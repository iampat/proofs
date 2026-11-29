import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Nat.Pairing
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import PiTower.Verified.FrozenRound3

/-!
# Track IV Gold: Kirby–Zilber Exponential-Field Barrier (`PiTower.Verified.ExponentialFieldBarrier`)

Clean-room Lean 4 formalization of `PiTower.FrozenRound3.T_T4_2`: finite partial exponential-field
5-point configuration encoding `^4 π_K = N` (`N ≥ 2`), Zilber predimension non-negativity on proper
subspaces, free kernel-preserving `(e)`/`(l)` extensions, relative predimension along chains, full
countable ELA-field closure, and O3 hypothesis-necessity witnesses.
-/

namespace PiTower.ExponentialFieldBarrier

open scoped Cardinal Polynomial Matrix

/-! ## Section 1: Core Predimension Definitions & Transcendence-Degree Lemmas -/

/-- The graph set `V ∪ E(V)` of a partial exponential map `E : D → Fˣ` restricted to a
`ℚ`-subspace `V ≤ D`. -/
def expGraphSet {F : Type} [Field F] [CharZero F]
    {D : Submodule ℚ F} (E : D → Fˣ)
    (V : Submodule ℚ F) (hVD : V ≤ D) : Set F :=
  (V : Set F) ∪ Set.range (fun x : V => ((E ⟨x.1, hVD x.2⟩ : Fˣ) : F))

/-- Non-negativity of Zilber's predimension `δ_{ℚ̄}(V) ≥ 0` over `algebraicClosure ℚ F`:
`Module.rank ℚ V ≤ trdeg_{ℚ̄} ℚ̄(V ∪ E(V))`. -/
def ZilberPredimNonnegOverQBar {F : Type} [Field F] [CharZero F]
    {D : Submodule ℚ F} (E : D → Fˣ)
    (V : Submodule ℚ F) (hVD : V ≤ D) : Prop :=
  Module.rank ℚ V ≤
    Algebra.trdeg ↥(algebraicClosure ℚ F)
      (IntermediateField.adjoin (E := F) ↥(algebraicClosure ℚ F) (expGraphSet E V hVD))

/-- Every intermediate field `IntermediateField.adjoin K S` is algebraic over the subalgebra
`Algebra.adjoin K S` (each element is a quotient `a / b` of elements in `Algebra.adjoin K S`). -/
theorem isAlgebraic_algebraAdjoin_intermediateField {K E : Type*} [Field K] [Field E]
    [Algebra K E] (S : Set E) :
    Algebra.IsAlgebraic
      (Algebra.adjoin K (Set.range (fun x : S => (⟨x.1, IntermediateField.subset_adjoin K S x.2⟩ :
        IntermediateField.adjoin K S))))
      (IntermediateField.adjoin K S) := by
  let fL : S → IntermediateField.adjoin K S :=
    fun x => ⟨x.1, IntermediateField.subset_adjoin K S x.2⟩
  have htop : (IntermediateField.adjoin K (Set.range fL) :
      IntermediateField K (IntermediateField.adjoin K S)) = ⊤ := by
    ext ⟨y, hy⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : IntermediateField.adjoin K S ≤
        (IntermediateField.adjoin K (Set.range fL)).map (IntermediateField.adjoin K S).val := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact ⟨fL ⟨z, hz⟩, IntermediateField.subset_adjoin K _ ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    obtain ⟨⟨z, hz⟩, hz_mem, hzy⟩ := hsub hy
    have hEq : (⟨z, hz⟩ : IntermediateField.adjoin K S) = ⟨y, hy⟩ := Subtype.ext hzy
    rwa [← hEq]
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin K (Set.range fL) := by rw [htop]; trivial
  rw [IntermediateField.mem_adjoin_iff_div] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  by_cases hb0 : b = 0
  · simp [hb0, isAlgebraic_zero]
  · have ha_alg : IsAlgebraic (Algebra.adjoin K (Set.range fL)) a :=
      isAlgebraic_algebraMap (R := Algebra.adjoin K (Set.range fL))
        (A := IntermediateField.adjoin K S) ⟨a, ha⟩
    have hbinv_alg : IsAlgebraic (Algebra.adjoin K (Set.range fL)) b⁻¹ := by
      refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun p : Polynomial (Algebra.adjoin K (Set.range fL)) => p.coeff 0) h0
        simp at h1
      · simp [hb0]
    simpa [div_eq_mul_inv] using ha_alg.mul hbinv_alg

/-- Transcendence degree of `IntermediateField.adjoin K S` is bounded above by `#S`. -/
theorem trdeg_adjoin_le_card {K E : Type*} [Field K] [Field E] [Algebra K E] (S : Set E) :
    Algebra.trdeg K (IntermediateField.adjoin K S) ≤ #S := by
  let fL : S → IntermediateField.adjoin K S :=
    fun x => ⟨x.1, IntermediateField.subset_adjoin K S x.2⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fL)) (IntermediateField.adjoin K S) :=
    isAlgebraic_algebraAdjoin_intermediateField S
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range fL)
  exact hle.trans (Cardinal.mk_range_le (f := fL))

/-- General transcendence-degree invariance when changing base field from `ℚ` to any
`ℚ`-algebraic intermediate field `B : IntermediateField ℚ F`. -/
theorem trdeg_adjoin_of_isAlgebraic_base {F : Type} [Field F] [CharZero F]
    (B : IntermediateField ℚ F) [Algebra.IsAlgebraic ℚ ↥B] (S : Set F) :
    Algebra.trdeg ↥B (IntermediateField.adjoin (E := F) ↥B S) =
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) := by
  let LQ : IntermediateField ℚ F := IntermediateField.adjoin ℚ S
  let LB : IntermediateField ↥B F := IntermediateField.adjoin (E := F) ↥B S
  let E : IntermediateField ↥LQ F := IntermediateField.adjoin (E := F) ↥LQ (B : Set F)
  -- Step 1: `trdeg ↥B LB = trdeg ℚ LB`.
  have hadd1 := trdeg_add_eq (A := ↥LB) ℚ ↥B
  have htr0 : Algebra.trdeg ℚ ↥B = 0 := trdeg_eq_zero
  rw [htr0, zero_add] at hadd1
  -- Step 2: `E = LQ(B)` has the same underlying elements in `F` as `LB = B(S)`.
  have hmem_iff : ∀ x : F, x ∈ LB ↔ x ∈ E := by
    have hLB_res : LB.restrictScalars ℚ = IntermediateField.adjoin ℚ ((B : Set F) ∪ S) :=
      IntermediateField.restrictScalars_adjoin ℚ B S
    have hE_res : E.restrictScalars ℚ = IntermediateField.adjoin ℚ ((B : Set F) ∪ S) := by
      rw [IntermediateField.restrictScalars_adjoin ℚ LQ (B : Set F)]
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro y (hyLQ | hyB)
        · exact IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_right hyLQ
        · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hyB)
      · rw [IntermediateField.adjoin_le_iff]
        rintro y (hyB | hyS)
        · exact IntermediateField.subset_adjoin ℚ _ (Or.inr hyB)
        · exact IntermediateField.subset_adjoin ℚ _
            (Or.inl (IntermediateField.subset_adjoin ℚ S hyS))
    intro x
    change x ∈ LB.restrictScalars ℚ ↔ x ∈ E.restrictScalars ℚ
    rw [hLB_res, hE_res]
  have htr_LB_E : Algebra.trdeg ℚ ↥LB = Algebra.trdeg ℚ ↥E := by
    let e : ↥LB ≃ₐ[ℚ] ↥E :=
      { toFun := fun x => ⟨x.1, (hmem_iff x.1).mp x.2⟩
        invFun := fun x => ⟨x.1, (hmem_iff x.1).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact le_antisymm
      (trdeg_le_of_injective e.toAlgHom e.injective)
      (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
  -- Step 3: `E` is algebraic over `LQ`, so `trdeg ℚ E = trdeg ℚ LQ`.
  have : Algebra.IsAlgebraic ↥LQ ↥E := by
    refine IntermediateField.isAlgebraic_adjoin fun z hzB => ?_
    have hz_Q : IsAlgebraic ℚ (⟨z, hzB⟩ : ↥B) := Algebra.IsAlgebraic.isAlgebraic (⟨z, hzB⟩ : ↥B)
    have hz_F : IsAlgebraic ℚ z := by
      rcases hz_Q with ⟨p, hp, hpeval⟩
      refine ⟨p, hp, ?_⟩
      have hmap := Polynomial.aeval_algHom_apply B.val (⟨z, hzB⟩ : ↥B) p
      simpa [hpeval] using hmap
    exact (hz_F.tower_top ↥LQ).isIntegral
  have hadd2 := trdeg_add_eq (A := ↥E) ℚ ↥LQ
  have htr2 : Algebra.trdeg ↥LQ ↥E = 0 := trdeg_eq_zero
  rw [htr2, add_zero] at hadd2
  exact hadd1.trans (htr_LB_E.trans hadd2.symm)

/-- Transcendence degree over `algebraicClosure ℚ F` equals transcendence degree over `ℚ`. -/
theorem trdeg_adjoin_algCl_eq {F : Type} [Field F] [CharZero F] (S : Set F) :
    Algebra.trdeg ↥(algebraicClosure ℚ F)
      (IntermediateField.adjoin (E := F) ↥(algebraicClosure ℚ F) S) =
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) := by
  have : Algebra.IsAlgebraic ℚ ↥(algebraicClosure ℚ F) := algebraicClosure.isAlgebraic ℚ F
  exact trdeg_adjoin_of_isAlgebraic_base (algebraicClosure ℚ F) S

/-- Enlarging the base field `L₀ ≤ F₀` can only decrease or preserve transcendence degree of
`adjoin _ S`. -/
theorem trdeg_adjoin_le_of_base_le {E : Type} [Field E] [CharZero E]
    {L₀ F₀ : IntermediateField ℚ E} (hLF : L₀ ≤ F₀) (S : Set E) :
    Algebra.trdeg ↥F₀ (IntermediateField.adjoin ↥F₀ S) ≤
      Algebra.trdeg ↥L₀ (IntermediateField.adjoin ↥L₀ S) := by
  let A : IntermediateField ↥L₀ E := IntermediateField.adjoin ↥L₀ S
  let B : IntermediateField ↥F₀ E := IntermediateField.adjoin ↥F₀ S
  obtain ⟨s, hs_basis⟩ := exists_isTranscendenceBasis ↥L₀ ↥A
  have hcard_eq : #(↥s) = Algebra.trdeg ↥L₀ ↥A := hs_basis.cardinalMk_eq_trdeg
  let tE : ↥s → E := fun i => (i.1 : E)
  let K_sub : IntermediateField ↥F₀ E := IntermediateField.adjoin ↥F₀ (Set.range tE)
  let B_over_K : IntermediateField ↥K_sub E := IntermediateField.adjoin ↥K_sub S
  -- Every element of `A` is algebraic over `K_sub` inside `E`.
  have hA_alg_K : ∀ x : ↥A, IsAlgebraic ↥K_sub (x : E) := by
    intro x
    have hx_alg : IsAlgebraic ↥(Algebra.adjoin ↥L₀ (Set.range (Subtype.val : ↥s → ↥A))) x :=
      hs_basis.isAlgebraic.isAlgebraic x
    have hmem_K : ∀ y ∈ Algebra.adjoin ↥L₀ (Set.range (Subtype.val : ↥s → ↥A)), (y : E) ∈ K_sub := by
      intro y hy
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin ↥F₀ (Set.range tE) ⟨i, rfl⟩
      · intro r
        exact K_sub.algebraMap_mem ⟨(r : E), hLF r.2⟩
      · intro u v _ _ hu hv
        exact K_sub.add_mem hu hv
      · intro u v _ _ hu hv
        exact K_sub.mul_mem hu hv
    let φ : ↥(Algebra.adjoin ↥L₀ (Set.range (Subtype.val : ↥s → ↥A))) →+* ↥K_sub :=
      { toFun := fun y => ⟨(y.1 : E), hmem_K y.1 y.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hφ_inj : Function.Injective φ := fun u v h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : ↥K_sub => (z : E)) h))
    rcases hx_alg with ⟨p, hp_ne, hp_eval⟩
    refine ⟨p.map φ, fun h0 => hp_ne (Polynomial.map_injective φ hφ_inj (by simpa using h0)), ?_⟩
    have h1 : Polynomial.aeval (x : E) (p.map φ) = ((Polynomial.aeval x p : ↥A) : E) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      have hcomp : (algebraMap ↥K_sub E).comp φ =
          A.val.toRingHom.comp (algebraMap ↥(Algebra.adjoin ↥L₀ (Set.range (Subtype.val : ↥s → ↥A))) ↥A) := rfl
      rw [hcomp]
      exact (Polynomial.hom_eval₂ p
        (algebraMap ↥(Algebra.adjoin ↥L₀ (Set.range (Subtype.val : ↥s → ↥A))) ↥A)
        A.val.toRingHom x).symm
    rw [h1, hp_eval]
    rfl
  -- `B_over_K` is algebraic over `K_sub` because every `x ∈ S` lies in `A`.
  have : Algebra.IsAlgebraic ↥K_sub ↥B_over_K := by
    refine IntermediateField.isAlgebraic_adjoin fun z hzS => ?_
    exact (hA_alg_K ⟨z, IntermediateField.subset_adjoin ↥L₀ S hzS⟩).isIntegral
  -- `B` embeds into `B_over_K` over `F₀`.
  have hB_le : B ≤ B_over_K.restrictScalars ↥F₀ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hzS
    exact IntermediateField.subset_adjoin ↥K_sub S hzS
  have htr_B_le : Algebra.trdeg ↥F₀ ↥B ≤ Algebra.trdeg ↥F₀ ↥B_over_K := by
    let ι : ↥B →ₐ[↥F₀] ↥B_over_K :=
      { toFun := fun x => ⟨x.1, hB_le x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl,
        commutes' := fun _ => rfl }
    exact trdeg_le_of_injective ι (fun a b h => Subtype.ext (congrArg (fun z : ↥B_over_K => (z : E)) h))
  have hadd := trdeg_add_eq (A := ↥B_over_K) ↥F₀ ↥K_sub
  have htr0 : Algebra.trdeg ↥K_sub ↥B_over_K = 0 := trdeg_eq_zero
  rw [htr0, add_zero] at hadd
  have htr_K : Algebra.trdeg ↥F₀ ↥K_sub ≤ #(↥s) :=
    (trdeg_adjoin_le_card (Set.range tE)).trans (Cardinal.mk_range_le (f := tE))
  exact htr_B_le.trans (hadd.symm.le.trans (htr_K.trans_eq hcard_eq))

/-- Lower bound for transcendence degree when extending from a sub-graph `L₀ ≤ F₀`:
`trdeg ℚ L₀ + trdeg F₀ (adjoin F₀ S) ≤ trdeg ℚ (adjoin ℚ S)` whenever `L₀ ≤ adjoin ℚ S` and `L₀ ≤ F₀`. -/
theorem trdeg_add_base_le {E : Type} [Field E] [CharZero E]
    {L₀ F₀ : IntermediateField ℚ E} (hLF : L₀ ≤ F₀) (S : Set E)
    (hL₀_le : L₀ ≤ IntermediateField.adjoin ℚ S) :
    Algebra.trdeg ℚ ↥L₀ + Algebra.trdeg ↥F₀ (IntermediateField.adjoin ↥F₀ S) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) := by
  let L := IntermediateField.adjoin ℚ S
  let A : IntermediateField ↥L₀ E := IntermediateField.adjoin ↥L₀ S
  have hA_eq : A.restrictScalars ℚ = L := by
    rw [IntermediateField.restrictScalars_adjoin]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (hxL | hxS)
      · exact hL₀_le hxL
      · exact IntermediateField.subset_adjoin ℚ S hxS
    · exact IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_right
  have hmem_iff : ∀ x : E, x ∈ A ↔ x ∈ L := by
    intro x
    change x ∈ A.restrictScalars ℚ ↔ x ∈ L
    rw [hA_eq]
  have hadd := trdeg_add_eq (A := ↥A) ℚ ↥L₀
  have htr_eq : Algebra.trdeg ℚ ↥A = Algebra.trdeg ℚ ↥L := by
    let e : ↥A ≃ₐ[ℚ] ↥L :=
      { toFun := fun x => ⟨x.1, (hmem_iff x.1).mp x.2⟩
        invFun := fun x => ⟨x.1, (hmem_iff x.1).mpr x.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
        commutes' := fun _ => rfl }
    exact le_antisymm
      (trdeg_le_of_injective e.toAlgHom e.injective)
      (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
  rw [← htr_eq, ← hadd]
  gcongr
  exact trdeg_adjoin_le_of_base_le hLF S

/-! ## Section 2: Countable Relatively Algebraically Closed Subfields of `ℂ` & `ℚ`-Power Homomorphisms -/

/-- Relative algebraic closure of `F : IntermediateField ℚ ℂ` inside `ℂ`. -/
noncomputable def algCl (F : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure ↥F ℂ).restrictScalars ℚ

theorem mem_algCl_iff (F : IntermediateField ℚ ℂ) (z : ℂ) :
    z ∈ algCl F ↔ IsAlgebraic ↥F z :=
  mem_algebraicClosure_iff (F := ↥F) (E := ℂ)

theorem le_algCl (F : IntermediateField ℚ ℂ) : F ≤ algCl F := by
  intro x hx
  rw [mem_algCl_iff]
  exact isAlgebraic_algebraMap (R := ↥F) (A := ℂ) ⟨x, hx⟩

/-- Any subfield `F : IntermediateField ℚ ℂ` closed under algebraic elements in `ℂ` is algebraically closed. -/
theorem isAlgClosed_of_relAlgClosed (F : IntermediateField ℚ ℂ)
    (hclosed : ∀ z : ℂ, IsAlgebraic ↥F z → z ∈ F) : IsAlgClosed ↥F := by
  refine IsAlgClosed.of_exists_root ↥F fun p _ hirr => ?_
  have hp_deg : p.degree ≠ 0 := by
    intro h0
    have hne : p ≠ 0 := hirr.ne_zero
    have hC := Polynomial.eq_C_of_degree_eq_zero h0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc
      apply hne
      rw [hC, hc, map_zero]
    have hu : IsUnit p := by
      rw [hC]
      exact (IsUnit.mk0 (p.coeff 0) hc0).map Polynomial.C
    exact hirr.not_isUnit hu
  let pC : Polynomial ℂ := p.map F.val.toRingHom
  have hpC_deg : pC.degree ≠ 0 := by
    rwa [Polynomial.degree_map_eq_of_injective F.val.injective]
  obtain ⟨z, hz_root⟩ := IsAlgClosed.exists_root pC hpC_deg
  have hz_alg : IsAlgebraic ↥F z := by
    refine ⟨p, hirr.ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hz_root
  have hzF : z ∈ F := hclosed z hz_alg
  refine ⟨⟨z, hzF⟩, ?_⟩
  apply F.val.injective
  rw [map_zero]
  have h1 : F.val.toRingHom (Polynomial.eval ⟨z, hzF⟩ p) = Polynomial.eval z pC := by
    rw [show pC = p.map F.val.toRingHom from rfl, Polynomial.eval_map]
    exact Polynomial.hom_eval₂ p (RingHom.id ↥F) F.val.toRingHom ⟨z, hzF⟩
  change F.val.toRingHom (Polynomial.eval ⟨z, hzF⟩ p) = 0
  rw [h1]
  exact hz_root

/-- `algCl F` is closed under algebraic elements in `ℂ`. -/
theorem algCl_relAlgClosed (F : IntermediateField ℚ ℂ) :
    ∀ z : ℂ, IsAlgebraic ↥(algCl F) z → z ∈ algCl F := by
  intro z hz
  rw [mem_algCl_iff]
  let A : IntermediateField ↥F ℂ := algebraicClosure ↥F ℂ
  have : Algebra.IsAlgebraic ↥F ↥A := algebraicClosure.isAlgebraic ↥F ℂ
  have hzA : IsAlgebraic ↥A z := by
    rcases hz with ⟨p, hp, hpeval⟩
    let e : ↥(algCl F) ≃+* ↥A := RingEquiv.refl _
    refine ⟨p.map e.toRingHom, Polynomial.map_ne_zero hp, ?_⟩
    have hcomp : (algebraMap ↥A ℂ).comp e.toRingHom = algebraMap ↥(algCl F) ℂ := rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hpeval
  let L : IntermediateField ↥A ℂ := IntermediateField.adjoin ↥A {z}
  have : Algebra.IsAlgebraic ↥A ↥L := IntermediateField.isAlgebraic_adjoin_simple hzA.isIntegral
  have : Algebra.IsAlgebraic ↥F ↥L := Algebra.IsAlgebraic.trans ↥F ↥A ↥L
  have hzL : z ∈ L := IntermediateField.subset_adjoin ↥A {z} rfl
  rcases (Algebra.IsAlgebraic.isAlgebraic (⟨z, hzL⟩ : ↥L) : IsAlgebraic ↥F (⟨z, hzL⟩ : ↥L)) with
    ⟨q, hq_ne, hq_eval⟩
  refine ⟨q, hq_ne, ?_⟩
  have hmap := Polynomial.aeval_algHom_apply (L.val.restrictScalars ↥F) (⟨z, hzL⟩ : ↥L) q
  simpa [hq_eval] using hmap

/-- Any countable ring `R` has a countable polynomial ring `Polynomial R`. -/
theorem countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let fromList : List R → Polynomial R := fun l =>
    ∑ i : Fin l.length, Polynomial.monomial i.1 (l.get i)
  have hsurj : Function.Surjective fromList := by
    intro p
    refine ⟨(List.finRange (p.natDegree + 1)).map (fun i => p.coeff i.1), ?_⟩
    dsimp only [fromList]
    have hlen : ((List.finRange (p.natDegree + 1)).map (fun i => p.coeff i.1)).length =
        p.natDegree + 1 := by simp
    conv_rhs => rw [Polynomial.as_sum_range' p (p.natDegree + 1) (Nat.lt_succ_self _)]
    rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (p.coeff i)) (p.natDegree + 1)]
    refine Finset.sum_bij (fun i _ => ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a b _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, lt_of_lt_of_eq j.2 hlen.symm⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by simp)
  exact hsurj.countable

/-- `algCl F` is countable whenever `F` is countable. -/
theorem countable_algCl (F : IntermediateField ℚ ℂ) [Countable ↥F] : Countable ↥(algCl F) := by
  have : Countable (Polynomial ↥F) := countable_polynomial
  have hS : Set.Countable (algCl F : Set ℂ) := by
    have hsub : (algCl F : Set ℂ) ⊆
        ⋃ p : { p : Polynomial ↥F // p ≠ 0 },
          ((p.1.map F.val.toRingHom).roots.toFinset : Set ℂ) := by
      intro z hz
      rw [Set.mem_iUnion]
      rcases (mem_algCl_iff F z).mp hz with ⟨p, hp_ne, hp_eval⟩
      refine ⟨⟨p, hp_ne⟩, ?_⟩
      have hne : p.map F.val.toRingHom ≠ 0 := Polynomial.map_ne_zero hp_ne
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hp_eval
      exact hp_eval
    exact (Set.countable_iUnion fun p =>
      (p.1.map F.val.toRingHom).roots.toFinset.countable_toSet).mono hsub
  exact hS.to_subtype

/-- `IntermediateField.adjoin ℚ S` is countable whenever `S : Set ℂ` is countable. -/
theorem countable_adjoin_rat {S : Set ℂ} (hS : S.Countable) :
    Countable ↥(IntermediateField.adjoin ℚ S) := by
  have : Countable ↥S := hS.to_subtype
  let R : Subalgebra ℚ ℂ := Algebra.adjoin ℚ S
  let evalTerm : ℚ × List ↥S → ℂ := fun t => (t.1 : ℂ) * (t.2.map Subtype.val).prod
  let evalList : List (ℚ × List ↥S) → ℂ := fun l => (l.map evalTerm).sum
  have heval_mem : ∀ l : List (ℚ × List ↥S), evalList l ∈ R := by
    intro l
    induction l with
    | nil => simp [evalList, R.zero_mem]
    | cons t ts ih =>
      simp only [evalList, List.map_cons, List.sum_cons]
      refine R.add_mem ?_ ih
      refine R.mul_mem (R.algebraMap_mem t.1) ?_
      clear ih ts
      induction t.2 with
      | nil => simp [R.one_mem]
      | cons x xs ihx =>
        simp only [List.map_cons, List.prod_cons]
        exact R.mul_mem (Algebra.subset_adjoin x.2) ihx
  have hmul_list : ∀ l₁ l₂ : List (ℚ × List ↥S),
      evalList (l₁.flatMap fun t₁ => l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)) =
        evalList l₁ * evalList l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂
      simp [evalList]
    | cons t₁ ts₁ ih₁ =>
      intro l₂
      simp only [List.flatMap_cons, List.map_append, List.sum_append, evalList,
        List.map_cons, List.sum_cons, add_mul]
      rw [show (List.map evalTerm (ts₁.flatMap fun t₁ => l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2))).sum =
        (ts₁.map evalTerm).sum * (l₂.map evalTerm).sum from ih₁ l₂]
      congr 1
      clear ih₁ ts₁
      induction l₂ with
      | nil => simp
      | cons t₂ ts₂ ih₂ =>
        simp only [List.map_cons, List.sum_cons, mul_add] at ih₂ ⊢
        rw [ih₂]
        congr 1
        simp only [evalTerm, List.map_append, List.prod_append, Rat.cast_mul]
        ring
  have hR_count : Countable ↥R := by
    have hsurj : Function.Surjective (fun l : List (ℚ × List ↥S) => (⟨evalList l, heval_mem l⟩ : ↥R)) := by
      rintro ⟨y, hy⟩
      have hex : ∃ l : List (ℚ × List ↥S), evalList l = y := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
        · intro x hx
          exact ⟨[(1, [⟨x, hx⟩])], by simp [evalList, evalTerm]⟩
        · intro q
          exact ⟨[(q, [])], by simp [evalList, evalTerm]⟩
        · rintro u v _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
          exact ⟨l₁ ++ l₂, by simp [evalList]⟩
        · rintro u v _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
          exact ⟨l₁.flatMap fun t₁ => l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2), hmul_list l₁ l₂⟩
      rcases hex with ⟨l, hl⟩
      exact ⟨l, Subtype.ext hl⟩
    exact hsurj.countable
  have hL_surj : Function.Surjective
      (fun ab : ↥R × ↥R =>
        (⟨(ab.1 : ℂ) / (ab.2 : ℂ),
          IntermediateField.div_mem _
            (IntermediateField.algebra_adjoin_le_adjoin ℚ S ab.1.2)
            (IntermediateField.algebra_adjoin_le_adjoin ℚ S ab.2.2)⟩ :
          ↥(IntermediateField.adjoin ℚ S))) := by
    rintro ⟨y, hy⟩
    rw [IntermediateField.mem_adjoin_iff_div] at hy
    rcases hy with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact hL_surj.countable

/-- Over any countable subfield `F : IntermediateField ℚ ℂ`, there exists a complex number
transcendental over `F`. -/
theorem exists_transcendental_over_countable (F : IntermediateField ℚ ℂ) [Countable ↥F] :
    ∃ t : ℂ, ¬ IsAlgebraic ↥F t := by
  have : Countable ↥(algCl F) := countable_algCl F
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (Subtype.val : ↥(algCl F) → ℂ) := by
    intro z
    exact ⟨⟨z, (mem_algCl_iff F z).mpr (hall z)⟩, rfl⟩
  have hle : Cardinal.mk ℂ ≤ Cardinal.mk ↥(algCl F) := Cardinal.mk_le_of_surjective hsurj
  have hcount : Cardinal.mk ↥(algCl F) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hlt : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  exact not_lt_of_ge (hle.trans hcount) hlt

/-- Adjoining a transcendental element extends an `AlgebraicIndependent` tuple by one coordinate. -/
theorem algebraicIndependent_snoc_of_not_isAlgebraic {F : IntermediateField ℚ ℂ}
    {n : ℕ} {v : Fin n → ℂ} (hv : AlgebraicIndependent ↥F v)
    {t : ℂ} (ht : ¬ IsAlgebraic ↥(IntermediateField.adjoin ↥F (Set.range v)) t) :
    AlgebraicIndependent ↥F (Fin.snoc v t) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP_ne
  let L := IntermediateField.adjoin ↥F (Set.range v)
  let e := MvPolynomial.finSuccEquiv ↥F n
  let σ : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := Fin.cases (Fin.last n) Fin.castSucc
      invFun := Fin.lastCases 0 Fin.succ
      left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp }
  let Q : Polynomial (MvPolynomial (Fin n) ↥F) := e (MvPolynomial.rename σ.symm P)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hP_ne
    have h1 : MvPolynomial.rename σ.symm P = 0 := e.injective (by simpa [Q] using h0)
    exact (MvPolynomial.rename_injective σ.symm σ.symm.injective) (by simpa using h1)
  let ev_v : MvPolynomial (Fin n) ↥F →+* ↥L :=
    (MvPolynomial.aeval (fun i : Fin n => (⟨v i, IntermediateField.subset_adjoin ↥F _ ⟨i, rfl⟩⟩ : ↥L))).toRingHom
  have hev_inj : Function.Injective ev_v := by
    intro p₁ p₂ heq
    have hval : MvPolynomial.aeval v p₁ = MvPolynomial.aeval v p₂ := by
      have h1 := congrArg (fun z : ↥L => (z : ℂ)) heq
      have hcomp : ∀ q : MvPolynomial (Fin n) ↥F,
          ((ev_v q : ↥L) : ℂ) = MvPolynomial.aeval v q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a => simp [ev_v]
        | add a b ha hb =>
          rw [map_add, IntermediateField.coe_add, ha, hb, map_add]
        | mul_X a i ha =>
          rw [map_mul, IntermediateField.coe_mul, ha, map_mul]
          simp [ev_v]
      rwa [hcomp p₁, hcomp p₂] at h1
    exact (algebraicIndependent_iff_injective_aeval.mp hv) hval
  let q_poly : Polynomial ↥L := Q.map ev_v
  have hq_ne : q_poly ≠ 0 :=
    fun h0 => hQ_ne (Polynomial.map_injective ev_v hev_inj (by simpa [q_poly] using h0))
  have hq_eval : Polynomial.aeval t q_poly = 0 := by
    let w : Fin (n + 1) → ℂ := Fin.cons t v
    let lhsHom : MvPolynomial (Fin (n + 1)) ↥F →+* ℂ :=
      ((Polynomial.aeval t).toRingHom.comp (Polynomial.mapRingHom ev_v)).comp e.toRingHom
    have hcomp_eq : lhsHom = (MvPolynomial.aeval w).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        have hL : lhsHom (MvPolynomial.C a) = Polynomial.aeval t ((e (MvPolynomial.C a)).map ev_v) := rfl
        have hR : (MvPolynomial.aeval w).toRingHom (MvPolynomial.C a) = (a : ℂ) := by simp
        rw [hL, hR]
        have hC : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := e.commutes a
        rw [hC, Polynomial.map_C, Polynomial.aeval_C]
        change ((ev_v (MvPolynomial.C a) : ↥L) : ℂ) = (a : ℂ)
        simp [ev_v]
      · intro i
        have hL : lhsHom (MvPolynomial.X i) = Polynomial.aeval t ((e (MvPolynomial.X i)).map ev_v) := rfl
        have hR : (MvPolynomial.aeval (R := ↥F) w).toRingHom (MvPolynomial.X i) = w i := by simp
        rw [hL, hR]
        refine Fin.cases ?_ ?_ i
        · have hX0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
          rw [hX0, Polynomial.map_X, Polynomial.aeval_X]
          rfl
        · intro j
          have hXs : e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
            MvPolynomial.finSuccEquiv_X_succ
          rw [hXs, Polynomial.map_C, Polynomial.aeval_C]
          change ((ev_v (MvPolynomial.X j) : ↥L) : ℂ) = w j.succ
          simp [ev_v, w]
    have hsnoc : w ∘ σ.symm = Fin.snoc v t := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [w, σ]
      · intro j
        simp [w, σ]
    have hq_lhs : Polynomial.aeval t q_poly = lhsHom (MvPolynomial.rename σ.symm P) := rfl
    rw [hq_lhs, hcomp_eq]
    change MvPolynomial.aeval w (MvPolynomial.rename σ.symm P) = 0
    rw [MvPolynomial.aeval_rename, hsnoc, hP]
  exact ht ⟨q_poly, hq_ne, hq_eval⟩

/-! ### Divisible-Group `ℚ`-Power & Root-of-Unity Homomorphisms in `ℂ` -/

/-- Complex `ℚ`-power map `q ↦ exp (q * log w)` for `w ≠ 0`. -/
noncomputable def qPow (w : ℂ) (q : ℚ) : ℂ :=
  Complex.exp ((q : ℂ) * Complex.log w)

theorem qPow_ne_zero (w : ℂ) (q : ℚ) : qPow w q ≠ 0 :=
  Complex.exp_ne_zero _

theorem qPow_zero (w : ℂ) : qPow w 0 = 1 := by
  simp [qPow]

theorem qPow_one {w : ℂ} (hw : w ≠ 0) : qPow w 1 = w := by
  simp [qPow, Complex.exp_log hw]

theorem qPow_add (w : ℂ) (q₁ q₂ : ℚ) : qPow w (q₁ + q₂) = qPow w q₁ * qPow w q₂ := by
  dsimp only [qPow]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem qPow_pow_den {w : ℂ} (hw : w ≠ 0) (q : ℚ) :
    qPow w q ^ q.den = w ^ q.num := by
  dsimp only [qPow]
  rw [← Complex.exp_nat_mul]
  have hmul : (q.den : ℂ) * ((q : ℂ) * Complex.log w) = (q.num : ℂ) * Complex.log w := by
    have hq : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
      exact_mod_cast Rat.den_mul_eq_num q
    linear_combination Complex.log w * hq
  rw [hmul, Complex.exp_int_mul, Complex.exp_log hw]

theorem qPow_intCast {w : ℂ} (hw : w ≠ 0) (n : ℤ) : qPow w (n : ℚ) = w ^ n := by
  dsimp only [qPow]
  push_cast
  rw [Complex.exp_int_mul, Complex.exp_log hw]

/-- If `F : IntermediateField ℚ ℂ` is relatively algebraically closed in `ℂ` and `w ∈ F`, `w ≠ 0`,
then `qPow w q ∈ F` for every `q : ℚ`. -/
theorem qPow_mem_of_relAlgClosed {F : IntermediateField ℚ ℂ}
    (hclosed : ∀ z : ℂ, IsAlgebraic ↥F z → z ∈ F) {w : ℂ} (hwF : w ∈ F) (hw : w ≠ 0) (q : ℚ) :
    qPow w q ∈ F := by
  apply hclosed
  have hwn_mem : w ^ q.num ∈ F := zpow_mem hwF q.num
  refine ⟨Polynomial.X ^ q.den - Polynomial.C ⟨w ^ q.num, hwn_mem⟩, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial ↥F => p.coeff q.den) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte,
      q.pos.ne', Polynomial.coeff_zero, sub_zero] at hc
    exact one_ne_zero hc
  · simp [qPow_pow_den hw q]

/-- Unit-valued `ℚ`-power homomorphism `q ↦ qPow w q` in `ℂˣ`. -/
noncomputable def qPowUnit (w : ℂ) (q : ℚ) : ℂˣ :=
  Units.mk0 (qPow w q) (qPow_ne_zero w q)

/-- Root-of-unity homomorphism `q ↦ exp (q * π * I)` mapping `ℚ` onto all roots of unity in `ℂˣ`
with `qRoot 1 = -1` and kernel `2ℤ`. -/
noncomputable def qRoot (q : ℚ) : ℂ :=
  Complex.exp ((q : ℂ) * (Real.pi : ℂ) * Complex.I)

theorem qRoot_ne_zero (q : ℚ) : qRoot q ≠ 0 :=
  Complex.exp_ne_zero _

theorem qRoot_zero : qRoot 0 = 1 := by simp [qRoot]

theorem qRoot_one : qRoot 1 = -1 := by
  simp [qRoot, Complex.exp_pi_mul_I]

theorem qRoot_add (q₁ q₂ : ℚ) : qRoot (q₁ + q₂) = qRoot q₁ * qRoot q₂ := by
  dsimp only [qRoot]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem qRoot_pow_den (q : ℚ) : qRoot q ^ q.den = (-1 : ℂ) ^ q.num := by
  dsimp only [qRoot]
  rw [← Complex.exp_nat_mul]
  have hmul : (q.den : ℂ) * ((q : ℂ) * (Real.pi : ℂ) * Complex.I) =
      (q.num : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    have hq : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
      exact_mod_cast Rat.den_mul_eq_num q
    linear_combination ((Real.pi : ℂ) * Complex.I) * hq
  rw [hmul, Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem qRoot_eq_one_iff (q : ℚ) : qRoot q = 1 ↔ ∃ k : ℤ, q = 2 * (k : ℚ) := by
  dsimp only [qRoot]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    have h1 : ((q : ℂ) - 2 * (k : ℂ)) * ((Real.pi : ℂ) * Complex.I) = 0 := by
      linear_combination hk
    have h2 : (q : ℂ) = 2 * (k : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpiI)
    have h3 : (q : ℂ) = ((2 * (k : ℚ) : ℚ) : ℂ) := by push_cast; exact h2
    exact Rat.cast_injective h3
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

theorem qRoot_mem_of_relAlgClosed {F : IntermediateField ℚ ℂ}
    (hclosed : ∀ z : ℂ, IsAlgebraic ↥F z → z ∈ F) (q : ℚ) : qRoot q ∈ F := by
  apply hclosed
  have hneg1_mem : (-1 : ℂ) ^ q.num ∈ F := zpow_mem (F.neg_mem F.one_mem) q.num
  refine ⟨Polynomial.X ^ q.den - Polynomial.C ⟨(-1 : ℂ) ^ q.num, hneg1_mem⟩, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial ↥F => p.coeff q.den) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte,
      q.pos.ne', Polynomial.coeff_zero, sub_zero] at hc
    exact one_ne_zero hc
  · simp [qRoot_pow_den q]

/-- Unit-valued root-of-unity homomorphism `q ↦ qRoot q` in `ℂˣ`. -/
noncomputable def qRootUnit (q : ℚ) : ℂˣ :=
  Units.mk0 (qRoot q) (qRoot_ne_zero q)

/-- Every element of finite order in `ℂˣ` lies in the image of `qRootUnit`. -/
theorem exists_qRootUnit_of_isOfFinOrder {ζ : ℂˣ} (hζ : IsOfFinOrder ζ) :
    ∃ q : ℚ, qRootUnit q = ζ := by
  rw [isOfFinOrder_iff_pow_eq_one] at hζ
  rcases hζ with ⟨n, hn_pos, hζn⟩
  have hζ_ne : (ζ : ℂ) ≠ 0 := ζ.ne_zero
  have hexp_n : Complex.exp ((n : ℂ) * Complex.log (ζ : ℂ)) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_log hζ_ne]
    have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) hζn
    simpa using h1
  rcases Complex.exp_eq_one_iff.mp hexp_n with ⟨k, hk⟩
  refine ⟨(2 * (k : ℚ)) / (n : ℚ), Units.ext ?_⟩
  change qRoot ((2 * (k : ℚ)) / (n : ℚ)) = (ζ : ℂ)
  dsimp only [qRoot]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have harg : (((2 * (k : ℚ)) / (n : ℚ) : ℚ) : ℂ) * (Real.pi : ℂ) * Complex.I =
      Complex.log (ζ : ℂ) := by
    push_cast
    apply mul_left_cancel₀ hn_ne
    calc (n : ℂ) * (2 * (k : ℂ) / (n : ℂ) * (Real.pi : ℂ) * Complex.I)
        = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hn_ne]
      _ = (n : ℂ) * Complex.log (ζ : ℂ) := hk.symm
  rw [harg, Complex.exp_log hζ_ne]

/-! ## Section 3: Partial Derivations on `FractionRing (MvPolynomial (Fin 4) B)` & Fact 2.3 -/

section FractionDeriv

variable {B : Type} [Field B]

private abbrev MvPoly4 (B : Type) [Field B] := MvPolynomial (Fin 4) B
private abbrev Frac4 (B : Type) [Field B] := FractionRing (MvPoly4 B)

/-- Lift `MvPolynomial.pderiv r` via the quotient rule to a `B`-derivation on `Frac4 B`. -/
noncomputable def pderivFracFun (r : Fin 4) : Frac4 B → Frac4 B :=
  fun x => Localization.liftOn x
    (fun (p : MvPoly4 B) (q : nonZeroDivisors (MvPoly4 B)) =>
      (algebraMap (MvPoly4 B) (Frac4 B) (q.1 * MvPolynomial.pderiv r p - p * MvPolynomial.pderiv r q.1)) /
      (algebraMap (MvPoly4 B) (Frac4 B) (q.1 * q.1)))
    (by
      intro p₁ p₂ q₁ q₂ hr
      rw [Localization.r_iff_exists] at hr
      rcases hr with ⟨u, hu⟩
      have hu_ne : (u : MvPoly4 B) ≠ 0 := nonZeroDivisors.ne_zero u.2
      have hcross : (q₂ : MvPoly4 B) * p₁ = (q₁ : MvPoly4 B) * p₂ :=
        mul_left_cancel₀ hu_ne (by linear_combination hu)
      have hderiv : MvPolynomial.pderiv r ((q₂ : MvPoly4 B) * p₁) =
          MvPolynomial.pderiv r ((q₁ : MvPoly4 B) * p₂) := congrArg (MvPolynomial.pderiv r) hcross
      simp only [Derivation.leibniz, smul_eq_mul] at hderiv
      have hnum : (q₂.1 * q₂.1) * (q₁.1 * MvPolynomial.pderiv r p₁ - p₁ * MvPolynomial.pderiv r q₁.1) =
          (q₁.1 * q₁.1) * (q₂.1 * MvPolynomial.pderiv r p₂ - p₂ * MvPolynomial.pderiv r q₂.1) := by
        linear_combination (q₁.1 * q₂.1) * hderiv -
          (q₂.1 * MvPolynomial.pderiv r q₁.1 + q₁.1 * MvPolynomial.pderiv r q₂.1) * hcross
      have hq1_ne : algebraMap (MvPoly4 B) (Frac4 B) q₁.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.2
      have hq2_ne : algebraMap (MvPoly4 B) (Frac4 B) q₂.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.2
      have hq1sq_ne : algebraMap (MvPoly4 B) (Frac4 B) (q₁.1 * q₁.1) ≠ 0 := by
        rw [map_mul]; exact mul_ne_zero hq1_ne hq1_ne
      have hq2sq_ne : algebraMap (MvPoly4 B) (Frac4 B) (q₂.1 * q₂.1) ≠ 0 := by
        rw [map_mul]; exact mul_ne_zero hq2_ne hq2_ne
      rw [div_eq_div_iff hq1sq_ne hq2sq_ne]
      have hmap := congrArg (algebraMap (MvPoly4 B) (Frac4 B)) hnum
      simp only [map_mul] at hmap ⊢
      linear_combination hmap)

theorem pderivFracFun_mk (r : Fin 4) (p : MvPoly4 B) (q : nonZeroDivisors (MvPoly4 B)) :
    pderivFracFun r (Localization.mk p q : Frac4 B) =
      (algebraMap (MvPoly4 B) (Frac4 B) (q.1 * MvPolynomial.pderiv r p - p * MvPolynomial.pderiv r q.1)) /
      (algebraMap (MvPoly4 B) (Frac4 B) (q.1 * q.1)) := rfl

private theorem pderivFracFun_add (r : Fin 4) (x y : Frac4 B) :
    pderivFracFun r (x + y) = pderivFracFun r x + pderivFracFun r y := by
  induction x using Localization.induction_on with
  | H a =>
    induction y using Localization.induction_on with
    | H b =>
      rcases a with ⟨p₁, q₁⟩
      rcases b with ⟨p₂, q₂⟩
      rw [Localization.add_mk, pderivFracFun_mk, pderivFracFun_mk, pderivFracFun_mk]
      have hq1 : algebraMap (MvPoly4 B) (Frac4 B) q₁.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.2
      have hq2 : algebraMap (MvPoly4 B) (Frac4 B) q₂.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.2
      simp only [Submonoid.coe_mul, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul]
      field_simp [hq1, hq2]
      ring

private theorem pderivFracFun_smul (r : Fin 4) (c : B) (x : Frac4 B) :
    pderivFracFun r (c • x) = c • pderivFracFun r x := by
  induction x using Localization.induction_on with
  | H a =>
    rcases a with ⟨p, q⟩
    have hsmul : c • (Localization.mk p q : Frac4 B) =
        Localization.mk (MvPolynomial.C c * p) q := by
      rw [Algebra.smul_def, show algebraMap B (Frac4 B) c =
        Localization.mk (MvPolynomial.C c) 1 from rfl, Localization.mk_mul]
      simp
    rw [hsmul, pderivFracFun_mk, pderivFracFun_mk]
    have hq : algebraMap (MvPoly4 B) (Frac4 B) q.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
    have hC : MvPolynomial.pderiv r (MvPolynomial.C c) = 0 := MvPolynomial.pderiv_C
    simp only [Derivation.leibniz, hC, smul_eq_mul, mul_zero, add_zero, map_sub, map_mul,
      Algebra.smul_def]
    have hCc : algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.C c) = algebraMap B (Frac4 B) c := rfl
    rw [hCc]
    field_simp [hq]

private theorem pderivFracFun_mul (r : Fin 4) (x y : Frac4 B) :
    pderivFracFun r (x * y) = x * pderivFracFun r y + y * pderivFracFun r x := by
  induction x using Localization.induction_on with
  | H a =>
    induction y using Localization.induction_on with
    | H b =>
      rcases a with ⟨p₁, q₁⟩
      rcases b with ⟨p₂, q₂⟩
      rw [Localization.mk_mul, pderivFracFun_mk, pderivFracFun_mk, pderivFracFun_mk]
      let ι : MvPoly4 B →+* Frac4 B := algebraMap (MvPoly4 B) (Frac4 B)
      have hq1 : ι q₁.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.2
      have hq2 : ι q₂.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.2
      have hmk : ∀ (u : MvPoly4 B) (v : nonZeroDivisors (MvPoly4 B)),
          (Localization.mk u v : Frac4 B) = ι u / ι v.1 := fun u v => by
        rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
      rw [hmk p₁ q₁, hmk p₂ q₂]
      change (ι ((q₁.1 * q₂.1) * MvPolynomial.pderiv r (p₁ * p₂) -
          (p₁ * p₂) * MvPolynomial.pderiv r (q₁.1 * q₂.1))) /
          (ι ((q₁.1 * q₂.1) * (q₁.1 * q₂.1))) =
        ι p₁ / ι q₁.1 * (ι (q₂.1 * MvPolynomial.pderiv r p₂ - p₂ * MvPolynomial.pderiv r q₂.1) /
          ι (q₂.1 * q₂.1)) +
        ι p₂ / ι q₂.1 * (ι (q₁.1 * MvPolynomial.pderiv r p₁ - p₁ * MvPolynomial.pderiv r q₁.1) /
          ι (q₁.1 * q₁.1))
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_mul]
      have hden1 : ι q₁.1 * ι q₂.1 * (ι q₁.1 * ι q₂.1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hq1 hq2) (mul_ne_zero hq1 hq2)
      have hden2 : ι q₁.1 * (ι q₂.1 * ι q₂.1) ≠ 0 := mul_ne_zero hq1 (mul_ne_zero hq2 hq2)
      have hden3 : ι q₂.1 * (ι q₁.1 * ι q₁.1) ≠ 0 := mul_ne_zero hq2 (mul_ne_zero hq1 hq1)
      rw [div_mul_div_comm, div_mul_div_comm, div_add_div _ _ hden2 hden3,
        div_eq_div_iff hden1 (mul_ne_zero hden2 hden3)]
      ring

/-- The `r`-th partial derivation on `Frac4 B` over `B`. -/
noncomputable def pderivFrac (r : Fin 4) : Derivation B (Frac4 B) (Frac4 B) where
  toFun := pderivFracFun r
  map_add' := pderivFracFun_add r
  map_smul' := pderivFracFun_smul r
  map_one_eq_zero' := by
    show pderivFracFun r 1 = 0
    have h1 : (1 : Frac4 B) = Localization.mk 1 1 :=
      (Localization.mk_self (1 : nonZeroDivisors (MvPoly4 B))).symm
    rw [h1, pderivFracFun_mk]
    simp
  leibniz' x y := by
    simpa [smul_eq_mul] using pderivFracFun_mul r x y

theorem pderivFrac_algebraMap (r : Fin 4) (p : MvPoly4 B) :
    pderivFrac r (algebraMap (MvPoly4 B) (Frac4 B) p) =
      algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.pderiv r p) := by
  change pderivFracFun r (Localization.mk p 1 : Frac4 B) = _
  rw [pderivFracFun_mk]
  simp

theorem pderivFrac_X (r s : Fin 4) :
    pderivFrac r (algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X s)) =
      if r = s then 1 else 0 := by
  rw [pderivFrac_algebraMap, MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all [eq_comm]

/-- Chain rule for any `B`-derivation `D` evaluated on a multivariate polynomial `P`. -/
theorem derivation_aeval_mvPolynomial {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : Derivation B (Frac4 B) (Frac4 B)) (h : σ → Frac4 B) (P : MvPolynomial σ B) :
    D (MvPolynomial.aeval h P) =
      ∑ i : σ, MvPolynomial.aeval h (MvPolynomial.pderiv i P) * D (h i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hlhs : D (MvPolynomial.aeval h (p * MvPolynomial.X j)) =
        MvPolynomial.aeval h p * D (h j) +
        h j * ∑ i : σ, MvPolynomial.aeval h (MvPolynomial.pderiv i p) * D (h i) := by
      rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    rw [hlhs]
    have hsplit : ∑ i : σ, MvPolynomial.aeval h (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * D (h i) =
        ∑ i : σ, (MvPolynomial.aeval h (MvPolynomial.pderiv i p) * h j * D (h i) +
          MvPolynomial.aeval h p * (if j = i then 1 else 0) * D (h i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, map_add,
        map_mul, MvPolynomial.aeval_X]
      split_ifs with hji
      · simp only [map_one, mul_one]; ring
      · simp only [map_zero, mul_zero, zero_mul, add_zero]; ring
    rw [hsplit, Finset.sum_add_distrib, Finset.mul_sum, add_comm (MvPolynomial.aeval h p * D (h j))]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Logarithmic derivative of an integer power `z ^ k` (`z ≠ 0`) under any derivation `D`. -/
theorem derivation_zpow (D : Derivation B (Frac4 B) (Frac4 B)) {z : Frac4 B} (hz : z ≠ 0) :
    ∀ k : ℤ, D (z ^ k) = z ^ k * ((k : Frac4 B) * (D z / z)) := by
  have hnat : ∀ {w : Frac4 B} (_hw : w ≠ 0) (n : ℕ),
      D (w ^ n) = w ^ n * ((n : Frac4 B) * (D w / w)) := by
    intro w hw n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
      push_cast
      field_simp [hw]
      ring
  have hinv : D z⁻¹ = -D z / z ^ 2 := by
    have h1 : D (z * z⁻¹) = 0 := by rw [mul_inv_cancel₀ hz, D.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : z ^ 2 * D z⁻¹ = -D z := by
      have hzinv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      linear_combination z * h1 - D z * hzinv
    rw [eq_div_iff (pow_ne_zero 2 hz), mul_comm]
    exact h2
  intro k
  cases k with
  | ofNat n =>
    simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat hz n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, hnat (inv_ne_zero hz) (n + 1), hinv]
    push_cast
    field_simp [hz]

/-- **Fact 2.3 (Jacobian Rank Lower Bound on Transcendence Degree):**
If `h : Fin r → Frac4 B` has Jacobian matrix `M i j = pderivFrac j (h i)` of row-span dimension `ρ`,
then `(ρ : Cardinal) ≤ Algebra.trdeg B (IntermediateField.adjoin B (Set.range h))`. -/
theorem jacobian_rank_le_trdeg [CharZero B] {r : ℕ} (h : Fin r → Frac4 B) :
    (Module.finrank (Frac4 B)
      (Submodule.span (Frac4 B) (Set.range fun i : Fin r => fun j : Fin 4 => pderivFrac j (h i))) :
      Cardinal) ≤
      Algebra.trdeg B (IntermediateField.adjoin B (Set.range h)) := by
  classical
  let valid : Finset (Finset (Fin r)) :=
    Finset.univ.filter (fun I : Finset (Fin r) => AlgebraicIndependent B (fun i : I => h i.1))
  have hvalid_ne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [algebraicIndependent_iff]
    intro P hP
    have hP_const : P = MvPolynomial.C (P.coeff 0) := by
      ext d
      have hd : d = 0 := by ext i; exact Fin.elim0 (absurd i.2 (Finset.notMem_empty i.1))
      subst hd; simp
    rw [hP_const] at hP ⊢
    simp only [MvPolynomial.aeval_C, map_eq_zero] at hP
    simp [hP]
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image valid Finset.card hvalid_ne
  have hI_ind : AlgebraicIndependent B (fun i : I => h i.1) := (Finset.mem_filter.mp hI_mem).2
  let Kh := IntermediateField.adjoin B (Set.range h)
  have hI_ind_Kh : AlgebraicIndependent B
      (fun i : I => (⟨h i.1, IntermediateField.subset_adjoin B _ ⟨i.1, rfl⟩⟩ : ↥Kh)) := by
    rw [algebraicIndependent_iff] at hI_ind ⊢
    intro P hP
    apply hI_ind P
    have hcomp : Kh.val.comp
        (MvPolynomial.aeval (fun i : I => (⟨h i.1, IntermediateField.subset_adjoin B _ ⟨i.1, rfl⟩⟩ : ↥Kh))) =
        MvPolynomial.aeval (fun i : I => h i.1) :=
      MvPolynomial.algHom_ext fun i => by simp
    have h1 := congrArg (fun f => f P) hcomp
    change Kh.val (MvPolynomial.aeval _ P) = MvPolynomial.aeval (fun i : I => h i.1) P at h1
    rw [← h1, hP, map_zero]
  have hcard_le_trdeg : (I.card : Cardinal) ≤ Algebra.trdeg B ↥Kh := by
    simpa using hI_ind_Kh.cardinalMk_le_trdeg
  let grad : Fin r → (Fin 4 → Frac4 B) := fun i j => pderivFrac j (h i)
  let W_I : Submodule (Frac4 B) (Fin 4 → Frac4 B) :=
    Submodule.span (Frac4 B) (Set.range fun i : I => grad i.1)
  have hgrad_mem : ∀ j : Fin r, grad j ∈ W_I := by
    intro j
    by_cases hj : j ∈ I
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · let J : Finset (Fin r) := insert j I
      have hJ_not_ind : ¬ AlgebraicIndependent B (fun i : J => h i.1) := by
        intro hJ_ind
        have hJ_mem : J ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ_ind⟩
        have hle := hI_max J hJ_mem
        rw [Finset.card_insert_of_notMem hj] at hle
        omega
      have hex_deg : ∃ d : ℕ, ∃ P : MvPolynomial J B,
          P ≠ 0 ∧ P.totalDegree = d ∧ MvPolynomial.aeval (fun i : J => h i.1) P = 0 := by
        rw [algebraicIndependent_iff] at hJ_not_ind
        push Not at hJ_not_ind
        rcases hJ_not_ind with ⟨P, hP_eval, hP_ne⟩
        exact ⟨P.totalDegree, P, hP_ne, rfl, hP_eval⟩
      let d_min : ℕ := Nat.find hex_deg
      obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hex_deg
      let jJ : J := ⟨j, Finset.mem_insert_self j I⟩
      have hpderiv_ne : MvPolynomial.pderiv jJ P ≠ 0 := by
        intro hpd0
        have hno_j : ∀ m : J →₀ ℕ, m jJ ≠ 0 → P.coeff m = 0 := by
          intro m hm
          have hpos : 0 < m jJ := Nat.pos_of_ne_zero hm
          let m' : J →₀ ℕ := m - Finsupp.single jJ 1
          have hm_eq : m' + Finsupp.single jJ 1 = m := by
            ext x
            by_cases hx : x = jJ
            · subst hx; simp [m']; omega
            · simp [m', hx]
          have hc := congrArg (fun q : MvPolynomial J B => q.coeff m') hpd0
          rw [MvPolynomial.coeff_pderiv, hm_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          have hnz : ((m' jJ : B) + 1) ≠ 0 := by
            have : (((m' jJ + 1 : ℕ) : B)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
            simpa using this
          exact (mul_eq_zero.mp hc).resolve_right hnz
        let emb : I → J := fun i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        let P_I : MvPolynomial I B :=
          MvPolynomial.aeval (fun x : J => if hx : x.1 ∈ I then MvPolynomial.X ⟨x.1, hx⟩ else 0) P
        have hPI_rename : MvPolynomial.rename emb P_I = P := by
          have hterm : ∀ m ∈ P.support,
              MvPolynomial.rename emb (MvPolynomial.aeval
                (fun x : J => if hx : x.1 ∈ I then MvPolynomial.X ⟨x.1, hx⟩ else (0 : MvPolynomial I B))
                (MvPolynomial.monomial m (P.coeff m))) = MvPolynomial.monomial m (P.coeff m) := by
            intro m hm
            have hm_j0 : m jJ = 0 := by
              by_contra hne
              exact (MvPolynomial.mem_support_iff.mp hm) (hno_j m hne)
            rw [MvPolynomial.aeval_monomial, map_mul, (MvPolynomial.rename emb).commutes,
              map_finsuppProd]
            have hprod : m.prod (fun x e =>
                MvPolynomial.rename emb
                  ((if hx : x.1 ∈ I then MvPolynomial.X ⟨x.1, hx⟩ else (0 : MvPolynomial I B)) ^ e)) =
                m.prod (fun x e => (MvPolynomial.X x : MvPolynomial J B) ^ e) := by
              refine Finsupp.prod_congr fun x hx => ?_
              have hx_ne_j : x ≠ jJ := by
                intro hxj
                subst hxj
                exact (Finsupp.mem_support_iff.mp hx) hm_j0
              have hxI : x.1 ∈ I := (Finset.mem_insert.mp x.2).resolve_left
                (fun hxj => hx_ne_j (Subtype.ext hxj))
              simp only [hxI, ↓reduceDIte, map_pow, MvPolynomial.rename_X, emb]
            rw [hprod, show algebraMap B (MvPolynomial J B) (P.coeff m) = MvPolynomial.C (P.coeff m) from rfl,
              ← MvPolynomial.monomial_eq]
          conv_rhs => rw [P.as_sum]
          dsimp only [P_I]
          conv_lhs => rw [P.as_sum]
          rw [map_sum, map_sum]
          exact Finset.sum_congr rfl hterm
        have hPI_ne : P_I ≠ 0 := by
          intro h0
          apply hP_ne
          rw [← hPI_rename, h0, map_zero]
        have hPI_eval : MvPolynomial.aeval (fun i : I => h i.1) P_I = 0 := by
          have h1 : MvPolynomial.aeval (fun i : J => h i.1) (MvPolynomial.rename emb P_I) =
              MvPolynomial.aeval (fun i : I => h i.1) P_I := by
            rw [MvPolynomial.aeval_rename]; rfl
          rw [← h1, hPI_rename, hP_eval]
        exact hPI_ne ((algebraicIndependent_iff.mp hI_ind) P_I hPI_eval)
      have hpderiv_lt : (MvPolynomial.pderiv jJ P).totalDegree < P.totalDegree := by
        rw [MvPolynomial.totalDegree]
        have hsup_lt : ∀ m ∈ (MvPolynomial.pderiv jJ P).support, m.sum (fun _ e => e) < P.totalDegree := by
          intro m hm
          have hcoeff_ne : ((MvPolynomial.pderiv jJ P).coeff m) ≠ 0 :=
            MvPolynomial.mem_support_iff.mp hm
          rw [MvPolynomial.coeff_pderiv] at hcoeff_ne
          have hP_coeff_ne : P.coeff (m + Finsupp.single jJ 1) ≠ 0 :=
            left_ne_zero_of_mul hcoeff_ne
          have hmem_P : m + Finsupp.single jJ 1 ∈ P.support :=
            MvPolynomial.mem_support_iff.mpr hP_coeff_ne
          have hle_deg := Finset.le_sup (f := fun s : J →₀ ℕ => s.sum fun _ e => e) hmem_P
          have hsum_add : (m + Finsupp.single jJ 1).sum (fun _ e => e) =
              m.sum (fun _ e => e) + 1 := by
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
            simp
          rw [hsum_add] at hle_deg
          change _ < P.totalDegree
          unfold MvPolynomial.totalDegree
          omega
        by_cases hemp : (MvPolynomial.pderiv jJ P).support = ∅
        · exact absurd (MvPolynomial.support_eq_empty.mp hemp) hpderiv_ne
        · have hne : (MvPolynomial.pderiv jJ P).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          have hP_pos : 0 < P.totalDegree := by
            rcases hne with ⟨m, hm⟩
            have := hsup_lt m hm
            omega
          exact (Finset.sup_lt_iff hP_pos).mpr hsup_lt
      have hcj_ne : MvPolynomial.aeval (fun i : J => h i.1) (MvPolynomial.pderiv jJ P) ≠ 0 := by
        intro h0
        exact Nat.find_min hex_deg (by omega : (MvPolynomial.pderiv jJ P).totalDegree < d_min)
          ⟨MvPolynomial.pderiv jJ P, hpderiv_ne, rfl, h0⟩
      let c : J → Frac4 B := fun i => MvPolynomial.aeval (fun x : J => h x.1) (MvPolynomial.pderiv i P)
      have hgrad_eq : grad j =
          ∑ i : I, (-(c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ / c jJ)) • grad i.1 := by
        funext u
        have hch := derivation_aeval_mvPolynomial (pderivFrac u) (fun x : J => h x.1) P
        rw [hP_eval, map_zero] at hch
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun x : J => c x * pderivFrac u (h x.1)) (Finset.mem_univ jJ)
        have herase_eq : ∑ x ∈ Finset.univ.erase jJ, c x * pderivFrac u (h x.1) =
            ∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * pderivFrac u (h i.1) := by
          symm
          refine Finset.sum_bij (fun (i : I) _ => (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : J))
            (fun i _ => Finset.mem_erase.mpr ⟨fun hEq => hj (by
              have hv : i.1 = j := congrArg Subtype.val hEq
              rw [← hv]; exact i.2), Finset.mem_univ _⟩)
            (fun _ _ _ _ hEq => Subtype.ext (congrArg (fun z : J => z.1) hEq))
            (fun x hx => by
              have hne : x ≠ jJ := (Finset.mem_erase.mp hx).1
              have hxI : x.1 ∈ I := (Finset.mem_insert.mp x.2).resolve_left
                (fun hEq => hne (Subtype.ext hEq))
              exact ⟨⟨x.1, hxI⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        rw [herase_eq] at hsplit
        have hzero_sum : c jJ * pderivFrac u (h j) +
            ∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * pderivFrac u (h i.1) = 0 := by
          simpa [c, jJ] using hsplit.trans hch.symm
        simp only [grad, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hdiv : pderivFrac u (h j) =
            -(∑ i : I, c ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * pderivFrac u (h i.1)) / c jJ := by
          rw [eq_div_iff hcj_ne]
          linear_combination hzero_sum
        rw [hdiv, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hcj_ne]
      rw [hgrad_eq]
      exact Submodule.sum_mem W_I fun i _ =>
        Submodule.smul_mem W_I _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan_le : Submodule.span (Frac4 B) (Set.range grad) ≤ W_I := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hgrad_mem j
  have hfin_le : Module.finrank (Frac4 B) (Submodule.span (Frac4 B) (Set.range grad)) ≤ I.card := by
    have hWI_eq : W_I = Submodule.span (Frac4 B) (I.image grad : Set (Fin 4 → Frac4 B)) := by
      dsimp only [W_I]
      congr 1
      ext w
      simp
    calc Module.finrank (Frac4 B) (Submodule.span (Frac4 B) (Set.range grad))
        ≤ Module.finrank (Frac4 B) W_I := Submodule.finrank_mono hspan_le
      _ = Module.finrank (Frac4 B) (Submodule.span (Frac4 B) (I.image grad : Set (Fin 4 → Frac4 B))) := by
          rw [hWI_eq]
      _ ≤ (I.image grad).card := by
          simpa [Fintype.card_coe] using finrank_span_le_card (I.image grad : Set (Fin 4 → Frac4 B))
      _ ≤ I.card := Finset.card_image_le
  exact (Nat.cast_le.mpr hfin_le).trans hcard_le_trdeg

end FractionDeriv

/-! ## Section 4: Theorem `S1` — Finite 5-Point Tower Configuration `(Ω, D₀, E₀)` -/

/-- Base-change kernel dimension lemma: for any `k` linearly independent vectors `q : Fin k → Fin 5 → ℚ`
and any characteristic-0 field `K`, the orthogonal complement `U_K = {x : Fin 5 → K | ∀ s, q s · x = 0}`
has dimension `5 - k` and is spanned over `K` by the rational orthogonal complement `U_Q`. -/
private theorem rat_kernel_base_change {K : Type} [Field K] [CharZero K] {k : ℕ}
    (q : Fin k → Fin 5 → ℚ) (hq : LinearIndependent ℚ q) :
    let U_Q : Submodule ℚ (Fin 5 → ℚ) :=
      LinearMap.ker (Matrix.mulVecLin (Matrix.of q))
    let U_K : Submodule K (Fin 5 → K) :=
      LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : K)))
    Module.finrank ℚ U_Q = 5 - k ∧
    Module.finrank K U_K = 5 - k ∧
    U_K = Submodule.span K ((fun (x : Fin 5 → ℚ) (j : Fin 5) => (x j : K)) '' (U_Q : Set (Fin 5 → ℚ))) := by
  intro U_Q U_K
  let Q : Matrix (Fin k) (Fin 5) ℚ := Matrix.of q
  let QK : Matrix (Fin k) (Fin 5) K := Matrix.of fun s j => (q s j : K)
  have hQ_surj : Function.Surjective Q.mulVecLin := by
    have hfin_range : Module.finrank ℚ (LinearMap.range Q.mulVecLin) = k := by
      have htrans_inj : Function.Injective Qᵀ.mulVecLin := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        rw [Fintype.linearIndependent_iff] at hq
        funext s
        apply hq v
        funext j
        have h1 := congrFun hv j
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, mul_comm,
          Finset.sum_apply] using h1
      have hker_T : LinearMap.ker Qᵀ.mulVecLin = ⊥ :=
        LinearMap.ker_eq_bot.mpr htrans_inj
      have hrank_T : Module.finrank ℚ (LinearMap.range Qᵀ.mulVecLin) = k := by
        have h := LinearMap.finrank_range_add_finrank_ker Qᵀ.mulVecLin
        rw [hker_T, finrank_bot, add_zero, Module.finrank_fin_fun] at h
        exact h
      have hrank_eq : Q.rank = Qᵀ.rank := (Matrix.rank_transpose Q).symm
      simpa [Matrix.rank, hrank_T] using hrank_eq
    have htop : LinearMap.range Q.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hfin_range)
    exact LinearMap.range_eq_top.mp htop
  have hex_R : ∃ R : Matrix (Fin 5) (Fin k) ℚ, Q * R = 1 := by
    choose g hg using fun s : Fin k => hQ_surj (Pi.single s (1 : ℚ))
    refine ⟨Matrix.of (fun j s => g s j), ?_⟩
    ext a b
    have h1 := congrFun (hg b) a
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, eq_comm] using h1
  rcases hex_R with ⟨R, hQR⟩
  let RK : Matrix (Fin 5) (Fin k) K := Matrix.of fun j s => (R j s : K)
  have hQKRK : QK * RK = 1 := by
    ext a b
    have h1 := congrArg (fun M : Matrix (Fin k) (Fin k) ℚ => (M a b : K)) hQR
    simpa [QK, RK, Q, Matrix.mul_apply, Matrix.one_apply, apply_ite (Rat.cast (K := K))] using h1
  have hQK_surj : Function.Surjective QK.mulVecLin := by
    intro w
    refine ⟨RK.mulVec w, ?_⟩
    change QK.mulVec (RK.mulVec w) = w
    rw [Matrix.mulVec_mulVec, hQKRK, Matrix.one_mulVec]
  have hfin_UQ : Module.finrank ℚ U_Q = 5 - k := by
    have h := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
    rw [LinearMap.range_eq_top.mpr hQ_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    change k + Module.finrank ℚ U_Q = 5 at h
    omega
  have hfin_UK : Module.finrank K U_K = 5 - k := by
    have h := LinearMap.finrank_range_add_finrank_ker QK.mulVecLin
    rw [LinearMap.range_eq_top.mpr hQK_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    change k + Module.finrank K U_K = 5 at h
    omega
  let uB := Module.finBasisOfFinrankEq ℚ U_Q hfin_UQ
  let Umat : Matrix (Fin (5 - k)) (Fin 5) ℚ := Matrix.of fun r j => (uB r : Fin 5 → ℚ) j
  have hU_ind : LinearIndependent ℚ (fun r : Fin (5 - k) => (uB r : Fin 5 → ℚ)) :=
    uB.linearIndependent.map' U_Q.subtype U_Q.ker_subtype
  have hU_surj : Function.Surjective Umat.mulVecLin := by
    have htrans_inj : Function.Injective Umatᵀ.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [Fintype.linearIndependent_iff] at hU_ind
      funext r
      apply hU_ind v
      funext j
      have h1 := congrFun hv j
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Umat, mul_comm,
        Finset.sum_apply] using h1
    have hrank_T : Umatᵀ.rank = 5 - k := by
      have h := LinearMap.finrank_range_add_finrank_ker Umatᵀ.mulVecLin
      rw [LinearMap.ker_eq_bot.mpr htrans_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h
      exact h
    have hrank_U : Module.finrank ℚ (LinearMap.range Umat.mulVecLin) = 5 - k := by
      change Umat.rank = 5 - k
      rw [← Matrix.rank_transpose]
      exact hrank_T
    exact LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hrank_U))
  obtain ⟨Smat, hUS⟩ : ∃ Smat : Matrix (Fin 5) (Fin (5 - k)) ℚ, Umat * Smat = 1 := by
    choose g hg using fun r : Fin (5 - k) => hU_surj (Pi.single r (1 : ℚ))
    refine ⟨Matrix.of (fun j r => g r j), ?_⟩
    ext a b
    have h1 := congrFun (hg b) a
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, eq_comm] using h1
  let uK : Fin (5 - k) → (Fin 5 → K) := fun r j => ((uB r : Fin 5 → ℚ) j : K)
  have huK_ind : LinearIndependent K uK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hUSK : (Matrix.of uK) * (Matrix.of fun j a => (Smat j a : K)) = 1 := by
      ext a b
      have h1 := congrArg (fun M : Matrix (Fin (5 - k)) (Fin (5 - k)) ℚ => (M a b : K)) hUS
      simpa [Umat, uK, Matrix.mul_apply, Matrix.one_apply, apply_ite (Rat.cast (K := K))] using h1
    have hdot : ∀ j : Fin 5, ∑ a : Fin (5 - k), c a * uK a j = 0 := by
      intro j
      simpa [Finset.sum_apply] using congrFun hc j
    calc c r = ∑ a : Fin (5 - k), c a * ((1 : Matrix (Fin (5 - k)) (Fin (5 - k)) K) a r) := by
          simp [Matrix.one_apply]
      _ = ∑ a : Fin (5 - k), c a * (∑ j : Fin 5, uK a j * (Smat j r : K)) := by
          rw [← hUSK]; simp [Matrix.mul_apply]
      _ = ∑ j : Fin 5, (∑ a : Fin (5 - k), c a * uK a j) * (Smat j r : K) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hdot]
  let span_UQ : Submodule K (Fin 5 → K) :=
    Submodule.span K ((fun (x : Fin 5 → ℚ) (j : Fin 5) => (x j : K)) '' (U_Q : Set (Fin 5 → ℚ)))
  have hspan_le : span_UQ ≤ U_K := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ U_Q at hx
    change (fun j => (x j : K)) ∈ U_K
    rw [LinearMap.mem_ker]
    funext s
    have h1 := congrFun (LinearMap.mem_ker.mp hx) s
    have h2 := congrArg (Rat.cast (K := K)) h1
    simpa [QK, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h2
  have huK_span_le : Submodule.span K (Set.range uK) ≤ span_UQ := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨(uB r : Fin 5 → ℚ), (uB r).2, rfl⟩
  have hfin_span_ge : 5 - k ≤ Module.finrank K span_UQ := by
    have h1 : Module.finrank K (Submodule.span K (Set.range uK)) = 5 - k := by
      rw [finrank_span_eq_card huK_ind, Fintype.card_fin]
    rw [← h1]
    exact Submodule.finrank_mono huK_span_le
  have hspan_eq : span_UQ = U_K :=
    Submodule.eq_of_le_of_finrank_eq hspan_le
      (le_antisymm (Submodule.finrank_mono hspan_le) (hfin_UK.symm ▸ hfin_span_ge))
  exact ⟨hfin_UQ, hfin_UK, hspan_eq.symm⟩

private theorem pderivFrac_F_fn {B : Type} [Field B] (i_B : B) (a : Fin 5 → ℤ) (r : Fin 4) :
    let X : Fin 4 → Frac4 B := fun j => algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X j)
    let iF : Frac4 B := algebraMap B (Frac4 B) i_B
    pderivFrac r ((a 0 : Frac4 B) * iF * X 1 + (a 1 : Frac4 B) * X 0 +
        (a 2 : Frac4 B) * X 1 * X 0 + (a 3 : Frac4 B) * X 2 * X 0 +
        (a 4 : Frac4 B) * X 3 * X 0) =
      match r with
      | ⟨0, _⟩ => (a 1 : Frac4 B) + (a 2 : Frac4 B) * X 1 +
          (a 3 : Frac4 B) * X 2 + (a 4 : Frac4 B) * X 3
      | ⟨1, _⟩ => (a 0 : Frac4 B) * iF + (a 2 : Frac4 B) * X 0
      | ⟨2, _⟩ => (a 3 : Frac4 B) * X 0
      | ⟨3, _⟩ => (a 4 : Frac4 B) * X 0 := by
  intro X iF
  have hpd_int : ∀ z : ℤ, pderivFrac r (z : Frac4 B) = 0 := by
    intro z
    have : (z : Frac4 B) = algebraMap B (Frac4 B) (z : B) := by simp
    rw [this, Derivation.map_algebraMap]
  have hpd_iF : pderivFrac r iF = 0 := Derivation.map_algebraMap _ _
  have hpd_X : ∀ s : Fin 4, pderivFrac r (X s) = if r = s then 1 else 0 := fun s => pderivFrac_X r s
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hpd_int, hpd_iF, hpd_X, mul_zero, add_zero]
  fin_cases r <;> simp <;> ring

private theorem pderivFrac_G_fn {B : Type} [Field B] (N : ℤ) (a : Fin 5 → ℤ) (r : Fin 4) :
    let X : Fin 4 → Frac4 B := fun j => algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X j)
    let G : Frac4 B := (-1 : Frac4 B) ^ (a 0) * (X 1) ^ (a 1) * (X 2) ^ (a 2) *
      (X 3) ^ (a 3) * (N : Frac4 B) ^ (a 4)
    pderivFrac r G =
      match r with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => G * ((a 1 : Frac4 B) / X 1)
      | ⟨2, _⟩ => G * ((a 2 : Frac4 B) / X 2)
      | ⟨3, _⟩ => G * ((a 3 : Frac4 B) / X 3) := by
  intro X G
  have hX_ne : ∀ j : Fin 4, X j ≠ 0 := by
    intro j h0
    have hinj := IsFractionRing.injective (MvPoly4 B) (Frac4 B)
    have h1 : (MvPolynomial.X j : MvPoly4 B) = 0 := hinj (by simp [X] at h0)
    exact MvPolynomial.X_ne_zero j h1
  have hpd_X : ∀ s : Fin 4, pderivFrac r (X s) = if r = s then 1 else 0 := fun s => pderivFrac_X r s
  have hpd_neg1 : pderivFrac r ((-1 : Frac4 B) ^ (a 0)) = 0 := by
    have : (-1 : Frac4 B) ^ (a 0) = algebraMap B (Frac4 B) ((-1 : B) ^ (a 0)) := by simp
    rw [this, Derivation.map_algebraMap]
  have hpd_N : pderivFrac r ((N : Frac4 B) ^ (a 4)) = 0 := by
    have : (N : Frac4 B) ^ (a 4) = algebraMap B (Frac4 B) ((N : B) ^ (a 4)) := by simp
    rw [this, Derivation.map_algebraMap]
  dsimp only [G]
  simp only [Derivation.leibniz, smul_eq_mul, hpd_neg1, hpd_N,
    derivation_zpow (pderivFrac r) (hX_ne 1),
    derivation_zpow (pderivFrac r) (hX_ne 2),
    derivation_zpow (pderivFrac r) (hX_ne 3), hpd_X]
  fin_cases r <;> simp <;> ring

private theorem five_point_jac_step1_aux {B : Type} [Field B] [CharZero B]
    {i_B : B} (hi_sq : i_B ^ 2 = -1) (x : Fin 5 → ℚ) (v : Fin 4 → Frac4 B)
    (h0 : algebraMap B (Frac4 B) i_B * v 1 = (x 0 : Frac4 B))
    (h1 : v 0 = (x 1 : Frac4 B))
    (h2 : algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 1) * v 0 +
          algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 0) * v 1 = (x 2 : Frac4 B)) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  let X : Fin 4 → Frac4 B := fun r => algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X r)
  let iF : Frac4 B := algebraMap B (Frac4 B) i_B
  have hiF_sq : iF ^ 2 = -1 := by
    dsimp only [iF]; rw [← map_pow, hi_sq, map_neg, map_one]
  have hv1 : v 1 = -iF * (x 0 : Frac4 B) := by
    calc v 1 = -(iF ^ 2) * v 1 := by rw [hiF_sq]; ring
      _ = -iF * (iF * v 1) := by ring
      _ = -iF * (x 0 : Frac4 B) := by rw [h0]
  rw [h1, hv1] at h2
  let P_lin : MvPoly4 B :=
    MvPolynomial.C (x 1 : B) * MvPolynomial.X 1 -
    MvPolynomial.C (i_B * (x 0 : B)) * MvPolynomial.X 0 -
    MvPolynomial.C (x 2 : B)
  have hP0 : P_lin = 0 := by
    apply IsFractionRing.injective (MvPoly4 B) (Frac4 B)
    have hmap : algebraMap (MvPoly4 B) (Frac4 B) P_lin =
        (x 1 : Frac4 B) * X 1 - (iF * (x 0 : Frac4 B)) * X 0 - (x 2 : Frac4 B) := by
      have hC : ∀ c : B, algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.C c) =
          algebraMap B (Frac4 B) c := fun _ => rfl
      simp only [P_lin, X, iF, map_sub, map_mul, hC, map_ratCast]
    rw [map_zero, hmap]
    linear_combination h2
  have hx2 : x 2 = 0 := by
    have h := congrArg (MvPolynomial.eval (![0, 0, 0, 0] : Fin 4 → B)) hP0
    simp [P_lin] at h
    exact h
  have hx1 : x 1 = 0 := by
    have h := congrArg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → B)) hP0
    simp [P_lin, hx2] at h
    exact h
  have hiB_ne : i_B ≠ 0 := by
    intro h0'
    have h00 : i_B ^ 2 = 0 := by rw [h0', sq, mul_zero]
    rw [h00] at hi_sq
    exact one_ne_zero (neg_eq_zero.mp hi_sq.symm)
  have hx0 : x 0 = 0 := by
    have h := congrArg (MvPolynomial.eval (![1, 0, 0, 0] : Fin 4 → B)) hP0
    simp [P_lin, hx2, hiB_ne] at h
    exact h
  exact ⟨hx0, hx1, hx2⟩

/-- **Core Rank Theorem for Proper Subspaces of `D₀` (Theorem 1(b) Jacobian Step):**
For any `k < 5`, any linearly independent integer-cleared coordinate rows `a : Fin k → Fin 5 → ℤ`
with common denominator `m > 0` (`a s j = m * q s j`), and any `i_B : B` with `i_B^2 = -1`,
the `2k` rational functions `F_s, G_s ∈ Frac4 B` have Jacobian rank `≥ k`. -/
private theorem five_point_jacobian_rank_ge {B : Type} [Field B] [CharZero B]
    {i_B : B} (hi_sq : i_B ^ 2 = -1) (N : ℤ) (hN : 2 ≤ N)
    {k : ℕ} (hk : k < 5) (q : Fin k → Fin 5 → ℚ) (hq : LinearIndependent ℚ q)
    (m : ℕ) (hm : 0 < m) (a : Fin k → Fin 5 → ℤ)
    (ha : ∀ s j, (a s j : ℚ) = (m : ℚ) * q s j) :
    let X : Fin 4 → Frac4 B := fun r => algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X r)
    let iF : Frac4 B := algebraMap B (Frac4 B) i_B
    let F_fn : Fin k → Frac4 B := fun s =>
      (a s 0 : Frac4 B) * iF * X 1 + (a s 1 : Frac4 B) * X 0 +
      (a s 2 : Frac4 B) * X 1 * X 0 + (a s 3 : Frac4 B) * X 2 * X 0 +
      (a s 4 : Frac4 B) * X 3 * X 0
    let G_fn : Fin k → Frac4 B := fun s =>
      (-1 : Frac4 B) ^ (a s 0) * (X 1) ^ (a s 1) * (X 2) ^ (a s 2) *
      (X 3) ^ (a s 3) * (N : Frac4 B) ^ (a s 4)
    let h_all : Fin (k + k) → Frac4 B := Fin.append F_fn G_fn
    k ≤ Module.finrank (Frac4 B)
      (Submodule.span (Frac4 B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin 4 => pderivFrac r (h_all idx))) := by
  intro X iF F_fn G_fn h_all
  have hiF_sq : iF ^ 2 = -1 := by
    dsimp only [iF]
    rw [← map_pow, hi_sq, map_neg, map_one]
  have hiF_ne : iF ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hiF_sq
    norm_num at hiF_sq
  have hX_ne : ∀ r : Fin 4, X r ≠ 0 := by
    intro r h0
    have hinj := IsFractionRing.injective (MvPoly4 B) (Frac4 B)
    have h1 : (MvPolynomial.X r : MvPoly4 B) = 0 := hinj (by simp [X] at h0)
    exact MvPolynomial.X_ne_zero r h1
  have hN_ne : (N : Frac4 B) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : Frac4 B) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hG_ne : ∀ s : Fin k, G_fn s ≠ 0 := fun s =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (zpow_ne_zero _ (hX_ne 1))) (zpow_ne_zero _ (hX_ne 2)))
      (zpow_ne_zero _ (hX_ne 3))) (zpow_ne_zero _ hN_ne)
  have hpd_F : ∀ (s : Fin k) (r : Fin 4),
      pderivFrac r (F_fn s) =
        match r with
        | ⟨0, _⟩ => (a s 1 : Frac4 B) + (a s 2 : Frac4 B) * X 1 +
            (a s 3 : Frac4 B) * X 2 + (a s 4 : Frac4 B) * X 3
        | ⟨1, _⟩ => (a s 0 : Frac4 B) * iF + (a s 2 : Frac4 B) * X 0
        | ⟨2, _⟩ => (a s 3 : Frac4 B) * X 0
        | ⟨3, _⟩ => (a s 4 : Frac4 B) * X 0 := fun s r => pderivFrac_F_fn i_B (a s) r
  have hpd_G : ∀ (s : Fin k) (r : Fin 4),
      pderivFrac r (G_fn s) =
        match r with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => G_fn s * ((a s 1 : Frac4 B) / X 1)
        | ⟨2, _⟩ => G_fn s * ((a s 2 : Frac4 B) / X 2)
        | ⟨3, _⟩ => G_fn s * ((a s 3 : Frac4 B) / X 3) := fun s r => pderivFrac_G_fn N (a s) r
  let α_lin : (Fin 4 → Frac4 B) →ₗ[Frac4 B] (Fin 5 → Frac4 B) :=
    { toFun := fun v j =>
        match j with
        | ⟨0, _⟩ => iF * v 1
        | ⟨1, _⟩ => v 0
        | ⟨2, _⟩ => X 1 * v 0 + X 0 * v 1
        | ⟨3, _⟩ => X 2 * v 0 + X 0 * v 2
        | ⟨4, _⟩ => X 3 * v 0 + X 0 * v 3
      map_add' := fun u v => by funext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c v => by funext j; fin_cases j <;> simp <;> ring }
  let β_lin : (Fin 4 → Frac4 B) →ₗ[Frac4 B] (Fin 5 → Frac4 B) :=
    { toFun := fun v j =>
        match j with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => v 1 / X 1
        | ⟨2, _⟩ => v 2 / X 2
        | ⟨3, _⟩ => v 3 / X 3
        | ⟨4, _⟩ => 0
      map_add' := fun u v => by funext j; fin_cases j <;> simp [add_div]
      map_smul' := fun c v => by funext j; fin_cases j <;> simp [mul_div_assoc] }
  have hα_inj : Function.Injective α_lin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : iF * v 1 = 0 := by simpa [α_lin] using congrFun hv 0
    have h1 : v 0 = 0 := by simpa [α_lin] using congrFun hv 1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h0).resolve_left hiF_ne
    have h3 : X 2 * v 0 + X 0 * v 2 = 0 := by simpa [α_lin] using congrFun hv 3
    have h4 : X 3 * v 0 + X 0 * v 3 = 0 := by simpa [α_lin] using congrFun hv 4
    rw [h1, mul_zero, zero_add] at h3 h4
    have hv2 : v 2 = 0 := (mul_eq_zero.mp h3).resolve_left (hX_ne 0)
    have hv3 : v 3 = 0 := (mul_eq_zero.mp h4).resolve_left (hX_ne 0)
    funext r
    fin_cases r <;> assumption
  let M : Matrix (Fin (k + k)) (Fin 4) (Frac4 B) :=
    Matrix.of fun idx r => pderivFrac r (h_all idx)
  let N_ker : Submodule (Frac4 B) (Fin 4 → Frac4 B) := LinearMap.ker M.mulVecLin
  obtain ⟨hfin_UQ, hfin_UK, hUK_span⟩ := rat_kernel_base_change (K := Frac4 B) q hq
  let U_Q : Submodule ℚ (Fin 5 → ℚ) := LinearMap.ker (Matrix.mulVecLin (Matrix.of q))
  let U_K : Submodule (Frac4 B) (Fin 5 → Frac4 B) :=
    LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac4 B)))
  have ha_F : ∀ s j, (a s j : Frac4 B) = (m : Frac4 B) * (q s j : Frac4 B) := by
    intro s j
    have h1 := congrArg (Rat.cast (K := Frac4 B)) (ha s j)
    simpa using h1
  have hN_ker_iff : ∀ v : Fin 4 → Frac4 B, v ∈ N_ker ↔ α_lin v ∈ U_K ∧ β_lin v ∈ U_K := by
    intro v
    have hF_dot : ∀ s : Fin k,
        (M.mulVec v) (Fin.castAdd k s) =
          (m : Frac4 B) * ∑ j : Fin 5, (q s j : Frac4 B) * α_lin v j := by
      intro s
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, h_all, Fin.append_left,
        Fin.sum_univ_four, Fin.sum_univ_five, hpd_F, α_lin, LinearMap.coe_mk, AddHom.coe_mk, ha_F]
      ring
    have hG_dot : ∀ s : Fin k,
        (M.mulVec v) (Fin.natAdd k s) =
          G_fn s * (m : Frac4 B) * ∑ j : Fin 5, (q s j : Frac4 B) * β_lin v j := by
      intro s
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, h_all, Fin.append_right,
        Fin.sum_univ_four, Fin.sum_univ_five, hpd_G, β_lin, LinearMap.coe_mk, AddHom.coe_mk, ha_F]
      ring
    constructor
    · intro hv
      rw [LinearMap.mem_ker] at hv
      constructor
      · rw [LinearMap.mem_ker]
        funext s
        have h0 := congrFun hv (Fin.castAdd k s)
        change (M.mulVec v) (Fin.castAdd k s) = 0 at h0
        rw [hF_dot s] at h0
        exact (mul_eq_zero.mp h0).resolve_left hm_ne
      · rw [LinearMap.mem_ker]
        funext s
        have h0 := congrFun hv (Fin.natAdd k s)
        change (M.mulVec v) (Fin.natAdd k s) = 0 at h0
        rw [hG_dot s] at h0
        exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (hG_ne s) hm_ne)
    · rintro ⟨hαU, hβU⟩
      rw [LinearMap.mem_ker]
      funext idx
      refine Fin.addCases ?_ ?_ idx
      · intro s
        change (M.mulVec v) (Fin.castAdd k s) = 0
        rw [hF_dot s]
        have h0 := congrFun (LinearMap.mem_ker.mp hαU) s
        change (∑ j : Fin 5, (q s j : Frac4 B) * α_lin v j) = 0 at h0
        rw [h0, mul_zero]
      · intro s
        change (M.mulVec v) (Fin.natAdd k s) = 0
        rw [hG_dot s]
        have h0 := congrFun (LinearMap.mem_ker.mp hβU) s
        change (∑ j : Fin 5, (q s j : Frac4 B) * β_lin v j) = 0 at h0
        rw [h0, mul_zero]
  have hmap_le : N_ker.map α_lin ≤ U_K := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hN_ker_iff v).mp hv |>.1
  have hfin_map : Module.finrank (Frac4 B) (N_ker.map α_lin) = Module.finrank (Frac4 B) N_ker := by
    rw [← LinearMap.range_domRestrict]
    exact (LinearEquiv.ofInjective (α_lin.domRestrict N_ker)
      (fun a b h => Subtype.ext (hα_inj h))).finrank_eq.symm
  have hker_le_5mk : Module.finrank (Frac4 B) N_ker ≤ 5 - k := by
    rw [← hfin_map, ← hfin_UK]
    exact Submodule.finrank_mono hmap_le
  have hker_lt : Module.finrank (Frac4 B) N_ker < 5 - k := by
    by_contra hnot_lt
    have hker_eq : Module.finrank (Frac4 B) N_ker = 5 - k := by omega
    have hmap_eq : N_ker.map α_lin = U_K :=
      Submodule.eq_of_le_of_finrank_eq hmap_le (by rw [hfin_map, hker_eq, hfin_UK])
    have hex_v : ∀ x ∈ U_Q, ∃ v ∈ N_ker, α_lin v = (fun j => (x j : Frac4 B)) := by
      intro x hx
      have hxK : (fun j => (x j : Frac4 B)) ∈ U_K := by
        change (fun j => (x j : Frac4 B)) ∈ LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac4 B)))
        rw [hUK_span]
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      rw [← hmap_eq] at hxK
      exact hxK
    have hstep1_Q : ∀ x ∈ U_Q, x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
      intro x hx
      obtain ⟨v, _, hv⟩ := hex_v x hx
      exact five_point_jac_step1_aux hi_sq x v
        (by simpa [α_lin] using congrFun hv 0)
        (by simpa [α_lin] using congrFun hv 1)
        (by simpa [α_lin] using congrFun hv 2)
    have hUK_coord2 : ∀ z ∈ U_K, z 2 = 0 := by
      intro z hz
      change z ∈ LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac4 B))) at hz
      rw [hUK_span] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, rfl⟩
        simp [(hstep1_Q x hx).2.2]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    have hstep2a_Q : ∀ x ∈ U_Q, x 3 = 0 := by
      intro x hx
      obtain ⟨v, hv_ker, hv⟩ := hex_v x hx
      have h1 : v 0 = 0 := by
        have := congrFun hv 1; simp [α_lin, (hstep1_Q x hx).2.1] at this; exact this
      have h3 : X 0 * v 2 = (x 3 : Frac4 B) := by
        have := congrFun hv 3; simp [α_lin, h1] at this; exact this
      have hβ2 : v 2 / X 2 = 0 := by
        have := hUK_coord2 (β_lin v) ((hN_ker_iff v).mp hv_ker).2
        simpa [β_lin] using this
      have hv2 : v 2 = 0 := (div_eq_zero_iff.mp hβ2).resolve_right (hX_ne 2)
      rw [hv2, mul_zero] at h3
      exact Rat.cast_eq_zero.mp h3.symm
    have hUK_coord3 : ∀ z ∈ U_K, z 3 = 0 := by
      intro z hz
      change z ∈ LinearMap.ker (Matrix.mulVecLin (Matrix.of fun s j => (q s j : Frac4 B))) at hz
      rw [hUK_span] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, rfl⟩
        simp [hstep2a_Q x hx]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    have hstep2b_Q : ∀ x ∈ U_Q, x 4 = 0 := by
      intro x hx
      obtain ⟨v, hv_ker, hv⟩ := hex_v x hx
      have h1 : v 0 = 0 := by
        have := congrFun hv 1; simp [α_lin, (hstep1_Q x hx).2.1] at this; exact this
      have h4 : X 0 * v 3 = (x 4 : Frac4 B) := by
        have := congrFun hv 4; simp [α_lin, h1] at this; exact this
      have hβ3 : v 3 / X 3 = 0 := by
        have := hUK_coord3 (β_lin v) ((hN_ker_iff v).mp hv_ker).2
        simpa [β_lin] using this
      have hv3 : v 3 = 0 := (div_eq_zero_iff.mp hβ3).resolve_right (hX_ne 3)
      rw [hv3, mul_zero] at h4
      exact Rat.cast_eq_zero.mp h4.symm
    have hUQ_bot : U_Q = ⊥ := by
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx
        funext j
        match j with
        | ⟨0, _⟩ => exact (hstep1_Q x hx).1
        | ⟨1, _⟩ => exact (hstep1_Q x hx).2.1
        | ⟨2, _⟩ => exact (hstep1_Q x hx).2.2
        | ⟨3, _⟩ => exact hstep2a_Q x hx
        | ⟨4, _⟩ => exact hstep2b_Q x hx
      · rintro rfl; exact U_Q.zero_mem
    change Module.finrank ℚ U_Q = 5 - k at hfin_UQ
    rw [hUQ_bot, finrank_bot] at hfin_UQ
    omega
  have hrank_M : 4 - Module.finrank (Frac4 B) N_ker = M.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at h
    change Module.finrank (Frac4 B) (LinearMap.range M.mulVecLin) + Module.finrank (Frac4 B) N_ker = 4 at h
    dsimp only [Matrix.rank]
    omega
  have hrow_eq : Module.finrank (Frac4 B)
      (Submodule.span (Frac4 B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin 4 => pderivFrac r (h_all idx))) = M.rank := by
    have hspan_eq_range : Submodule.span (Frac4 B)
        (Set.range fun idx : Fin (k + k) => fun r : Fin 4 => pderivFrac r (h_all idx)) =
        LinearMap.range Mᵀ.mulVecLin := by
      ext w
      simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext r
        simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun idx _ => mul_comm _ _
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext r
        simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun idx _ => mul_comm _ _
    rw [hspan_eq_range]
    exact Matrix.rank_transpose M
  omega

/-- Bundled finite 5-point tower configuration `(Ω, D₀, E₀)` living inside `ℂ`, ready both to
discharge `S1` directly and to seed the free ELA-closure chain for `S2–S4`. -/
structure FivePointConfig (N : ℤ) where
  Ω_sub : IntermediateField ℚ ℂ
  hΩ_count : Countable ↥Ω_sub
  hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub
  B₀ : IntermediateField ℚ ℂ
  hB₀_eq : B₀ = algCl ⊥
  hB₀_le : B₀ ≤ Ω_sub
  gen : Fin 4 → ℂ
  hgen_mem : ∀ r, gen r ∈ Ω_sub
  hgen_ind : AlgebraicIndependent ↥B₀ gen
  hΩ_eq : Ω_sub = algCl (IntermediateField.adjoin ℚ (Set.range gen))
  D₀ : Submodule ℚ ℂ
  hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub
  y_C : Fin 5 → ℂ
  hy_eq : y_C = ![Complex.I * gen 1, gen 0, gen 1 * gen 0, gen 2 * gen 0, gen 3 * gen 0]
  hy_ind : LinearIndependent ℚ y_C
  hD₀_eq : D₀ = Submodule.span ℚ (Set.range y_C)
  E₀ : D₀ → ℂˣ
  hE₀_zero : E₀ 0 = 1
  hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b
  hE₀_mem : ∀ a : D₀, ((E₀ a : ℂˣ) : ℂ) ∈ Ω_sub
  hE₀_y : ∀ j : Fin 5,
    ((E₀ ⟨y_C j, by rw [hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩⟩ : ℂˣ) : ℂ) =
      match j with
      | ⟨0, _⟩ => -1
      | ⟨1, _⟩ => gen 1
      | ⟨2, _⟩ => gen 2
      | ⟨3, _⟩ => gen 3
      | ⟨4, _⟩ => (N : ℂ)
  hE₀_ker : ∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * (2 * Complex.I * gen 1)
  hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ

/-- Construction of the 5-point configuration `FivePointConfig N` for every integer `N ≥ 2`. -/
noncomputable def buildFivePointConfig (N : ℤ) (hN : 2 ≤ N) : FivePointConfig N := by
  classical
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  haveI hB₀_count : Countable ↥B₀ := by
    have : Countable ↥(⊥ : IntermediateField ℚ ℂ) := by
      have hsurj : Function.Surjective (fun q : ℚ => (algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) q)) := by
        rintro ⟨x, hx⟩
        rw [IntermediateField.mem_bot] at hx
        rcases hx with ⟨q, rfl⟩
        exact ⟨q, rfl⟩
      exact hsurj.countable
    exact countable_algCl ⊥
  have hB₀_rel : ∀ z : ℂ, IsAlgebraic ↥B₀ z → z ∈ B₀ := algCl_relAlgClosed ⊥
  have hex0 := exists_transcendental_over_countable B₀
  let g0 : ℂ := Classical.choose hex0
  have hg0 : ¬ IsAlgebraic ↥B₀ g0 := Classical.choose_spec hex0
  let F1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ {g0})
  haveI hF1_count : Countable ↥F1 :=
    countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union (Set.countable_singleton g0))
  have hex1 := exists_transcendental_over_countable F1
  let g1 : ℂ := Classical.choose hex1
  have hg1 : ¬ IsAlgebraic ↥F1 g1 := Classical.choose_spec hex1
  let F2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ {g0, g1})
  haveI hF2_count : Countable ↥F2 :=
    countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union
      ((Set.countable_singleton g0).union (Set.countable_singleton g1)))
  have hex2 := exists_transcendental_over_countable F2
  let g2 : ℂ := Classical.choose hex2
  have hg2 : ¬ IsAlgebraic ↥F2 g2 := Classical.choose_spec hex2
  let F3 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((B₀ : Set ℂ) ∪ {g0, g1, g2})
  haveI hF3_count : Countable ↥F3 :=
    countable_adjoin_rat ((Set.countable_coe_iff.mp hB₀_count).union
      ((Set.countable_singleton g0).union
        ((Set.countable_singleton g1).union (Set.countable_singleton g2))))
  have hex3 := exists_transcendental_over_countable F3
  let g3 : ℂ := Classical.choose hex3
  have hg3 : ¬ IsAlgebraic ↥F3 g3 := Classical.choose_spec hex3
  let gen : Fin 4 → ℂ := ![g0, g1, g2, g3]
  have htrans_down : ∀ {L : IntermediateField ↥B₀ ℂ} {F : IntermediateField ℚ ℂ} {t : ℂ},
      L.restrictScalars ℚ ≤ F → ¬ IsAlgebraic ↥F t → ¬ IsAlgebraic ↥L t := by
    intro L F t hle hnot halg
    apply hnot
    rcases halg with ⟨p, hp_ne, hp_eval⟩
    let ι : ↥L →+* ↥F :=
      { toFun := fun x => ⟨x.1, hle x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine ⟨p.map ι, Polynomial.map_ne_zero hp_ne, ?_⟩
    have hcomp : (algebraMap ↥F ℂ).comp ι = algebraMap ↥L ℂ := rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hp_eval
  have hind0 : AlgebraicIndependent ↥B₀ (![] : Fin 0 → ℂ) := by
    rw [algebraicIndependent_iff]
    intro P hP
    have hP_const : P = MvPolynomial.C (P.coeff 0) := by
      ext d; have : d = 0 := by ext i; exact Fin.elim0 i
      subst this; simp
    rw [hP_const] at hP ⊢
    simp only [MvPolynomial.aeval_C, map_eq_zero] at hP
    simp [hP]
  have hind1 : AlgebraicIndependent ↥B₀ ![g0] := by
    have heq : Fin.snoc (![] : Fin 0 → ℂ) g0 = ![g0] := by funext i; fin_cases i; rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind0 ?_
    refine htrans_down ?_ hg0
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, _⟩)
    · exact hx
    · exact Fin.elim0 i
  have hind2 : AlgebraicIndependent ↥B₀ ![g0, g1] := by
    have heq : Fin.snoc ![g0] g1 = ![g0, g1] := by funext i; fin_cases i <;> rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind1 ?_
    refine htrans_down ?_ hg1
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    · fin_cases i; exact IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
  have hind3 : AlgebraicIndependent ↥B₀ ![g0, g1, g2] := by
    have heq : Fin.snoc ![g0, g1] g2 = ![g0, g1, g2] := by funext i; fin_cases i <;> rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind2 ?_
    refine htrans_down ?_ hg2
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    · fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr rfl))
  have hgen_ind : AlgebraicIndependent ↥B₀ gen := by
    have heq : Fin.snoc ![g0, g1, g2] g3 = gen := by funext i; fin_cases i <;> rfl
    rw [← heq]
    refine algebraicIndependent_snoc_of_not_isAlgebraic hind3 ?_
    refine htrans_down ?_ hg3
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    · fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl rfl))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr (Or.inr rfl)))
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  haveI hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hB₀_le : B₀ ≤ Ω_sub := by
    intro z hz
    rw [mem_algCl_iff]
    have hz_Q : IsAlgebraic ℚ z := by
      rw [mem_algCl_iff] at hz
      rcases hz with ⟨p, hp, hpeval⟩
      let e : ↥(⊥ : IntermediateField ℚ ℂ) ≃+* ℚ :=
        (IntermediateField.botEquiv ℚ ℂ).toRingEquiv
      refine ⟨p.map e.toRingHom, Polynomial.map_ne_zero hp, ?_⟩
      have hcomp : (algebraMap ℚ ℂ).comp e.toRingHom =
          algebraMap ↥(⊥ : IntermediateField ℚ ℂ) ℂ := by
        ext x
        change ((IntermediateField.botEquiv ℚ ℂ x : ℚ) : ℂ) = (x : ℂ)
        have hx := x.2
        rw [IntermediateField.mem_bot] at hx
        rcases hx with ⟨q, hq⟩
        have hEq : x = algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) q := Subtype.ext hq.symm
        rw [hEq]
        simp
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact hpeval
    exact hz_Q.tower_top _
  have hI_B₀ : Complex.I ∈ B₀ := by
    apply hB₀_rel
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial ↥B₀ => p.eval 0) h0
      simp at hc
    · simp
  have hgen_mem : ∀ r : Fin 4, gen r ∈ Ω_sub := fun r =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩)
  have hgen_ne : ∀ r : Fin 4, gen r ≠ 0 := by
    intro r h0
    have htr := hgen_ind.transcendental r
    apply htr
    rw [h0]
    exact isAlgebraic_zero
  let y_C : Fin 5 → ℂ := ![Complex.I * gen 1, gen 0, gen 1 * gen 0, gen 2 * gen 0, gen 3 * gen 0]
  have hy_mem : ∀ j : Fin 5, y_C j ∈ Ω_sub := by
    intro j
    fin_cases j
    · exact Ω_sub.mul_mem (hB₀_le hI_B₀) (hgen_mem 1)
    · exact hgen_mem 0
    · exact Ω_sub.mul_mem (hgen_mem 1) (hgen_mem 0)
    · exact Ω_sub.mul_mem (hgen_mem 2) (hgen_mem 0)
    · exact Ω_sub.mul_mem (hgen_mem 3) (hgen_mem 0)
  have hy_ind : LinearIndependent ℚ y_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let iB : ↥B₀ := ⟨Complex.I, hI_B₀⟩
    let d0 : Fin 4 →₀ ℕ := Finsupp.single 1 1
    let d1 : Fin 4 →₀ ℕ := Finsupp.single 0 1
    let d2 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 0 1
    let d3 : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 0 1
    let d4 : Fin 4 →₀ ℕ := Finsupp.single 3 1 + Finsupp.single 0 1
    let P : MvPolynomial (Fin 4) ↥B₀ :=
      MvPolynomial.monomial d0 ((c 0 : ↥B₀) * iB) +
      MvPolynomial.monomial d1 (c 1 : ↥B₀) +
      MvPolynomial.monomial d2 (c 2 : ↥B₀) +
      MvPolynomial.monomial d3 (c 3 : ↥B₀) +
      MvPolynomial.monomial d4 (c 4 : ↥B₀)
    have hP_eval : MvPolynomial.aeval gen P = 0 := by
      have hsum : (c 0 : ℂ) * (Complex.I * gen 1) + (c 1 : ℂ) * gen 0 +
          (c 2 : ℂ) * (gen 1 * gen 0) + (c 3 : ℂ) * (gen 2 * gen 0) +
          (c 4 : ℂ) * (gen 3 * gen 0) = 0 := by
        simpa [y_C, Fin.sum_univ_five, Rat.smul_def, add_assoc] using hc
      have hm_prod : ∀ (a b : Fin 4),
          ((Finsupp.single a 1 + Finsupp.single b 1 : Fin 4 →₀ ℕ).prod fun r e => gen r ^ e) =
            gen a * gen b := by
        intro a b
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp
      simp only [P, map_add, MvPolynomial.aeval_monomial, d0, d1, d2, d3, d4, hm_prod,
        Finsupp.prod_single_index, pow_one, pow_zero]
      change ((c 0 : ℂ) * Complex.I) * gen 1 + (c 1 : ℂ) * gen 0 +
        (c 2 : ℂ) * (gen 1 * gen 0) + (c 3 : ℂ) * (gen 2 * gen 0) +
        (c 4 : ℂ) * (gen 3 * gen 0) = 0
      linear_combination hsum
    have hP0 : P = 0 := (algebraicIndependent_iff.mp hgen_ind) P hP_eval
    have hne01 : d0 ≠ d1 := by intro h; have := congrArg (fun f => f 1) h; simp [d0, d1] at this
    have hne02 : d0 ≠ d2 := by intro h; have := congrArg (fun f => f 0) h; simp [d0, d2] at this
    have hne03 : d0 ≠ d3 := by intro h; have := congrArg (fun f => f 0) h; simp [d0, d3] at this
    have hne04 : d0 ≠ d4 := by intro h; have := congrArg (fun f => f 0) h; simp [d0, d4] at this
    have hne12 : d1 ≠ d2 := by intro h; have := congrArg (fun f => f 1) h; simp [d1, d2] at this
    have hne13 : d1 ≠ d3 := by intro h; have := congrArg (fun f => f 2) h; simp [d1, d3] at this
    have hne14 : d1 ≠ d4 := by intro h; have := congrArg (fun f => f 3) h; simp [d1, d4] at this
    have hne23 : d2 ≠ d3 := by intro h; have := congrArg (fun f => f 2) h; simp [d2, d3] at this
    have hne24 : d2 ≠ d4 := by intro h; have := congrArg (fun f => f 3) h; simp [d2, d4] at this
    have hne34 : d3 ≠ d4 := by intro h; have := congrArg (fun f => f 3) h; simp [d3, d4] at this
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 4) ↥B₀ => p.coeff d0) hP0
      simp only [P, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
        Finsupp.zero_apply, MvPolynomial.coeff_monomial, ↓reduceIte,
        hne01.symm, hne02.symm, hne03.symm, hne04.symm, add_zero] at h
      have hC : (c 0 : ℂ) * Complex.I = 0 := congrArg Subtype.val h
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right Complex.I_ne_zero)
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 4) ↥B₀ => p.coeff d1) hP0
      simp only [P, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
        Finsupp.zero_apply, MvPolynomial.coeff_monomial, ↓reduceIte,
        hne01, hne12.symm, hne13.symm, hne14.symm, zero_add, add_zero] at h
      exact Rat.cast_eq_zero.mp (congrArg Subtype.val h)
    have hc2 : c 2 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 4) ↥B₀ => p.coeff d2) hP0
      simp only [P, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
        Finsupp.zero_apply, MvPolynomial.coeff_monomial, ↓reduceIte,
        hne02, hne12, hne23.symm, hne24.symm, zero_add, add_zero] at h
      exact Rat.cast_eq_zero.mp (congrArg Subtype.val h)
    have hc3 : c 3 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 4) ↥B₀ => p.coeff d3) hP0
      simp only [P, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
        Finsupp.zero_apply, MvPolynomial.coeff_monomial, ↓reduceIte,
        hne03, hne13, hne23, hne34.symm, zero_add, add_zero] at h
      exact Rat.cast_eq_zero.mp (congrArg Subtype.val h)
    have hc4 : c 4 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 4) ↥B₀ => p.coeff d4) hP0
      simp only [P, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
        Finsupp.zero_apply, MvPolynomial.coeff_monomial, ↓reduceIte,
        hne04, hne14, hne24, hne34, zero_add] at h
      exact Rat.cast_eq_zero.mp (congrArg Subtype.val h)
    intro j
    fin_cases j <;> assumption
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range y_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hy_mem j
    · exact Ω_sub.zero_mem
    · intro a b _ _ ha hb; exact Ω_sub.add_mem ha hb
    · intro q a _ ha
      rw [Rat.smul_def]
      exact Ω_sub.mul_mem (Ω_sub.algebraMap_mem q) ha
  let bD₀ : Module.Basis (Fin 5) ℚ D₀ := Module.Basis.span hy_ind
  let E_coord : (Fin 5 → ℚ) → ℂˣ := fun q =>
    qRootUnit (q 0) * qPowUnit (gen 1) (q 1) * qPowUnit (gen 2) (q 2) *
    qPowUnit (gen 3) (q 3) * qPowUnit (N : ℂ) (q 4)
  let E₀ : D₀ → ℂˣ := fun d => E_coord (bD₀.repr d)
  have hE₀_zero : E₀ 0 = 1 := by
    apply Units.ext
    simp [E₀, E_coord, qRootUnit, qPowUnit, qRoot_zero, qPow_zero]
  have hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b := by
    intro a b
    apply Units.ext
    simp only [E₀, E_coord, map_add, Finsupp.add_apply, Units.val_mul, qRootUnit, qPowUnit,
      Units.val_mk0, qRoot_add, qPow_add]
    ring
  have hN_ne_C : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hN_mem : (N : ℂ) ∈ Ω_sub := by
    have : (N : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
    rw [this]; exact Ω_sub.algebraMap_mem (N : ℚ)
  have hE₀_mem : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro d
    simp only [E₀, E_coord, Units.val_mul, qRootUnit, qPowUnit, Units.val_mk0]
    exact Ω_sub.mul_mem (Ω_sub.mul_mem (Ω_sub.mul_mem (Ω_sub.mul_mem
      (qRoot_mem_of_relAlgClosed hΩ_algCl _)
      (qPow_mem_of_relAlgClosed hΩ_algCl (hgen_mem 1) (hgen_ne 1) _))
      (qPow_mem_of_relAlgClosed hΩ_algCl (hgen_mem 2) (hgen_ne 2) _))
      (qPow_mem_of_relAlgClosed hΩ_algCl (hgen_mem 3) (hgen_ne 3) _))
      (qPow_mem_of_relAlgClosed hΩ_algCl hN_mem hN_ne_C _)
  have hE₀_y : ∀ j : Fin 5,
      ((E₀ ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ : ℂˣ) : ℂ) =
        match j with
        | ⟨0, _⟩ => -1
        | ⟨1, _⟩ => gen 1
        | ⟨2, _⟩ => gen 2
        | ⟨3, _⟩ => gen 3
        | ⟨4, _⟩ => (N : ℂ) := by
    intro j
    have hrepr : bD₀.repr ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ = Finsupp.single j 1 := by
      have hbj : (⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ : D₀) = bD₀ j :=
        (Module.Basis.span_apply hy_ind j).symm
      rw [hbj, bD₀.repr_self]
    have hval : ((E₀ ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩ : ℂˣ) : ℂ) =
        qRoot (Finsupp.single j (1 : ℚ) 0) * qPow (gen 1) (Finsupp.single j (1 : ℚ) 1) *
        qPow (gen 2) (Finsupp.single j (1 : ℚ) 2) * qPow (gen 3) (Finsupp.single j (1 : ℚ) 3) *
        qPow (N : ℂ) (Finsupp.single j (1 : ℚ) 4) := by
      change ((E_coord (bD₀.repr ⟨y_C j, Submodule.subset_span ⟨j, rfl⟩⟩) : ℂˣ) : ℂ) = _
      rw [hrepr]
      rfl
    rw [hval]
    fin_cases j
    · simp only [Fin.zero_eta, Finsupp.single_apply, ↓reduceIte, Fin.reduceEq,
        qRoot_one, qPow_zero, mul_one]
    · simp only [Fin.mk_one, Finsupp.single_apply, ↓reduceIte, Fin.reduceEq,
        qRoot_zero, qPow_zero, qPow_one (hgen_ne 1), one_mul, mul_one]
    · simp only [Fin.reduceFinMk, Finsupp.single_apply, ↓reduceIte, Fin.reduceEq,
        qRoot_zero, qPow_zero, qPow_one (hgen_ne 2), one_mul, mul_one]
    · simp only [Fin.reduceFinMk, Finsupp.single_apply, ↓reduceIte, Fin.reduceEq,
        qRoot_zero, qPow_zero, qPow_one (hgen_ne 3), one_mul, mul_one]
    · simp only [Fin.reduceFinMk, Finsupp.single_apply, ↓reduceIte, Fin.reduceEq,
        qRoot_zero, qPow_zero, qPow_one hN_ne_C, one_mul, mul_one]
  have hE₀_ker : ∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : ℂ) = (k : ℂ) * (2 * Complex.I * gen 1) := by
    intro d
    let q : Fin 5 → ℚ := bD₀.repr d
    have hd_sum : (d : ℂ) = ∑ j : Fin 5, (q j : ℂ) * y_C j := by
      have h1 := congrArg (fun x : D₀ => (x : ℂ)) (bD₀.sum_repr d).symm
      rw [Submodule.coe_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      change q j • (bD₀ j : ℂ) = (q j : ℂ) * y_C j
      rw [Rat.smul_def, show (bD₀ j : ℂ) = y_C j from congrArg Subtype.val (Module.Basis.span_apply hy_ind j)]
    constructor
    · intro h1
      have h1C : ((E₀ d : ℂˣ) : ℂ) = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
      let m : ℕ := ∏ j : Fin 5, (q j).den
      have hm_pos : 0 < m := Finset.prod_pos fun j _ => (q j).pos
      have hex_int : ∀ j : Fin 5, ∃ a : ℤ, (a : ℚ) = (m : ℚ) * q j := by
        intro j
        have hdvd : (q j).den ∣ m :=
          Finset.dvd_prod_of_mem (fun j' => (q j').den) (Finset.mem_univ j)
        rcases hdvd with ⟨c, hc⟩
        refine ⟨(c : ℤ) * (q j).num, ?_⟩
        rw [hc]
        have hq := Rat.mul_den_eq_num (q j)
        push_cast
        linear_combination (c : ℚ) * hq.symm
      choose a ha using hex_int
      have hpow_m : (-1 : ℂ) ^ (a 0) * gen 1 ^ (a 1) * gen 2 ^ (a 2) *
          gen 3 ^ (a 3) * (N : ℂ) ^ (a 4) = 1 := by
        have hpow := congrArg (fun z : ℂ => z ^ m) h1C
        rw [one_pow] at hpow
        have hroot_m : qRoot (q 0) ^ m = (-1 : ℂ) ^ (a 0) := by
          dsimp only [qRoot]
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * ((q 0 : ℂ) * (Real.pi : ℂ) * Complex.I) =
              (a 0 : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
            have h0 : (a 0 : ℂ) = (m : ℂ) * (q 0 : ℂ) := by exact_mod_cast ha 0
            linear_combination ((Real.pi : ℂ) * Complex.I) * h0.symm
          rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
        have hqpow_m : ∀ {w : ℂ} (_hw : w ≠ 0) (j : Fin 5), qPow w (q j) ^ m = w ^ (a j) := by
          intro w hw j
          dsimp only [qPow]
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * ((q j : ℂ) * Complex.log w) = (a j : ℂ) * Complex.log w := by
            have hj : (a j : ℂ) = (m : ℂ) * (q j : ℂ) := by exact_mod_cast ha j
            linear_combination Complex.log w * hj.symm
          rw [harg, Complex.exp_int_mul, Complex.exp_log hw]
        have hE_val : ((E₀ d : ℂˣ) : ℂ) =
            qRoot (q 0) * qPow (gen 1) (q 1) * qPow (gen 2) (q 2) *
            qPow (gen 3) (q 3) * qPow (N : ℂ) (q 4) := rfl
        rw [hE_val] at hpow
        simp only [mul_pow] at hpow
        rw [hroot_m, hqpow_m (hgen_ne 1) 1, hqpow_m (hgen_ne 2) 2, hqpow_m (hgen_ne 3) 3,
          hqpow_m hN_ne_C 4] at hpow
        exact hpow
      let p : Fin 5 → ℕ := fun j => (a j).toNat
      let r : Fin 5 → ℕ := fun j => (-(a j)).toNat
      have ha_split : ∀ j : Fin 5, a j = (p j : ℤ) - (r j : ℤ) := by
        intro j; dsimp only [p, r]; omega
      have hclear : (gen 1 ^ p 1 * gen 2 ^ p 2 * gen 3 ^ p 3) * ((-1 : ℂ) ^ (a 0) * (N : ℂ) ^ p 4) =
          (gen 1 ^ r 1 * gen 2 ^ r 2 * gen 3 ^ r 3) * (N : ℂ) ^ r 4 := by
        have hrew : ∀ {w : ℂ} (_hw : w ≠ 0) (j : Fin 5),
            w ^ (a j) = w ^ (p j) / w ^ (r j) := by
          intro w hw j
          rw [ha_split j, zpow_sub₀ hw, zpow_natCast, zpow_natCast]
        rw [hrew (hgen_ne 1) 1, hrew (hgen_ne 2) 2, hrew (hgen_ne 3) 3, hrew hN_ne_C 4] at hpow_m
        field_simp [hgen_ne 1, hgen_ne 2, hgen_ne 3, hN_ne_C] at hpow_m
        linear_combination hpow_m
      have hN_B₀ : (N : ℂ) ∈ B₀ := by
        have : (N : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
        rw [this]; exact B₀.algebraMap_mem (N : ℚ)
      let c_left : ↥B₀ :=
        ⟨(-1 : ℂ) ^ (a 0) * (N : ℂ) ^ p 4,
          B₀.mul_mem (zpow_mem (B₀.neg_mem B₀.one_mem) (a 0)) (B₀.pow_mem hN_B₀ (p 4))⟩
      let c_right : ↥B₀ := ⟨(N : ℂ) ^ r 4, B₀.pow_mem hN_B₀ (r 4)⟩
      let dp : Fin 4 →₀ ℕ :=
        Finsupp.single 1 (p 1) + Finsupp.single 2 (p 2) + Finsupp.single 3 (p 3)
      let dr : Fin 4 →₀ ℕ :=
        Finsupp.single 1 (r 1) + Finsupp.single 2 (r 2) + Finsupp.single 3 (r 3)
      let P_eq : MvPolynomial (Fin 4) ↥B₀ :=
        MvPolynomial.monomial dp c_left - MvPolynomial.monomial dr c_right
      have hP_eval : MvPolynomial.aeval gen P_eq = 0 := by
        simp only [P_eq, map_sub, MvPolynomial.aeval_monomial]
        have hmp : (dp.prod fun j e => gen j ^ e) = gen 1 ^ p 1 * gen 2 ^ p 2 * gen 3 ^ p 3 := by
          dsimp only [dp]
          rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
            Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          simp
        have hmr : (dr.prod fun j e => gen j ^ e) = gen 1 ^ r 1 * gen 2 ^ r 2 * gen 3 ^ r 3 := by
          dsimp only [dr]
          rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
            Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          simp
        rw [hmp, hmr]
        change ((-1 : ℂ) ^ (a 0) * (N : ℂ) ^ p 4) * (gen 1 ^ p 1 * gen 2 ^ p 2 * gen 3 ^ p 3) -
          (N : ℂ) ^ r 4 * (gen 1 ^ r 1 * gen 2 ^ r 2 * gen 3 ^ r 3) = 0
        linear_combination hclear
      have hP0 : P_eq = 0 := (algebraicIndependent_iff.mp hgen_ind) P_eq hP_eval
      have hdp_eq_dr : dp = dr := by
        by_contra hne
        have hc := congrArg (fun f : MvPolynomial (Fin 4) ↥B₀ => f.coeff dp) hP0
        simp only [P_eq, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.sub_apply,
          Finsupp.zero_apply, MvPolynomial.coeff_monomial, ↓reduceIte, Ne.symm hne, sub_zero] at hc
        have hval := congrArg Subtype.val hc
        change (-1 : ℂ) ^ (a 0) * (N : ℂ) ^ p 4 = 0 at hval
        exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (pow_ne_zero _ hN_ne_C) hval
      have ha1 : a 1 = 0 := by
        have h := congrArg (fun f : Fin 4 →₀ ℕ => f 1) hdp_eq_dr
        simp [dp, dr] at h
        have hs := ha_split 1
        omega
      have ha2 : a 2 = 0 := by
        have h := congrArg (fun f : Fin 4 →₀ ℕ => f 2) hdp_eq_dr
        simp [dp, dr] at h
        have hs := ha_split 2
        omega
      have ha3 : a 3 = 0 := by
        have h := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hdp_eq_dr
        simp [dp, dr] at h
        have hs := ha_split 3
        omega
      have hcoeff_eq : (-1 : ℂ) ^ (a 0) * (N : ℂ) ^ p 4 = (N : ℂ) ^ r 4 := by
        have hc := congrArg (fun f : MvPolynomial (Fin 4) ↥B₀ => f.coeff dp) hP0
        simp only [P_eq, hdp_eq_dr, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero,
          Finsupp.sub_apply, Finsupp.zero_apply, MvPolynomial.coeff_monomial, ↓reduceIte] at hc
        exact sub_eq_zero.mp (congrArg Subtype.val hc)
      have hsq : ((N : ℂ) ^ p 4) ^ 2 = ((N : ℂ) ^ r 4) ^ 2 := by
        have h1 := congrArg (fun z : ℂ => z ^ 2) hcoeff_eq
        have hneg1_sq : ((-1 : ℂ) ^ a 0) ^ 2 = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
          norm_num
        rw [mul_pow, hneg1_sq, one_mul] at h1
        exact h1
      have hN_pow_eq : (N.toNat) ^ (2 * p 4) = (N.toNat) ^ (2 * r 4) := by
        have hNC : (N : ℂ) = ((N.toNat : ℕ) : ℂ) := by
          exact_mod_cast (Int.toNat_of_nonneg (show (0 : ℤ) ≤ N by omega)).symm
        rw [hNC, ← pow_mul, ← pow_mul, mul_comm (p 4) 2, mul_comm (r 4) 2] at hsq
        exact_mod_cast hsq
      have hp4_eq_r4 : p 4 = r 4 := by
        have hstrict : StrictMono (fun n : ℕ => N.toNat ^ n) :=
          fun u v huv => Nat.pow_lt_pow_right (by omega) huv
        have h2 := hstrict.injective hN_pow_eq
        omega
      have ha4 : a 4 = 0 := by
        have hs := ha_split 4
        omega
      have hq_zero : ∀ j : Fin 5, j ≠ 0 → q j = 0 := by
        intro j hj
        have haj : a j = 0 := by fin_cases j <;> simp_all
        have hmq := ha j
        rw [haj, Int.cast_zero] at hmq
        exact (mul_eq_zero.mp hmq.symm).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
      have hq1 : q 1 = 0 := hq_zero 1 (by decide)
      have hq2 : q 2 = 0 := hq_zero 2 (by decide)
      have hq3 : q 3 = 0 := hq_zero 3 (by decide)
      have hq4 : q 4 = 0 := hq_zero 4 (by decide)
      have hroot1 : qRoot (q 0) = 1 := by
        have hE_val : ((E₀ d : ℂˣ) : ℂ) =
            qRoot (q 0) * qPow (gen 1) (q 1) * qPow (gen 2) (q 2) *
            qPow (gen 3) (q 3) * qPow (N : ℂ) (q 4) := rfl
        rw [hE_val, hq1, hq2, hq3, hq4] at h1C
        simpa [qPow_zero] using h1C
      rcases (qRoot_eq_one_iff (q 0)).mp hroot1 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hd_sum, Fin.sum_univ_five, hq1, hq2, hq3, hq4, hk]
      simp [y_C]
      ring
    · rintro ⟨k, hk⟩
      have hd_eq : d = (2 * (k : ℚ)) • bD₀ 0 := by
        apply Subtype.ext
        rw [hk]
        change (k : ℂ) * (2 * Complex.I * gen 1) = (2 * (k : ℚ)) • (bD₀ 0 : ℂ)
        rw [Rat.smul_def, show (bD₀ 0 : ℂ) = y_C 0 from congrArg Subtype.val (Module.Basis.span_apply hy_ind 0)]
        simp [y_C]
        ring
      have hrepr : bD₀.repr d = (2 * (k : ℚ)) • Finsupp.single 0 1 := by
        rw [hd_eq, map_smul, bD₀.repr_self]
      apply Units.ext
      have hE_val : ((E₀ d : ℂˣ) : ℂ) =
          qRoot (bD₀.repr d 0) * qPow (gen 1) (bD₀.repr d 1) * qPow (gen 2) (bD₀.repr d 2) *
          qPow (gen 3) (bD₀.repr d 3) * qPow (N : ℂ) (bD₀.repr d 4) := rfl
      rw [hE_val, hrepr]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, ↓reduceIte, Fin.reduceEq,
        mul_one, mul_zero, Units.val_one]
      have hroot1 : qRoot (2 * (k : ℚ)) = 1 := (qRoot_eq_one_iff _).mpr ⟨k, rfl⟩
      simp [hroot1, qPow_zero]
  have hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ := by
    intro ζ hζ
    rcases exists_qRootUnit_of_isOfFinOrder hζ with ⟨q0, hq0⟩
    refine ⟨q0 • bD₀ 0, ?_⟩
    apply Units.ext
    have hrepr : bD₀.repr (q0 • bD₀ 0) = q0 • Finsupp.single 0 1 := by
      rw [map_smul, bD₀.repr_self]
    have hE_val : ((E₀ (q0 • bD₀ 0) : ℂˣ) : ℂ) =
        qRoot (bD₀.repr (q0 • bD₀ 0) 0) * qPow (gen 1) (bD₀.repr (q0 • bD₀ 0) 1) *
        qPow (gen 2) (bD₀.repr (q0 • bD₀ 0) 2) * qPow (gen 3) (bD₀.repr (q0 • bD₀ 0) 3) *
        qPow (N : ℂ) (bD₀.repr (q0 • bD₀ 0) 4) := rfl
    rw [hE_val, hrepr]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, ↓reduceIte, Fin.reduceEq,
      mul_one, mul_zero]
    have hq0C := congrArg (fun u : ℂˣ => (u : ℂ)) hq0
    simp only [qRootUnit, Units.val_mk0] at hq0C
    simp [hq0C, qPow_zero]
  exact
    { Ω_sub := Ω_sub
      hΩ_count := hΩ_count
      hΩ_algCl := hΩ_algCl
      B₀ := B₀
      hB₀_eq := rfl
      hB₀_le := hB₀_le
      gen := gen
      hgen_mem := hgen_mem
      hgen_ind := hgen_ind
      hΩ_eq := rfl
      D₀ := D₀
      hD₀_le := hD₀_le
      y_C := y_C
      hy_eq := rfl
      hy_ind := hy_ind
      hD₀_eq := rfl
      E₀ := E₀
      hE₀_zero := hE₀_zero
      hE₀_add := hE₀_add
      hE₀_mem := hE₀_mem
      hE₀_y := hE₀_y
      hE₀_ker := hE₀_ker
      hE₀_roots := hE₀_roots }

/-- Submodule `D₀` viewed inside `↥cfg.Ω_sub`. -/
noncomputable def FivePointConfig.D₀_in_Ω {N : ℤ} (cfg : FivePointConfig N) :
    Submodule ℚ ↥cfg.Ω_sub :=
  cfg.D₀.comap (Submodule.subtype (cfg.Ω_sub.toSubmodule))

/-- Partial exponential `E₀ : D₀_in_Ω → (↥cfg.Ω_sub)ˣ` valued in units of `↥cfg.Ω_sub`. -/
noncomputable def FivePointConfig.E₀_in_Ω {N : ℤ} (cfg : FivePointConfig N) :
    cfg.D₀_in_Ω → (↥cfg.Ω_sub)ˣ := fun d =>
  Units.mk0 ⟨(cfg.E₀ ⟨d.1.1, d.2⟩ : ℂ), cfg.hE₀_mem ⟨d.1.1, d.2⟩⟩
    (fun h0 => (cfg.E₀ ⟨d.1.1, d.2⟩).ne_zero (congrArg Subtype.val h0))

/-- Algebraic closure of `ℚ` inside `↥cfg.Ω_sub`, matching `cfg.B₀`. -/
noncomputable def FivePointConfig.B₀_in_Ω {N : ℤ} (cfg : FivePointConfig N) :
    IntermediateField ℚ ↥cfg.Ω_sub where
  carrier := { x : ↥cfg.Ω_sub | (x : ℂ) ∈ cfg.B₀ }
  mul_mem' ha hb := cfg.B₀.mul_mem ha hb
  one_mem' := cfg.B₀.one_mem
  add_mem' ha hb := cfg.B₀.add_mem ha hb
  zero_mem' := cfg.B₀.zero_mem
  inv_mem' _ ha := cfg.B₀.inv_mem ha
  algebraMap_mem' q := cfg.B₀.algebraMap_mem q

/-- Polymorphic bridge transferring the Jacobian rank bound on `Frac4 B` through an
injective `B`-algebra map `φ : Frac4 B →ₐ[B] Ω` into `L_W : IntermediateField B Ω`,
avoiding typeclass-search blowup on nested intermediate-field subtypes. -/
private theorem five_point_trdeg_of_lift {B Ω : Type} [Field B] [CharZero B] [Field Ω] [Algebra B Ω]
    (φ : Frac4 B →ₐ[B] Ω) {i_B : B} (hi_sq : i_B ^ 2 = -1) (N : ℤ) (hN : 2 ≤ N)
    {k : ℕ} (hk : k < 5) (q : Fin k → Fin 5 → ℚ) (hq : LinearIndependent ℚ q)
    (m : ℕ) (hm : 0 < m) (a : Fin k → Fin 5 → ℤ)
    (ha : ∀ s j, (a s j : ℚ) = (m : ℚ) * q s j)
    (L_W : IntermediateField B Ω)
    (hφ_F : ∀ s : Fin k,
      φ ((a s 0 : Frac4 B) * algebraMap B (Frac4 B) i_B *
            algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 1) +
         (a s 1 : Frac4 B) * algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 0) +
         (a s 2 : Frac4 B) * algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 1) *
            algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 0) +
         (a s 3 : Frac4 B) * algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 2) *
            algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 0) +
         (a s 4 : Frac4 B) * algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 3) *
            algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 0)) ∈ L_W)
    (hφ_G : ∀ s : Fin k,
      φ ((-1 : Frac4 B) ^ (a s 0) *
         (algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 1)) ^ (a s 1) *
         (algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 2)) ^ (a s 2) *
         (algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X 3)) ^ (a s 3) *
         (N : Frac4 B) ^ (a s 4)) ∈ L_W) :
    (k : Cardinal) ≤ Algebra.trdeg B ↥L_W := by
  let X : Fin 4 → Frac4 B := fun r => algebraMap (MvPoly4 B) (Frac4 B) (MvPolynomial.X r)
  let iF : Frac4 B := algebraMap B (Frac4 B) i_B
  let F_fn : Fin k → Frac4 B := fun s =>
    (a s 0 : Frac4 B) * iF * X 1 + (a s 1 : Frac4 B) * X 0 +
    (a s 2 : Frac4 B) * X 1 * X 0 + (a s 3 : Frac4 B) * X 2 * X 0 +
    (a s 4 : Frac4 B) * X 3 * X 0
  let G_fn : Fin k → Frac4 B := fun s =>
    (-1 : Frac4 B) ^ (a s 0) * (X 1) ^ (a s 1) * (X 2) ^ (a s 2) *
    (X 3) ^ (a s 3) * (N : Frac4 B) ^ (a s 4)
  let h_all : Fin (k + k) → Frac4 B := Fin.append F_fn G_fn
  have hjac_k := five_point_jacobian_rank_ge hi_sq N hN hk q hq m hm a ha
  let Kh_frac : IntermediateField B (Frac4 B) := IntermediateField.adjoin B (Set.range h_all)
  have htr_frac : (k : Cardinal) ≤ Algebra.trdeg B ↥Kh_frac :=
    (Nat.cast_le.mpr hjac_k).trans (jacobian_rank_le_trdeg h_all)
  have hmap_le : Kh_frac.map φ ≤ L_W := by
    rintro _ ⟨x, hx, rfl⟩
    have hsub : Kh_frac ≤ L_W.comap φ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨idx, rfl⟩
      change φ (h_all idx) ∈ L_W
      refine Fin.addCases ?_ ?_ idx
      · intro s
        rw [show h_all (Fin.castAdd k s) = F_fn s from Fin.append_left F_fn G_fn s]
        exact hφ_F s
      · intro s
        rw [show h_all (Fin.natAdd k s) = G_fn s from Fin.append_right F_fn G_fn s]
        exact hφ_G s
    exact hsub hx
  let ψ : ↥Kh_frac →ₐ[B] ↥L_W :=
    (IntermediateField.inclusion hmap_le).comp
      (Kh_frac.equivMap φ).toAlgHom
  have hψ_inj : Function.Injective ψ :=
    (IntermediateField.inclusion_injective hmap_le).comp
      (Kh_frac.equivMap φ).injective
  exact htr_frac.trans (trdeg_le_of_injective ψ hψ_inj)

theorem FivePointConfig.B₀_in_Ω_isAlgebraic {N : ℤ} (cfg : FivePointConfig N) :
    Algebra.IsAlgebraic ℚ ↥cfg.B₀_in_Ω := by
  have hB₀_alg_Q : ∀ x : ↥cfg.B₀, IsAlgebraic ℚ (x : ℂ) := by
    intro x
    have hx : (x : ℂ) ∈ algCl ⊥ := cfg.hB₀_eq ▸ x.2
    rw [mem_algCl_iff] at hx
    rcases hx with ⟨p, hp, hpeval⟩
    let e : ↥(⊥ : IntermediateField ℚ ℂ) ≃+* ℚ := (IntermediateField.botEquiv ℚ ℂ).toRingEquiv
    refine ⟨p.map e.toRingHom, Polynomial.map_ne_zero hp, ?_⟩
    have hcomp : (algebraMap ℚ ℂ).comp e.toRingHom =
        algebraMap ↥(⊥ : IntermediateField ℚ ℂ) ℂ := by
      ext y
      have hy := y.2
      rw [IntermediateField.mem_bot] at hy
      rcases hy with ⟨q, hq⟩
      have hEq : y = algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) q := Subtype.ext hq.symm
      rw [hEq]; simp [e]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hpeval
  constructor
  intro x
  rcases hB₀_alg_Q ⟨x.1.1, x.2⟩ with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  let f : ↥cfg.B₀_in_Ω →+* ℂ := cfg.Ω_sub.val.toRingHom.comp cfg.B₀_in_Ω.val.toRingHom
  have hcomp : f (Polynomial.aeval x p) = Polynomial.aeval (x.1 : ℂ) p := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  change f (Polynomial.aeval x p) = 0
  rw [hcomp, hpeval]

theorem FivePointConfig.genΩ_ind {N : ℤ} (cfg : FivePointConfig N) :
    AlgebraicIndependent ↥cfg.B₀_in_Ω (fun r : Fin 4 => (⟨cfg.gen r, cfg.hgen_mem r⟩ : ↥cfg.Ω_sub)) := by
  let Ω := ↥cfg.Ω_sub
  let eB₀ : ↥cfg.B₀ ≃ₐ[ℚ] ↥cfg.B₀_in_Ω :=
    { toFun := fun x => ⟨⟨x.1, cfg.hB₀_le x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let genΩ : Fin 4 → Ω := fun r => ⟨cfg.gen r, cfg.hgen_mem r⟩
  rw [algebraicIndependent_iff]
  intro P hP
  let P_B₀ : MvPolynomial (Fin 4) ↥cfg.B₀ := P.map eB₀.symm.toRingHom
  have hPB0 : P_B₀ = 0 := by
    apply (algebraicIndependent_iff.mp cfg.hgen_ind) P_B₀
    let lhsH : MvPolynomial (Fin 4) ↥cfg.B₀_in_Ω →+* ℂ :=
      (MvPolynomial.aeval cfg.gen).toRingHom.comp (MvPolynomial.map eB₀.symm.toRingHom)
    let rhsH : MvPolynomial (Fin 4) ↥cfg.B₀_in_Ω →+* ℂ :=
      cfg.Ω_sub.val.toRingHom.comp (MvPolynomial.aeval genΩ).toRingHom
    have hheq : lhsH = rhsH := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [lhsH, rhsH, eB₀]; rfl
      · intro r; simp [lhsH, rhsH, genΩ]
    have h1 := congrArg (fun f => f P) hheq
    change MvPolynomial.aeval cfg.gen P_B₀ = ((MvPolynomial.aeval genΩ P : Ω) : ℂ) at h1
    rw [h1, hP]; rfl
  exact MvPolynomial.map_injective eB₀.symm.toRingHom eB₀.symm.injective (by simpa [P_B₀] using hPB0)

/-- **Theorem 1(a) on `FivePointConfig N`:** `trdeg_{ℚ̄} ℚ̄(D₀ ∪ E₀(D₀)) = 4`. -/
theorem fivePointConfig_trdeg_eq_four {N : ℤ} (cfg : FivePointConfig N) :
    Algebra.trdeg ↥(algebraicClosure ℚ ↥cfg.Ω_sub)
      (IntermediateField.adjoin (E := ↥cfg.Ω_sub) ↥(algebraicClosure ℚ ↥cfg.Ω_sub)
        (expGraphSet cfg.E₀_in_Ω cfg.D₀_in_Ω le_rfl)) = 4 := by
  classical
  let Ω := ↥cfg.Ω_sub
  let genΩ : Fin 4 → Ω := fun r => ⟨cfg.gen r, cfg.hgen_mem r⟩
  have hgenΩ_ind : AlgebraicIndependent ↥cfg.B₀_in_Ω genΩ := cfg.genΩ_ind
  rw [trdeg_adjoin_algCl_eq]
  let S_all := expGraphSet cfg.E₀_in_Ω cfg.D₀_in_Ω le_rfl
  let L_all := IntermediateField.adjoin ℚ S_all
  apply le_antisymm
  · have hL_le : Algebra.trdeg ℚ ↥L_all ≤ Algebra.trdeg ℚ Ω :=
      trdeg_le_of_injective L_all.val L_all.val.injective
    let Kgen : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (Set.range genΩ)
    have : Algebra.IsAlgebraic ↥Kgen Ω := by
      constructor
      intro z
      have hz : (z : ℂ) ∈ algCl (IntermediateField.adjoin ℚ (Set.range cfg.gen)) :=
        cfg.hΩ_eq ▸ z.2
      rw [mem_algCl_iff] at hz
      rcases hz with ⟨p, hp, hpeval⟩
      let e : ↥(IntermediateField.adjoin ℚ (Set.range cfg.gen)) →+* ↥Kgen :=
        { toFun := fun w => ⟨⟨w.1, cfg.hΩ_eq.symm ▸ le_algCl _ w.2⟩, by
            have hsub : IntermediateField.adjoin ℚ (Set.range cfg.gen) ≤
                Kgen.map cfg.Ω_sub.val := by
              rw [IntermediateField.adjoin_le_iff]
              rintro _ ⟨r, rfl⟩
              exact ⟨genΩ r, IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩, rfl⟩
            obtain ⟨u, hu_mem, hu_eq⟩ := hsub w.2
            have hEq : u = ⟨w.1, cfg.hΩ_eq.symm ▸ le_algCl _ w.2⟩ := Subtype.ext hu_eq
            rwa [← hEq]⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      refine ⟨p.map e, Polynomial.map_ne_zero hp, ?_⟩
      apply cfg.Ω_sub.val.injective
      rw [map_zero]
      have hcomp : cfg.Ω_sub.val.toRingHom (Polynomial.aeval z (p.map e)) =
          Polynomial.aeval (z : ℂ) p := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, Polynomial.aeval_def]
        rfl
      change cfg.Ω_sub.val.toRingHom (Polynomial.aeval z (p.map e)) = 0
      rw [hcomp, hpeval]
    have hadd := trdeg_add_eq (A := Ω) ℚ ↥Kgen
    have htr0 : Algebra.trdeg ↥Kgen Ω = 0 := trdeg_eq_zero
    rw [htr0, add_zero] at hadd
    have htr_Kgen : Algebra.trdeg ℚ ↥Kgen ≤ 4 :=
      (trdeg_adjoin_le_card (K := ℚ) (E := Ω) (Set.range genΩ)).trans
        (by simpa using Cardinal.mk_range_le (f := genΩ))
    exact hL_le.trans (hadd.symm.le.trans htr_Kgen)
  · have hgen_in_S : ∀ r : Fin 4, genΩ r ∈ L_all := by
      intro r
      refine IntermediateField.subset_adjoin ℚ S_all ?_
      fin_cases r
      · left
        change cfg.gen 0 ∈ cfg.D₀
        rw [cfg.hD₀_eq]
        refine Submodule.subset_span ⟨1, ?_⟩
        simp [cfg.hy_eq]
      · right
        have hy1 : cfg.y_C 1 ∈ cfg.D₀ := by rw [cfg.hD₀_eq]; exact Submodule.subset_span ⟨1, rfl⟩
        refine ⟨⟨⟨cfg.y_C 1, cfg.hD₀_le _ hy1⟩, hy1⟩, ?_⟩
        apply Subtype.ext
        simpa [FivePointConfig.E₀_in_Ω, genΩ] using cfg.hE₀_y 1
      · right
        have hy2 : cfg.y_C 2 ∈ cfg.D₀ := by rw [cfg.hD₀_eq]; exact Submodule.subset_span ⟨2, rfl⟩
        refine ⟨⟨⟨cfg.y_C 2, cfg.hD₀_le _ hy2⟩, hy2⟩, ?_⟩
        apply Subtype.ext
        simpa [FivePointConfig.E₀_in_Ω, genΩ] using cfg.hE₀_y 2
      · right
        have hy3 : cfg.y_C 3 ∈ cfg.D₀ := by rw [cfg.hD₀_eq]; exact Submodule.subset_span ⟨3, rfl⟩
        refine ⟨⟨⟨cfg.y_C 3, cfg.hD₀_le _ hy3⟩, hy3⟩, ?_⟩
        apply Subtype.ext
        simpa [FivePointConfig.E₀_in_Ω, genΩ] using cfg.hE₀_y 3
    have hgen_ind_Q : AlgebraicIndependent ℚ (fun r : Fin 4 => (⟨genΩ r, hgen_in_S r⟩ : ↥L_all)) := by
      rw [algebraicIndependent_iff]
      intro P hP
      let PB : MvPolynomial (Fin 4) ↥cfg.B₀_in_Ω := P.map (algebraMap ℚ ↥cfg.B₀_in_Ω)
      have hPB0 : PB = 0 := by
        apply (algebraicIndependent_iff.mp hgenΩ_ind) PB
        let lhsH : MvPolynomial (Fin 4) ℚ →+* Ω :=
          (MvPolynomial.aeval genΩ).toRingHom.comp (MvPolynomial.map (algebraMap ℚ ↥cfg.B₀_in_Ω))
        let rhsH : MvPolynomial (Fin 4) ℚ →+* Ω :=
          L_all.val.toRingHom.comp
            (MvPolynomial.aeval (fun r : Fin 4 => (⟨genΩ r, hgen_in_S r⟩ : ↥L_all))).toRingHom
        have hheq : lhsH = rhsH := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [lhsH, rhsH]
          · intro r; simp [lhsH, rhsH]
        have h1 := congrArg (fun f => f P) hheq
        change MvPolynomial.aeval genΩ PB =
          ((MvPolynomial.aeval (fun r : Fin 4 => (⟨genΩ r, hgen_in_S r⟩ : ↥L_all)) P : ↥L_all) : Ω) at h1
        rw [h1, hP]; rfl
      exact MvPolynomial.map_injective (algebraMap ℚ ↥cfg.B₀_in_Ω) (RingHom.injective _)
        (by simpa [PB] using hPB0)
    simpa using hgen_ind_Q.cardinalMk_le_trdeg

/-- **Theorem 1(b) on `FivePointConfig N`:** every proper `ℚ`-subspace `W < D₀` satisfies
`ZilberPredimNonnegOverQBar cfg.E₀_in_Ω W (le_of_lt hW)`. -/
theorem fivePointConfig_predim_proper {N : ℤ} (hN : 2 ≤ N) (cfg : FivePointConfig N) :
    ∀ W : Submodule ℚ ↥cfg.Ω_sub, ∀ hW : W < cfg.D₀_in_Ω,
      ZilberPredimNonnegOverQBar cfg.E₀_in_Ω W (le_of_lt hW) := by
  classical
  let Ω := ↥cfg.Ω_sub
  let bD₀_C : Module.Basis (Fin 5) ℚ cfg.D₀ :=
    (Module.Basis.span cfg.hy_ind).map (LinearEquiv.ofEq _ _ cfg.hD₀_eq.symm)
  have hbD₀_C_apply : ∀ j : Fin 5, (bD₀_C j : ℂ) = cfg.y_C j := by
    intro j
    simp [bD₀_C, Module.Basis.span_apply]
  have : Algebra.IsAlgebraic ℚ ↥cfg.B₀_in_Ω := cfg.B₀_in_Ω_isAlgebraic
  let genΩ : Fin 4 → Ω := fun r => ⟨cfg.gen r, cfg.hgen_mem r⟩
  have hgenΩ_ind : AlgebraicIndependent ↥cfg.B₀_in_Ω genΩ := cfg.genΩ_ind
  let φ : Frac4 ↥cfg.B₀_in_Ω →ₐ[↥cfg.B₀_in_Ω] Ω :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hgenΩ_ind)
  have hφ_X : ∀ r : Fin 4, φ (algebraMap (MvPoly4 ↥cfg.B₀_in_Ω) (Frac4 ↥cfg.B₀_in_Ω) (MvPolynomial.X r)) =
      genΩ r := by
    intro r
    dsimp only [φ]
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X genΩ r
  · intro W hW
    unfold ZilberPredimNonnegOverQBar
    rw [trdeg_adjoin_algCl_eq, ← trdeg_adjoin_of_isAlgebraic_base cfg.B₀_in_Ω]
    let eD : cfg.D₀_in_Ω ≃ₗ[ℚ] cfg.D₀ :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, cfg.hD₀_le x.1 x.2⟩, x.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hD₀_fin : Module.finrank ℚ cfg.D₀_in_Ω = 5 := by
      rw [eD.finrank_eq, Module.finrank_eq_card_basis bD₀_C, Fintype.card_fin]
    have hD₀_fd : FiniteDimensional ℚ cfg.D₀_in_Ω := by
      have : FiniteDimensional ℚ cfg.D₀ := Module.Finite.of_basis bD₀_C
      exact eD.symm.finiteDimensional
    have hk : Module.finrank ℚ W < 5 := by
      rw [← hD₀_fin]
      exact Submodule.finrank_lt_finrank_of_lt hW
    let k : ℕ := Module.finrank ℚ W
    have : FiniteDimensional ℚ W := Submodule.finiteDimensional_of_le (le_of_lt hW)
    rw [← Module.finrank_eq_rank ℚ W]
    let vB : Module.Basis (Fin k) ℚ W := Module.finBasis ℚ W
    let q : Fin k → Fin 5 → ℚ := fun s j => bD₀_C.repr ⟨(vB s : Ω).1, (le_of_lt hW) (vB s).2⟩ j
    have hq_ind : LinearIndependent ℚ q := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum0 : ∑ s : Fin k, c s • vB s = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        have hrepr0 : bD₀_C.repr ⟨((∑ s : Fin k, c s • vB s : W) : Ω).1,
            (le_of_lt hW) (∑ s : Fin k, c s • vB s).2⟩ = 0 := by
          ext j
          have hlin : (⟨((∑ s : Fin k, c s • vB s : W) : Ω).1,
              (le_of_lt hW) (∑ s : Fin k, c s • vB s).2⟩ : cfg.D₀) =
              ∑ s : Fin k, c s • (⟨(vB s : Ω).1, (le_of_lt hW) (vB s).2⟩ : cfg.D₀) := by
            apply Subtype.ext; simp
          rw [hlin, map_sum]
          simpa [q, Finset.sum_apply, Rat.smul_def] using congrFun hc j
        have hd0 := bD₀_C.repr.injective (hrepr0.trans (map_zero bD₀_C.repr).symm)
        exact congrArg (fun x : cfg.D₀ => (x : ℂ)) hd0
      exact (Fintype.linearIndependent_iff.mp vB.linearIndependent) c hsum0
    let m : ℕ := ∏ s : Fin k, ∏ j : Fin 5, (q s j).den
    have hm_pos : 0 < m :=
      Finset.prod_pos fun s _ => Finset.prod_pos fun j _ => (q s j).pos
    have hex_a : ∀ s j, ∃ z : ℤ, (z : ℚ) = (m : ℚ) * q s j := by
      intro s j
      have hdvd : (q s j).den ∣ m :=
        dvd_trans (Finset.dvd_prod_of_mem (fun j' => (q s j').den) (Finset.mem_univ j))
          (Finset.dvd_prod_of_mem (fun s' => ∏ j' : Fin 5, (q s' j').den) (Finset.mem_univ s))
      rcases hdvd with ⟨c, hc⟩
      refine ⟨(c : ℤ) * (q s j).num, ?_⟩
      rw [hc]
      have hqj := Rat.mul_den_eq_num (q s j)
      push_cast
      linear_combination (c : ℚ) * hqj.symm
    choose a ha using hex_a
    have hI_B₀ : Complex.I ∈ cfg.B₀ := by
      rw [cfg.hB₀_eq, mem_algCl_iff]
      refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
      · intro h0; have := congrArg (fun p : Polynomial ↥(⊥ : IntermediateField ℚ ℂ) => p.eval 0) h0
        simp at this
      · simp
    let i_B : ↥cfg.B₀_in_Ω := ⟨⟨Complex.I, cfg.hB₀_le hI_B₀⟩, hI_B₀⟩
    have hi_sq : i_B ^ 2 = -1 := by
      apply Subtype.ext; apply Subtype.ext
      change Complex.I ^ 2 = -1
      exact Complex.I_sq
    let X : Fin 4 → Frac4 ↥cfg.B₀_in_Ω := fun r =>
      algebraMap (MvPoly4 ↥cfg.B₀_in_Ω) (Frac4 ↥cfg.B₀_in_Ω) (MvPolynomial.X r)
    let iF : Frac4 ↥cfg.B₀_in_Ω := algebraMap ↥cfg.B₀_in_Ω (Frac4 ↥cfg.B₀_in_Ω) i_B
    let F_fn : Fin k → Frac4 ↥cfg.B₀_in_Ω := fun s =>
      (a s 0 : Frac4 ↥cfg.B₀_in_Ω) * iF * X 1 + (a s 1 : Frac4 ↥cfg.B₀_in_Ω) * X 0 +
      (a s 2 : Frac4 ↥cfg.B₀_in_Ω) * X 1 * X 0 + (a s 3 : Frac4 ↥cfg.B₀_in_Ω) * X 2 * X 0 +
      (a s 4 : Frac4 ↥cfg.B₀_in_Ω) * X 3 * X 0
    let G_fn : Fin k → Frac4 ↥cfg.B₀_in_Ω := fun s =>
      (-1 : Frac4 ↥cfg.B₀_in_Ω) ^ (a s 0) * (X 1) ^ (a s 1) * (X 2) ^ (a s 2) *
      (X 3) ^ (a s 3) * (N : Frac4 ↥cfg.B₀_in_Ω) ^ (a s 4)
    let L_W : IntermediateField ↥cfg.B₀_in_Ω Ω :=
      IntermediateField.adjoin ↥cfg.B₀_in_Ω (expGraphSet cfg.E₀_in_Ω W (le_of_lt hW))
    refine five_point_trdeg_of_lift φ hi_sq N hN hk q hq_ind m hm_pos a ha L_W ?_ ?_
    · intro s
      have hEq : φ (F_fn s) = (m : Ω) * (vB s : Ω) := by
        apply Subtype.ext
        have hv_sum : ((vB s : Ω) : ℂ) = ∑ j : Fin 5, (q s j : ℂ) * cfg.y_C j := by
          have h1 := congrArg (fun x : cfg.D₀ => (x : ℂ))
            (bD₀_C.sum_repr ⟨(vB s : Ω).1, (le_of_lt hW) (vB s).2⟩).symm
          rw [Submodule.coe_sum] at h1
          rw [h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          change q s j • (bD₀_C j : ℂ) = (q s j : ℂ) * cfg.y_C j
          rw [Rat.smul_def, hbD₀_C_apply j]
        have hφ_F : (φ (F_fn s) : ℂ) =
            (a s 0 : ℂ) * Complex.I * cfg.gen 1 + (a s 1 : ℂ) * cfg.gen 0 +
            (a s 2 : ℂ) * cfg.gen 1 * cfg.gen 0 + (a s 3 : ℂ) * cfg.gen 2 * cfg.gen 0 +
            (a s 4 : ℂ) * cfg.gen 3 * cfg.gen 0 := by
          simp only [F_fn, X, iF, map_add, map_mul, map_intCast, hφ_X, AlgHom.commutes]
          rw [show ∀ z : Ω, (z : ℂ) = cfg.Ω_sub.val z from fun _ => rfl]
          simp only [map_add, map_mul, map_intCast]
          rfl
        change (φ (F_fn s) : ℂ) = (m : ℂ) * ((vB s : Ω) : ℂ)
        rw [hφ_F, hv_sum, Fin.sum_univ_five]
        have haC : ∀ j : Fin 5, (a s j : ℂ) = (m : ℂ) * (q s j : ℂ) := by
          intro j; exact_mod_cast ha s j
        have hy_vals : cfg.y_C 0 = Complex.I * cfg.gen 1 ∧ cfg.y_C 1 = cfg.gen 0 ∧
            cfg.y_C 2 = cfg.gen 1 * cfg.gen 0 ∧ cfg.y_C 3 = cfg.gen 2 * cfg.gen 0 ∧
            cfg.y_C 4 = cfg.gen 3 * cfg.gen 0 := by
          rw [cfg.hy_eq]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases hy_vals with ⟨hy0, hy1, hy2, hy3, hy4⟩
        rw [hy0, hy1, hy2, hy3, hy4, haC 0, haC 1, haC 2, haC 3, haC 4]
        ring
      change φ (F_fn s) ∈ L_W
      rw [hEq]
      exact L_W.mul_mem (L_W.natCast_mem m)
        (IntermediateField.subset_adjoin ↥cfg.B₀_in_Ω _ (Or.inl (vB s).2))
    · intro s
      have hEq : φ (G_fn s) =
          ((cfg.E₀_in_Ω ⟨(vB s : Ω), (le_of_lt hW) (vB s).2⟩ : Ωˣ) : Ω) ^ m := by
        apply Subtype.ext
        have hE_eq : (((cfg.E₀_in_Ω ⟨(vB s : Ω), (le_of_lt hW) (vB s).2⟩ : Ωˣ) : Ω) : ℂ) ^ m =
            (-1 : ℂ) ^ (a s 0) * cfg.gen 1 ^ (a s 1) * cfg.gen 2 ^ (a s 2) *
            cfg.gen 3 ^ (a s 3) * (N : ℂ) ^ (a s 4) := by
          have hv_sum : (⟨(vB s : Ω).1, (le_of_lt hW) (vB s).2⟩ : cfg.D₀) =
              ∑ j : Fin 5, q s j • bD₀_C j := (bD₀_C.sum_repr _).symm
          have hE_zsmul : ∀ (u : cfg.D₀) (z : ℤ), cfg.E₀ (z • u) = cfg.E₀ u ^ z := by
            intro u z
            have hnat : ∀ n : ℕ, cfg.E₀ (n • u) = cfg.E₀ u ^ n := by
              intro n; induction n with
              | zero => simp [cfg.hE₀_zero]
              | succ n ih => rw [succ_nsmul, cfg.hE₀_add, ih, pow_succ]
            have hneg : ∀ v : cfg.D₀, cfg.E₀ (-v) = (cfg.E₀ v)⁻¹ := by
              intro v
              apply eq_inv_of_mul_eq_one_left
              rw [← cfg.hE₀_add, neg_add_cancel, cfg.hE₀_zero]
            cases z with
            | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
            | negSucc n =>
              rw [negSucc_zsmul, hneg, hnat (n + 1), zpow_negSucc]
          have hE_nsmul : ∀ (u : cfg.D₀) (n : ℕ), cfg.E₀ (n • u) = cfg.E₀ u ^ n := by
            intro u n; simpa using hE_zsmul u (n : ℤ)
          have hmd : m • (⟨(vB s : Ω).1, (le_of_lt hW) (vB s).2⟩ : cfg.D₀) =
              ∑ j : Fin 5, a s j • bD₀_C j := by
            rw [hv_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Int.cast_smul_eq_zsmul ℚ (a s j), ha s j, ← Nat.cast_smul_eq_nsmul ℚ m,
              smul_smul]
          have hE_sum : ∀ S : Finset (Fin 5), ∀ f : Fin 5 → cfg.D₀,
              cfg.E₀ (∑ j ∈ S, f j) = ∏ j ∈ S, cfg.E₀ (f j) := by
            intro S f
            induction S using Finset.induction with
            | empty => simp [cfg.hE₀_zero]
            | insert j S hj ih =>
              rw [Finset.sum_insert hj, cfg.hE₀_add, Finset.prod_insert hj, ih]
          have hunit_eq : cfg.E₀ ⟨(vB s : Ω).1, (le_of_lt hW) (vB s).2⟩ ^ m =
              ∏ j : Fin 5, cfg.E₀ (bD₀_C j) ^ (a s j) := by
            rw [← hE_nsmul, hmd, hE_sum]
            exact Finset.prod_congr rfl fun j _ => hE_zsmul (bD₀_C j) (a s j)
          have hC_eq := congrArg (fun u : ℂˣ => (u : ℂ)) hunit_eq
          have hb_val : ∀ j : Fin 5, ((cfg.E₀ (bD₀_C j) : ℂˣ) : ℂ) =
              match j with
              | ⟨0, _⟩ => -1
              | ⟨1, _⟩ => cfg.gen 1
              | ⟨2, _⟩ => cfg.gen 2
              | ⟨3, _⟩ => cfg.gen 3
              | ⟨4, _⟩ => (N : ℂ) := by
            intro j
            have hEqj : bD₀_C j = ⟨cfg.y_C j, by rw [cfg.hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩⟩ := by
              apply Subtype.ext; exact hbD₀_C_apply j
            rw [hEqj]
            exact cfg.hE₀_y j
          simpa [FivePointConfig.E₀_in_Ω, Fin.prod_univ_five, hb_val, mul_assoc] using hC_eq
        have hφ_G : (φ (G_fn s) : ℂ) =
            (-1 : ℂ) ^ (a s 0) * cfg.gen 1 ^ (a s 1) * cfg.gen 2 ^ (a s 2) *
            cfg.gen 3 ^ (a s 3) * (N : ℂ) ^ (a s 4) := by
          simp only [G_fn, X, map_mul, map_zpow₀, map_neg, map_one, map_intCast, hφ_X]
          rw [show ∀ z : Ω, (z : ℂ) = cfg.Ω_sub.val z from fun _ => rfl]
          simp only [map_mul, map_zpow₀, map_neg, map_one, map_intCast]
          rfl
        change (φ (G_fn s) : ℂ) = _
        rw [hφ_G, ← hE_eq]
        exact (map_pow cfg.Ω_sub.val
          ((cfg.E₀_in_Ω ⟨(vB s : Ω), (le_of_lt hW) (vB s).2⟩ : Ωˣ) : Ω) m).symm
      change φ (G_fn s) ∈ L_W
      rw [hEq]
      exact L_W.pow_mem (IntermediateField.subset_adjoin ↥cfg.B₀_in_Ω _ (Or.inr ⟨vB s, rfl⟩)) m

/-- Combined Theorem 1(a) & 1(b) on `FivePointConfig N`. -/
theorem fivePointConfig_predim {N : ℤ} (hN : 2 ≤ N) (cfg : FivePointConfig N) :
    Algebra.trdeg ↥(algebraicClosure ℚ ↥cfg.Ω_sub)
      (IntermediateField.adjoin (E := ↥cfg.Ω_sub) ↥(algebraicClosure ℚ ↥cfg.Ω_sub)
        (expGraphSet cfg.E₀_in_Ω cfg.D₀_in_Ω le_rfl)) = 4 ∧
    ∀ W : Submodule ℚ ↥cfg.Ω_sub, ∀ hW : W < cfg.D₀_in_Ω,
      ZilberPredimNonnegOverQBar cfg.E₀_in_Ω W (le_of_lt hW) :=
  ⟨fivePointConfig_trdeg_eq_four cfg, fivePointConfig_predim_proper hN cfg⟩

/-- **Theorem `S1` (Finite 5-Point Tower Configuration for every integer `N ≥ 2`):**
Constructs a countable algebraically closed characteristic-0 field `Ω` with `ℚ`-subspace `D₀`
and partial exponential `E₀ : D₀ → Ωˣ` realizing `^4 π_Ω = N` with standard cyclic full kernel,
`trdeg_{ℚ̄}(D₀ ∪ E₀(D₀)) = 4`, and Zilber predimension `δ_{ℚ̄}(W) ≥ 0` on every proper subspace
`W < D₀`. -/
theorem S1_five_point_tower_config (N : ℤ) (hN : 2 ≤ N) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (_ : Countable Ω)
      (D₀ : Submodule ℚ Ω) (E₀ : D₀ → Ωˣ)
      (i_Ω π_Ω ℓ w₂ w₃ : Ω) (y : Fin 5 → D₀),
      E₀ 0 = 1 ∧
      (∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b) ∧
      (y 0 : Ω) = i_Ω * π_Ω ∧ (y 1 : Ω) = ℓ ∧ (y 2 : Ω) = π_Ω * ℓ ∧
      (y 3 : Ω) = w₂ * ℓ ∧ (y 4 : Ω) = w₃ * ℓ ∧
      ((E₀ (y 0) : Ωˣ) : Ω) = -1 ∧ ((E₀ (y 1) : Ωˣ) : Ω) = π_Ω ∧
      ((E₀ (y 2) : Ωˣ) : Ω) = w₂ ∧ ((E₀ (y 3) : Ωˣ) : Ω) = w₃ ∧
      ((E₀ (y 4) : Ωˣ) : Ω) = (N : Ω) ∧
      i_Ω ^ 2 = -1 ∧
      Transcendental ℚ π_Ω ∧
      LinearIndependent ℚ y ∧
      D₀ = Submodule.span ℚ (Set.range fun j : Fin 5 => (y j : Ω)) ∧
      (∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : Ω) = (k : Ω) * (2 * i_Ω * π_Ω)) ∧
      (∀ ζ : Ωˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ) ∧
      Algebra.trdeg ↥(algebraicClosure ℚ Ω)
        (IntermediateField.adjoin (E := Ω) ↥(algebraicClosure ℚ Ω)
          (expGraphSet E₀ D₀ le_rfl)) = 4 ∧
      (∀ W : Submodule ℚ Ω, ∀ hW : W < D₀,
        ZilberPredimNonnegOverQBar E₀ W (le_of_lt hW)) := by
  let cfg := buildFivePointConfig N hN
  let Ω := ↥cfg.Ω_sub
  have : IsAlgClosed Ω := isAlgClosed_of_relAlgClosed cfg.Ω_sub cfg.hΩ_algCl
  have : Countable Ω := cfg.hΩ_count
  have hI_mem : Complex.I ∈ cfg.Ω_sub := by
    apply cfg.hΩ_algCl
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0; have := congrArg (fun p : Polynomial Ω => p.eval 0) h0; simp at this
    · simp
  let i_Ω : Ω := ⟨Complex.I, hI_mem⟩
  let ℓ : Ω := ⟨cfg.gen 0, cfg.hgen_mem 0⟩
  let π_Ω : Ω := ⟨cfg.gen 1, cfg.hgen_mem 1⟩
  let w₂ : Ω := ⟨cfg.gen 2, cfg.hgen_mem 2⟩
  let w₃ : Ω := ⟨cfg.gen 3, cfg.hgen_mem 3⟩
  have hy_mem : ∀ j : Fin 5, cfg.y_C j ∈ cfg.D₀ := fun j => by
    rw [cfg.hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩
  let y : Fin 5 → cfg.D₀_in_Ω := fun j =>
    ⟨⟨cfg.y_C j, cfg.hD₀_le _ (hy_mem j)⟩, hy_mem j⟩
  obtain ⟨htr4, hpredim⟩ := fivePointConfig_predim hN cfg
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance,
    cfg.D₀_in_Ω, cfg.E₀_in_Ω, i_Ω, π_Ω, ℓ, w₂, w₃, y,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htr4, hpredim⟩
  · apply Units.ext; apply Subtype.ext
    exact congrArg (fun u : ℂˣ => (u : ℂ)) cfg.hE₀_zero
  · intro a b; apply Units.ext; apply Subtype.ext
    exact congrArg (fun u : ℂˣ => (u : ℂ)) (cfg.hE₀_add ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)
  · apply Subtype.ext; change cfg.y_C 0 = Complex.I * cfg.gen 1; simp [cfg.hy_eq]
  · apply Subtype.ext; change cfg.y_C 1 = cfg.gen 0; simp [cfg.hy_eq]
  · apply Subtype.ext; change cfg.y_C 2 = cfg.gen 1 * cfg.gen 0; simp [cfg.hy_eq]
  · apply Subtype.ext; change cfg.y_C 3 = cfg.gen 2 * cfg.gen 0; simp [cfg.hy_eq]
  · apply Subtype.ext; change cfg.y_C 4 = cfg.gen 3 * cfg.gen 0; simp [cfg.hy_eq]
  · apply Subtype.ext; change ((cfg.E₀ ⟨cfg.y_C 0, hy_mem 0⟩ : ℂˣ) : ℂ) = -1; exact cfg.hE₀_y 0
  · apply Subtype.ext; change ((cfg.E₀ ⟨cfg.y_C 1, hy_mem 1⟩ : ℂˣ) : ℂ) = cfg.gen 1; exact cfg.hE₀_y 1
  · apply Subtype.ext; change ((cfg.E₀ ⟨cfg.y_C 2, hy_mem 2⟩ : ℂˣ) : ℂ) = cfg.gen 2; exact cfg.hE₀_y 2
  · apply Subtype.ext; change ((cfg.E₀ ⟨cfg.y_C 3, hy_mem 3⟩ : ℂˣ) : ℂ) = cfg.gen 3; exact cfg.hE₀_y 3
  · apply Subtype.ext; change ((cfg.E₀ ⟨cfg.y_C 4, hy_mem 4⟩ : ℂˣ) : ℂ) = (N : ℂ); exact cfg.hE₀_y 4
  · apply Subtype.ext; change Complex.I ^ 2 = -1; exact Complex.I_sq
  · intro halg
    apply (cfg.hgen_ind.transcendental 1)
    rcases halg with ⟨p, hp, hpeval⟩
    refine ⟨p.map (algebraMap ℚ ↥cfg.B₀), Polynomial.map_ne_zero hp, ?_⟩
    have hcomp : Polynomial.aeval (cfg.gen 1) (p.map (algebraMap ℚ ↥cfg.B₀)) =
        ((Polynomial.aeval π_Ω p : Ω) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ p (algebraMap ℚ Ω) cfg.Ω_sub.val.toRingHom π_Ω).symm
    rw [hcomp, hpeval]; rfl
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    apply (Fintype.linearIndependent_iff.mp cfg.hy_ind) c
    have h1 := congrArg (fun d : cfg.D₀_in_Ω => (d.1 : ℂ)) hc
    simpa [y, Finset.sum_apply] using h1
  · ext ⟨x, hxΩ⟩
    change x ∈ cfg.D₀ ↔ ⟨x, hxΩ⟩ ∈ Submodule.span ℚ (Set.range fun j : Fin 5 => (y j : Ω))
    rw [cfg.hD₀_eq]
    constructor
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
      rcases hx with ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      have hsum : ((∑ j : Fin 5, c j • (y j : Ω) : Ω) : ℂ) = ∑ j : Fin 5, c j • cfg.y_C j := by
        change cfg.Ω_sub.val (∑ j : Fin 5, c j • (y j : Ω)) = _
        rw [map_sum]
        rfl
      exact hsum.trans hc
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
      rcases hx with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have h1 := congrArg (fun z : Ω => (z : ℂ)) hc
      have hsum : ((∑ j : Fin 5, c j • (y j : Ω) : Ω) : ℂ) = ∑ j : Fin 5, c j • cfg.y_C j := by
        change cfg.Ω_sub.val (∑ j : Fin 5, c j • (y j : Ω)) = _
        rw [map_sum]
        rfl
      exact hsum.symm.trans h1
  · intro d
    constructor
    · intro h1
      have hC : cfg.E₀ ⟨d.1.1, d.2⟩ = 1 :=
        Units.ext (by simpa [FivePointConfig.E₀_in_Ω] using congrArg (fun u : Ωˣ => (u.1 : ℂ)) h1)
      rcases (cfg.hE₀_ker ⟨d.1.1, d.2⟩).mp hC with ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      change (d.1 : ℂ) = cfg.Ω_sub.val ((k : Ω) * (2 * i_Ω * π_Ω))
      simp only [map_mul, map_intCast, map_ofNat, i_Ω, π_Ω]
      exact hk
    · rintro ⟨k, hk⟩
      have hkC : (d.1 : ℂ) = (k : ℂ) * (2 * Complex.I * cfg.gen 1) := by
        have h1 : (d.1 : ℂ) = cfg.Ω_sub.val ((k : Ω) * (2 * i_Ω * π_Ω)) :=
          congrArg (fun z : Ω => (z : ℂ)) hk
        simp only [map_mul, map_intCast, map_ofNat, i_Ω, π_Ω] at h1
        exact h1
      have hC : cfg.E₀ ⟨d.1.1, d.2⟩ = 1 := (cfg.hE₀_ker ⟨d.1.1, d.2⟩).mpr ⟨k, hkC⟩
      apply Units.ext; apply Subtype.ext
      exact congrArg (fun u : ℂˣ => (u : ℂ)) hC
  · intro ζ hζ
    let ζC : ℂˣ := Units.map cfg.Ω_sub.val.toRingHom.toMonoidHom ζ
    have hζC : IsOfFinOrder ζC := by
      rw [isOfFinOrder_iff_pow_eq_one] at hζ ⊢
      rcases hζ with ⟨n, hn, hpow⟩
      exact ⟨n, hn, by simp [ζC, ← map_pow, hpow]⟩
    rcases cfg.hE₀_roots ζC hζC with ⟨dC, hdC⟩
    refine ⟨⟨⟨dC.1, cfg.hD₀_le dC.1 dC.2⟩, dC.2⟩, ?_⟩
    apply Units.ext; apply Subtype.ext
    simpa [FivePointConfig.E₀_in_Ω, ζC] using congrArg Units.val hdC

/-! ## Section 5: `PartialExpSubfield`, Free One-Step Extensions (`S2`), & Chain Relative Predimension (`S3`) -/

/-- A countable relatively algebraically closed partial exponential subfield of `ℂ`
whose exponential image contains all roots of unity. -/
structure PartialExpSubfield where
  F : IntermediateField ℚ ℂ
  hF_count : Countable ↥F
  hF_algCl : ∀ z : ℂ, IsAlgebraic ↥F z → z ∈ F
  D : Submodule ℚ ℂ
  hD_le : ∀ x ∈ D, x ∈ F
  E : D → ℂˣ
  hE_zero : E 0 = 1
  hE_add : ∀ a b : D, E (a + b) = E a * E b
  hE_mem : ∀ a : D, ((E a : ℂˣ) : ℂ) ∈ F
  hE_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D, E d = ζ

/-- Package a `FivePointConfig N` as a `PartialExpSubfield` to seed the free ELA-closure chain. -/
noncomputable def FivePointConfig.toPartialExpSubfield {N : ℤ} (cfg : FivePointConfig N) :
    PartialExpSubfield where
  F := cfg.Ω_sub
  hF_count := cfg.hΩ_count
  hF_algCl := cfg.hΩ_algCl
  D := cfg.D₀
  hD_le := cfg.hD₀_le
  E := cfg.E₀
  hE_zero := cfg.hE₀_zero
  hE_add := cfg.hE₀_add
  hE_mem := cfg.hE₀_mem
  hE_roots := cfg.hE₀_roots

/-- Extension relation `P ≤ P'` between partial exponential subfields of `ℂ`. -/
structure PartialExpSubfield.Extends (P P' : PartialExpSubfield) : Prop where
  hF : P.F ≤ P'.F
  hD : P.D ≤ P'.D
  hE : ∀ (x : ℂ) (hx : x ∈ P.D), P'.E ⟨x, hD hx⟩ = P.E ⟨x, hx⟩

theorem PartialExpSubfield.Extends.refl (P : PartialExpSubfield) : P.Extends P :=
  ⟨le_rfl, le_rfl, fun _ _ => rfl⟩

theorem PartialExpSubfield.Extends.trans {P₁ P₂ P₃ : PartialExpSubfield}
    (h₁₂ : P₁.Extends P₂) (h₂₃ : P₂.Extends P₃) : P₁.Extends P₃ :=
  ⟨h₁₂.hF.trans h₂₃.hF, h₁₂.hD.trans h₂₃.hD,
    fun x hx => (h₂₃.hE x (h₁₂.hD hx)).trans (h₁₂.hE x hx)⟩

/-- Kernel preservation for an extension `P' / P`: no new elements of `P'.D \ P.D` map to `1`. -/
def PartialExpSubfield.PreservesKer (P P' : PartialExpSubfield)
    (_h : P.Extends P') : Prop :=
  ∀ (x : ℂ) (hx : x ∈ P'.D), P'.E ⟨x, hx⟩ = 1 → x ∈ P.D

theorem PartialExpSubfield.PreservesKer.refl (P : PartialExpSubfield) :
    P.PreservesKer P (PartialExpSubfield.Extends.refl P) :=
  fun _ hx _ => hx

theorem PartialExpSubfield.PreservesKer.trans {P₁ P₂ P₃ : PartialExpSubfield}
    {h₁₂ : P₁.Extends P₂} {h₂₃ : P₂.Extends P₃}
    (hk₁₂ : P₁.PreservesKer P₂ h₁₂) (hk₂₃ : P₂.PreservesKer P₃ h₂₃) :
    P₁.PreservesKer P₃ (h₁₂.trans h₂₃) := by
  intro x hx h1
  have hx₂ : x ∈ P₂.D := hk₂₃ x hx h1
  have h1₂ : P₂.E ⟨x, hx₂⟩ = 1 := (h₂₃.hE x hx₂).symm.trans h1
  exact hk₁₂ x hx₂ h1₂

/-- Integer-scalar law `P.E (z • d) = (P.E d) ^ z` for any partial exponential subfield `P`. -/
theorem PartialExpSubfield.map_zsmul (P : PartialExpSubfield) (d : P.D) (z : ℤ) :
    P.E (z • d) = P.E d ^ z := by
  have hnat : ∀ n : ℕ, P.E (n • d) = P.E d ^ n := by
    intro n
    induction n with
    | zero => simp [P.hE_zero]
    | succ m ih => rw [succ_nsmul, P.hE_add, ih, pow_succ]
  have hneg : ∀ u : P.D, P.E (-u) = (P.E u)⁻¹ := by
    intro u
    apply eq_inv_of_mul_eq_one_left
    rw [← P.hE_add, neg_add_cancel, P.hE_zero]
  cases z with
  | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
  | negSucc n => rw [negSucc_zsmul, hneg, hnat (n + 1), zpow_negSucc]

theorem PartialExpSubfield.map_nsmul (P : PartialExpSubfield) (d : P.D) (n : ℕ) :
    P.E (n • d) = P.E d ^ n := by
  simpa using P.map_zsmul d (n : ℤ)

/-! ### Direct-Sum Decomposition `D ⊔ span ℚ {z}` for `z ∉ D` -/

private theorem exists_unique_sup_span_singleton {D : Submodule ℚ ℂ} {z : ℂ} (hz : z ∉ D)
    (x : ↥(D ⊔ Submodule.span ℚ {z})) :
    ∃! pair : D × ℚ, (pair.1 : ℂ) + pair.2 • z = (x : ℂ) := by
  rcases Submodule.mem_sup.mp x.2 with ⟨d, hd, y, hy, hxy⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨q, rfl⟩
  refine ⟨(⟨d, hd⟩, q), hxy, ?_⟩
  rintro ⟨⟨d', hd'⟩, q'⟩ hEq
  have hsub : (q' - q) • z = d - d' := by
    rw [sub_smul]
    linear_combination hEq - hxy
  have hq_eq : q' = q := by
    by_contra hne
    have hqnz : q' - q ≠ 0 := sub_ne_zero.mpr hne
    have hz_mem : z ∈ D := by
      have h1 : (q' - q)⁻¹ • ((q' - q) • z) ∈ D := by
        rw [hsub]
        exact D.smul_mem _ (D.sub_mem hd hd')
      rwa [inv_smul_smul₀ hqnz] at h1
    exact hz hz_mem
  subst hq_eq
  have hd_eq : d' = d := by linear_combination hEq - hxy
  exact Prod.ext (Subtype.ext hd_eq) rfl

private noncomputable def splitSup {D : Submodule ℚ ℂ} {z : ℂ} (hz : z ∉ D)
    (x : ↥(D ⊔ Submodule.span ℚ {z})) : D × ℚ :=
  Classical.choose (exists_unique_sup_span_singleton hz x)

private theorem splitSup_spec {D : Submodule ℚ ℂ} {z : ℂ} (hz : z ∉ D)
    (x : ↥(D ⊔ Submodule.span ℚ {z})) :
    ((splitSup hz x).1 : ℂ) + (splitSup hz x).2 • z = (x : ℂ) :=
  (Classical.choose_spec (exists_unique_sup_span_singleton hz x)).1

private theorem splitSup_unique {D : Submodule ℚ ℂ} {z : ℂ} (hz : z ∉ D)
    (x : ↥(D ⊔ Submodule.span ℚ {z})) (d : D) (q : ℚ) (h : (d : ℂ) + q • z = (x : ℂ)) :
    splitSup hz x = (d, q) :=
  ((Classical.choose_spec (exists_unique_sup_span_singleton hz x)).2 (d, q) h).symm

private theorem splitSup_zero {D : Submodule ℚ ℂ} {z : ℂ} (hz : z ∉ D) :
    splitSup hz 0 = (0, 0) :=
  splitSup_unique hz 0 0 0 (by simp)

private theorem splitSup_add {D : Submodule ℚ ℂ} {z : ℂ} (hz : z ∉ D)
    (x y : ↥(D ⊔ Submodule.span ℚ {z})) :
    splitSup hz (x + y) = ((splitSup hz x).1 + (splitSup hz y).1,
      (splitSup hz x).2 + (splitSup hz y).2) := by
  apply splitSup_unique hz (x + y)
  have hx := splitSup_spec hz x
  have hy := splitSup_spec hz y
  simp only [Submodule.coe_add, add_smul]
  linear_combination hx + hy

private theorem splitSup_of_mem {D : Submodule ℚ ℂ} {z : ℂ} (hz : z ∉ D)
    (d : D) : splitSup hz ⟨d.1, Submodule.mem_sup_left d.2⟩ = (d, 0) :=
  splitSup_unique hz ⟨d.1, Submodule.mem_sup_left d.2⟩ d 0 (by simp)

private theorem splitSup_self {D : Submodule ℚ ℂ} {z : ℂ} (hz : z ∉ D) :
    splitSup hz ⟨z, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩ = (0, 1) :=
  splitSup_unique hz _ 0 1 (by simp)

/-! ### One-Step Free Exponential `(e)` and Free Logarithm `(l)` Extensions (`S2`) -/

/-- One-step free exponential extension `stepE` adjoining a transcendental value `E'(a) = t` for
`a ∈ P.F \ P.D`. -/
noncomputable def stepE (P : PartialExpSubfield) (a : ℂ) (haF : a ∈ P.F) (haD : a ∉ P.D) :
    PartialExpSubfield := by
  haveI : Countable ↥P.F := P.hF_count
  let hex := exists_transcendental_over_countable P.F
  let t : ℂ := Classical.choose hex
  have ht : ¬ IsAlgebraic ↥P.F t := Classical.choose_spec hex
  have ht_ne : t ≠ 0 := fun h0 => ht (by rw [h0]; exact isAlgebraic_zero)
  let F' : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ ((P.F : Set ℂ) ∪ {t}))
  have hF_le : P.F ≤ F' := fun x hx =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ (Or.inl hx))
  have ht_mem : t ∈ F' :=
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ (Or.inr rfl))
  have hF'_count : Countable ↥F' := by
    have : Countable ↥(IntermediateField.adjoin ℚ ((P.F : Set ℂ) ∪ {t})) :=
      countable_adjoin_rat ((Set.countable_coe_iff.mp P.hF_count).union (Set.countable_singleton t))
    exact countable_algCl _
  have hF'_algCl : ∀ z : ℂ, IsAlgebraic ↥F' z → z ∈ F' := algCl_relAlgClosed _
  let D' : Submodule ℚ ℂ := P.D ⊔ Submodule.span ℚ {a}
  have hD'_le : ∀ x ∈ D', x ∈ F' := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨d, hd, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨q, rfl⟩
    refine F'.add_mem (hF_le (P.hD_le d hd)) ?_
    rw [Rat.smul_def]
    exact F'.mul_mem (F'.algebraMap_mem q) (hF_le haF)
  let E' : D' → ℂˣ := fun x => P.E (splitSup haD x).1 * qPowUnit t (splitSup haD x).2
  refine
    { F := F'
      hF_count := hF'_count
      hF_algCl := hF'_algCl
      D := D'
      hD_le := hD'_le
      E := E'
      hE_zero := ?_
      hE_add := ?_
      hE_mem := ?_
      hE_roots := ?_ }
  · apply Units.ext
    simp only [E', splitSup_zero, P.hE_zero, Units.val_mul, Units.val_one, qPowUnit,
      Units.val_mk0, qPow_zero, mul_one]
  · intro x y
    apply Units.ext
    change ((P.E (splitSup haD (x + y)).1 : ℂˣ) : ℂ) * qPow t (splitSup haD (x + y)).2 =
      ((P.E (splitSup haD x).1 : ℂˣ) : ℂ) * qPow t (splitSup haD x).2 *
      (((P.E (splitSup haD y).1 : ℂˣ) : ℂ) * qPow t (splitSup haD y).2)
    rw [splitSup_add haD x y, P.hE_add, Units.val_mul, qPow_add]
    ring
  · intro x
    simp only [E', Units.val_mul, qPowUnit, Units.val_mk0]
    exact F'.mul_mem (hF_le (P.hE_mem _)) (qPow_mem_of_relAlgClosed hF'_algCl ht_mem ht_ne _)
  · intro ζ hζ
    rcases P.hE_roots ζ hζ with ⟨d, hd⟩
    refine ⟨⟨d.1, Submodule.mem_sup_left d.2⟩, ?_⟩
    apply Units.ext
    simp only [E', splitSup_of_mem, hd, Units.val_mul, qPowUnit, Units.val_mk0, qPow_zero, mul_one]

/-- Properties of `stepE`: extension, kernel preservation, value `E'(a)` transcendental over `P.F`,
and `D' = P.D ⊔ span ℚ {a}`. -/
theorem stepE_spec (P : PartialExpSubfield) (a : ℂ) (haF : a ∈ P.F) (haD : a ∉ P.D) :
    let P' := stepE P a haF haD
    ∃ (hext : P.Extends P') (haD' : a ∈ P'.D),
      P.PreservesKer P' hext ∧
      P'.D = P.D ⊔ Submodule.span ℚ {a} ∧
      ¬ IsAlgebraic ↥P.F ((P'.E ⟨a, haD'⟩ : ℂˣ) : ℂ) := by
  have : Countable ↥P.F := P.hF_count
  let hex := exists_transcendental_over_countable P.F
  let t : ℂ := Classical.choose hex
  have ht : ¬ IsAlgebraic ↥P.F t := Classical.choose_spec hex
  have ht_ne : t ≠ 0 := fun h0 => ht (by rw [h0]; exact isAlgebraic_zero)
  let P' := stepE P a haF haD
  have hext : P.Extends P' :=
    { hF := fun x hx => le_algCl _ (IntermediateField.subset_adjoin ℚ _ (Or.inl hx))
      hD := le_sup_left
      hE := fun x hx => by
        apply Units.ext
        change ((P.E (splitSup haD ⟨x, Submodule.mem_sup_left hx⟩).1 : ℂˣ) : ℂ) *
            qPow t (splitSup haD ⟨x, Submodule.mem_sup_left hx⟩).2 = ((P.E ⟨x, hx⟩ : ℂˣ) : ℂ)
        rw [splitSup_of_mem haD ⟨x, hx⟩]
        simp [qPow_zero] }
  have haD' : a ∈ P'.D := Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hE_a : ((P'.E ⟨a, haD'⟩ : ℂˣ) : ℂ) = t := by
    change ((P.E (splitSup haD ⟨a, haD'⟩).1 : ℂˣ) : ℂ) *
      qPow t (splitSup haD ⟨a, haD'⟩).2 = t
    rw [splitSup_self haD, P.hE_zero, Units.val_one, one_mul, qPow_one ht_ne]
  have hker : P.PreservesKer P' hext := by
    intro x hx h1
    let sp := splitSup haD ⟨x, hx⟩
    have hsp_eq : (sp.1 : ℂ) + sp.2 • a = x := splitSup_spec haD ⟨x, hx⟩
    have h1C : ((P.E sp.1 : ℂˣ) : ℂ) * qPow t sp.2 = 1 :=
      congrArg (fun u : ℂˣ => (u : ℂ)) h1
    have hq0 : sp.2 = 0 := by
      by_contra hq_ne
      have hnum_ne : sp.2.num ≠ 0 := Rat.num_ne_zero.mpr hq_ne
      have hpow : ((P.E sp.1 : ℂˣ) : ℂ) ^ sp.2.den * t ^ sp.2.num = 1 := by
        have h := congrArg (fun z : ℂ => z ^ sp.2.den) h1C
        rw [mul_pow, qPow_pow_den ht_ne sp.2, one_pow] at h
        exact h
      let c : ↥P.F := ⟨((P.E sp.1 : ℂˣ) : ℂ) ^ sp.2.den, P.F.pow_mem (P.hE_mem sp.1) sp.2.den⟩
      have hc_ne : c ≠ 0 := by
        intro hc0
        have h0 : ((P.E sp.1 : ℂˣ) : ℂ) ^ sp.2.den = 0 := congrArg Subtype.val hc0
        exact pow_ne_zero sp.2.den (P.E sp.1).ne_zero h0
      apply ht
      rcases lt_or_gt_of_ne hnum_ne with hneg | hpos
      · let k : ℕ := (-sp.2.num).toNat
        have hk_pos : 0 < k := by omega
        have htk : t ^ k = (c : ℂ) := by
          have hk_eq : sp.2.num = -(k : ℤ) := by omega
          rw [hk_eq, zpow_neg, zpow_natCast] at hpow
          have htk_ne : t ^ k ≠ 0 := pow_ne_zero k ht_ne
          have h1' : (c : ℂ) * (t ^ k)⁻¹ = 1 := hpow
          calc t ^ k = 1 * t ^ k := (one_mul _).symm
            _ = ((c : ℂ) * (t ^ k)⁻¹) * t ^ k := by rw [h1']
            _ = (c : ℂ) := by rw [mul_assoc, inv_mul_cancel₀ htk_ne, mul_one]
        refine ⟨Polynomial.X ^ k - Polynomial.C c, ?_, ?_⟩
        · intro h0
          have hcoeff := congrArg (fun p : Polynomial ↥P.F => p.coeff k) h0
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte,
            hk_pos.ne', Polynomial.coeff_zero, sub_zero] at hcoeff
          exact one_ne_zero hcoeff
        · simp [htk]
      · let k : ℕ := sp.2.num.toNat
        have hk_pos : 0 < k := by omega
        have htk : (c : ℂ) * t ^ k = 1 := by
          have hk_eq : sp.2.num = (k : ℤ) := by omega
          rw [hk_eq, zpow_natCast] at hpow
          exact hpow
        refine ⟨Polynomial.C c * Polynomial.X ^ k - 1, ?_, ?_⟩
        · intro h0
          have hcoeff := congrArg (fun p : Polynomial ↥P.F => p.coeff k) h0
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_one, ↓reduceIte, hk_pos.ne', mul_one, sub_zero,
            Polynomial.coeff_zero] at hcoeff
          exact hc_ne hcoeff
        · simp [htk]
    rw [hq0, zero_smul, add_zero] at hsp_eq
    rw [← hsp_eq]
    exact sp.1.2
  exact ⟨hext, haD', hker, rfl, hE_a.symm ▸ ht⟩

/-- One-step free logarithm extension `stepL` adjoining a transcendental preimage `s ∉ P.D` with
`E'(s) = b` for `b ∈ P.F \ ({0} ∪ range P.E)`. -/
noncomputable def stepL (P : PartialExpSubfield) (b : ℂ) (hbF : b ∈ P.F) (hb0 : b ≠ 0)
    (_hb_not_range : ∀ d : P.D, ((P.E d : ℂˣ) : ℂ) ≠ b) : PartialExpSubfield := by
  haveI : Countable ↥P.F := P.hF_count
  let hex := exists_transcendental_over_countable P.F
  let s : ℂ := Classical.choose hex
  have hs : ¬ IsAlgebraic ↥P.F s := Classical.choose_spec hex
  have hsD : s ∉ P.D := fun hs_mem =>
    hs (isAlgebraic_algebraMap (R := ↥P.F) (A := ℂ) ⟨s, P.hD_le s hs_mem⟩)
  let F' : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ ((P.F : Set ℂ) ∪ {s}))
  have hF_le : P.F ≤ F' := fun x hx =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ (Or.inl hx))
  have hs_mem : s ∈ F' :=
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ (Or.inr rfl))
  have hF'_count : Countable ↥F' := by
    have : Countable ↥(IntermediateField.adjoin ℚ ((P.F : Set ℂ) ∪ {s})) :=
      countable_adjoin_rat ((Set.countable_coe_iff.mp P.hF_count).union (Set.countable_singleton s))
    exact countable_algCl _
  have hF'_algCl : ∀ z : ℂ, IsAlgebraic ↥F' z → z ∈ F' := algCl_relAlgClosed _
  let D' : Submodule ℚ ℂ := P.D ⊔ Submodule.span ℚ {s}
  have hD'_le : ∀ x ∈ D', x ∈ F' := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨d, hd, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨q, rfl⟩
    refine F'.add_mem (hF_le (P.hD_le d hd)) ?_
    rw [Rat.smul_def]
    exact F'.mul_mem (F'.algebraMap_mem q) hs_mem
  let E' : D' → ℂˣ := fun x => P.E (splitSup hsD x).1 * qPowUnit b (splitSup hsD x).2
  refine
    { F := F'
      hF_count := hF'_count
      hF_algCl := hF'_algCl
      D := D'
      hD_le := hD'_le
      E := E'
      hE_zero := ?_
      hE_add := ?_
      hE_mem := ?_
      hE_roots := ?_ }
  · apply Units.ext
    simp only [E', splitSup_zero, P.hE_zero, Units.val_mul, Units.val_one, qPowUnit,
      Units.val_mk0, qPow_zero, mul_one]
  · intro x y
    apply Units.ext
    change ((P.E (splitSup hsD (x + y)).1 : ℂˣ) : ℂ) * qPow b (splitSup hsD (x + y)).2 =
      ((P.E (splitSup hsD x).1 : ℂˣ) : ℂ) * qPow b (splitSup hsD x).2 *
      (((P.E (splitSup hsD y).1 : ℂˣ) : ℂ) * qPow b (splitSup hsD y).2)
    rw [splitSup_add hsD x y, P.hE_add, Units.val_mul, qPow_add]
    ring
  · intro x
    simp only [E', Units.val_mul, qPowUnit, Units.val_mk0]
    exact F'.mul_mem (hF_le (P.hE_mem _)) (qPow_mem_of_relAlgClosed hF'_algCl (hF_le hbF) hb0 _)
  · intro ζ hζ
    rcases P.hE_roots ζ hζ with ⟨d, hd⟩
    refine ⟨⟨d.1, Submodule.mem_sup_left d.2⟩, ?_⟩
    apply Units.ext
    simp only [E', splitSup_of_mem, hd, Units.val_mul, qPowUnit, Units.val_mk0, qPow_zero, mul_one]

/-- Properties of `stepL`: extension, kernel preservation (using `P.hE_roots`), transcendental
preimage `s ∈ P'.D` with `E'(s) = b`, and `D' = P.D ⊔ span ℚ {s}`. -/
theorem stepL_spec (P : PartialExpSubfield) (b : ℂ) (hbF : b ∈ P.F) (hb0 : b ≠ 0)
    (hb_not_range : ∀ d : P.D, ((P.E d : ℂˣ) : ℂ) ≠ b) :
    let P' := stepL P b hbF hb0 hb_not_range
    ∃ (hext : P.Extends P') (s : ℂ) (hsD' : s ∈ P'.D),
      P.PreservesKer P' hext ∧
      P'.D = P.D ⊔ Submodule.span ℚ {s} ∧
      ((P'.E ⟨s, hsD'⟩ : ℂˣ) : ℂ) = b ∧
      ¬ IsAlgebraic ↥P.F s := by
  have : Countable ↥P.F := P.hF_count
  let hex := exists_transcendental_over_countable P.F
  let s : ℂ := Classical.choose hex
  have hs : ¬ IsAlgebraic ↥P.F s := Classical.choose_spec hex
  have hsD : s ∉ P.D := fun hs_mem =>
    hs (isAlgebraic_algebraMap (R := ↥P.F) (A := ℂ) ⟨s, P.hD_le s hs_mem⟩)
  let P' := stepL P b hbF hb0 hb_not_range
  have hext : P.Extends P' :=
    { hF := fun x hx => le_algCl _ (IntermediateField.subset_adjoin ℚ _ (Or.inl hx))
      hD := le_sup_left
      hE := fun x hx => by
        apply Units.ext
        change ((P.E (splitSup hsD ⟨x, Submodule.mem_sup_left hx⟩).1 : ℂˣ) : ℂ) *
            qPow b (splitSup hsD ⟨x, Submodule.mem_sup_left hx⟩).2 = ((P.E ⟨x, hx⟩ : ℂˣ) : ℂ)
        rw [splitSup_of_mem hsD ⟨x, hx⟩]
        simp [qPow_zero] }
  have hsD' : s ∈ P'.D := Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hE_s : ((P'.E ⟨s, hsD'⟩ : ℂˣ) : ℂ) = b := by
    change ((P.E (splitSup hsD ⟨s, hsD'⟩).1 : ℂˣ) : ℂ) *
      qPow b (splitSup hsD ⟨s, hsD'⟩).2 = b
    rw [splitSup_self hsD, P.hE_zero, Units.val_one, one_mul, qPow_one hb0]
  have hker : P.PreservesKer P' hext := by
    intro x hx h1
    let sp := splitSup hsD ⟨x, hx⟩
    have hsp_eq : (sp.1 : ℂ) + sp.2 • s = x := splitSup_spec hsD ⟨x, hx⟩
    have h1C : ((P.E sp.1 : ℂˣ) : ℂ) * qPow b sp.2 = 1 :=
      congrArg (fun u : ℂˣ => (u : ℂ)) h1
    have hq0 : sp.2 = 0 := by
      by_contra hq_ne
      have hnum_ne : sp.2.num ≠ 0 := Rat.num_ne_zero.mpr hq_ne
      let bU : ℂˣ := Units.mk0 b hb0
      have hpowU : P.E sp.1 ^ sp.2.den * bU ^ sp.2.num = 1 := by
        apply Units.ext
        have h := congrArg (fun z : ℂ => z ^ sp.2.den) h1C
        rw [mul_pow, qPow_pow_den hb0 sp.2, one_pow] at h
        simpa [bU] using h
      let u : P.D := (-sp.2⁻¹) • sp.1
      have hnum_u : sp.2.num • u = (-(sp.2.den : ℤ)) • sp.1 := by
        dsimp only [u]
        rw [← Int.cast_smul_eq_zsmul ℚ sp.2.num, ← Int.cast_smul_eq_zsmul ℚ (-(sp.2.den : ℤ)),
          smul_smul]
        congr 1
        have hq_eq : (sp.2.num : ℚ) = sp.2 * (sp.2.den : ℚ) := (Rat.mul_den_eq_num sp.2).symm
        push_cast
        rw [hq_eq]
        field_simp [hq_ne]
      have hEu_pow : P.E u ^ sp.2.num = bU ^ sp.2.num := by
        rw [← P.map_zsmul u sp.2.num, hnum_u, P.map_zsmul sp.1 (-(sp.2.den : ℤ)),
          zpow_neg, zpow_natCast]
        exact mul_left_cancel (a := P.E sp.1 ^ sp.2.den) (by rw [mul_inv_cancel, hpowU])
      let ζ : ℂˣ := bU * (P.E u)⁻¹
      have hζ_zpow : ζ ^ sp.2.num = 1 := by
        dsimp only [ζ]
        rw [mul_zpow, inv_zpow, hEu_pow, mul_inv_cancel]
      have hζ_fin : IsOfFinOrder ζ := by
        rw [isOfFinOrder_iff_pow_eq_one]
        refine ⟨sp.2.num.natAbs, Int.natAbs_pos.mpr hnum_ne, ?_⟩
        rcases lt_or_gt_of_ne hnum_ne with hneg | hpos
        · have hEq : sp.2.num = -(sp.2.num.natAbs : ℤ) := by omega
          rw [hEq, zpow_neg, zpow_natCast, inv_eq_one] at hζ_zpow
          exact hζ_zpow
        · have hEq : sp.2.num = (sp.2.num.natAbs : ℤ) := by omega
          rw [hEq, zpow_natCast] at hζ_zpow
          exact hζ_zpow
      rcases P.hE_roots ζ hζ_fin with ⟨w, hw⟩
      have hEw : ((P.E (u + w) : ℂˣ) : ℂ) = b := by
        have hU : P.E (u + w) = bU := by
          rw [P.hE_add, hw]
          dsimp only [ζ]
          rw [mul_comm bU, ← mul_assoc, mul_inv_cancel, one_mul]
        simpa [bU] using congrArg (fun r : ℂˣ => (r : ℂ)) hU
      exact hb_not_range (u + w) hEw
    rw [hq0, zero_smul, add_zero] at hsp_eq
    rw [← hsp_eq]
    exact sp.1.2
  exact ⟨hext, s, hsD', hker, rfl, hE_s, hs⟩

/-- **Theorem `S2a` (One-Step Free Exponential Extension `(e)`):**
For any countable algebraically closed partial exponential subfield `P` and `a ∈ P.F \ P.D`,
`stepE` produces a kernel-preserving extension `P'` with `a ∈ P'.D`, `E'(a)` transcendental over `P.F`,
and transcendence degree `1` over `P.F`. -/
theorem S2_free_exp_extension (P : PartialExpSubfield) (a : ℂ) (haF : a ∈ P.F) (haD : a ∉ P.D) :
    ∃ (P' : PartialExpSubfield) (hext : P.Extends P') (haD' : a ∈ P'.D),
      P.PreservesKer P' hext ∧
      P'.D = P.D ⊔ Submodule.span ℚ {a} ∧
      ¬ IsAlgebraic ↥P.F ((P'.E ⟨a, haD'⟩ : ℂˣ) : ℂ) :=
  ⟨stepE P a haF haD, stepE_spec P a haF haD⟩

/-- **Theorem `S2b` (One-Step Free Logarithm Extension `(l)`):**
For any countable algebraically closed partial exponential subfield `P` and nonzero `b ∈ P.F \ range P.E`,
`stepL` produces a kernel-preserving extension `P'` with a transcendental preimage `s ∈ P'.D`,
`E'(s) = b`, and `D' = P.D ⊔ span ℚ {s}`. -/
theorem S2_free_log_extension (P : PartialExpSubfield) (b : ℂ) (hbF : b ∈ P.F) (hb0 : b ≠ 0)
    (hb_not_range : ∀ d : P.D, ((P.E d : ℂˣ) : ℂ) ≠ b) :
    ∃ (P' : PartialExpSubfield) (hext : P.Extends P') (s : ℂ) (hsD' : s ∈ P'.D),
      P.PreservesKer P' hext ∧
      P'.D = P.D ⊔ Submodule.span ℚ {s} ∧
      ((P'.E ⟨s, hsD'⟩ : ℂˣ) : ℂ) = b ∧
      ¬ IsAlgebraic ↥P.F s :=
  ⟨stepL P b hbF hb0 hb_not_range, stepL_spec P b hbF hb0 hb_not_range⟩

/-! ### Relative Predimension Along Free Chains (`S3`, Lemma 3.2) -/

/-- Graph set `V ∪ E(V)` in `ℂ` for a `ℚ`-subspace `V ≤ P.D`. -/
noncomputable def expGraphSetC (P : PartialExpSubfield) (V : Submodule ℚ ℂ) (hVD : V ≤ P.D) : Set ℂ :=
  (V : Set ℂ) ∪ Set.range (fun x : V => ((P.E ⟨x.1, hVD x.2⟩ : ℂˣ) : ℂ))

/-- A single step `P → P'` in a free extension chain: either trivial (`P' = P`) or a rank-1 free
extension adjoining a generator `z` such that `z` or `E'(z)` is transcendental over `P.F`. -/
structure IsFreeStep (P P' : PartialExpSubfield) : Prop where
  ext : P.Extends P'
  ker : P.PreservesKer P' ext
  step_eq_or_free :
    P' = P ∨
    ∃ (z : ℂ) (hz : z ∈ P'.D),
      P'.D = P.D ⊔ Submodule.span ℚ {z} ∧
      (¬ IsAlgebraic ↥P.F z ∨ ¬ IsAlgebraic ↥P.F ((P'.E ⟨z, hz⟩ : ℂˣ) : ℂ))

theorem IsFreeStep.refl (P : PartialExpSubfield) : IsFreeStep P P :=
  ⟨PartialExpSubfield.Extends.refl P, PartialExpSubfield.PreservesKer.refl P, Or.inl rfl⟩

/-- Transcendence-degree monotonicity when adjoining a single element `t ∈ L` transcendental over
a sub-intermediate-field `L₁ ≤ L` over a common base `F₀ : IntermediateField ℚ ℂ`. -/
private theorem trdeg_add_one_le_of_not_isAlgebraic {F₀ : IntermediateField ℚ ℂ}
    {L₁ L : IntermediateField ↥F₀ ℂ} (hL₁L : L₁ ≤ L) {t : ℂ} (htL : t ∈ L)
    (ht_not_alg : ¬ IsAlgebraic ↥L₁ t) :
    Algebra.trdeg ↥F₀ ↥L₁ + 1 ≤ Algebra.trdeg ↥F₀ ↥L := by
  let L₁_in_L : IntermediateField ↥F₀ ↥L :=
    { carrier := { x : ↥L | (x : ℂ) ∈ L₁ }
      mul_mem' := fun ha hb => L₁.mul_mem ha hb
      one_mem' := L₁.one_mem
      add_mem' := fun ha hb => L₁.add_mem ha hb
      zero_mem' := L₁.zero_mem
      inv_mem' := fun _ ha => L₁.inv_mem ha
      algebraMap_mem' := fun r => L₁.algebraMap_mem r }
  let e : ↥L₁ ≃ₐ[↥F₀] ↥L₁_in_L :=
    { toFun := fun x => ⟨⟨x.1, hL₁L x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have htr_e : Algebra.trdeg ↥F₀ ↥L₁ = Algebra.trdeg ↥F₀ ↥L₁_in_L :=
    le_antisymm (trdeg_le_of_injective e.toAlgHom e.injective)
      (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
  have ht_trans : Transcendental ↥L₁_in_L (⟨t, htL⟩ : ↥L) := by
    intro halg
    apply ht_not_alg
    rcases halg with ⟨p, hp_ne, hp_eval⟩
    refine ⟨p.map e.symm.toRingHom, Polynomial.map_ne_zero hp_ne, ?_⟩
    have hcomp : Polynomial.aeval t (p.map e.symm.toRingHom) =
        ((Polynomial.aeval (⟨t, htL⟩ : ↥L) p : ↥L) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ p (algebraMap ↥L₁_in_L ↥L) L.val.toRingHom ⟨t, htL⟩).symm
    rw [hcomp, hp_eval]; rfl
  have hind : AlgebraicIndependent ↥L₁_in_L (fun _ : Unit => (⟨t, htL⟩ : ↥L)) :=
    (algebraicIndependent_singleton_iff ()).mpr ht_trans
  have hone_le : (1 : Cardinal) ≤ Algebra.trdeg ↥L₁_in_L ↥L := by
    simpa using hind.cardinalMk_le_trdeg
  have hadd := trdeg_add_eq (A := ↥L) ↥F₀ ↥L₁_in_L
  rw [htr_e, ← hadd]
  gcongr

/-- **Theorem `S3` (Relative Predimension Along a Free Extension Chain — Lemma 3.2):**
Along any chain `P : ℕ → PartialExpSubfield` of free one-step extensions, every finite-dimensional
`ℚ`-subspace `V ≤ (P n).D` satisfies
`(Module.finrank ℚ V : Cardinal) ≤ trdeg_{(P 0).F} (P 0).F(V ∪ E_n(V)) + (Module.finrank ℚ (V ⊓ (P 0).D) : Cardinal)`. -/
theorem S3_relative_predim_chain (P : ℕ → PartialExpSubfield)
    (hstep : ∀ n : ℕ, IsFreeStep (P n) (P (n + 1))) :
    ∀ (n : ℕ) (V : Submodule ℚ ℂ) (_hfin : FiniteDimensional ℚ V) (hVD : V ≤ (P n).D),
      (Module.finrank ℚ V : Cardinal) ≤
        Algebra.trdeg ↥(P 0).F
          (IntermediateField.adjoin ↥(P 0).F (expGraphSetC (P n) V hVD)) +
        (Module.finrank ℚ ↥(V ⊓ (P 0).D : Submodule ℚ ℂ) : Cardinal) := by
  have hext_le : ∀ {m n : ℕ}, m ≤ n → (P m).Extends (P n) := by
    intro m n hmn
    induction hmn with
    | refl => exact PartialExpSubfield.Extends.refl (P m)
    | @step k _ ih => exact ih.trans (hstep k).ext
  intro n
  induction n with
  | zero =>
    intro V _ hVD
    have hinf : V ⊓ (P 0).D = V := inf_eq_left.mpr hVD
    rw [hinf]
    exact le_add_self
  | succ n ih =>
    intro V hV_fd hVD
    rcases (hstep n).step_eq_or_free with hEq | ⟨z, hzD', hD'_eq, hz_free⟩
    · -- Trivial step `P (n + 1) = P n`.
      have hVD_n : V ≤ (P n).D := hEq ▸ hVD
      have hgraph : expGraphSetC (P (n + 1)) V hVD = expGraphSetC (P n) V hVD_n := by
        ext w
        simp only [expGraphSetC, Set.mem_union, Set.mem_range]
        constructor
        · rintro (hw | ⟨x, rfl⟩)
          · exact Or.inl hw
          · exact Or.inr ⟨x, congrArg (fun u : ℂˣ => (u : ℂ)) ((hstep n).ext.hE x.1 (hVD_n x.2)).symm⟩
        · rintro (hw | ⟨x, rfl⟩)
          · exact Or.inl hw
          · exact Or.inr ⟨x, congrArg (fun u : ℂˣ => (u : ℂ)) ((hstep n).ext.hE x.1 (hVD_n x.2))⟩
      rw [hgraph]
      exact ih V hV_fd hVD_n
    · by_cases hVn : V ≤ (P n).D
      · -- `V` already lies inside `(P n).D`.
        have hgraph : expGraphSetC (P (n + 1)) V hVD = expGraphSetC (P n) V hVn := by
          ext w
          simp only [expGraphSetC, Set.mem_union, Set.mem_range]
          constructor
          · rintro (hw | ⟨x, rfl⟩)
            · exact Or.inl hw
            · exact Or.inr ⟨x, congrArg (fun u : ℂˣ => (u : ℂ)) ((hstep n).ext.hE x.1 (hVn x.2)).symm⟩
          · rintro (hw | ⟨x, rfl⟩)
            · exact Or.inl hw
            · exact Or.inr ⟨x, congrArg (fun u : ℂˣ => (u : ℂ)) ((hstep n).ext.hE x.1 (hVn x.2))⟩
        rw [hgraph]
        exact ih V hV_fd hVn
      · -- Active rank-1 step: `V` strictly extends `V₁ := V ⊓ (P n).D` by a vector `x' = d' + z`.
        let V₁ : Submodule ℚ ℂ := V ⊓ (P n).D
        have hV₁_le_V : V₁ ≤ V := inf_le_left
        have hV₁_le_Dn : V₁ ≤ (P n).D := inf_le_right
        have hV₁_fd : FiniteDimensional ℚ V₁ := Submodule.finiteDimensional_of_le hV₁_le_V
        have hnot_sub : ∃ v₀ ∈ V, v₀ ∉ (P n).D := by
          by_contra h
          push Not at h
          exact hVn h
        rcases hnot_sub with ⟨v₀, hv₀V, hv₀_not⟩
        have hv₀D' : v₀ ∈ (P n).D ⊔ Submodule.span ℚ {z} := hD'_eq ▸ hVD hv₀V
        rcases Submodule.mem_sup.mp hv₀D' with ⟨d₀, hd₀, y₀, hy₀, hdy₀⟩
        rcases Submodule.mem_span_singleton.mp hy₀ with ⟨q₀, rfl⟩
        have hq₀_ne : q₀ ≠ 0 := by
          intro hq
          rw [hq, zero_smul, add_zero] at hdy₀
          exact hv₀_not (hdy₀ ▸ hd₀)
        let d' : ℂ := q₀⁻¹ • d₀
        have hd'_mem : d' ∈ (P n).D := (P n).D.smul_mem q₀⁻¹ hd₀
        let x' : ℂ := q₀⁻¹ • v₀
        have hx'V : x' ∈ V := V.smul_mem q₀⁻¹ hv₀V
        have hx'_eq : x' = d' + z := by
          dsimp only [x', d']
          rw [← hdy₀, smul_add, inv_smul_smul₀ hq₀_ne]
        have hx'_not_Dn : x' ∉ (P n).D := by
          intro hx'D
          have hv0D : v₀ ∈ (P n).D := by
            have h1 := (P n).D.smul_mem q₀ hx'D
            dsimp only [x'] at h1
            rwa [smul_inv_smul₀ hq₀_ne] at h1
          exact hv₀_not hv0D
        have hz_not_Dn : z ∉ (P n).D := by
          intro hzD
          exact hx'_not_Dn (hx'_eq ▸ (P n).D.add_mem hd'_mem hzD)
        -- Step 1: `V = V₁ ⊔ span ℚ {x'}` and `V₁ ⊓ span ℚ {x'} = ⊥`, so `finrank V = finrank V₁ + 1`.
        have hV_eq_sup : V = V₁ ⊔ Submodule.span ℚ {x'} := by
          apply le_antisymm
          · intro w hwV
            have hwD' : w ∈ (P n).D ⊔ Submodule.span ℚ {z} := hD'_eq ▸ hVD hwV
            rcases Submodule.mem_sup.mp hwD' with ⟨dw, hdw, yw, hyw, hdw_eq⟩
            rcases Submodule.mem_span_singleton.mp hyw with ⟨qw, rfl⟩
            have hw_sub : w - qw • x' ∈ V₁ := by
              refine ⟨V.sub_mem hwV (V.smul_mem qw hx'V), ?_⟩
              have hEq : w - qw • x' = dw - qw • d' := by
                rw [hx'_eq, smul_add]
                linear_combination hdw_eq.symm
              rw [hEq]
              exact (P n).D.sub_mem hdw ((P n).D.smul_mem qw hd'_mem)
            have hdecomp : (w - qw • x') + qw • x' = w := sub_add_cancel w _
            exact Submodule.mem_sup.mpr
              ⟨w - qw • x', hw_sub, qw • x', Submodule.mem_span_singleton.mpr ⟨qw, rfl⟩, hdecomp⟩
          · refine sup_le hV₁_le_V ?_
            rw [Submodule.span_singleton_le_iff_mem]
            exact hx'V
        have hinf_bot : V₁ ⊓ Submodule.span ℚ {x'} = ⊥ := by
          rw [eq_bot_iff]
          intro w hw
          rcases hw with ⟨hwV₁, hwspan⟩
          rcases Submodule.mem_span_singleton.mp hwspan with ⟨q, rfl⟩
          by_cases hq : q = 0
          · simp [hq]
          · exfalso
            have hx'D : x' ∈ (P n).D := by
              have h1 := (P n).D.smul_mem q⁻¹ hwV₁.2
              rwa [inv_smul_smul₀ hq] at h1
            exact hx'_not_Dn hx'D
        have hfin_span : Module.finrank ℚ (Submodule.span ℚ ({x'} : Set ℂ)) = 1 :=
          finrank_span_singleton (fun h0 => hx'_not_Dn (h0 ▸ (P n).D.zero_mem))
        have hfin_V : Module.finrank ℚ V = Module.finrank ℚ V₁ + 1 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq V₁ (Submodule.span ℚ {x'})
          rw [← hV_eq_sup, hinf_bot, finrank_bot, add_zero, hfin_span] at h
          exact h
        have hinf_D0 : V₁ ⊓ (P 0).D = V ⊓ (P 0).D := by
          dsimp only [V₁]
          rw [inf_assoc, inf_eq_right.mpr (hext_le (Nat.zero_le n)).hD]
        -- Step 2: `L₁ ≤ L`, `L₁ ≤ (P n).F`, and either `x'` or `E_{n+1}(x')` is transcendental over `(P n).F`.
        let L₁ : IntermediateField ↥(P 0).F ℂ :=
          IntermediateField.adjoin ↥(P 0).F (expGraphSetC (P n) V₁ hV₁_le_Dn)
        let L : IntermediateField ↥(P 0).F ℂ :=
          IntermediateField.adjoin ↥(P 0).F (expGraphSetC (P (n + 1)) V hVD)
        have hL₁_le_L : L₁ ≤ L := by
          rw [IntermediateField.adjoin_le_iff]
          rintro w (hw | ⟨x, rfl⟩)
          · exact IntermediateField.subset_adjoin _ _ (Or.inl (hV₁_le_V hw))
          · refine IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨x.1, hV₁_le_V x.2⟩, ?_⟩)
            exact congrArg (fun u : ℂˣ => (u : ℂ)) ((hstep n).ext.hE x.1 (hV₁_le_Dn x.2))
        have hL₁_le_Fn : L₁.restrictScalars ℚ ≤ (P n).F := by
          rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
          rintro w (hw0 | hw | ⟨x, rfl⟩)
          · exact (hext_le (Nat.zero_le n)).hF hw0
          · exact (P n).hD_le w (hV₁_le_Dn hw)
          · exact (P n).hE_mem ⟨x.1, hV₁_le_Dn x.2⟩
        have htrans_L₁ : ∀ t : ℂ, ¬ IsAlgebraic ↥(P n).F t → ¬ IsAlgebraic ↥L₁ t := by
          intro t ht_Fn halg
          apply ht_Fn
          rcases halg with ⟨p, hp_ne, hp_eval⟩
          let ι : ↥L₁ →+* ↥(P n).F :=
            { toFun := fun u => ⟨u.1, hL₁_le_Fn u.2⟩
              map_one' := rfl, map_mul' := fun _ _ => rfl,
              map_zero' := rfl, map_add' := fun _ _ => rfl }
          refine ⟨p.map ι, Polynomial.map_ne_zero hp_ne, ?_⟩
          have hcomp : (algebraMap ↥(P n).F ℂ).comp ι = algebraMap ↥L₁ ℂ := rfl
          rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
          exact hp_eval
        have hex_trans : ∃ t ∈ L, ¬ IsAlgebraic ↥L₁ t := by
          rcases hz_free with hz_tr | hEz_tr
          · refine ⟨x', IntermediateField.subset_adjoin _ _ (Or.inl hx'V), htrans_L₁ x' ?_⟩
            intro hx'_alg
            apply hz_tr
            have hd'_alg : IsAlgebraic ↥(P n).F d' :=
              isAlgebraic_algebraMap (R := ↥(P n).F) (A := ℂ) ⟨d', (P n).hD_le d' hd'_mem⟩
            have hz_eq : z = x' - d' := by linear_combination hx'_eq.symm
            rw [hz_eq]
            exact hx'_alg.sub hd'_alg
          · let t : ℂ := (((P (n + 1)).E ⟨x', hVD hx'V⟩ : ℂˣ) : ℂ)
            refine ⟨t, IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨x', hx'V⟩, rfl⟩),
              htrans_L₁ t ?_⟩
            intro ht_alg
            apply hEz_tr
            have hEt : t = (((P n).E ⟨d', hd'_mem⟩ : ℂˣ) : ℂ) * (((P (n + 1)).E ⟨z, hzD'⟩ : ℂˣ) : ℂ) := by
              have hsum : (⟨x', hVD hx'V⟩ : (P (n + 1)).D) =
                  ⟨d', (hstep n).ext.hD hd'_mem⟩ + ⟨z, hzD'⟩ := Subtype.ext hx'_eq
              have h1 := congrArg (fun u : ℂˣ => (u : ℂ))
                ((P (n + 1)).hE_add ⟨d', (hstep n).ext.hD hd'_mem⟩ ⟨z, hzD'⟩)
              rw [← hsum] at h1
              have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) ((hstep n).ext.hE d' hd'_mem)
              simpa [t, h2] using h1
            let c_inv : ↥(P n).F :=
              ⟨(((P n).E ⟨d', hd'_mem⟩ : ℂˣ) : ℂ)⁻¹, (P n).F.inv_mem ((P n).hE_mem ⟨d', hd'_mem⟩)⟩
            have hEz_eq : (((P (n + 1)).E ⟨z, hzD'⟩ : ℂˣ) : ℂ) = (c_inv : ℂ) * t := by
              rw [hEt, ← mul_assoc]
              have hne : (((P n).E ⟨d', hd'_mem⟩ : ℂˣ) : ℂ) ≠ 0 := ((P n).E _).ne_zero
              simp [c_inv]
            rw [hEz_eq]
            exact (isAlgebraic_algebraMap (R := ↥(P n).F) (A := ℂ) c_inv).mul ht_alg
        rcases hex_trans with ⟨t, htL, ht_tr⟩
        have htr_jump : Algebra.trdeg ↥(P 0).F ↥L₁ + 1 ≤ Algebra.trdeg ↥(P 0).F ↥L :=
          trdeg_add_one_le_of_not_isAlgebraic hL₁_le_L htL ht_tr
        have hih := ih V₁ hV₁_fd hV₁_le_Dn
        rw [hinf_D0] at hih
        calc (Module.finrank ℚ V : Cardinal)
            = (Module.finrank ℚ V₁ : Cardinal) + 1 := by rw [hfin_V, Nat.cast_add, Nat.cast_one]
          _ ≤ (Algebra.trdeg ↥(P 0).F ↥L₁ + (Module.finrank ℚ ↥(V ⊓ (P 0).D : Submodule ℚ ℂ) : Cardinal)) + 1 := by
              gcongr
          _ = (Algebra.trdeg ↥(P 0).F ↥L₁ + 1) + (Module.finrank ℚ ↥(V ⊓ (P 0).D : Submodule ℚ ℂ) : Cardinal) := by
              rw [add_assoc, add_comm ((Module.finrank ℚ ↥(V ⊓ (P 0).D : Submodule ℚ ℂ) : Cardinal)) 1, ← add_assoc]
          _ ≤ Algebra.trdeg ↥(P 0).F ↥L + (Module.finrank ℚ ↥(V ⊓ (P 0).D : Submodule ℚ ℂ) : Cardinal) := by
              gcongr

/-! ## Section 6: Theorem `S4` — Countable ELA-Field Closure & Theorem 3 Barrier -/

/-- Surjective `ℕ`-enumeration of the underlying field `P.F` of any `PartialExpSubfield`. -/
noncomputable def enumF (P : PartialExpSubfield) : ℕ → ℂ :=
  haveI : Countable ↥P.F := P.hF_count
  haveI : Nonempty ↥P.F := ⟨⟨0, P.F.zero_mem⟩⟩
  fun k => (Classical.choose (exists_surjective_nat ↥P.F) k : ℂ)

theorem enumF_mem (P : PartialExpSubfield) (k : ℕ) : enumF P k ∈ P.F := by
  have : Countable ↥P.F := P.hF_count
  have : Nonempty ↥P.F := ⟨⟨0, P.F.zero_mem⟩⟩
  exact (Classical.choose (exists_surjective_nat ↥P.F) k).2

theorem enumF_surj (P : PartialExpSubfield) {x : ℂ} (hx : x ∈ P.F) :
    ∃ k : ℕ, enumF P k = x := by
  have : Countable ↥P.F := P.hF_count
  have : Nonempty ↥P.F := ⟨⟨0, P.F.zero_mem⟩⟩
  rcases Classical.choose_spec (exists_surjective_nat ↥P.F) ⟨x, hx⟩ with ⟨k, hk⟩
  exact ⟨k, congrArg Subtype.val hk⟩

/-- Single `(e)` or `(l)` step at target value `x : ℂ` depending on parity of `n`. -/
noncomputable def elaStepAt (cur : PartialExpSubfield) (n : ℕ) (x : ℂ) : PartialExpSubfield := by
  classical
  exact
    if n % 2 = 0 then
      if hxF : x ∈ cur.F then
        if hxD : x ∈ cur.D then cur
        else stepE cur x hxF hxD
      else cur
    else
      if hxF : x ∈ cur.F then
        if hx0 : x ≠ 0 then
          if hxr : ∃ d : cur.D, ((cur.E d : ℂˣ) : ℂ) = x then cur
          else stepL cur x hxF hx0 (by push Not at hxr; exact hxr)
        else cur
      else cur

/-- One dovetailed step on a finite history `Fin (n + 1) → PartialExpSubfield`. -/
noncomputable def elaNextStep {n : ℕ} (prev : Fin (n + 1) → PartialExpSubfield) :
    PartialExpSubfield :=
  let cur := prev (Fin.last n)
  let p := Nat.unpair (n / 2)
  if hs : p.1 ≤ n then
    elaStepAt cur n (enumF (prev ⟨p.1, Nat.lt_succ_of_le hs⟩) p.2)
  else cur

/-- Finite history `Fin (n + 1) → PartialExpSubfield` built by dovetailed `(e)`/`(l)` extensions. -/
noncomputable def elaHistory (P₀ : PartialExpSubfield) : (n : ℕ) → Fin (n + 1) → PartialExpSubfield
  | 0 => fun _ => P₀
  | n + 1 => Fin.snoc (elaHistory P₀ n) (elaNextStep (elaHistory P₀ n))

/-- The `n`-th stage of the dovetailed ELA-closure chain starting from `P₀`. -/
noncomputable def elaChain (P₀ : PartialExpSubfield) (n : ℕ) : PartialExpSubfield :=
  elaHistory P₀ n (Fin.last n)

theorem elaChain_zero (P₀ : PartialExpSubfield) : elaChain P₀ 0 = P₀ := rfl

theorem elaHistory_eq_elaChain (P₀ : PartialExpSubfield) :
    ∀ (n : ℕ) (s : Fin (n + 1)), elaHistory P₀ n s = elaChain P₀ s.1 := by
  intro n
  induction n with
  | zero =>
    intro s
    have hs0 : s.1 = 0 := Nat.lt_one_iff.mp s.2
    rw [hs0]; rfl
  | succ n ih =>
    intro s
    refine Fin.lastCases ?_ ?_ s
    · rfl
    · intro j
      simp only [elaHistory, Fin.snoc_castSucc]
      exact ih j

private theorem elaStepAt_isFreeStep (cur : PartialExpSubfield) (n : ℕ) (x : ℂ) :
    IsFreeStep cur (elaStepAt cur n x) := by
  classical
  dsimp only [elaStepAt]
  split_ifs with heven hxF hxD hxF' hx0 hxr
  · exact IsFreeStep.refl cur
  · obtain ⟨hext, haD', hker, hD', htr⟩ := stepE_spec cur x hxF hxD
    exact ⟨hext, hker, Or.inr ⟨x, haD', hD', Or.inr htr⟩⟩
  · exact IsFreeStep.refl cur
  · exact IsFreeStep.refl cur
  · obtain ⟨hext, s, hsD', hker, hD', _, htr⟩ := stepL_spec cur x hxF' hx0 _
    exact ⟨hext, hker, Or.inr ⟨s, hsD', hD', Or.inl htr⟩⟩
  · exact IsFreeStep.refl cur
  · exact IsFreeStep.refl cur

theorem elaChain_isFreeStep (P₀ : PartialExpSubfield) (n : ℕ) :
    IsFreeStep (elaChain P₀ n) (elaChain P₀ (n + 1)) := by
  have hnext : elaChain P₀ (n + 1) = elaNextStep (elaHistory P₀ n) := by
    dsimp only [elaChain, elaHistory]
    exact Fin.snoc_last _ _
  rw [hnext]
  dsimp only [elaNextStep]
  change IsFreeStep (elaHistory P₀ n (Fin.last n)) _
  split_ifs with hs
  · exact elaStepAt_isFreeStep _ n _
  · exact IsFreeStep.refl _

theorem elaChain_extends (P₀ : PartialExpSubfield) {m n : ℕ} (hmn : m ≤ n) :
    (elaChain P₀ m).Extends (elaChain P₀ n) := by
  induction hmn with
  | refl => exact PartialExpSubfield.Extends.refl _
  | @step k _ ih => exact ih.trans (elaChain_isFreeStep P₀ k).ext

theorem elaChain_preservesKer (P₀ : PartialExpSubfield) {m n : ℕ} (hmn : m ≤ n) :
    (elaChain P₀ m).PreservesKer (elaChain P₀ n) (elaChain_extends P₀ hmn) := by
  induction hmn with
  | refl => exact PartialExpSubfield.PreservesKer.refl _
  | @step k _ ih => exact ih.trans (elaChain_isFreeStep P₀ k).ker

/-- Every element `x ∈ (elaChain P₀ s).F` enters the exponential domain at a later stage. -/
theorem elaChain_mem_D_eventually (P₀ : PartialExpSubfield) (s : ℕ) {x : ℂ}
    (hx : x ∈ (elaChain P₀ s).F) :
    ∃ n : ℕ, x ∈ (elaChain P₀ n).D := by
  classical
  obtain ⟨idx, hidx⟩ := enumF_surj (elaChain P₀ s) hx
  let m : ℕ := Nat.pair s idx
  let n : ℕ := 2 * m
  have hs_le_m : s ≤ m := Nat.left_le_pair s idx
  have hs_le_n : s ≤ n := by omega
  have hunp : Nat.unpair (n / 2) = (s, idx) := by
    have hdiv : n / 2 = m := by omega
    rw [hdiv]
    exact Nat.unpair_pair s idx
  have heven : n % 2 = 0 := by omega
  have hx_curF : x ∈ (elaChain P₀ n).F := (elaChain_extends P₀ hs_le_n).hF hx
  have hs' : (Nat.unpair (n / 2)).1 ≤ n := by rw [hunp]; exact hs_le_n
  have hx_enum : enumF (elaHistory P₀ n ⟨(Nat.unpair (n / 2)).1,
      Nat.lt_succ_of_le hs'⟩) (Nat.unpair (n / 2)).2 = x := by
    have h1 : elaHistory P₀ n ⟨(Nat.unpair (n / 2)).1,
        Nat.lt_succ_of_le hs'⟩ = elaChain P₀ s := by
      rw [elaHistory_eq_elaChain]
      simp [hunp]
    rw [h1]
    simpa [hunp] using hidx
  have hstep_eq : elaChain P₀ (n + 1) = elaStepAt (elaChain P₀ n) n x := by
    have hnext : elaChain P₀ (n + 1) = elaNextStep (elaHistory P₀ n) := by
      dsimp only [elaChain, elaHistory]; exact Fin.snoc_last _ _
    rw [hnext]
    dsimp only [elaNextStep]
    simp only [hs', ↓reduceDIte, hx_enum]
    rfl
  refine ⟨n + 1, ?_⟩
  rw [hstep_eq]
  dsimp only [elaStepAt]
  simp only [heven, ↓reduceIte, hx_curF, ↓reduceDIte]
  by_cases hxD : x ∈ (elaChain P₀ n).D
  · simp only [hxD, ↓reduceDIte]
  · simp only [hxD, ↓reduceDIte]
    exact (stepE_spec (elaChain P₀ n) x hx_curF hxD).choose_spec.choose

/-- Every nonzero element `x ∈ (elaChain P₀ s).F` enters the exponential range at a later stage. -/
theorem elaChain_mem_range_eventually (P₀ : PartialExpSubfield) (s : ℕ) {x : ℂ}
    (hx : x ∈ (elaChain P₀ s).F) (hx0 : x ≠ 0) :
    ∃ (n : ℕ) (d : (elaChain P₀ n).D), ((elaChain P₀ n).E d : ℂ) = x := by
  classical
  obtain ⟨idx, hidx⟩ := enumF_surj (elaChain P₀ s) hx
  let m : ℕ := Nat.pair s idx
  let n : ℕ := 2 * m + 1
  have hs_le_m : s ≤ m := Nat.left_le_pair s idx
  have hs_le_n : s ≤ n := by omega
  have hunp : Nat.unpair (n / 2) = (s, idx) := by
    have hdiv : n / 2 = m := by omega
    rw [hdiv]
    exact Nat.unpair_pair s idx
  have hodd : ¬ n % 2 = 0 := by omega
  have hx_curF : x ∈ (elaChain P₀ n).F := (elaChain_extends P₀ hs_le_n).hF hx
  have hs' : (Nat.unpair (n / 2)).1 ≤ n := by rw [hunp]; exact hs_le_n
  have hx_enum : enumF (elaHistory P₀ n ⟨(Nat.unpair (n / 2)).1,
      Nat.lt_succ_of_le hs'⟩) (Nat.unpair (n / 2)).2 = x := by
    have h1 : elaHistory P₀ n ⟨(Nat.unpair (n / 2)).1,
        Nat.lt_succ_of_le hs'⟩ = elaChain P₀ s := by
      rw [elaHistory_eq_elaChain]
      simp [hunp]
    rw [h1]
    simpa [hunp] using hidx
  have hstep_eq : elaChain P₀ (n + 1) = elaStepAt (elaChain P₀ n) n x := by
    have hnext : elaChain P₀ (n + 1) = elaNextStep (elaHistory P₀ n) := by
      dsimp only [elaChain, elaHistory]; exact Fin.snoc_last _ _
    rw [hnext]
    dsimp only [elaNextStep]
    simp only [hs', ↓reduceDIte, hx_enum]
    rfl
  refine ⟨n + 1, ?_⟩
  by_cases hxr : ∃ d : (elaChain P₀ n).D, (((elaChain P₀ n).E d : ℂˣ) : ℂ) = x
  · have hEq : elaChain P₀ (n + 1) = elaChain P₀ n := by
      rw [hstep_eq]; dsimp only [elaStepAt]
      simp only [hodd, ↓reduceIte, hx_curF, hxr, ↓reduceDIte]
      split_ifs
      rfl
    rw [hEq]
    exact hxr
  · have hEq : elaChain P₀ (n + 1) =
        stepL (elaChain P₀ n) x hx_curF hx0 (by push Not at hxr; exact hxr) := by
      rw [hstep_eq]; dsimp only [elaStepAt]
      simp only [hodd, ↓reduceIte, hx_curF, hxr, ↓reduceDIte]
      split_ifs
      rfl
    rw [hEq]
    obtain ⟨_, s', hs'D, _, _, hEs', _⟩ :=
      stepL_spec (elaChain P₀ n) x hx_curF hx0 (by push Not at hxr; exact hxr)
    exact ⟨⟨s', hs'D⟩, hEs'⟩

/-- The union field `K_∞ = ⋃ n, (elaChain P₀ n).F` as an `IntermediateField ℚ ℂ`. -/
noncomputable def elaField (P₀ : PartialExpSubfield) : IntermediateField ℚ ℂ where
  carrier := ⋃ n : ℕ, ((elaChain P₀ n).F : Set ℂ)
  mul_mem' := by
    rintro a b ⟨_, ⟨n₁, rfl⟩, ha⟩ ⟨_, ⟨n₂, rfl⟩, hb⟩
    refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ?_⟩
    exact (elaChain P₀ (max n₁ n₂)).F.mul_mem
      ((elaChain_extends P₀ (le_max_left n₁ n₂)).hF ha)
      ((elaChain_extends P₀ (le_max_right n₁ n₂)).hF hb)
  one_mem' := Set.mem_iUnion.mpr ⟨0, (elaChain P₀ 0).F.one_mem⟩
  add_mem' := by
    rintro a b ⟨_, ⟨n₁, rfl⟩, ha⟩ ⟨_, ⟨n₂, rfl⟩, hb⟩
    refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ?_⟩
    exact (elaChain P₀ (max n₁ n₂)).F.add_mem
      ((elaChain_extends P₀ (le_max_left n₁ n₂)).hF ha)
      ((elaChain_extends P₀ (le_max_right n₁ n₂)).hF hb)
  zero_mem' := Set.mem_iUnion.mpr ⟨0, (elaChain P₀ 0).F.zero_mem⟩
  inv_mem' := by
    rintro a ⟨_, ⟨n, rfl⟩, ha⟩
    exact Set.mem_iUnion.mpr ⟨n, (elaChain P₀ n).F.inv_mem ha⟩
  algebraMap_mem' q := Set.mem_iUnion.mpr ⟨0, (elaChain P₀ 0).F.algebraMap_mem q⟩

theorem mem_elaField_iff (P₀ : PartialExpSubfield) (z : ℂ) :
    z ∈ elaField P₀ ↔ ∃ n : ℕ, z ∈ (elaChain P₀ n).F :=
  Set.mem_iUnion

theorem elaChain_F_le_elaField (P₀ : PartialExpSubfield) (n : ℕ) :
    (elaChain P₀ n).F ≤ elaField P₀ :=
  fun _ hz => (mem_elaField_iff P₀ _).mpr ⟨n, hz⟩

theorem countable_elaField (P₀ : PartialExpSubfield) : Countable ↥(elaField P₀) := by
  have hS : Set.Countable (elaField P₀ : Set ℂ) :=
    Set.countable_iUnion fun n => Set.countable_coe_iff.mp (elaChain P₀ n).hF_count
  exact hS.to_subtype

theorem elaField_relAlgClosed (P₀ : PartialExpSubfield) :
    ∀ z : ℂ, IsAlgebraic ↥(elaField P₀) z → z ∈ elaField P₀ := by
  intro z hz
  rcases hz with ⟨p, hp_ne, hp_eval⟩
  have hex_stage : ∀ i : ℕ, ∃ n : ℕ, ((p.coeff i : ↥(elaField P₀)) : ℂ) ∈ (elaChain P₀ n).F :=
    fun i => (mem_elaField_iff P₀ _).mp (p.coeff i).2
  choose f hf using hex_stage
  let M : ℕ := (Finset.range (p.natDegree + 1)).sup f
  have hcoeff_M : ∀ i : ℕ, ((p.coeff i : ↥(elaField P₀)) : ℂ) ∈ (elaChain P₀ M).F := by
    intro i
    by_cases hi : i < p.natDegree + 1
    · have hle : f i ≤ M := Finset.le_sup (f := f) (Finset.mem_range.mpr hi)
      exact (elaChain_extends P₀ hle).hF (hf i)
    · have h0 : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0]
      exact (elaChain P₀ M).F.zero_mem
  let q : Polynomial ↥(elaChain P₀ M).F :=
    ∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.monomial i ⟨((p.coeff i : ↥(elaField P₀)) : ℂ), hcoeff_M i⟩
  let ι : ↥(elaChain P₀ M).F →+* ↥(elaField P₀) :=
    { toFun := fun u => ⟨u.1, elaChain_F_le_elaField P₀ M u.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hq_map : q.map ι = p := by
    ext i
    rw [Polynomial.coeff_map]
    dsimp only [q]
    have hcoeff_sum : (∑ j ∈ Finset.range (p.natDegree + 1),
        Polynomial.monomial j (⟨((p.coeff j : ↥(elaField P₀)) : ℂ), hcoeff_M j⟩ : ↥(elaChain P₀ M).F)).coeff i =
        ∑ j ∈ Finset.range (p.natDegree + 1),
          (Polynomial.monomial j (⟨((p.coeff j : ↥(elaField P₀)) : ℂ), hcoeff_M j⟩ : ↥(elaChain P₀ M).F)).coeff i :=
      map_sum (Polynomial.lcoeff ↥(elaChain P₀ M).F i) _ _
    rw [hcoeff_sum]
    by_cases hi : i < p.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp [ι]
      · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
      · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro j hj
        have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
        simp [Polynomial.coeff_monomial, hji]
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hp_ne
    rw [← hq_map, h0, Polynomial.map_zero]
  have hq_eval : Polynomial.aeval z q = 0 := by
    have hcomp : (algebraMap ↥(elaField P₀) ℂ).comp ι = algebraMap ↥(elaChain P₀ M).F ℂ := rfl
    rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map, hq_map]
    exact hp_eval
  exact elaChain_F_le_elaField P₀ M ((elaChain P₀ M).hF_algCl z ⟨q, hq_ne, hq_eval⟩)

theorem isAlgClosed_elaField (P₀ : PartialExpSubfield) : IsAlgClosed ↥(elaField P₀) :=
  isAlgClosed_of_relAlgClosed (elaField P₀) (elaField_relAlgClosed P₀)

/-- Total exponential map `elaExp P₀ : ↥(elaField P₀) → (↥(elaField P₀))ˣ`. -/
noncomputable def elaExpC (P₀ : PartialExpSubfield) (x : ↥(elaField P₀)) : ℂˣ :=
  let hs := (mem_elaField_iff P₀ x.1).mp x.2
  let hn := elaChain_mem_D_eventually P₀ (Classical.choose hs) (Classical.choose_spec hs)
  (elaChain P₀ (Classical.choose hn)).E ⟨x.1, Classical.choose_spec hn⟩

theorem elaExpC_eq_stage (P₀ : PartialExpSubfield) (x : ↥(elaField P₀)) (n : ℕ)
    (hx : x.1 ∈ (elaChain P₀ n).D) :
    elaExpC P₀ x = (elaChain P₀ n).E ⟨x.1, hx⟩ := by
  dsimp only [elaExpC]
  let hs := (mem_elaField_iff P₀ x.1).mp x.2
  let hn := elaChain_mem_D_eventually P₀ (Classical.choose hs) (Classical.choose_spec hs)
  let m := Classical.choose hn
  have hm : x.1 ∈ (elaChain P₀ m).D := Classical.choose_spec hn
  have h1 := (elaChain_extends P₀ (le_max_left m n)).hE x.1 hm
  have h2 := (elaChain_extends P₀ (le_max_right m n)).hE x.1 hx
  exact h1.symm.trans h2

theorem elaExpC_mem (P₀ : PartialExpSubfield) (x : ↥(elaField P₀)) :
    ((elaExpC P₀ x : ℂˣ) : ℂ) ∈ elaField P₀ := by
  let hs := (mem_elaField_iff P₀ x.1).mp x.2
  obtain ⟨n, hn⟩ := elaChain_mem_D_eventually P₀ (Classical.choose hs) (Classical.choose_spec hs)
  rw [elaExpC_eq_stage P₀ x n hn]
  exact elaChain_F_le_elaField P₀ n ((elaChain P₀ n).hE_mem ⟨x.1, hn⟩)

/-- Total exponential map valued in `(↥(elaField P₀))ˣ`. -/
noncomputable def elaExp (P₀ : PartialExpSubfield) (x : ↥(elaField P₀)) : (↥(elaField P₀))ˣ :=
  Units.mk0 ⟨(elaExpC P₀ x : ℂ), elaExpC_mem P₀ x⟩
    (fun h0 => (elaExpC P₀ x).ne_zero (congrArg Subtype.val h0))

theorem elaExp_zero (P₀ : PartialExpSubfield) : elaExp P₀ 0 = 1 := by
  apply Units.ext; apply Subtype.ext
  change ((elaExpC P₀ 0 : ℂˣ) : ℂ) = 1
  rw [elaExpC_eq_stage P₀ 0 0 (elaChain P₀ 0).D.zero_mem]
  exact congrArg (fun u : ℂˣ => (u : ℂ)) (elaChain P₀ 0).hE_zero

theorem elaExp_add (P₀ : PartialExpSubfield) (a b : ↥(elaField P₀)) :
    elaExp P₀ (a + b) = elaExp P₀ a * elaExp P₀ b := by
  apply Units.ext; apply Subtype.ext
  change ((elaExpC P₀ (a + b) : ℂˣ) : ℂ) = ((elaExpC P₀ a : ℂˣ) : ℂ) * ((elaExpC P₀ b : ℂˣ) : ℂ)
  obtain ⟨sa, hsa⟩ := (mem_elaField_iff P₀ a.1).mp a.2
  obtain ⟨sb, hsb⟩ := (mem_elaField_iff P₀ b.1).mp b.2
  obtain ⟨na, hna⟩ := elaChain_mem_D_eventually P₀ sa hsa
  obtain ⟨nb, hnb⟩ := elaChain_mem_D_eventually P₀ sb hsb
  let M := max na nb
  have haM : a.1 ∈ (elaChain P₀ M).D := (elaChain_extends P₀ (le_max_left na nb)).hD hna
  have hbM : b.1 ∈ (elaChain P₀ M).D := (elaChain_extends P₀ (le_max_right na nb)).hD hnb
  have habM : (a + b : ↥(elaField P₀)).1 ∈ (elaChain P₀ M).D := (elaChain P₀ M).D.add_mem haM hbM
  rw [elaExpC_eq_stage P₀ (a + b) M habM, elaExpC_eq_stage P₀ a M haM, elaExpC_eq_stage P₀ b M hbM]
  exact congrArg (fun u : ℂˣ => (u : ℂ)) ((elaChain P₀ M).hE_add ⟨a.1, haM⟩ ⟨b.1, hbM⟩)

theorem elaExp_surjective (P₀ : PartialExpSubfield) : Function.Surjective (elaExp P₀) := by
  intro u
  have hu0 : (u.1 : ℂ) ≠ 0 := by
    intro h0
    exact u.ne_zero (Subtype.ext h0)
  obtain ⟨s, hs⟩ := (mem_elaField_iff P₀ u.1.1).mp u.1.2
  obtain ⟨n, d, hd⟩ := elaChain_mem_range_eventually P₀ s hs hu0
  refine ⟨⟨d.1, elaChain_F_le_elaField P₀ n ((elaChain P₀ n).hD_le d.1 d.2)⟩, ?_⟩
  apply Units.ext; apply Subtype.ext
  change ((elaExpC P₀ ⟨d.1, _⟩ : ℂˣ) : ℂ) = (u.1 : ℂ)
  rw [elaExpC_eq_stage P₀ _ n d.2]
  exact hd

theorem elaExp_ker (P₀ : PartialExpSubfield) (x : ↥(elaField P₀)) :
    elaExp P₀ x = 1 ↔ ∃ hx : x.1 ∈ P₀.D, P₀.E ⟨x.1, hx⟩ = 1 := by
  constructor
  · intro h1
    have h1C : elaExpC P₀ x = 1 :=
      Units.ext (congrArg (fun u : (↥(elaField P₀))ˣ => (u.1 : ℂ)) h1)
    obtain ⟨s, hs⟩ := (mem_elaField_iff P₀ x.1).mp x.2
    obtain ⟨n, hn⟩ := elaChain_mem_D_eventually P₀ s hs
    rw [elaExpC_eq_stage P₀ x n hn] at h1C
    have hx0 : x.1 ∈ P₀.D := elaChain_preservesKer P₀ (Nat.zero_le n) x.1 hn h1C
    have hE0 : P₀.E ⟨x.1, hx0⟩ = 1 :=
      ((elaChain_extends P₀ (Nat.zero_le n)).hE x.1 hx0).symm.trans h1C
    exact ⟨hx0, hE0⟩
  · rintro ⟨hx0, hE0⟩
    apply Units.ext; apply Subtype.ext
    change ((elaExpC P₀ x : ℂˣ) : ℂ) = 1
    rw [elaExpC_eq_stage P₀ x 0 hx0]
    exact congrArg (fun u : ℂˣ => (u : ℂ)) hE0

/-- **Theorem `S4` (Full Countable ELA-Field Closure & Zilber Predimension Barrier — Theorem 3):**
For every integer `N ≥ 2`, there exists a countable algebraically closed characteristic-0 field `K`,
a surjective exponential homomorphism `E : K → Kˣ`, elements `i_K π_K ℓ w₂ w₃ : K`, and a
5-dimensional `ℚ`-subspace `D₀ = span ℚ (range y)` realizing `^4 π_K = N` with standard cyclic
kernel `ker E = 2 * i_K * π_K * ℤ` such that EVERY finite-dimensional `ℚ`-subspace `V : Submodule ℚ K`
not containing `D₀` satisfies `ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top`. -/
theorem S4_countable_ela_barrier (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (D₀ : Submodule ℚ K) (y : Fin 5 → D₀),
      E 0 = 1 ∧
      (∀ a b : K, E (a + b) = E a * E b) ∧
      Function.Surjective E ∧
      (y 0 : K) = i_K * π_K ∧ (y 1 : K) = ℓ ∧ (y 2 : K) = π_K * ℓ ∧
      (y 3 : K) = w₂ * ℓ ∧ (y 4 : K) = w₃ * ℓ ∧
      ((E (y 0 : K) : Kˣ) : K) = -1 ∧ ((E (y 1 : K) : Kˣ) : K) = π_K ∧
      ((E (y 2 : K) : Kˣ) : K) = w₂ ∧ ((E (y 3 : K) : Kˣ) : K) = w₃ ∧
      ((E (y 4 : K) : Kˣ) : K) = (N : K) ∧
      i_K ^ 2 = -1 ∧
      Transcendental ℚ π_K ∧
      LinearIndependent ℚ y ∧
      D₀ = Submodule.span ℚ (Set.range fun j : Fin 5 => (y j : K)) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      (∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
        ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) := by
  classical
  let cfg := buildFivePointConfig N hN
  let P₀ := cfg.toPartialExpSubfield
  let K_sub := elaField P₀
  let K := ↥K_sub
  have : IsAlgClosed K := isAlgClosed_elaField P₀
  have : Countable K := countable_elaField P₀
  have hΩ_le_K : cfg.Ω_sub ≤ K_sub := elaChain_F_le_elaField P₀ 0
  have hI_mem : Complex.I ∈ cfg.Ω_sub := by
    apply cfg.hΩ_algCl
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0; have := congrArg (fun p : Polynomial ↥cfg.Ω_sub => p.eval 0) h0; simp at this
    · simp
  let i_K : K := ⟨Complex.I, hΩ_le_K hI_mem⟩
  let ℓ : K := ⟨cfg.gen 0, hΩ_le_K (cfg.hgen_mem 0)⟩
  let π_K : K := ⟨cfg.gen 1, hΩ_le_K (cfg.hgen_mem 1)⟩
  let w₂ : K := ⟨cfg.gen 2, hΩ_le_K (cfg.hgen_mem 2)⟩
  let w₃ : K := ⟨cfg.gen 3, hΩ_le_K (cfg.hgen_mem 3)⟩
  let D₀ : Submodule ℚ K := cfg.D₀.comap (Submodule.subtype K_sub.toSubmodule)
  have hy_mem : ∀ j : Fin 5, cfg.y_C j ∈ cfg.D₀ := fun j => by
    rw [cfg.hD₀_eq]; exact Submodule.subset_span ⟨j, rfl⟩
  let y : Fin 5 → D₀ := fun j =>
    ⟨⟨cfg.y_C j, hΩ_le_K (cfg.hD₀_le _ (hy_mem j))⟩, hy_mem j⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    elaExp P₀, i_K, π_K, ℓ, w₂, w₃, D₀, y,
    elaExp_zero P₀, elaExp_add P₀, elaExp_surjective P₀,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext; change cfg.y_C 0 = Complex.I * cfg.gen 1; simp [cfg.hy_eq]
  · apply Subtype.ext; change cfg.y_C 1 = cfg.gen 0; simp [cfg.hy_eq]
  · apply Subtype.ext; change cfg.y_C 2 = cfg.gen 1 * cfg.gen 0; simp [cfg.hy_eq]
  · apply Subtype.ext; change cfg.y_C 3 = cfg.gen 2 * cfg.gen 0; simp [cfg.hy_eq]
  · apply Subtype.ext; change cfg.y_C 4 = cfg.gen 3 * cfg.gen 0; simp [cfg.hy_eq]
  · apply Subtype.ext
    change ((elaExpC P₀ (y 0 : K) : ℂˣ) : ℂ) = -1
    rw [elaExpC_eq_stage P₀ (y 0 : K) 0 (hy_mem 0)]
    exact cfg.hE₀_y 0
  · apply Subtype.ext
    change ((elaExpC P₀ (y 1 : K) : ℂˣ) : ℂ) = cfg.gen 1
    rw [elaExpC_eq_stage P₀ (y 1 : K) 0 (hy_mem 1)]
    exact cfg.hE₀_y 1
  · apply Subtype.ext
    change ((elaExpC P₀ (y 2 : K) : ℂˣ) : ℂ) = cfg.gen 2
    rw [elaExpC_eq_stage P₀ (y 2 : K) 0 (hy_mem 2)]
    exact cfg.hE₀_y 2
  · apply Subtype.ext
    change ((elaExpC P₀ (y 3 : K) : ℂˣ) : ℂ) = cfg.gen 3
    rw [elaExpC_eq_stage P₀ (y 3 : K) 0 (hy_mem 3)]
    exact cfg.hE₀_y 3
  · apply Subtype.ext
    change ((elaExpC P₀ (y 4 : K) : ℂˣ) : ℂ) = (N : ℂ)
    rw [elaExpC_eq_stage P₀ (y 4 : K) 0 (hy_mem 4)]
    exact cfg.hE₀_y 4
  · apply Subtype.ext; change Complex.I ^ 2 = -1; exact Complex.I_sq
  · intro halg
    apply cfg.hgen_ind.transcendental 1
    rcases halg with ⟨p, hp, hpeval⟩
    refine ⟨p.map (algebraMap ℚ ↥cfg.B₀), Polynomial.map_ne_zero hp, ?_⟩
    have hcomp : Polynomial.aeval (cfg.gen 1) (p.map (algebraMap ℚ ↥cfg.B₀)) =
        ((Polynomial.aeval π_K p : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ p (algebraMap ℚ K) K_sub.val.toRingHom π_K).symm
    rw [hcomp, hpeval]; rfl
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    apply (Fintype.linearIndependent_iff.mp cfg.hy_ind) c
    have h1 := congrArg (fun d : D₀ => (d.1 : ℂ)) hc
    rw [Submodule.coe_sum] at h1
    have hsum : ((∑ j : Fin 5, c j • (y j : K) : K) : ℂ) = ∑ j : Fin 5, c j • cfg.y_C j := by
      change K_sub.val (∑ j : Fin 5, c j • (y j : K)) = _
      rw [map_sum]
      rfl
    exact hsum.symm.trans h1
  · ext ⟨x, hxK⟩
    change x ∈ cfg.D₀ ↔ ⟨x, hxK⟩ ∈ Submodule.span ℚ (Set.range fun j : Fin 5 => (y j : K))
    rw [cfg.hD₀_eq]
    constructor
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
      rcases hx with ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      have hsum : ((∑ j : Fin 5, c j • (y j : K) : K) : ℂ) = ∑ j : Fin 5, c j • cfg.y_C j := by
        change K_sub.val (∑ j : Fin 5, c j • (y j : K)) = _
        rw [map_sum]
        rfl
      exact hsum.trans hc
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
      rcases hx with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have h1 := congrArg (fun z : K => (z : ℂ)) hc
      have hsum : ((∑ j : Fin 5, c j • (y j : K) : K) : ℂ) = ∑ j : Fin 5, c j • cfg.y_C j := by
        change K_sub.val (∑ j : Fin 5, c j • (y j : K)) = _
        rw [map_sum]
        rfl
      exact hsum.symm.trans h1
  · intro x
    rw [elaExp_ker P₀ x]
    constructor
    · rintro ⟨hxD₀, hE0⟩
      rcases (cfg.hE₀_ker ⟨x.1, hxD₀⟩).mp hE0 with ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      change (x : ℂ) = K_sub.val ((k : K) * (2 * i_K * π_K))
      simp only [map_mul, map_intCast, map_ofNat, i_K, π_K]
      exact hk
    · rintro ⟨k, hk⟩
      have hkC : (x : ℂ) = (k : ℂ) * (2 * Complex.I * cfg.gen 1) := by
        have h1 : (x : ℂ) = K_sub.val ((k : K) * (2 * i_K * π_K)) :=
          congrArg (fun z : K => (z : ℂ)) hk
        simp only [map_mul, map_intCast, map_ofNat, i_K, π_K] at h1
        exact h1
      have hxD₀ : x.1 ∈ cfg.D₀ := by
        have hmem : (2 * (k : ℚ)) • cfg.y_C 0 ∈ cfg.D₀ :=
          cfg.D₀.smul_mem _ (hy_mem 0)
        have hEq : (2 * (k : ℚ)) • cfg.y_C 0 = (x : ℂ) := by
          rw [hkC, Rat.smul_def, cfg.hy_eq]
          simp only [Matrix.cons_val_zero]
          push_cast
          ring
        exact hEq ▸ hmem
      exact ⟨hxD₀, (cfg.hE₀_ker ⟨x.1, hxD₀⟩).mpr ⟨k, hkC⟩⟩
  · -- Zilber predimension `δ_{ℚ̄}(V) ≥ 0` for every finite-dimensional `V : Submodule ℚ K` with `¬ D₀ ≤ V`.
    intro V hV_fd hnot_D₀
    unfold ZilberPredimNonnegOverQBar
    rw [trdeg_adjoin_algCl_eq]
    rw [← Module.finrank_eq_rank ℚ V]
    let emb : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubmodule
    have hemb_inj : Function.Injective emb := Subtype.val_injective
    let V_C : Submodule ℚ ℂ := V.map emb
    have hVC_eq : V_C = LinearMap.range (emb.domRestrict V) :=
      (LinearMap.range_domRestrict V emb).symm
    have hV_fin_eq : Module.finrank ℚ V_C = Module.finrank ℚ V := by
      rw [hVC_eq]
      exact (LinearEquiv.ofInjective (emb.domRestrict V)
        (fun a b h => Subtype.ext (hemb_inj h))).finrank_eq.symm
    have hV_C_fd : FiniteDimensional ℚ V_C := by
      rw [hVC_eq]
      exact (LinearEquiv.ofInjective (emb.domRestrict V)
        (fun a b h => Subtype.ext (hemb_inj h))).finiteDimensional
    -- Push finite basis of `V_C` into a single stage `M` of `elaChain P₀`.
    let bV := Module.finBasis ℚ V_C
    have hex_stage : ∀ i : Fin (Module.finrank ℚ V_C),
        ∃ n : ℕ, (bV i : ℂ) ∈ (elaChain P₀ n).D := by
      intro i
      rcases (bV i).2 with ⟨u, _, hu_eq⟩
      obtain ⟨s, hs⟩ := (mem_elaField_iff P₀ u.1).mp u.2
      obtain ⟨n, hn⟩ := elaChain_mem_D_eventually P₀ s hs
      exact ⟨n, hu_eq ▸ hn⟩
    choose n_of hn_of using hex_stage
    let M : ℕ := Finset.univ.sup n_of
    have hVM : V_C ≤ (elaChain P₀ M).D := by
      intro w hw
      have hw_sum : (⟨w, hw⟩ : V_C) = ∑ i, bV.repr ⟨w, hw⟩ i • bV i := (bV.sum_repr _).symm
      have hwC : w = ∑ i, bV.repr ⟨w, hw⟩ i • (bV i : ℂ) := by
        have h1 := congrArg (fun u : V_C => (u : ℂ)) hw_sum
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [hwC]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact (elaChain_extends P₀ (Finset.le_sup (f := n_of) (Finset.mem_univ i))).hD (hn_of i)
    -- Step A: `S3` relative predimension along `elaChain P₀` up to stage `M`.
    have hS3 := S3_relative_predim_chain (elaChain P₀) (elaChain_isFreeStep P₀) M V_C hV_C_fd hVM
    -- Step B: `W_Ω := (V_C ⊓ D₀)` viewed inside `Ω` is a proper subspace of `cfg.D₀_in_Ω`.
    let W_C : Submodule ℚ ℂ := V_C ⊓ P₀.D
    let W_Ω : Submodule ℚ ↥cfg.Ω_sub := W_C.comap (Submodule.subtype cfg.Ω_sub.toSubmodule)
    have hW_le : W_Ω ≤ cfg.D₀_in_Ω := fun _ hx => hx.2
    have hW_lt : W_Ω < cfg.D₀_in_Ω := by
      refine lt_of_le_of_ne hW_le ?_
      intro hEq
      apply hnot_D₀
      intro u huD₀
      have huΩ : u.1 ∈ cfg.Ω_sub := cfg.hD₀_le u.1 huD₀
      have huW : (⟨u.1, huΩ⟩ : ↥cfg.Ω_sub) ∈ W_Ω := by
        rw [hEq]; exact huD₀
      rcases huW.1 with ⟨v, hvV, hvu⟩
      have hv_eq : v = u := Subtype.ext hvu
      exact hv_eq ▸ hvV
    -- Step C: Theorem 1(b) on proper subspace `W_Ω < cfg.D₀_in_Ω`.
    have hT1b := fivePointConfig_predim_proper hN cfg W_Ω hW_lt
    unfold ZilberPredimNonnegOverQBar at hT1b
    rw [trdeg_adjoin_algCl_eq] at hT1b
    let eW : W_Ω ≃ₗ[ℚ] W_C :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, cfg.hD₀_le x.1 x.2.2⟩, x.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hW_C_fd : FiniteDimensional ℚ W_C := Submodule.finiteDimensional_of_le inf_le_left
    have hW_Ω_fd : FiniteDimensional ℚ W_Ω := eW.symm.finiteDimensional
    have hW_fin_eq : Module.finrank ℚ W_Ω = Module.finrank ℚ W_C := eW.finrank_eq
    -- Step D: Transport `trdeg ℚ` from `↥cfg.Ω_sub` to `ℂ` for `L₀` and from `ℂ` to `K` for `L_V`.
    let L₀_C : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ (expGraphSetC P₀ W_C inf_le_right)
    let L₀_Ω : IntermediateField ℚ ↥cfg.Ω_sub :=
      IntermediateField.adjoin ℚ (expGraphSet cfg.E₀_in_Ω W_Ω hW_le)
    have htr_L0 : Algebra.trdeg ℚ ↥L₀_Ω ≤ Algebra.trdeg ℚ ↥L₀_C := by
      have hmap_le : L₀_Ω.map cfg.Ω_sub.val ≤ L₀_C := by
        rintro _ ⟨u, hu, rfl⟩
        have hsub : L₀_Ω ≤ L₀_C.comap cfg.Ω_sub.val := by
          rw [IntermediateField.adjoin_le_iff]
          rintro z (hz | ⟨x, rfl⟩)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hz)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨x.1.1, x.2⟩, rfl⟩)
        exact hsub hu
      let ψ : ↥L₀_Ω →ₐ[ℚ] ↥L₀_C :=
        (IntermediateField.inclusion hmap_le).comp (L₀_Ω.equivMap cfg.Ω_sub.val).toAlgHom
      exact trdeg_le_of_injective ψ
        ((IntermediateField.inclusion_injective hmap_le).comp (L₀_Ω.equivMap cfg.Ω_sub.val).injective)
    have hW_C_le_trL0 : (Module.finrank ℚ W_C : Cardinal) ≤ Algebra.trdeg ℚ ↥L₀_C := by
      rw [← hW_fin_eq, Module.finrank_eq_rank ℚ W_Ω]
      exact hT1b.trans htr_L0
    -- Step E: Apply `trdeg_add_base_le` in `ℂ` with `L₀_C ≤ P₀.F` and `L₀_C ≤ L_V_C`.
    have hL0_le_P0 : L₀_C ≤ P₀.F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | ⟨x, rfl⟩)
      · exact P₀.hD_le w hw.2
      · exact P₀.hE_mem ⟨x.1, x.2.2⟩
    let S_V_C : Set ℂ := expGraphSetC (elaChain P₀ M) V_C hVM
    have hL0_le_LV : L₀_C ≤ IntermediateField.adjoin ℚ S_V_C := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | ⟨x, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ S_V_C (Or.inl hw.1)
      · refine IntermediateField.subset_adjoin ℚ S_V_C (Or.inr ⟨⟨x.1, x.2.1⟩, ?_⟩)
        exact congrArg (fun u : ℂˣ => (u : ℂ))
          ((elaChain_extends P₀ (Nat.zero_le M)).hE x.1 x.2.2)
    have hadd_base := trdeg_add_base_le hL0_le_P0 S_V_C hL0_le_LV
    -- Step F: Transport `trdeg ℚ (adjoin ℚ S_V_C)` in `ℂ` back into `K`.
    let L_V_C : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S_V_C
    let L_V_K : IntermediateField ℚ K :=
      IntermediateField.adjoin ℚ (expGraphSet (D := ⊤) (fun x => elaExp P₀ x.1) V le_top)
    have htr_LV : Algebra.trdeg ℚ ↥L_V_C ≤ Algebra.trdeg ℚ ↥L_V_K := by
      have hsub : L_V_C ≤ L_V_K.map K_sub.val := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w (⟨v, hvV, rfl⟩ | ⟨⟨w', ⟨v, hvV, hvw⟩⟩, rfl⟩)
        · exact ⟨v, IntermediateField.subset_adjoin ℚ _ (Or.inl hvV), rfl⟩
        · refine ⟨((elaExp P₀ v : Kˣ) : K),
            IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨v, hvV⟩, rfl⟩), ?_⟩
          change ((elaExpC P₀ v : ℂˣ) : ℂ) = _
          have hvM : v.1 ∈ (elaChain P₀ M).D := hVM ⟨v, hvV, rfl⟩
          rw [elaExpC_eq_stage P₀ v M hvM]
          congr 2
          exact Subtype.ext hvw
      let ψ : ↥L_V_C →ₐ[ℚ] ↥L_V_K :=
        (L_V_K.equivMap K_sub.val).symm.toAlgHom.comp (IntermediateField.inclusion hsub)
      exact trdeg_le_of_injective ψ
        ((L_V_K.equivMap K_sub.val).symm.injective.comp (IntermediateField.inclusion_injective hsub))
    calc (Module.finrank ℚ V : Cardinal)
        = (Module.finrank ℚ V_C : Cardinal) := by rw [hV_fin_eq]
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) +
            (Module.finrank ℚ W_C : Cardinal) := hS3
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) +
            Algebra.trdeg ℚ ↥L₀_C := by gcongr
      _ = Algebra.trdeg ℚ ↥L₀_C +
            Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) := add_comm _ _
      _ ≤ Algebra.trdeg ℚ ↥L_V_C := hadd_base
      _ ≤ Algebra.trdeg ℚ ↥L_V_K := htr_LV

/-! ## Section 7: O3 Hypothesis-Necessity Witnesses (`w_t4_2_N_ge_two`, `w_t4_2_proper_subspace`) -/

/-- **O3 Witness `w_t4_2_N_ge_two`:** Dropping `2 ≤ N` allows `N = 1`, for which no characteristic-0
partial exponential field `(K, D₀, E₀, y)` can realize `E₀(y 4) = 1` with `y 0 = i_K * π_K`,
`LinearIndependent ℚ y`, and standard cyclic kernel `ker E₀ = 2 * i_K * π_K * ℤ`. -/
theorem w_t4_2_N_ge_two :
    ¬ ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (D₀ : Submodule ℚ K) (E₀ : D₀ → Kˣ)
      (i_K π_K : K) (y : Fin 5 → D₀),
      (y 0 : K) = i_K * π_K ∧
      ((E₀ (y 4) : Kˣ) : K) = 1 ∧
      LinearIndependent ℚ y ∧
      (∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : K) = (k : K) * (2 * i_K * π_K)) := by
  rintro ⟨K, _, _, D₀, E₀, i_K, π_K, y, hy0, hEy4, hy_ind, hker⟩
  have h1 : E₀ (y 4) = 1 := Units.ext hEy4
  rcases (hker (y 4)).mp h1 with ⟨k, hk⟩
  have hy4_eq : y 4 = (2 * (k : ℚ)) • y 0 := by
    apply Subtype.ext
    rw [hk]
    change (k : K) * (2 * i_K * π_K) = (2 * (k : ℚ)) • (y 0 : K)
    rw [hy0, Rat.smul_def]
    push_cast
    ring
  let c : Fin 5 → ℚ := fun j =>
    match j with
    | ⟨0, _⟩ => -(2 * (k : ℚ))
    | ⟨4, _⟩ => 1
    | _ => 0
  have hsum : ∑ j : Fin 5, c j • y j = 0 := by
    rw [Fin.sum_univ_five]
    change -(2 * (k : ℚ)) • y 0 + (0 : ℚ) • y 1 + (0 : ℚ) • y 2 + (0 : ℚ) • y 3 + (1 : ℚ) • y 4 = 0
    rw [zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero, one_smul, hy4_eq,
      ← add_smul, neg_add_cancel, zero_smul]
  have hc4 : c 4 = 0 := (Fintype.linearIndependent_iff.mp hy_ind) c hsum 4
  exact one_ne_zero hc4

/-- **O3 Witness `w_t4_2_proper_subspace`:** Dropping the proper-subspace condition `W < D₀`
(evaluating at `W = D₀`) fails in EVERY characteristic-0 partial exponential field `(K, D₀, E₀)`
realizing the 5-point tower configuration `^4 π_K = N` with `LinearIndependent ℚ y` and
`D₀ = span ℚ (range y)`: `trdeg_{ℚ̄} ℚ̄(D₀ ∪ E₀(D₀)) ≤ 4 < 5 = Module.rank ℚ D₀`. -/
theorem w_t4_2_proper_subspace (N : ℤ)
    (K : Type) [Field K] [CharZero K]
    (D₀ : Submodule ℚ K) (E₀ : D₀ → Kˣ)
    (hE₀_zero : E₀ 0 = 1) (hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b)
    (i_K π_K ℓ w₂ w₃ : K) (y : Fin 5 → D₀)
    (hy0 : (y 0 : K) = i_K * π_K) (hy1 : (y 1 : K) = ℓ) (hy2 : (y 2 : K) = π_K * ℓ)
    (hy3 : (y 3 : K) = w₂ * ℓ) (hy4 : (y 4 : K) = w₃ * ℓ)
    (hEy0 : ((E₀ (y 0) : Kˣ) : K) = -1) (hEy1 : ((E₀ (y 1) : Kˣ) : K) = π_K)
    (hEy2 : ((E₀ (y 2) : Kˣ) : K) = w₂) (hEy3 : ((E₀ (y 3) : Kˣ) : K) = w₃)
    (hEy4 : ((E₀ (y 4) : Kˣ) : K) = (N : K))
    (hi_sq : i_K ^ 2 = -1)
    (hy_ind : LinearIndependent ℚ y)
    (hD₀_span : D₀ = Submodule.span ℚ (Set.range fun j : Fin 5 => (y j : K))) :
    ¬ ZilberPredimNonnegOverQBar E₀ D₀ le_rfl := by
  classical
  intro hpred
  unfold ZilberPredimNonnegOverQBar at hpred
  rw [trdeg_adjoin_algCl_eq] at hpred
  -- Step 1: `Module.rank ℚ D₀ = 5`.
  have hyK_ind : LinearIndependent ℚ (fun j : Fin 5 => (y j : K)) :=
    hy_ind.map' D₀.subtype D₀.ker_subtype
  let bD₀ : Module.Basis (Fin 5) ℚ D₀ :=
    (Module.Basis.span hyK_ind).map (LinearEquiv.ofEq _ _ hD₀_span.symm)
  have hbD₀_apply : ∀ j : Fin 5, bD₀ j = y j := by
    intro j
    apply Subtype.ext
    simp [bD₀, Module.Basis.span_apply]
  have hD₀_rank : Module.rank ℚ D₀ = 5 := by
    have : FiniteDimensional ℚ D₀ := Module.Finite.of_basis bD₀
    rw [← Module.finrank_eq_rank ℚ D₀, Module.finrank_eq_card_basis bD₀, Fintype.card_fin]
    simp
  -- Step 2: `G := ℚ(π_K, ℓ, w₂, w₃)` has `trdeg ℚ G ≤ 4`.
  let gen4 : Fin 4 → K := ![π_K, ℓ, w₂, w₃]
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range gen4)
  have htr_G : Algebra.trdeg ℚ ↥G ≤ 4 :=
    (trdeg_adjoin_le_card (K := ℚ) (E := K) (Set.range gen4)).trans
      (by simpa using Cardinal.mk_range_le (f := gen4))
  have hπ_G : π_K ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hℓ_G : ℓ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hw2_G : w₂ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
  have hw3_G : w₃ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩
  -- Step 3: Every element of `expGraphSet E₀ D₀ le_rfl` is algebraic over `↥G`.
  have hi_alg : IsAlgebraic ↥G i_K := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial ↥G => p.eval 0) h0
      simp at hc
    · simp [hi_sq]
  have hy_alg : ∀ j : Fin 5, IsAlgebraic ↥G (y j : K) := by
    intro j
    match j with
    | ⟨0, _⟩ => exact hy0 ▸ hi_alg.mul (isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨π_K, hπ_G⟩)
    | ⟨1, _⟩ => exact hy1 ▸ isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨ℓ, hℓ_G⟩
    | ⟨2, _⟩ => exact hy2 ▸ isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨π_K * ℓ, G.mul_mem hπ_G hℓ_G⟩
    | ⟨3, _⟩ => exact hy3 ▸ isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨w₂ * ℓ, G.mul_mem hw2_G hℓ_G⟩
    | ⟨4, _⟩ => exact hy4 ▸ isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨w₃ * ℓ, G.mul_mem hw3_G hℓ_G⟩
  have hE_zsmul : ∀ (u : D₀) (z : ℤ), E₀ (z • u) = E₀ u ^ z := by
    intro u z
    have hnat : ∀ n : ℕ, E₀ (n • u) = E₀ u ^ n := by
      intro n; induction n with
      | zero => simp [hE₀_zero]
      | succ n ih => rw [succ_nsmul, hE₀_add, ih, pow_succ]
    have hneg : ∀ v : D₀, E₀ (-v) = (E₀ v)⁻¹ := by
      intro v
      apply eq_inv_of_mul_eq_one_left
      rw [← hE₀_add, neg_add_cancel, hE₀_zero]
    cases z with
    | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
    | negSucc n => rw [negSucc_zsmul, hneg, hnat (n + 1), zpow_negSucc]
  have hE_sum : ∀ S : Finset (Fin 5), ∀ f : Fin 5 → D₀,
      E₀ (∑ j ∈ S, f j) = ∏ j ∈ S, E₀ (f j) := by
    intro S f
    induction S using Finset.induction with
    | empty => simp [hE₀_zero]
    | insert j S hj ih => rw [Finset.sum_insert hj, hE₀_add, Finset.prod_insert hj, ih]
  have halg_sum : ∀ (S : Finset (Fin 5)) (f : Fin 5 → K),
      (∀ j ∈ S, IsAlgebraic ↥G (f j)) → IsAlgebraic ↥G (∑ j ∈ S, f j) := by
    intro S f hf
    induction S using Finset.induction with
    | empty => simpa using isAlgebraic_zero
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j S)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hS_alg : ∀ x ∈ expGraphSet E₀ D₀ le_rfl, IsAlgebraic ↥G x := by
    rintro x (hxD | ⟨d, rfl⟩)
    · have hd_sum : x = ∑ j : Fin 5, ((bD₀.repr ⟨x, hxD⟩ j : ℚ) : K) * (y j : K) := by
        have h1 := congrArg (fun u : D₀ => (u : K)) (bD₀.sum_repr ⟨x, hxD⟩).symm
        rw [Submodule.coe_sum] at h1
        refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
        change bD₀.repr ⟨x, hxD⟩ j • (bD₀ j : K) = _
        rw [Rat.smul_def, hbD₀_apply j]
      rw [hd_sum]
      refine halg_sum Finset.univ _ fun j _ => ?_
      exact (isAlgebraic_algebraMap (R := ↥G) (A := K)
        ⟨(bD₀.repr ⟨x, hxD⟩ j : K), G.algebraMap_mem _⟩).mul (hy_alg j)
    · let q : Fin 5 → ℚ := bD₀.repr d
      let m : ℕ := ∏ j : Fin 5, (q j).den
      have hm_pos : 0 < m := Finset.prod_pos fun j _ => (q j).pos
      have hex_a : ∀ j : Fin 5, ∃ a : ℤ, (a : ℚ) = (m : ℚ) * q j := by
        intro j
        rcases Finset.dvd_prod_of_mem (fun j' => (q j').den) (Finset.mem_univ j) with ⟨c, hc⟩
        refine ⟨(c : ℤ) * (q j).num, ?_⟩
        dsimp only [m]
        rw [hc]
        have hqj := Rat.mul_den_eq_num (q j)
        push_cast
        linear_combination (c : ℚ) * hqj.symm
      choose a ha using hex_a
      have hmd : m • d = ∑ j : Fin 5, a j • y j := by
        have hd_repr : d = ∑ j : Fin 5, q j • y j := by
          have h1 := (bD₀.sum_repr d).symm
          simpa [q, hbD₀_apply] using h1
        conv_lhs => rw [hd_repr]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℚ (a j), ha j, ← Nat.cast_smul_eq_nsmul ℚ m, smul_smul]
      have hpow_unit : E₀ d ^ m = ∏ j : Fin 5, E₀ (y j) ^ (a j) := by
        have h1 : E₀ (m • d) = E₀ d ^ m := by simpa using hE_zsmul d (m : ℤ)
        rw [← h1, hmd, hE_sum]
        exact Finset.prod_congr rfl fun j _ => hE_zsmul (y j) (a j)
      have hpow_K : ((E₀ d : Kˣ) : K) ^ m ∈ G := by
        have h1 := congrArg (fun u : Kˣ => (u : K)) hpow_unit
        have hEq : ((E₀ d : Kˣ) : K) ^ m =
            (-1 : K) ^ (a 0) * π_K ^ (a 1) * w₂ ^ (a 2) * w₃ ^ (a 3) * (N : K) ^ (a 4) := by
          simpa [Fin.prod_univ_five, hEy0, hEy1, hEy2, hEy3, hEy4, mul_assoc] using h1
        rw [hEq]
        exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem
          (zpow_mem (G.neg_mem G.one_mem) (a 0)) (zpow_mem hπ_G (a 1)))
          (zpow_mem hw2_G (a 2))) (zpow_mem hw3_G (a 3)))
          (zpow_mem (G.intCast_mem N) (a 4))
      refine ⟨Polynomial.X ^ m - Polynomial.C ⟨((E₀ d : Kˣ) : K) ^ m, hpow_K⟩, ?_, ?_⟩
      · intro h0
        have hc := congrArg (fun p : Polynomial ↥G => p.coeff m) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte,
          hm_pos.ne', Polynomial.coeff_zero, sub_zero] at hc
        exact one_ne_zero hc
      · simp
  -- Step 4: `L ≤ LG` with `LG` algebraic over `G`, so `trdeg ℚ L ≤ trdeg ℚ G ≤ 4 < 5`.
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ (expGraphSet E₀ D₀ le_rfl)
  let LG : IntermediateField ↥G K := IntermediateField.adjoin ↥G (expGraphSet E₀ D₀ le_rfl)
  have : Algebra.IsAlgebraic ↥G ↥LG :=
    IntermediateField.isAlgebraic_adjoin fun z hz => (hS_alg z hz).isIntegral
  have hadd := trdeg_add_eq (A := ↥LG) ℚ ↥G
  have htr0 : Algebra.trdeg ↥G ↥LG = 0 := trdeg_eq_zero
  rw [htr0, add_zero] at hadd
  have hL_le_LG : L ≤ LG.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact IntermediateField.subset_adjoin ↥G _ hx
  have htr_L : Algebra.trdeg ℚ ↥L ≤ 4 := by
    let ι : ↥L →ₐ[ℚ] ↥LG :=
      { toFun := fun x => ⟨x.1, hL_le_LG x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    have hle := trdeg_le_of_injective ι (fun a b h => Subtype.ext (congrArg (fun z : ↥LG => (z : K)) h))
    exact hle.trans (hadd.symm.le.trans htr_G)
  have h5_le_4 : (5 : Cardinal) ≤ 4 := by
    rw [hD₀_rank] at hpred
    exact hpred.trans htr_L
  exact not_lt_of_ge h5_le_4 (by norm_num)

/-- **Frozen Round 3 Target `T4.2` (Gold — Countable ELA-Field Barrier for `${}^4 π_K = N`):**
Directly discharges `PiTower.FrozenRound3.T_T4_2` from `S4_countable_ela_barrier`. -/
theorem t4_2 : PiTower.FrozenRound3.T_T4_2 :=
  S4_countable_ela_barrier

end PiTower.ExponentialFieldBarrier
