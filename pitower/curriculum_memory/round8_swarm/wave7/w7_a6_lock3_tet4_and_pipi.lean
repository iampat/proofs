import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound3
import PiTower.Verified.FrozenRound4
import PiTower.Verified.HeightUniformBarrierAndNivenExp
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds

/-!
# Round 8 Wave 7 (`w7_a6_lock3_tet4_and_pipi`): Formal Lock-3 Non-Transfer Barriers for `π^π = 36` and `${}^4 π = N`, O3 Intertwining Control, and 4-Target Lock-3 Summary

Track A micro-worker W7-A6.

## Summary of Formalized Results (`PiTower.Staging.W7A6Lock3Tet4PiPi`)

1. **Shared Unipotent-Shear & Algebraic-Independence Infrastructure (Section 0):**
   - `ExpFieldSchanuelLe`, `qbarSubmodule`, `algIndep_of_card_le_trdeg_adjoin`,
     `algIndep_qbar_pair_of_schanuelLe_two`, `exists_rat_linear_functional_vanishing_on_subspace`,
     and `shear_exp_hom_data`.

2. **Formal Lock-3 Non-Transfer Barrier for `π^π = 36` (Section 1):**
   - `lock3_abstract_transfer_iff_pipi_general`, `lock3_abstract_transfer_iff_pipi`,
     `lock3_abstract_transfer_iff_pipi_nested`: across any `QBar`-fixing embedding
     `σ : K₁ →ₐ[QBar] K₂` matching `E` on `QBar`, at `i₀ * π_K` (`↦ -1`), and at `ℓ_K` (`↦ π_K`),
     the identity `π^π = 36` (`E(π_K * ℓ_K) = 36`) transfers if and only if `σ` intertwines `E₁`
     and `E₂` at `π_K * ℓ_K`.
   - `lock3_same_field_non_transfer_pipi_general` and `lock3_same_field_non_transfer_pipi` (`N = 36`),
     plus two-field realizations `lock3_two_exp_fields_non_transfer_pipi_general` and
     `lock3_two_exp_fields_non_transfer_pipi`: constructs two surjective exponential homomorphisms
     `E₁, E₂ : K → Kˣ` with identical cyclic kernel `2 * i_K * π_K * ℤ` on the SAME countable
     algebraically closed characteristic-zero field `K` (via a `ℚ`-linear unipotent shear along `ℓ_K`
     from the height-2 Lock-1 barrier model) such that:
     - `E₁` and `E₂` agree identically on ALL of `algebraicClosure ℚ K`,
     - `E₁(i_K * π_K) = E₂(i_K * π_K) = -1` and `E₁(ℓ_K) = E₂(ℓ_K) = π_K`,
     - YET `E₁(π_K * ℓ_K) = 36` while `E₂(π_K * ℓ_K) ≠ 36` (in fact `E₂(π_K * ℓ_K) = 36 * π_K`,
       transcendental over `ℚ`).

3. **Formal Lock-3 Non-Transfer Barrier for `${}^4 π = N` (Section 2):**
   - `lock3_abstract_transfer_iff_tet4` and `lock3_abstract_transfer_iff_tet4_nested`: across any
     `QBar`-fixing embedding `σ : K₁ →ₐ[QBar] K₂` matching `E` on `QBar` and on the height-3
     Euler–tetration chain `{i₀ * π_K, ℓ_K, π_K * ℓ_K, t₂ * ℓ_K}`, height-4 integrality
     `E(t₃ * ℓ_K) = N` transfers if and only if `σ` intertwines `E₁` and `E₂` at `t₃ * ℓ_K`.
   - `lock3_same_field_non_transfer_tet4` (uniform `∀ N ≥ 2`), concrete specializations
     `lock3_same_field_non_transfer_tet4_ten` (`N = 10`) and
     `lock3_same_field_non_transfer_tet4_two` (`N = 2`), plus two-field form
     `lock3_two_exp_fields_non_transfer_tet4`: constructs two surjective exponential homomorphisms
     `E₁, E₂ : K → Kˣ` with identical cyclic kernel `2 * i_K * π_K * ℤ` on the SAME countable
     algebraically closed characteristic-zero field `K` (via unipotent shear along `ℓ_K` from
     `PiTower.ExponentialFieldBarrier.t4_2`) such that:
     - `E₁` and `E₂` agree identically on ALL of `algebraicClosure ℚ K`,
     - `E₁` and `E₂` agree identically on the entire height-3 chain
       `{i_K * π_K, ℓ_K, π_K * ℓ_K, t₂ * ℓ_K}`,
     - YET `E₁(t₃ * ℓ_K) = N` while `E₂(t₃ * ℓ_K) ≠ N` (`E₂(t₃ * ℓ_K) = N * π_K`, transcendental).

4. **O3 Positive Control & Unified 4-Target Lock-3 Summary (Section 3):**
   - `o3_intertwining_embedding_transfers_tet4_and_pipi` and
     `o3_intertwining_embedding_transfers_pipi_36_and_tet4`: verifies that when `σ` DOES
     intertwine `E₁` and `E₂` globally (`∀ z, E₂ (σ z) = σ (E₁ z)`), both `π^π = 36` and `^4 π = N`
     transfer unconditionally.
   - `lock3_unified_four_target_non_transfer`: packages simultaneous formal Lock-3 non-transfer
     realizations across all four Round 8 targets (`π^π = 36`, `^4 π = N`, `t_2` / `^4 r = 2`,
     and `2^(2^√2) = 6`).
-/

namespace PiTower.Staging.W7A6Lock3Tet4PiPi

open scoped Cardinal Polynomial
open IntermediateField
open PiTower.FrozenRound4
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierModelsSatisfyAil
open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.HeightUniformBarrierAndNivenExp
open PiTower.MoonshotFourExpAndTowerReductions

/-! ## Section 0: Shared Unipotent-Shear & Algebraic-Independence Infrastructure -/

/-- Zero-defect Schanuel up to tuple size `k` in a characteristic-zero exponential field `(K, E)`. -/
def ExpFieldSchanuelLe (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) : Prop :=
  ∀ (n : ℕ), n ≤ k → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- The `ℚ`-subspace `algebraicClosure ℚ K` inside `K`. -/
def qbarSubmodule (K : Type*) [Field K] [CharZero K] : Submodule ℚ K where
  carrier := (algebraicClosure ℚ K : Set K)
  add_mem' ha hb := (algebraicClosure ℚ K).add_mem ha hb
  zero_mem' := (algebraicClosure ℚ K).zero_mem
  smul_mem' q x hx := by
    rw [Rat.smul_def]
    exact (algebraicClosure ℚ K).mul_mem (SubfieldClass.ratCast_mem _ q) hx

private theorem algIndep_of_card_le_trdeg_adjoin {B K : Type} [Field B] [Field K] [Algebra B K]
    {m : ℕ} (f : Fin m → K)
    (hle : (m : Cardinal) ≤ Algebra.trdeg B (IntermediateField.adjoin B (Set.range f))) :
    AlgebraicIndependent B f := by
  let F := IntermediateField.adjoin B (Set.range f)
  let fF : Fin m → F := fun i => ⟨f i, IntermediateField.subset_adjoin B _ ⟨i, rfl⟩⟩
  have hrange : (IntermediateField.adjoin B (Set.range fF) : IntermediateField B F) = ⊤ := by
    ext ⟨x, hx⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : F ≤ (IntermediateField.adjoin B (Set.range fF)).map F.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      exact ⟨fF i, IntermediateField.subset_adjoin B _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨⟨y, hy⟩, _, hy_eq⟩ := hsub hx
    have hxy : (⟨y, hy⟩ : F) = ⟨x, hx⟩ := Subtype.ext hy_eq
    rwa [← hxy]
  have _halg : Algebra.IsAlgebraic (Algebra.adjoin B (Set.range fF)) F := by
    constructor
    intro x
    have hx_mem : x ∈ IntermediateField.adjoin B (Set.range fF) := by
      rw [hrange]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hx_mem
    rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
    by_cases hb0 : b = 0
    · simp [hb0, isAlgebraic_zero]
    · have ha_alg : IsAlgebraic (Algebra.adjoin B (Set.range fF)) a :=
        isAlgebraic_algebraMap (R := Algebra.adjoin B (Set.range fF)) (A := F) ⟨a, ha⟩
      have hbinv_alg : IsAlgebraic (Algebra.adjoin B (Set.range fF)) b⁻¹ := by
        refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin B (Set.range fF)) => p.coeff 0) h0
          simp at h1
        · simp [hb0]
      simpa [div_eq_mul_inv] using ha_alg.mul hbinv_alg
  have hle' : #(Fin m) ≤ Algebra.trdeg B F := by simpa using hle
  have hbasis : IsTranscendenceBasis B fF :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite B fF hle'
  exact hbasis.1.map' (f := F.val) F.val.injective

private theorem algIndep_qbar_pair_of_schanuelLe_two
    {K : Type} [Field K] [CharZero K] {E : K → Kˣ} (h0 : E 0 = 1)
    {r : ℚ} (hr : 1 < r) {lam β γ : K}
    (hElam : ((E lam : Kˣ) : K) = (r : K))
    (hβ_alg : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, (q : K) = β)
    (hEβ : ((E (β * lam) : Kˣ) : K) = γ)
    (hS2 : ExpFieldSchanuelLe K E 2) :
    AlgebraicIndependent ℚ (![lam, γ] : Fin 2 → K) ∧
      AlgebraicIndependent ↥(algebraicClosure ℚ K) (![lam, γ] : Fin 2 → K) := by
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hElam
    have hr1 : r = 1 := by exact_mod_cast hElam.symm
    linarith
  let u2 : Fin 2 → K := ![lam, β * lam]
  have hli2 : LinearIndependent ℚ u2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ((c 0 : K) + (c 1 : K) * β) * lam = 0 := by
      have h1 : (c 0 : K) * lam + (c 1 : K) * (β * lam) = 0 := by
        simpa [u2, Fin.sum_univ_two, Rat.smul_def] using hc
      linear_combination h1
    have hlin : (c 0 : K) + (c 1 : K) * β = 0 := (mul_eq_zero.mp hsum).resolve_right hlam_ne
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hβ_irr
      refine ⟨-(c 0 / c 1), ?_⟩
      have hc1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast
      field_simp [hc1K]
      linear_combination -hlin
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hlin
      exact Rat.cast_eq_zero.mp hlin
    intro idx; fin_cases idx
    · exact hc0
    · exact hc1
  let g2 : Fin 2 → K := ![lam, γ]
  let G2 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g2)
  have hlam_G2 : lam ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγ_G2 : γ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmem2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
  have halg2 : ∀ x ∈ Set.range u2 ∪ Set.range (fun i => ((E (u2 i) : Kˣ) : K)),
      IsAlgebraic ↥G2 x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hmem2 _ hlam_G2
      · exact (hβ_alg.tower_top ↥G2).mul (hmem2 _ hlam_G2)
    · fin_cases i
      · change IsAlgebraic ↥G2 ((E lam : Kˣ) : K)
        rw [hElam]; exact hmem2 _ (SubfieldClass.ratCast_mem G2 r)
      · change IsAlgebraic ↥G2 ((E (β * lam) : Kˣ) : K)
        rw [hEβ]; exact hmem2 _ hγ_G2
  have htr_ge2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ G2 :=
    (hS2 2 le_rfl u2 hli2).trans (trdeg_adjoin_le_of_forall_isAlgebraic G2 halg2)
  have hindQ : AlgebraicIndependent ℚ g2 :=
    algIndep_of_card_le_trdeg_adjoin g2 htr_ge2
  have htr_algCl :
      (2 : Cardinal) ≤
        Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin (E := K) ↥(algebraicClosure ℚ K) (Set.range g2)) := by
    rw [PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq (F := K) (Set.range g2)]
    exact htr_ge2
  exact ⟨hindQ, algIndep_of_card_le_trdeg_adjoin g2 htr_algCl⟩

private theorem transcendental_mul_of_algIndep_pair {K : Type*} [Field K] [CharZero K]
    {a b : K} (hind : AlgebraicIndependent ℚ (![a, b] : Fin 2 → K)) :
    Transcendental ℚ (b * a) := by
  rintro ⟨p, hp, hpe⟩
  let Q : MvPolynomial (Fin 2) ℚ :=
    Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) p
  have hQ_eval : MvPolynomial.aeval (![a, b] : Fin 2 → K) Q = 0 := by
    dsimp only [Q]
    rw [← Polynomial.aeval_algHom_apply]
    simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_comm a b]
    exact hpe
  have hQ0 : Q = 0 := (algebraicIndependent_iff.mp hind) Q hQ_eval
  apply hp
  have hspec :
      MvPolynomial.aeval (![(1 : Polynomial ℚ), Polynomial.X] : Fin 2 → Polynomial ℚ) Q = 0 := by
    rw [hQ0, map_zero]
  dsimp only [Q] at hspec
  rw [← Polynomial.aeval_algHom_apply] at hspec
  simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at hspec
  simpa [Polynomial.aeval_def, Polynomial.C_eq_algebraMap, Polynomial.eval₂_C_X] using hspec

private theorem transcendental_intCast_mul_of_transcendental {K : Type*} [Field K] [CharZero K]
    {N : ℤ} (hN : N ≠ 0) {x : K} (hx : Transcendental ℚ x) :
    Transcendental ℚ ((N : K) * x) ∧ (N : K) * x ≠ (N : K) := by
  have hN_ne : (N : K) ≠ 0 := Int.cast_ne_zero.mpr hN
  have htr : Transcendental ℚ ((N : K) * x) := by
    intro halg
    apply hx
    have hmul : x = algebraMap ℚ K (N : ℚ)⁻¹ * ((N : K) * x) := by
      rw [map_inv₀, map_intCast]
      field_simp [hN_ne]
    rw [hmul]
    exact (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ)⁻¹).mul halg
  refine ⟨htr, ?_⟩
  intro heq
  apply hx
  have hx1 : x = 1 := mul_left_cancel₀ hN_ne (heq.trans (mul_one (N : K)).symm)
  rw [hx1]
  exact isAlgebraic_one

private theorem exists_rat_linear_functional_vanishing_on_subspace
    {V : Type*} [AddCommGroup V] [Module ℚ V] (W : Submodule ℚ V) {v₀ : V} (hv₀ : v₀ ∉ W) :
    ∃ f : V →ₗ[ℚ] ℚ, (∀ w ∈ W, f w = 0) ∧ f v₀ = 1 := by
  let π : V →ₗ[ℚ] V ⧸ W := W.mkQ
  let u : V ⧸ W := π v₀
  have hu : u ≠ 0 := by
    intro h0
    exact hv₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let L : Submodule ℚ (V ⧸ W) := Submodule.span ℚ ({u} : Set (V ⧸ W))
  obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
  let pL : (V ⧸ W) →ₗ[ℚ] ↥L := L.projectionOnto C hLC
  let e : ℚ ≃ₗ[ℚ] ↥L := LinearEquiv.toSpanNonzeroSingleton ℚ (V ⧸ W) u hu
  let f : V →ₗ[ℚ] ℚ := e.symm.toLinearMap.comp (pL.comp π)
  refine ⟨f, ?_, ?_⟩
  · intro w hw
    have hπw : π w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    simp [f, hπw]
  · have hpL : pL u = ⟨u, Submodule.mem_span_singleton_self u⟩ :=
      Submodule.projectionOnto_apply_left hLC ⟨u, Submodule.mem_span_singleton_self u⟩
    have he1 : e 1 = ⟨u, Submodule.mem_span_singleton_self u⟩ :=
      LinearEquiv.toSpanNonzeroSingleton_one ℚ (V ⧸ W) u hu
    simp [f, u, hpL, ← he1]

private theorem shear_exp_hom_data
    {K : Type*} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (hsurj : Function.Surjective E) (τ : K)
    (hker : ∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ)
    (f : K →ₗ[ℚ] ℚ) (δ : K) (hfδ : f δ = 0) :
    let E' : K → Kˣ := fun x => E (x + (f x : K) * δ)
    let τ' : K := τ - (f τ : K) * δ
    E' 0 = 1 ∧
      (∀ a b : K, E' (a + b) = E' a * E' b) ∧
      Function.Surjective E' ∧
      (∀ z : K, E' z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ') ∧
      (∀ x : K, f x = 0 → E' x = E x) := by
  intro E' τ'
  let φ : K → K := fun x => x + (f x : K) * δ
  let ψ : K → K := fun x => x - (f x : K) * δ
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_add : ∀ a b : K, φ (a + b) = φ a + φ b := by
    intro a b
    simp only [φ, map_add, Rat.cast_add]
    ring
  have hf_mul_δ : ∀ q : ℚ, f ((q : K) * δ) = 0 := by
    intro q
    have hsmul : (q : K) * δ = q • δ := (Rat.smul_def q δ).symm
    rw [hsmul, f.map_smul, hfδ, smul_zero]
  have hψ_φ : ∀ x : K, ψ (φ x) = x := by
    intro x
    have hfx : f (φ x) = f x := by
      dsimp [φ]
      rw [map_add, hf_mul_δ (f x), add_zero]
    dsimp [ψ]
    rw [hfx]
    dsimp [φ]
    ring
  have hφ_ψ : ∀ x : K, φ (ψ x) = x := by
    intro x
    have hfx : f (ψ x) = f x := by
      dsimp [ψ]
      rw [map_sub, hf_mul_δ (f x), sub_zero]
    dsimp [φ]
    rw [hfx]
    dsimp [ψ]
    ring
  have hψ_int_mul : ∀ (k : ℤ) (z : K), ψ ((k : K) * z) = (k : K) * ψ z := by
    intro k z
    have hsmul : (k : K) * z = (k : ℚ) • z := by
      rw [Rat.smul_def, Rat.cast_intCast]
    have hf_kz : f ((k : K) * z) = (k : ℚ) * f z := by
      rw [hsmul, f.map_smul, smul_eq_mul]
    dsimp [ψ]
    rw [hf_kz, Rat.cast_mul, Rat.cast_intCast]
    ring
  have hφ_int_mul : ∀ (k : ℤ) (z : K), φ ((k : K) * z) = (k : K) * φ z := by
    intro k z
    have hsmul : (k : K) * z = (k : ℚ) • z := by
      rw [Rat.smul_def, Rat.cast_intCast]
    have hf_kz : f ((k : K) * z) = (k : ℚ) * f z := by
      rw [hsmul, f.map_smul, smul_eq_mul]
    dsimp [φ]
    rw [hf_kz, Rat.cast_mul, Rat.cast_intCast]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show E (φ 0) = 1
    rw [hφ_zero, h0]
  · intro a b
    show E (φ (a + b)) = E (φ a) * E (φ b)
    rw [hφ_add, hadd]
  · intro u
    obtain ⟨z, hz⟩ := hsurj u
    exact ⟨ψ z, by show E (φ (ψ z)) = u; rw [hφ_ψ, hz]⟩
  · intro z
    change E (φ z) = 1 ↔ ∃ k : ℤ, z = (k : K) * ψ τ
    rw [hker (φ z)]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 := congrArg ψ hk
      rwa [hψ_φ, hψ_int_mul] at h1
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [hφ_int_mul, hφ_ψ]
  · intro x hx
    simp [E', hx]

/-! ## Section 1: Formal Lock-3 Non-Transfer Barrier for `π^π = 36` -/

/-- **General Abstract Two-Field Lock-3 Transfer Criterion for `π^π = N`:**
Across any `QBar`-fixing embedding `σ : K₁ →ₐ[QBar] K₂` matching `E` on `QBar`, at `i₀ * π_K`
(`E(i₀ * π_K) = -1`), and at `ℓ_K` (`E(ℓ_K) = π_K`), the identity `E(π_K * ℓ_K) = N` transfers from
`(K₁, E₁)` to `(K₂, E₂)` if and only if `σ` intertwines `E₁` and `E₂` at `π_K * ℓ_K`. -/
theorem lock3_abstract_transfer_iff_pipi_general
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    {N : ℤ} {i₀ : QBar} {π_K ℓ_K : K₁}
    (_hQBar : ∀ a : QBar,
      ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁))
    (_hE_iπ : ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1 ∧
      ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1)
    (_hE_ℓ : ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K ∧ ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K)
    (hid₁ : ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = (N : K₁)) :
    (((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = (N : K₂)) ↔
      (((E₂ (σ (π_K * ℓ_K)) : K₂ˣ) : K₂) =
        σ ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁)) := by
  have harg : σ (π_K * ℓ_K) = σ π_K * σ ℓ_K := map_mul σ π_K ℓ_K
  have hval : σ ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = (N : K₂) := by
    rw [hid₁, map_intCast]
  rw [harg, hval]

/-- **Abstract Two-Field Lock-3 Transfer Characterization for `π^π = 36` (`lock3_abstract_transfer_iff_pipi`):**
Across any `QBar`-fixing embedding `σ : K₁ →ₐ[QBar] K₂` matching `E` on `QBar`, at `i * π_K`
(`E(i * π_K) = -1`), and at `ℓ_K` (`E(ℓ_K) = π_K`), `E(π_K * ℓ_K) = 36` transfers iff `σ`
intertwines `E₁` and `E₂` at `π_K * ℓ_K`. -/
theorem lock3_abstract_transfer_iff_pipi
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    {i₀ : QBar} {π_K ℓ_K : K₁}
    (hQBar : ∀ a : QBar,
      ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁))
    (hE_iπ : ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1 ∧
      ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1)
    (hE_ℓ : ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K ∧ ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K)
    (hid₁ : ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = (36 : K₁)) :
    (((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = (36 : K₂)) ↔
      (((E₂ (σ (π_K * ℓ_K)) : K₂ˣ) : K₂) =
        σ ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁)) := by
  simpa using lock3_abstract_transfer_iff_pipi_general σ E₁ E₂ (N := 36) hQBar hE_iπ hE_ℓ
    (by simpa using hid₁)

/-- Nested exponential form of `lock3_abstract_transfer_iff_pipi`:
`E₂ (E₂ (σ ℓ_K) * σ ℓ_K) = 36 ↔ E₂ (σ (π_K * ℓ_K)) = σ (E₁ (π_K * ℓ_K))`. -/
theorem lock3_abstract_transfer_iff_pipi_nested
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    {i₀ : QBar} {π_K ℓ_K : K₁}
    (hQBar : ∀ a : QBar,
      ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁))
    (hE_iπ : ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1 ∧
      ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1)
    (hE_ℓ : ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K ∧ ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K)
    (hid₁ : ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = (36 : K₁)) :
    (((E₂ (((E₂ (σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) = (36 : K₂)) ↔
      (((E₂ (σ (π_K * ℓ_K)) : K₂ˣ) : K₂) =
        σ ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁)) := by
  rw [hE_ℓ.2]
  exact lock3_abstract_transfer_iff_pipi σ E₁ E₂ hQBar hE_iπ hE_ℓ hid₁

/-- The fixed `ℚ`-subspace `ℚ̄ + ℚ · (i_K * π_K) + ℚ · ℓ_K` for the `π^π` Lock-3 shear. -/
def lock3PiPiFixedSubspace (K : Type*) [Field K] [CharZero K] (i_K π_K ℓ_K : K) :
    Submodule ℚ K :=
  qbarSubmodule K ⊔ Submodule.span ℚ ({i_K * π_K} : Set K) ⊔ Submodule.span ℚ ({ℓ_K} : Set K)

private theorem pi_mul_ell_not_mem_lock3PiPiFixedSubspace
    {K : Type} [Field K] [CharZero K] {i_K π_K ℓ_K : K}
    (hi_sq : i_K ^ (2 : ℕ) = -1)
    (hind : AlgebraicIndependent ↥(algebraicClosure ℚ K) (![ℓ_K, π_K] : Fin 2 → K)) :
    π_K * ℓ_K ∉ lock3PiPiFixedSubspace K i_K π_K ℓ_K := by
  intro hmem
  unfold lock3PiPiFixedSubspace at hmem
  obtain ⟨u₂, hu₂, w₂, hw₂, huw₂⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨u, hu, w₁, hw₁, huw₁⟩ := Submodule.mem_sup.mp hu₂
  obtain ⟨q₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨q₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  let F : IntermediateField ℚ K := algebraicClosure ℚ K
  have hi_alg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  have huF : u ∈ F := hu
  have hiF : i_K ∈ F := (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hi_alg
  have hq₁F : (q₁ : K) ∈ F := SubfieldClass.ratCast_mem F q₁
  have hq₂F : (q₂ : K) ∈ F := SubfieldClass.ratCast_mem F q₂
  let c₀ : ↥F := ⟨u, huF⟩
  let c₁ : ↥F := ⟨(q₂ : K), hq₂F⟩
  let c₂ : ↥F := ⟨(q₁ : K) * i_K, F.mul_mem hq₁F hiF⟩
  let P : MvPolynomial (Fin 2) ↥F :=
    MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 +
      MvPolynomial.C c₂ * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1
  have hcomb : u + (q₁ : K) * (i_K * π_K) + (q₂ : K) * ℓ_K = π_K * ℓ_K := by
    rw [← huw₁] at huw₂
    simpa [Rat.smul_def, add_assoc] using huw₂
  have heval : MvPolynomial.aeval (![ℓ_K, π_K] : Fin 2 → K) P = 0 := by
    simp only [P, map_sub, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change u + (q₂ : K) * ℓ_K + ((q₁ : K) * i_K) * π_K - ℓ_K * π_K = 0
    linear_combination hcomb
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P heval
  have hev_formula : ∀ x₀ x₁ : ↥F,
      MvPolynomial.eval (![x₀, x₁] : Fin 2 → ↥F) P =
        c₀ + c₁ * x₀ + c₂ * x₁ - x₀ * x₁ := by
    intro x₀ x₁
    simp [P]
  have h00 : c₀ = 0 := by
    have h := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ↥F)) hP0
    rw [map_zero, hev_formula] at h
    simp at h
    exact h
  have h01 : c₂ = 0 := by
    have h := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ↥F)) hP0
    rw [map_zero, hev_formula, h00] at h
    simp at h
    exact h
  have h10 : c₁ = 0 := by
    have h := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ↥F)) hP0
    rw [map_zero, hev_formula, h00] at h
    simp at h
    exact h
  have h := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ↥F)) hP0
  rw [map_zero, hev_formula, h00, h10, h01] at h
  simp at h

/-- Height-2 (`m = 0`) tower seed `P₀` with explicit cyclic kernel
`E₀ d = 1 ↔ ∃ k : ℤ, d = k * (2 * I * gen 1)` (from `PiTower.Verified.*`). -/
private theorem exists_tower_seed_height2_with_ker (N : ℤ) (hN : 2 ≤ N) :
    ∃ (gen : Fin 2 → ℂ) (P₀ : PartialExpSubfield)
      (hy : ∀ j, towerY Complex.I gen j ∈ P₀.D),
      AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen ∧
      P₀.F = algCl (IntermediateField.adjoin ℚ (Set.range gen)) ∧
      LinearIndependent ℚ (towerY Complex.I gen) ∧
      P₀.D = Submodule.span ℚ (Set.range (towerY Complex.I gen)) ∧
      (∀ j, ((P₀.E ⟨_, hy j⟩ : ℂˣ) : ℂ) = towerEv (N : ℂ) gen j) ∧
      (∀ z : ℂ, (∃ hz : z ∈ P₀.D, P₀.E ⟨z, hz⟩ = 1) ↔
        ∃ k : ℤ, z = (k : ℂ) * (2 * Complex.I * gen 1)) := by
  classical
  have hN_ne : N ≠ 0 := by omega
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot 2
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hgen_mem : ∀ r, gen r ∈ Ω_sub := fun r =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩)
  have hgen_ne : ∀ r, gen r ≠ 0 := fun r h0 =>
    hgen.transcendental r (by rw [h0]; exact isAlgebraic_zero)
  have hN_ne_C : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hN_ne
  have hI_mem : Complex.I ∈ Ω_sub := by
    apply hΩ_algCl
    refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
    intro h0; have := congrArg (fun p : Polynomial ↥Ω_sub => p.eval 0) h0; simp at this
  let y_C : Fin 3 → ℂ := towerY Complex.I gen
  have hy_mem : ∀ j, y_C j ∈ Ω_sub := towerY_mem hI_mem hgen_mem
  have hy_ind : LinearIndependent ℚ y_C := linearIndependent_towerY hgen
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range y_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hy_mem j
    · exact Ω_sub.zero_mem
    · intro a b _ _ ha hb; exact Ω_sub.add_mem ha hb
    · intro q a _ ha; rw [Rat.smul_def]; exact Ω_sub.mul_mem (Ω_sub.algebraMap_mem q) ha
  let bD₀ : Module.Basis (Fin 3) ℚ D₀ := Module.Basis.span hy_ind
  have hbD₀_val : ∀ j : Fin 3, (bD₀ j : ℂ) = y_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hy_ind j)
  let U : Fin 3 → ℚ → ℂˣ := fun j t =>
    if j.val = 0 then qRootUnit t else qPowUnit (towerEv (N : ℂ) gen j) t
  have hU_zero : ∀ j, U j 0 = 1 := by
    intro j; apply Units.ext; simp only [U]
    split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_zero, qPow_zero]
  have hU_add : ∀ j t₁ t₂, U j (t₁ + t₂) = U j t₁ * U j t₂ := by
    intro j t₁ t₂; apply Units.ext; simp only [U]
    split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_add, qPow_add]
  have hU_one : ∀ j, ((U j 1 : ℂˣ) : ℂ) = towerEv (N : ℂ) gen j := by
    intro j; simp only [U]
    split_ifs with h0
    · simp [qRootUnit, qRoot_one, towerEv, h0]
    · simp [qPowUnit, qPow_one (towerEv_ne_zero_C hN_ne hgen_ne j)]
  have hU_mem : ∀ j t, ((U j t : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro j t; simp only [U]
    split_ifs
    · exact qRoot_mem_of_relAlgClosed hΩ_algCl t
    · exact qPow_mem_of_relAlgClosed hΩ_algCl (towerEv_mem N hgen_mem j)
        (towerEv_ne_zero_C hN_ne hgen_ne j) t
  let E₀ : D₀ → ℂˣ := fun d => ∏ j, U j (bD₀.repr d j)
  have hE₀_zero : E₀ 0 = 1 := by simp [E₀, hU_zero]
  have hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b := by
    intro a b
    simp only [E₀, map_add, Finsupp.add_apply, hU_add]
    exact Finset.prod_mul_distrib
  have hE₀_mem : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro d; simp only [E₀, Units.coe_prod]; exact prod_mem fun j _ => hU_mem j _
  have hE₀_single : ∀ (j : Fin 3) (t : ℚ), E₀ (t • bD₀ j) = U j t := by
    intro j t
    simp only [E₀, map_smul, bD₀.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij, hU_zero]
    · simp
  have hE₀_roots : ∀ ζ : ℂˣ, IsOfFinOrder ζ → ∃ d : D₀, E₀ d = ζ := by
    intro ζ hζ
    rcases exists_qRootUnit_of_isOfFinOrder hζ with ⟨q0, hq0⟩
    refine ⟨q0 • bD₀ 0, ?_⟩
    rw [hE₀_single, ← hq0]; simp [U]
  let P₀ : PartialExpSubfield :=
    { F := Ω_sub, hF_count := hΩ_count, hF_algCl := hΩ_algCl,
      D := D₀, hD_le := hD₀_le, E := E₀,
      hE_zero := hE₀_zero, hE_add := hE₀_add, hE_mem := hE₀_mem, hE_roots := hE₀_roots }
  have hy : ∀ j, towerY Complex.I gen j ∈ P₀.D := fun j => Submodule.subset_span ⟨j, rfl⟩
  have hE_basis : ∀ j, ((P₀.E ⟨_, hy j⟩ : ℂˣ) : ℂ) = towerEv (N : ℂ) gen j := by
    intro j
    have hbj : (⟨towerY Complex.I gen j, hy j⟩ : D₀) = (1 : ℚ) • bD₀ j := by
      rw [one_smul]; exact (Module.Basis.span_apply hy_ind j).symm
    change ((E₀ ⟨towerY Complex.I gen j, hy j⟩ : ℂˣ) : ℂ) = _
    rw [hbj, hE₀_single, hU_one]
  have hker_seed : ∀ z : ℂ, (∃ hz : z ∈ P₀.D, P₀.E ⟨z, hz⟩ = 1) ↔
      ∃ k : ℤ, z = (k : ℂ) * (2 * Complex.I * gen 1) := by
    intro z
    constructor
    · rintro ⟨hz, hEz1⟩
      let d : D₀ := ⟨z, hz⟩
      let q₀ : ℚ := bD₀.repr d 0
      let q₁ : ℚ := bD₀.repr d 1
      let q₂ : ℚ := bD₀.repr d 2
      let M : ℕ := 2 * q₀.den * q₁.den * q₂.den
      have hM_pos : 0 < M :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos q₀.pos) q₁.pos) q₂.pos
      have hroot_M : qRoot q₀ ^ M = 1 := by
        have hsplit : M = q₀.den * (2 * (q₁.den * q₂.den)) := by dsimp only [M]; ring
        rw [hsplit, pow_mul, qRoot_pow_den, pow_mul]
        have hsq : ((-1 : ℂ) ^ q₀.num) ^ (2 : ℕ) = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
        rw [hsq, one_pow]
      let m₁ : ℤ := ((2 * q₀.den * q₂.den : ℕ) : ℤ) * q₁.num
      let m₂ : ℤ := ((2 * q₀.den * q₁.den : ℕ) : ℤ) * q₂.num
      have hpow1 : qPow (gen 1) q₁ ^ M = (gen 1) ^ m₁ := by
        have hsplit : M = q₁.den * (2 * q₀.den * q₂.den) := by dsimp only [M]; ring
        rw [hsplit, pow_mul, qPow_pow_den (hgen_ne 1), ← zpow_natCast, ← zpow_mul]
        congr 1; dsimp only [m₁]; ring
      have hpow2 : qPow (N : ℂ) q₂ ^ M = (N : ℂ) ^ m₂ := by
        have hsplit : M = q₂.den * (2 * q₀.den * q₁.den) := by dsimp only [M]; ring
        rw [hsplit, pow_mul, qPow_pow_den hN_ne_C, ← zpow_natCast, ← zpow_mul]
        congr 1; dsimp only [m₂]; ring
      have hEd_val : ((E₀ d : ℂˣ) : ℂ) =
          qRoot q₀ * qPow (gen 1) q₁ * qPow (N : ℂ) q₂ := by
        dsimp only [E₀]
        rw [Units.coe_prod, Fin.prod_univ_three]
        simp [U, qRootUnit, qPowUnit, towerEv, towerXn, q₀, q₁, q₂, mul_assoc]
      have hEd1 : ((E₀ d : ℂˣ) : ℂ) = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) hEz1
      have hpow_eq1 : (gen 1) ^ m₁ * (N : ℂ) ^ m₂ = 1 := by
        have hp := congrArg (fun w : ℂ => w ^ M) hEd1
        rw [hEd_val, one_pow, mul_pow, mul_pow, hroot_M, one_mul, hpow1, hpow2] at hp
        exact hp
      let posZ : ℤ → ℕ := fun u => u.toNat
      let negZ : ℤ → ℕ := fun u => (-u).toNat
      have zpow_split : ∀ {x : ℂ} (_ : x ≠ 0) (u : ℤ), x ^ u = x ^ posZ u / x ^ negZ u := by
        intro x hx u
        have hu : (posZ u : ℤ) - (negZ u : ℤ) = u := by dsimp only [posZ, negZ]; omega
        conv_lhs => rw [← hu]
        rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]
      rw [zpow_split (hgen_ne 1) m₁, zpow_split hN_ne_C m₂] at hpow_eq1
      have hd1 : (gen 1) ^ negZ m₁ ≠ 0 := pow_ne_zero _ (hgen_ne 1)
      have hd2 : (N : ℂ) ^ negZ m₂ ≠ 0 := pow_ne_zero _ hN_ne_C
      have hclear : (N : ℂ) ^ posZ m₂ * (gen 1) ^ posZ m₁ =
          (N : ℂ) ^ negZ m₂ * (gen 1) ^ negZ m₁ := by
        have hmul := congrArg (fun u => u * ((gen 1) ^ negZ m₁ * (N : ℂ) ^ negZ m₂)) hpow_eq1
        field_simp [hd1, hd2] at hmul
        linear_combination hmul
      let NB : ↥B₀ := (N : ↥B₀)
      let Q : Polynomial ↥B₀ :=
        Polynomial.C (NB ^ posZ m₂) * Polynomial.X ^ posZ m₁ -
        Polynomial.C (NB ^ negZ m₂) * Polynomial.X ^ negZ m₁
      have hQ_eval : Polynomial.aeval (gen 1) Q = 0 := by
        dsimp only [Q]
        simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        have hNB : (algebraMap ↥B₀ ℂ NB) = (N : ℂ) := by simp [NB]
        simp only [hNB]
        exact sub_eq_zero.mpr hclear
      have hQ_zero : Q = 0 := by
        by_contra hne
        exact (hgen.transcendental 1) ⟨Q, hne, hQ_eval⟩
      have hQ_all : ∀ w : ℂ,
          (N : ℂ) ^ posZ m₂ * w ^ posZ m₁ = (N : ℂ) ^ negZ m₂ * w ^ negZ m₁ := by
        intro w
        have hw0 : Polynomial.aeval w Q = 0 := by rw [hQ_zero, map_zero]
        dsimp only [Q] at hw0
        simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hw0
        have hNB : (algebraMap ↥B₀ ℂ NB) = (N : ℂ) := by simp [NB]
        simp only [hNB] at hw0
        exact sub_eq_zero.mp hw0
      have hm₁ : m₁ = 0 := by
        by_contra hm₁_ne
        have hev0 := hQ_all 0
        rcases lt_or_gt_of_ne hm₁_ne with hlt | hgt
        · have hp1 : posZ m₁ = 0 := by dsimp only [posZ]; omega
          have hn1 : 0 < negZ m₁ := by dsimp only [negZ]; omega
          simp only [hp1, pow_zero, mul_one, zero_pow hn1.ne', mul_zero] at hev0
          exact pow_ne_zero _ hN_ne_C hev0
        · have hp1 : 0 < posZ m₁ := by dsimp only [posZ]; omega
          have hn1 : negZ m₁ = 0 := by dsimp only [negZ]; omega
          simp only [hn1, pow_zero, mul_one, zero_pow hp1.ne', mul_zero] at hev0
          exact pow_ne_zero _ hN_ne_C hev0.symm
      have hm₂ : m₂ = 0 := by
        by_contra hm₂_ne
        have hev1 := hQ_all 1
        simp only [one_pow, mul_one] at hev1
        have hevR : (N : ℝ) ^ posZ m₂ = (N : ℝ) ^ negZ m₂ := by exact_mod_cast hev1
        have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
        rcases lt_or_gt_of_ne hm₂_ne with hlt | hgt
        · have hp2 : posZ m₂ = 0 := by dsimp only [posZ]; omega
          have hn2 : 0 < negZ m₂ := by dsimp only [negZ]; omega
          rw [hp2, pow_zero] at hevR
          exact (one_lt_pow₀ hN_gt1 hn2.ne').ne hevR
        · have hp2 : 0 < posZ m₂ := by dsimp only [posZ]; omega
          have hn2 : negZ m₂ = 0 := by dsimp only [negZ]; omega
          rw [hn2, pow_zero] at hevR
          exact (one_lt_pow₀ hN_gt1 hp2.ne').ne' hevR
      have hM_neQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have hq₁ : q₁ = 0 := by
        have hMq1 : (M : ℚ) * q₁ = (m₁ : ℚ) := by
          dsimp only [M, m₁]; push_cast
          have hq := Rat.mul_den_eq_num q₁
          linear_combination (2 * (q₀.den : ℚ) * (q₂.den : ℚ)) * hq
        rw [hm₁, Int.cast_zero] at hMq1
        exact (mul_eq_zero.mp hMq1).resolve_left hM_neQ
      have hq₂ : q₂ = 0 := by
        have hMq2 : (M : ℚ) * q₂ = (m₂ : ℚ) := by
          dsimp only [M, m₂]; push_cast
          have hq := Rat.mul_den_eq_num q₂
          linear_combination (2 * (q₀.den : ℚ) * (q₁.den : ℚ)) * hq
        rw [hm₂, Int.cast_zero] at hMq2
        exact (mul_eq_zero.mp hMq2).resolve_left hM_neQ
      have hd_eq : d = q₀ • bD₀ 0 := by
        have hrepr := (bD₀.sum_repr d).symm
        rw [Fin.sum_univ_three] at hrepr
        change d = q₀ • bD₀ 0 + q₁ • bD₀ 1 + q₂ • bD₀ 2 at hrepr
        rw [hq₁, hq₂, zero_smul, zero_smul, add_zero, add_zero] at hrepr
        exact hrepr
      have hroot1 : qRoot q₀ = 1 := by
        have h1 : E₀ d = U 0 q₀ := by rw [hd_eq, hE₀_single]
        have h2 : ((U 0 q₀ : ℂˣ) : ℂ) = 1 := by rw [← h1]; exact hEd1
        simpa [U, qRootUnit] using h2
      have hy0_eq : y_C 0 = Complex.I * gen 1 := by simp [y_C, towerY, towerXn]
      obtain ⟨k, hk⟩ := (qRoot_eq_one_iff _).mp hroot1
      refine ⟨k, ?_⟩
      have hval := congrArg (Subtype.val : D₀ → ℂ) hd_eq
      change z = q₀ • (bD₀ 0 : ℂ) at hval
      rw [hbD₀_val 0, hy0_eq, hk, Rat.smul_def] at hval
      push_cast at hval
      linear_combination hval
    · rintro ⟨k, rfl⟩
      have hy0_eq : y_C 0 = Complex.I * gen 1 := by simp [y_C, towerY, towerXn]
      have hz0 : (k : ℂ) * (2 * Complex.I * gen 1) ∈ D₀ := by
        have hsmul : ((2 * k : ℤ) : ℚ) • y_C 0 = (k : ℂ) * (2 * Complex.I * gen 1) := by
          rw [hy0_eq, Rat.smul_def]; push_cast; ring
        rw [← hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      refine ⟨hz0, ?_⟩
      have hd_eq : (⟨(k : ℂ) * (2 * Complex.I * gen 1), hz0⟩ : D₀) =
          ((2 * (k : ℚ)) : ℚ) • bD₀ 0 := by
        apply Subtype.ext
        change (k : ℂ) * (2 * Complex.I * gen 1) = (2 * (k : ℚ) : ℚ) • (bD₀ 0 : ℂ)
        rw [hbD₀_val 0, hy0_eq, Rat.smul_def]
        push_cast; ring
      change E₀ ⟨(k : ℂ) * (2 * Complex.I * gen 1), hz0⟩ = 1
      rw [hd_eq, hE₀_single]
      apply Units.ext
      change ((U 0 (2 * (k : ℚ)) : ℂˣ) : ℂ) = 1
      simp only [U, qRootUnit]
      exact (qRoot_eq_one_iff _).mpr ⟨k, rfl⟩
  exact ⟨gen, P₀, hy, hgen, rfl, hy_ind, rfl, hE_basis, hker_seed⟩

/-- **Same-Field Lock-3 Non-Transfer for `π^π = N` (Uniform `N ≥ 2`):**
On a single countable algebraically closed characteristic-zero field `K`, there exist two surjective
exponential homomorphisms `E₁, E₂ : K → Kˣ` with identical cyclic kernel `2 * i_K * π_K * ℤ`
(and `(K, E₁)` satisfying `Strong4EFull`, `6E`, `GS`, `HL`, `AIL`, and `ExpFieldSchanuelLe K E₁ 2`)
such that:
- `E₁` and `E₂` agree identically on all of `algebraicClosure ℚ K`,
- `E₁(i_K * π_K) = E₂(i_K * π_K) = -1` and `E₁(ℓ_K) = E₂(ℓ_K) = π_K`,
- `E₁(π_K * ℓ_K) = N` (`π_K ^ π_K = N` in `(K, E₁)`),
- YET `E₂(π_K * ℓ_K) ≠ N` (in fact `E₂(π_K * ℓ_K) = N * π_K`, transcendental over `ℚ`). -/
theorem lock3_same_field_non_transfer_pipi_general (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (τ₁ τ₂ i_K π_K ℓ_K : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₁) ∧
      (∀ z : K, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₂) ∧
      τ₁ = 2 * i_K * π_K ∧ τ₂ = 2 * i_K * π_K ∧
      SatisfiesStrongFourExpFull K E₁ ∧ SatisfiesSixExp K E₁ ∧
      SatisfiesGelfondSchneider K E₁ ∧ SatisfiesHermiteLindemann K E₁ ∧
      SatisfiesAIL K E₁ ∧ ExpFieldSchanuelLe K E₁ 2 ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧ Transcendental ℚ (π_K * ℓ_K) ∧
      AlgebraicIndependent ℚ ![ℓ_K, π_K] ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ (i_K * π_K) : Kˣ) : K) = -1 ∧ ((E₂ (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E₁ ℓ_K : Kˣ) : K) = π_K ∧ ((E₂ ℓ_K : Kˣ) : K) = π_K ∧
      ((E₁ (π_K * ℓ_K) : Kˣ) : K) = (N : K) ∧
      ((E₁ (((E₁ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) = (N : K) ∧
      ((E₂ (π_K * ℓ_K) : Kˣ) : K) = (N : K) * π_K ∧
      Transcendental ℚ ((E₂ (π_K * ℓ_K) : Kˣ) : K) ∧
      ((E₂ (π_K * ℓ_K) : Kˣ) : K) ≠ (N : K) ∧
      ((E₂ (((E₂ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) ≠ (N : K) := by
  classical
  have hN_ne : N ≠ 0 := by omega
  obtain ⟨gen, P₀, hy, hgen, hF, hy_ind, hD, hE, hker_seed⟩ :=
    exists_tower_seed_height2_with_ker N hN
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  let E₁ : K → Kˣ := elaExp P₀
  have h0 : E₁ 0 = 1 := elaExp_zero P₀
  have hadd : ∀ a b : K, E₁ (a + b) = E₁ a * E₁ b := elaExp_add P₀
  have hsurj : Function.Surjective E₁ := elaExp_surjective P₀
  have hF_le : P₀.F ≤ K_sub := elaChain_F_le_elaField P₀ 0
  have hgenF : ∀ r, gen r ∈ P₀.F := by
    rw [hF]; exact fun r => le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩)
  have hIF : Complex.I ∈ P₀.F := by
    apply P₀.hF_algCl
    refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
    intro h0; have := congrArg (fun p : Polynomial ↥P₀.F => p.eval 0) h0; simp at this
  let i_K : K := ⟨Complex.I, hF_le hIF⟩
  let g : Fin 2 → K := fun r => ⟨gen r, hF_le (hgenF r)⟩
  let ℓ_K : K := g 0
  let π_K : K := g 1
  have hi_sq : i_K ^ (2 : ℕ) = -1 := Subtype.ext Complex.I_sq
  have hi_alg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  let fK : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubalgebra.toSubmodule
  have hfK_inj : Function.Injective fK := Subtype.val_injective
  have hval : ∀ j, ((towerY i_K g j : K) : ℂ) = towerY Complex.I gen j := fun j =>
    towerY_map K_sub.val i_K g j
  have hfy : fK ∘ towerY i_K g = towerY Complex.I gen := funext hval
  have hDspan : P₀.D = (Submodule.span ℚ (Set.range (towerY i_K g))).map fK := by
    rw [hD, Submodule.map_span, ← Set.range_comp, hfy]
  let D₀ : Submodule ℚ K := P₀.D.comap (Submodule.subtype (elaField P₀).toSubmodule)
  have hD₀_eq : D₀ = Submodule.span ℚ (Set.range (towerY i_K g)) := by
    change P₀.D.comap fK = _
    rw [hDspan]
    exact Submodule.comap_map_eq_of_injective hfK_inj _
  have hyK_ind : LinearIndependent ℚ (towerY i_K g) :=
    LinearIndependent.of_comp fK (hfy ▸ hy_ind)
  have hEv : ∀ j, ((E₁ (towerY i_K g j) : Kˣ) : K) = towerEv (N : K) g j := by
    intro j
    apply Subtype.ext
    have hx : ((towerY i_K g j : K) : ℂ) ∈ (elaChain P₀ 0).D := by rw [hval]; exact hy j
    change ((elaExpC P₀ (towerY i_K g j) : ℂˣ) : ℂ) = _
    rw [elaExpC_eq_stage P₀ _ 0 hx]
    have h1 : ((elaChain P₀ 0).E ⟨_, hx⟩ : ℂˣ) = P₀.E ⟨_, hy j⟩ := by
      congr 1; exact Subtype.ext (hval j)
    rw [h1, hE j]
    have h2 := towerEv_map K_sub.val (N : K) g j
    simp only [map_intCast] at h2
    exact h2.symm
  have hpred : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E₁ x.1) V le_top :=
    fun V hV hnot =>
      ela_predim_avoiding P₀ (tower_predim_proper 0 N hN_ne gen P₀ hy hgen hy_ind hD hE) V hV hnot
  have hE0 : ((E₁ (i_K * π_K) : Kˣ) : K) = -1 := by
    simpa [towerY, towerEv, towerXn, π_K] using hEv 0
  have hE1 : ((E₁ ℓ_K : Kˣ) : K) = π_K := by
    simpa [towerY, towerEv, towerXn, ℓ_K, π_K] using hEv 1
  have hE2 : ((E₁ (π_K * ℓ_K) : Kˣ) : K) = (N : K) := by
    simpa [towerY, towerEv, towerXn, ℓ_K, π_K] using hEv 2
  let τ₁ : K := 2 * i_K * π_K
  have hker₁ : ∀ x : K, E₁ x = 1 ↔ ∃ k : ℤ, x = (k : K) * τ₁ := by
    intro x
    rw [elaExp_ker P₀, hker_seed x.1]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, Subtype.ext hk⟩, fun ⟨k, hk⟩ => ⟨k, congrArg Subtype.val hk⟩⟩
  let lam₃ : Fin 3 → K := ![i_K * π_K, ℓ_K, π_K * ℓ_K]
  have hy_eq : towerY i_K g = lam₃ := by
    ext j; fin_cases j <;> simp [lam₃, towerY, towerXn, ℓ_K, π_K]
  have hlam3_li : LinearIndependent ℚ lam₃ := hy_eq ▸ hyK_ind
  let lam₂ : Fin 2 → K := ![i_K * π_K, ℓ_K]
  have hlam2_comp : lam₂ = lam₃ ∘ Fin.castSucc := by ext j; fin_cases j <;> rfl
  have hlam2_li : LinearIndependent ℚ lam₂ := by
    rw [hlam2_comp]; exact hlam3_li.comp Fin.castSucc (Fin.castSucc_injective 2)
  have hV3_eq_D₀ : D₀ = Submodule.span ℚ (Set.range lam₃) := by rw [hD₀_eq, hy_eq]
  have hrankD : Module.finrank ℚ D₀ = 3 := by
    rw [hV3_eq_D₀, finrank_span_eq_card hlam3_li, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hUp2 : SatisfiesSchanuelPredimUpTo K E₁ 2 :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E₁ D₀ (by omega) hpred
  have hSle2 : ExpFieldSchanuelLe K E₁ 2 := schanuelTuple_of_predimUpTo h0 hadd hUp2
  have hg_indQ : AlgebraicIndependent ℚ g :=
    AlgebraicIndependent.of_comp K_sub.val
      (hgen.restrictScalars (algebraMap ℚ ↥(algCl (⊥ : IntermediateField ℚ ℂ))).injective)
  have hπ_tr : Transcendental ℚ π_K := hg_indQ.transcendental 1
  have : IsAlgClosed K := isAlgClosed_elaField P₀
  have hi0 : i_K ≠ 0 := by intro h0i; rw [h0i] at hi_sq; norm_num at hi_sq
  have hLWQ : SatisfiesLWOverQBar K E₁ :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E₁ h0 hadd D₀
      ⟨lam₃ 0, hV3_eq_D₀ ▸ Submodule.subset_span ⟨0, rfl⟩,
        by simpa [lam₃] using transcendental_mul_of_isAlgebraic hi_alg hi0 hπ_tr⟩ hpred
  have hAIL : SatisfiesAIL K E₁ :=
    satisfiesAIL_of_predim_avoiding_subspace E₁ h0 hadd D₀
      ⟨lam₃ 1, hV3_eq_D₀ ▸ Submodule.subset_span ⟨1, rfl⟩, by simpa [lam₃, hE1] using hπ_tr⟩ hpred
  obtain ⟨_, hHL, hGS, _, _, _, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E₁ := strongFourExpFull_of_ail h0 hadd hAIL
  -- Derive `AlgebraicIndependent ℚ ![ℓ_K, π_K]` and `AlgebraicIndependent ↥(algebraicClosure ℚ K) ![ℓ_K, π_K]`
  -- from `hSle2` at `lam₂ = ![i_K * π_K, ℓ_K]`.
  let g₂ : Fin 2 → K := ![ℓ_K, π_K]
  let G₂ : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g₂)
  have hℓG₂ : ℓ_K ∈ G₂ := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hπG₂ : π_K ∈ G₂ := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmemG₂ : ∀ z ∈ G₂, IsAlgebraic ↥G₂ z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G₂) (A := K) ⟨z, hz⟩
  have halg₂ : ∀ x ∈ Set.range lam₂ ∪ Set.range (fun i => ((E₁ (lam₂ i) : Kˣ) : K)),
      IsAlgebraic ↥G₂ x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact (hi_alg.tower_top ↥G₂).mul (hmemG₂ _ hπG₂)
      · exact hmemG₂ _ hℓG₂
    · fin_cases j
      · change IsAlgebraic ↥G₂ ((E₁ (i_K * π_K) : Kˣ) : K)
        rw [hE0]; exact hmemG₂ _ (G₂.neg_mem G₂.one_mem)
      · change IsAlgebraic ↥G₂ ((E₁ ℓ_K : Kˣ) : K)
        rw [hE1]; exact hmemG₂ _ hπG₂
  have htr_ge2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ G₂ :=
    (hSle2 2 le_rfl lam₂ hlam2_li).trans (trdeg_adjoin_le_of_forall_isAlgebraic G₂ halg₂)
  have hindQ : AlgebraicIndependent ℚ g₂ :=
    algIndep_of_card_le_trdeg_adjoin g₂ htr_ge2
  have htr_algCl :
      (2 : Cardinal) ≤
        Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin (E := K) ↥(algebraicClosure ℚ K) (Set.range g₂)) := by
    rw [PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq (F := K) (Set.range g₂)]
    exact htr_ge2
  have hindQBar : AlgebraicIndependent ↥(algebraicClosure ℚ K) g₂ :=
    algIndep_of_card_le_trdeg_adjoin g₂ htr_algCl
  have hπℓ_tr : Transcendental ℚ (π_K * ℓ_K) :=
    transcendental_mul_of_algIndep_pair hindQ
  -- Construct the `ℚ`-linear unipotent shear along `ℓ_K` fixing `ℚ̄`, `i_K * π_K`, `ℓ_K`.
  have hnot_mem : π_K * ℓ_K ∉ lock3PiPiFixedSubspace K i_K π_K ℓ_K :=
    pi_mul_ell_not_mem_lock3PiPiFixedSubspace hi_sq hindQBar
  obtain ⟨f, hf_zero, hf_one⟩ :=
    exists_rat_linear_functional_vanishing_on_subspace
      (lock3PiPiFixedSubspace K i_K π_K ℓ_K) hnot_mem
  have hmem_qbar : ∀ x ∈ algebraicClosure ℚ K, x ∈ lock3PiPiFixedSubspace K i_K π_K ℓ_K :=
    fun _ hx => Submodule.mem_sup_left (Submodule.mem_sup_left hx)
  have hmem_iπ : i_K * π_K ∈ lock3PiPiFixedSubspace K i_K π_K ℓ_K :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (i_K * π_K)))
  have hmem_ℓ : ℓ_K ∈ lock3PiPiFixedSubspace K i_K π_K ℓ_K :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self ℓ_K)
  have hf_qbar : ∀ x ∈ algebraicClosure ℚ K, f x = 0 := fun x hx => hf_zero x (hmem_qbar x hx)
  have hf_iπ : f (i_K * π_K) = 0 := hf_zero (i_K * π_K) hmem_iπ
  have hf_ℓ : f ℓ_K = 0 := hf_zero ℓ_K hmem_ℓ
  have hf_τ₁ : f τ₁ = 0 := by
    have hsmul : τ₁ = (2 : ℚ) • (i_K * π_K) := by
      dsimp [τ₁]
      rw [Rat.smul_def]
      push_cast
      ring
    rw [hsmul, f.map_smul, hf_iπ, smul_zero]
  obtain ⟨hE₂_0, hE₂_add, hE₂_surj, hE₂_ker, hE₂_fix⟩ :=
    shear_exp_hom_data E₁ h0 hadd hsurj τ₁ hker₁ f ℓ_K hf_ℓ
  let E₂ : K → Kˣ := fun x => E₁ (x + (f x : K) * ℓ_K)
  let τ₂ : K := τ₁ - (f τ₁ : K) * ℓ_K
  have hτ₂_eq : τ₂ = 2 * i_K * π_K := by
    dsimp [τ₂, τ₁]
    rw [hf_τ₁]
    simp
  have hagree_qbar : ∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x := fun x hx =>
    (hE₂_fix x (hf_qbar x hx)).symm
  have hE₂_iπ : ((E₂ (i_K * π_K) : Kˣ) : K) = -1 := by
    rw [show E₂ (i_K * π_K) = E₁ (i_K * π_K) from hE₂_fix _ hf_iπ, hE0]
  have hE₂_ℓ : ((E₂ ℓ_K : Kˣ) : K) = π_K := by
    rw [show E₂ ℓ_K = E₁ ℓ_K from hE₂_fix _ hf_ℓ, hE1]
  have hE₁_nested : ((E₁ (((E₁ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) = (N : K) := by
    rw [hE1, hE2]
  have hE₂_val : ((E₂ (π_K * ℓ_K) : Kˣ) : K) = (N : K) * π_K := by
    have harg : π_K * ℓ_K + (f (π_K * ℓ_K) : K) * ℓ_K = π_K * ℓ_K + ℓ_K := by
      rw [hf_one]
      simp
    change ((E₁ (π_K * ℓ_K + (f (π_K * ℓ_K) : K) * ℓ_K) : Kˣ) : K) = (N : K) * π_K
    rw [harg, hadd, Units.val_mul, hE2, hE1]
  obtain ⟨hE₂_tr, hE₂_ne⟩ := transcendental_intCast_mul_of_transcendental hN_ne hπ_tr
  have hE₂_ne_N : ((E₂ (π_K * ℓ_K) : Kˣ) : K) ≠ (N : K) := by
    rw [hE₂_val]
    exact hE₂_ne
  have hE₂_nested_ne : ((E₂ (((E₂ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) ≠ (N : K) := by
    rw [hE₂_ℓ]
    exact hE₂_ne_N
  exact ⟨K, inferInstance, inferInstance, inferInstance, countable_elaField P₀,
    E₁, E₂, τ₁, τ₂, i_K, π_K, ℓ_K,
    h0, hadd, hsurj, hE₂_0, hE₂_add, hE₂_surj, hker₁, hE₂_ker, rfl, hτ₂_eq,
    hS4F, h6, hGS, hHL, hAIL, hSle2, hi_sq, hπ_tr, hπℓ_tr, hindQ, hagree_qbar,
    hE0, hE₂_iπ, hE1, hE₂_ℓ, hE2, hE₁_nested, hE₂_val, hE₂_val ▸ hE₂_tr,
    hE₂_ne_N, hE₂_nested_ne⟩

/-- **Same-Field Lock-3 Non-Transfer for `π^π = 36` (`lock3_same_field_non_transfer_pipi`):**
Specialization of `lock3_same_field_non_transfer_pipi_general` at `N = 36`. -/
theorem lock3_same_field_non_transfer_pipi :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (τ₁ τ₂ i_K π_K ℓ_K : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₁) ∧
      (∀ z : K, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₂) ∧
      τ₁ = 2 * i_K * π_K ∧ τ₂ = 2 * i_K * π_K ∧
      SatisfiesStrongFourExpFull K E₁ ∧ SatisfiesSixExp K E₁ ∧
      SatisfiesGelfondSchneider K E₁ ∧ SatisfiesHermiteLindemann K E₁ ∧
      SatisfiesAIL K E₁ ∧ ExpFieldSchanuelLe K E₁ 2 ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧ Transcendental ℚ (π_K * ℓ_K) ∧
      AlgebraicIndependent ℚ ![ℓ_K, π_K] ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ (i_K * π_K) : Kˣ) : K) = -1 ∧ ((E₂ (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E₁ ℓ_K : Kˣ) : K) = π_K ∧ ((E₂ ℓ_K : Kˣ) : K) = π_K ∧
      ((E₁ (π_K * ℓ_K) : Kˣ) : K) = (36 : K) ∧
      ((E₁ (((E₁ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) = (36 : K) ∧
      ((E₂ (π_K * ℓ_K) : Kˣ) : K) = (36 : K) * π_K ∧
      Transcendental ℚ ((E₂ (π_K * ℓ_K) : Kˣ) : K) ∧
      ((E₂ (π_K * ℓ_K) : Kˣ) : K) ≠ (36 : K) ∧
      ((E₂ (((E₂ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) ≠ (36 : K) := by
  simpa using lock3_same_field_non_transfer_pipi_general 36 (by decide)

/-- **Two-Field Lock-3 Non-Transfer for `π^π = N` (Uniform `N ≥ 2`):**
Two-field `(QBar, K₁, K₂, σ : K₁ ≃ₐ[QBar] K₂)` formulation matching `E₁, E₂` on `QBar`,
at `i₀ * π_K`, and at `ℓ_K`, yet `E₁(π_K * ℓ_K) = N` while `E₂(σ π_K * σ ℓ_K) ≠ N`. -/
theorem lock3_two_exp_fields_non_transfer_pipi_general (N : ℤ) (hN : 2 ≤ N) :
    ∃ (QBar K₁ K₂ : Type) (_ : Field QBar) (_ : CharZero QBar) (_ : Algebra.IsAlgebraic ℚ QBar)
      (_ : Field K₁) (_ : CharZero K₁) (_ : IsAlgClosed K₁) (_ : Countable K₁)
      (_ : Field K₂) (_ : CharZero K₂) (_ : IsAlgClosed K₂) (_ : Countable K₂)
      (_ : Algebra QBar K₁) (_ : Algebra QBar K₂)
      (σ : K₁ ≃ₐ[QBar] K₂) (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
      (τ₁ : K₁) (τ₂ : K₂) (i₀ : QBar) (π_K ℓ_K : K₁),
      E₁ 0 = 1 ∧ (∀ a b : K₁, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K₂, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K₁, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K₁) * τ₁) ∧
      (∀ z : K₂, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K₂) * τ₂) ∧
      i₀ ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      (∀ a : QBar,
        ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
          σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁)) ∧
      ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1 ∧
      ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1 ∧
      ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K ∧ ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K ∧
      ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = (N : K₁) ∧
      ((E₁ (((E₁ ℓ_K : K₁ˣ) : K₁) * ℓ_K) : K₁ˣ) : K₁) = (N : K₁) ∧
      ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) ≠ (N : K₂) ∧
      ((E₂ (((E₂ (σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) ≠ (N : K₂) := by
  obtain ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, τ₁, τ₂, i_K, π_K, ℓ_K,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hker₁, hker₂, _, _,
    _, _, _, _, _, _, hi_sq, hπ_tr, _, _, hagree,
    hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₁_nested, _, _, hE₂_ne, hE₂_nested⟩ :=
    lock3_same_field_non_transfer_pipi_general N hN
  let QBar : Type := ↥(algebraicClosure ℚ K)
  have hi_alg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  let i₀ : QBar := ⟨i_K, (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hi_alg⟩
  have hi₀_sq : i₀ ^ (2 : ℕ) = -1 := Subtype.ext hi_sq
  refine ⟨QBar, K, K, inferInstance, inferInstance, algebraicClosure.isAlgebraic ℚ K,
    iF, iCZ, iAC, iCnt, iF, iCZ, iAC, iCnt, inferInstance, inferInstance,
    AlgEquiv.refl, E₁, E₂, τ₁, τ₂, i₀, π_K, ℓ_K,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hker₁, hker₂, hi₀_sq, hπ_tr, ?_,
    hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₁_nested, hE₂_ne, hE₂_nested⟩
  intro a
  exact (congrArg Units.val (hagree a.1 a.2)).symm

/-- **Two-Field Lock-3 Non-Transfer for `π^π = 36` (`lock3_two_exp_fields_non_transfer_pipi`):**
Specialization of `lock3_two_exp_fields_non_transfer_pipi_general` at `N = 36`. -/
theorem lock3_two_exp_fields_non_transfer_pipi :
    ∃ (QBar K₁ K₂ : Type) (_ : Field QBar) (_ : CharZero QBar) (_ : Algebra.IsAlgebraic ℚ QBar)
      (_ : Field K₁) (_ : CharZero K₁) (_ : IsAlgClosed K₁) (_ : Countable K₁)
      (_ : Field K₂) (_ : CharZero K₂) (_ : IsAlgClosed K₂) (_ : Countable K₂)
      (_ : Algebra QBar K₁) (_ : Algebra QBar K₂)
      (σ : K₁ ≃ₐ[QBar] K₂) (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
      (τ₁ : K₁) (τ₂ : K₂) (i₀ : QBar) (π_K ℓ_K : K₁),
      E₁ 0 = 1 ∧ (∀ a b : K₁, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K₂, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K₁, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K₁) * τ₁) ∧
      (∀ z : K₂, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K₂) * τ₂) ∧
      i₀ ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      (∀ a : QBar,
        ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
          σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁)) ∧
      ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1 ∧
      ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1 ∧
      ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K ∧ ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K ∧
      ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = (36 : K₁) ∧
      ((E₁ (((E₁ ℓ_K : K₁ˣ) : K₁) * ℓ_K) : K₁ˣ) : K₁) = (36 : K₁) ∧
      ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) ≠ (36 : K₂) ∧
      ((E₂ (((E₂ (σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) ≠ (36 : K₂) := by
  simpa using lock3_two_exp_fields_non_transfer_pipi_general 36 (by decide)

/-! ## Section 2: Formal Lock-3 Non-Transfer Barrier for `${}^4 π = N` -/

/-- **Abstract Two-Field Lock-3 Transfer Characterization for `${}^4 π = N` (`lock3_abstract_transfer_iff_tet4`):**
Across any `QBar`-fixing embedding `σ : K₁ →ₐ[QBar] K₂` matching `E` on `QBar`, at `i₀ * π_K`,
`ℓ_K`, `π_K * ℓ_K`, and `t₂ * ℓ_K` (all heights up to `^3 π`), the height-4 integrality identity
`E(t₃ * ℓ_K) = N` transfers from `(K₁, E₁)` to `(K₂, E₂)` if and only if `σ` intertwines `E₁` and
`E₂` at `t₃ * ℓ_K`. -/
theorem lock3_abstract_transfer_iff_tet4
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    {N : ℤ} {i₀ : QBar} {π_K ℓ_K t₂ t₃ : K₁}
    (_hQBar : ∀ a : QBar,
      ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁))
    (_hE_iπ : ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1 ∧
      ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1)
    (_hE_ℓ : ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K ∧ ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K)
    (_hE_πℓ : ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = t₂ ∧
      ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = σ t₂)
    (_hE_t₂ℓ : ((E₁ (t₂ * ℓ_K) : K₁ˣ) : K₁) = t₃ ∧
      ((E₂ (σ t₂ * σ ℓ_K) : K₂ˣ) : K₂) = σ t₃)
    (hid₁ : ((E₁ (t₃ * ℓ_K) : K₁ˣ) : K₁) = (N : K₁)) :
    (((E₂ (σ t₃ * σ ℓ_K) : K₂ˣ) : K₂) = (N : K₂)) ↔
      (((E₂ (σ (t₃ * ℓ_K)) : K₂ˣ) : K₂) =
        σ ((E₁ (t₃ * ℓ_K) : K₁ˣ) : K₁)) := by
  have harg : σ (t₃ * ℓ_K) = σ t₃ * σ ℓ_K := map_mul σ t₃ ℓ_K
  have hval : σ ((E₁ (t₃ * ℓ_K) : K₁ˣ) : K₁) = (N : K₂) := by
    rw [hid₁, map_intCast]
  rw [harg, hval]

/-- Nested 4-fold exponential form of `lock3_abstract_transfer_iff_tet4`:
`^4_{E₂}(σ π_K) = N ↔ E₂(σ(t₃ * ℓ_K)) = σ(E₁(t₃ * ℓ_K))`. -/
theorem lock3_abstract_transfer_iff_tet4_nested
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    {N : ℤ} {i₀ : QBar} {π_K ℓ_K t₂ t₃ : K₁}
    (hQBar : ∀ a : QBar,
      ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁))
    (hE_iπ : ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1 ∧
      ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1)
    (hE_ℓ : ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K ∧ ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K)
    (hE_πℓ : ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = t₂ ∧
      ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = σ t₂)
    (hE_t₂ℓ : ((E₁ (t₂ * ℓ_K) : K₁ˣ) : K₁) = t₃ ∧
      ((E₂ (σ t₂ * σ ℓ_K) : K₂ˣ) : K₂) = σ t₃)
    (hid₁ : ((E₁ (t₃ * ℓ_K) : K₁ˣ) : K₁) = (N : K₁)) :
    (((E₂ (((E₂ (((E₂ (((E₂ (σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) =
        (N : K₂)) ↔
      (((E₂ (σ (t₃ * ℓ_K)) : K₂ˣ) : K₂) =
        σ ((E₁ (t₃ * ℓ_K) : K₁ˣ) : K₁)) := by
  rw [hE_ℓ.2, hE_πℓ.2, hE_t₂ℓ.2]
  exact lock3_abstract_transfer_iff_tet4 σ E₁ E₂ hQBar hE_iπ hE_ℓ hE_πℓ hE_t₂ℓ hid₁

/-- The fixed `ℚ`-subspace `ℚ̄ + ℚ · (i_K * π_K) + ℚ · ℓ_K + ℚ · (π_K * ℓ_K) + ℚ · (t₂ * ℓ_K)`
preserved identically by the `${}^4 π = N` Lock-3 unipotent shear. -/
def lock3Tet4FixedSubspace (K : Type*) [Field K] [CharZero K] (i_K π_K ℓ_K t₂ : K) :
    Submodule ℚ K :=
  qbarSubmodule K ⊔ Submodule.span ℚ ({i_K * π_K} : Set K) ⊔ Submodule.span ℚ ({ℓ_K} : Set K) ⊔
    Submodule.span ℚ ({π_K * ℓ_K} : Set K) ⊔ Submodule.span ℚ ({t₂ * ℓ_K} : Set K)

private theorem t3_mul_ell_not_mem_lock3Tet4FixedSubspace
    {K : Type} [Field K] [CharZero K] {i_K π_K ℓ_K t₂ t₃ : K}
    (hi_sq : i_K ^ (2 : ℕ) = -1)
    (hind : AlgebraicIndependent ↥(algebraicClosure ℚ K) (![ℓ_K, π_K, t₂, t₃] : Fin 4 → K)) :
    t₃ * ℓ_K ∉ lock3Tet4FixedSubspace K i_K π_K ℓ_K t₂ := by
  intro hmem
  unfold lock3Tet4FixedSubspace at hmem
  obtain ⟨u₄, hu₄, w₄, hw₄, huw₄⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨u₃, hu₃, w₃, hw₃, huw₃⟩ := Submodule.mem_sup.mp hu₄
  obtain ⟨u₂, hu₂, w₂, hw₂, huw₂⟩ := Submodule.mem_sup.mp hu₃
  obtain ⟨u, hu, w₁, hw₁, huw₁⟩ := Submodule.mem_sup.mp hu₂
  obtain ⟨q₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨q₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  obtain ⟨q₃, rfl⟩ := Submodule.mem_span_singleton.mp hw₃
  obtain ⟨q₄, rfl⟩ := Submodule.mem_span_singleton.mp hw₄
  let F : IntermediateField ℚ K := algebraicClosure ℚ K
  have hi_alg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  have huF : u ∈ F := hu
  have hiF : i_K ∈ F := (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hi_alg
  have hq₁F : (q₁ : K) ∈ F := SubfieldClass.ratCast_mem F q₁
  have hq₂F : (q₂ : K) ∈ F := SubfieldClass.ratCast_mem F q₂
  have hq₃F : (q₃ : K) ∈ F := SubfieldClass.ratCast_mem F q₃
  have hq₄F : (q₄ : K) ∈ F := SubfieldClass.ratCast_mem F q₄
  let c₀ : ↥F := ⟨u, huF⟩
  let c₁ : ↥F := ⟨(q₂ : K), hq₂F⟩
  let c₂ : ↥F := ⟨(q₁ : K) * i_K, F.mul_mem hq₁F hiF⟩
  let c₃ : ↥F := ⟨(q₃ : K), hq₃F⟩
  let c₄ : ↥F := ⟨(q₄ : K), hq₄F⟩
  let P : MvPolynomial (Fin 4) ↥F :=
    MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 +
      MvPolynomial.C c₂ * MvPolynomial.X 1 +
      MvPolynomial.C c₃ * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.C c₄ * (MvPolynomial.X 0 * MvPolynomial.X 2) -
      MvPolynomial.X 0 * MvPolynomial.X 3
  have hcomb :
      u + (q₁ : K) * (i_K * π_K) + (q₂ : K) * ℓ_K + (q₃ : K) * (π_K * ℓ_K) +
          (q₄ : K) * (t₂ * ℓ_K) =
        t₃ * ℓ_K := by
    rw [← huw₁] at huw₂
    rw [← huw₂] at huw₃
    rw [← huw₃] at huw₄
    simpa [Rat.smul_def, add_assoc] using huw₄
  have haev :
      MvPolynomial.aeval (![ℓ_K, π_K, t₂, t₃] : Fin 4 → K) P = 0 := by
    have hx0 : MvPolynomial.aeval (![ℓ_K, π_K, t₂, t₃] : Fin 4 → K)
        (MvPolynomial.X 0 : MvPolynomial (Fin 4) ↥F) = ℓ_K := by simp
    have hx1 : MvPolynomial.aeval (![ℓ_K, π_K, t₂, t₃] : Fin 4 → K)
        (MvPolynomial.X 1 : MvPolynomial (Fin 4) ↥F) = π_K := by simp
    have hx2 : MvPolynomial.aeval (![ℓ_K, π_K, t₂, t₃] : Fin 4 → K)
        (MvPolynomial.X 2 : MvPolynomial (Fin 4) ↥F) = t₂ := by simp
    have hx3 : MvPolynomial.aeval (![ℓ_K, π_K, t₂, t₃] : Fin 4 → K)
        (MvPolynomial.X 3 : MvPolynomial (Fin 4) ↥F) = t₃ := by simp
    simp only [P, map_sub, map_add, map_mul, MvPolynomial.aeval_C, hx0, hx1, hx2, hx3]
    change u + (q₂ : K) * ℓ_K + ((q₁ : K) * i_K) * π_K + (q₃ : K) * (ℓ_K * π_K) +
      (q₄ : K) * (ℓ_K * t₂) - ℓ_K * t₃ = 0
    linear_combination hcomb
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P haev
  have hev_formula : ∀ x₀ x₁ x₂ x₃ : ↥F,
      MvPolynomial.eval (![x₀, x₁, x₂, x₃] : Fin 4 → ↥F) P =
        c₀ + c₁ * x₀ + c₂ * x₁ + c₃ * (x₀ * x₁) + c₄ * (x₀ * x₂) - x₀ * x₃ := by
    intro x₀ x₁ x₂ x₃
    have hx0 : MvPolynomial.eval (![x₀, x₁, x₂, x₃] : Fin 4 → ↥F) (MvPolynomial.X 0) = x₀ := by simp
    have hx1 : MvPolynomial.eval (![x₀, x₁, x₂, x₃] : Fin 4 → ↥F) (MvPolynomial.X 1) = x₁ := by simp
    have hx2 : MvPolynomial.eval (![x₀, x₁, x₂, x₃] : Fin 4 → ↥F) (MvPolynomial.X 2) = x₂ := by simp
    have hx3 : MvPolynomial.eval (![x₀, x₁, x₂, x₃] : Fin 4 → ↥F) (MvPolynomial.X 3) = x₃ := by simp
    simp only [P, map_sub, map_add, map_mul, MvPolynomial.eval_C, hx0, hx1, hx2, hx3]
  have h1000 : c₀ + c₁ = 0 := by
    have h := congrArg (MvPolynomial.eval (![1, 0, 0, 0] : Fin 4 → ↥F)) hP0
    rw [map_zero, hev_formula] at h
    simpa using h
  have h1001 : c₀ + c₁ - 1 = 0 := by
    have h := congrArg (MvPolynomial.eval (![1, 0, 0, 1] : Fin 4 → ↥F)) hP0
    rw [map_zero, hev_formula] at h
    simpa using h
  have h1_zero : (1 : ↥F) = 0 := by linear_combination h1000 - h1001
  exact one_ne_zero h1_zero

/-- **Same-Field Lock-3 Non-Transfer for `${}^4 π = N` (Uniform `N ≥ 2`):**
On a single countable algebraically closed characteristic-zero field `K`, there exist two surjective
exponential homomorphisms `E₁, E₂ : K → Kˣ` with identical cyclic kernel `2 * i_K * π_K * ℤ`
(and `(K, E₁)` satisfying `Strong4EFull`, `6E`, `GS`, `HL`, `AIL`, and `ExpFieldSchanuelLe K E₁ 4`)
such that:
- `E₁` and `E₂` agree identically on all of `algebraicClosure ℚ K`,
- `E₁` and `E₂` agree identically on the ENTIRE height-3 Euler–tetration chain
  `{i_K * π_K, ℓ_K, π_K * ℓ_K, t₂ * ℓ_K}` (same `e^{iπ} = -1`, same `π`, same `^2 π`, same `^3 π`),
- YET `E₁(t₃ * ℓ_K) = N` (`^4 π_K = N` in `(K, E₁)`) while `E₂(t₃ * ℓ_K) ≠ N` (in fact
  `E₂(t₃ * ℓ_K) = N * π_K`, transcendental over `ℚ`). -/
theorem lock3_same_field_non_transfer_tet4 (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (τ₁ τ₂ i_K π_K ℓ_K t₂ t₃ : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₁) ∧
      (∀ z : K, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₂) ∧
      τ₁ = 2 * i_K * π_K ∧ τ₂ = 2 * i_K * π_K ∧
      SatisfiesStrongFourExpFull K E₁ ∧ SatisfiesSixExp K E₁ ∧
      SatisfiesGelfondSchneider K E₁ ∧ SatisfiesHermiteLindemann K E₁ ∧
      SatisfiesAIL K E₁ ∧ ExpFieldSchanuelLe K E₁ 4 ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧ Transcendental ℚ (t₃ * ℓ_K) ∧
      AlgebraicIndependent ℚ ![ℓ_K, π_K, t₂, t₃] ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ (i_K * π_K) : Kˣ) : K) = -1 ∧ ((E₂ (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E₁ ℓ_K : Kˣ) : K) = π_K ∧ ((E₂ ℓ_K : Kˣ) : K) = π_K ∧
      ((E₁ (π_K * ℓ_K) : Kˣ) : K) = t₂ ∧ ((E₂ (π_K * ℓ_K) : Kˣ) : K) = t₂ ∧
      ((E₁ (t₂ * ℓ_K) : Kˣ) : K) = t₃ ∧ ((E₂ (t₂ * ℓ_K) : Kˣ) : K) = t₃ ∧
      ((E₁ (t₃ * ℓ_K) : Kˣ) : K) = (N : K) ∧
      ((E₁ (((E₁ (((E₁ (((E₁ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) * ℓ_K) : Kˣ) : K) * ℓ_K) : Kˣ) : K) = (N : K) ∧
      ((E₂ (t₃ * ℓ_K) : Kˣ) : K) = (N : K) * π_K ∧
      Transcendental ℚ ((E₂ (t₃ * ℓ_K) : Kˣ) : K) ∧
      ((E₂ (t₃ * ℓ_K) : Kˣ) : K) ≠ (N : K) ∧
      ((E₂ (((E₂ (((E₂ (((E₂ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) * ℓ_K) : Kˣ) : K) * ℓ_K) : Kˣ) : K) ≠ (N : K) := by
  classical
  have hN_ne : N ≠ 0 := by omega
  obtain ⟨K, iF, iCZ, iAC, iCnt, E₁, i_K, π_K, ℓ_K, t₂, t₃, D₀, y,
    h0, hadd, hsurj, hy0, hy1, hy2, hy3, hy4, hE0, hE1, hE2, hE3, hE4,
    hi_sq, hπ_tr, hli, hspan, hker_base, hpred⟩ :=
    PiTower.ExponentialFieldBarrier.t4_2 N hN
  rw [hy0] at hE0
  rw [hy1] at hE1
  rw [hy2] at hE2
  rw [hy3] at hE3
  rw [hy4] at hE4
  have hpred' : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E₁ x.1) V le_top :=
    fun V hV hle => (zilberPredim_round3_iff_round4 _ V le_top).1 (hpred V hV hle)
  have hrank : Module.finrank ℚ D₀ = 5 := finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hUp4 : SatisfiesSchanuelPredimUpTo K E₁ 4 :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E₁ D₀ (by omega) hpred'
  have hSle4 : ExpFieldSchanuelLe K E₁ 4 := schanuelTuple_of_predimUpTo h0 hadd hUp4
  have hi_alg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  have hAIL : SatisfiesAIL K E₁ :=
    satisfiesAIL_of_predim_avoiding_subspace E₁ h0 hadd D₀
      ⟨y 1, (y 1).2, by rw [hy1, hE1]; exact hπ_tr⟩ hpred'
  obtain ⟨_, hHL, hGS, _, _, _, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E₁ := strongFourExpFull_of_ail h0 hadd hAIL
  -- Derive `AlgebraicIndependent ↥(algebraicClosure ℚ K) ![ℓ_K, π_K, t₂, t₃]` from `hSle4`.
  have hyK_li : LinearIndependent ℚ (fun j : Fin 5 => (y j : K)) :=
    hli.map' D₀.subtype D₀.ker_subtype
  let lam₄ : Fin 4 → K := ![i_K * π_K, ℓ_K, π_K * ℓ_K, t₂ * ℓ_K]
  have hlam4_comp : lam₄ = (fun j : Fin 5 => (y j : K)) ∘ Fin.castSucc := by
    ext j
    fin_cases j <;> simp [lam₄, hy0, hy1, hy2, hy3]
  have hlam4_li : LinearIndependent ℚ lam₄ := by
    rw [hlam4_comp]
    exact hyK_li.comp Fin.castSucc (Fin.castSucc_injective 4)
  let g₄ : Fin 4 → K := ![ℓ_K, π_K, t₂, t₃]
  let G₄ : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g₄)
  have hℓG₄ : ℓ_K ∈ G₄ := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hπG₄ : π_K ∈ G₄ := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have ht₂G₄ : t₂ ∈ G₄ := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
  have ht₃G₄ : t₃ ∈ G₄ := IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩
  have hmemG₄ : ∀ z ∈ G₄, IsAlgebraic ↥G₄ z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G₄) (A := K) ⟨z, hz⟩
  have halg₄ : ∀ x ∈ Set.range lam₄ ∪ Set.range (fun j => ((E₁ (lam₄ j) : Kˣ) : K)),
      IsAlgebraic ↥G₄ x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact (hi_alg.tower_top ↥G₄).mul (hmemG₄ _ hπG₄)
      · exact hmemG₄ _ hℓG₄
      · exact hmemG₄ _ (G₄.mul_mem hπG₄ hℓG₄)
      · exact hmemG₄ _ (G₄.mul_mem ht₂G₄ hℓG₄)
    · fin_cases j
      · change IsAlgebraic ↥G₄ ((E₁ (i_K * π_K) : Kˣ) : K)
        rw [hE0]; exact hmemG₄ _ (G₄.neg_mem G₄.one_mem)
      · change IsAlgebraic ↥G₄ ((E₁ ℓ_K : Kˣ) : K)
        rw [hE1]; exact hmemG₄ _ hπG₄
      · change IsAlgebraic ↥G₄ ((E₁ (π_K * ℓ_K) : Kˣ) : K)
        rw [hE2]; exact hmemG₄ _ ht₂G₄
      · change IsAlgebraic ↥G₄ ((E₁ (t₂ * ℓ_K) : Kˣ) : K)
        rw [hE3]; exact hmemG₄ _ ht₃G₄
  have htr_ge4 : (4 : Cardinal) ≤ Algebra.trdeg ℚ G₄ :=
    (hSle4 4 le_rfl lam₄ hlam4_li).trans (trdeg_adjoin_le_of_forall_isAlgebraic G₄ halg₄)
  have hindQ : AlgebraicIndependent ℚ g₄ :=
    algIndep_of_card_le_trdeg_adjoin g₄ htr_ge4
  have htr_algCl :
      (4 : Cardinal) ≤
        Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin (E := K) ↥(algebraicClosure ℚ K) (Set.range g₄)) := by
    rw [PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq (F := K) (Set.range g₄)]
    exact htr_ge4
  have hindQBar : AlgebraicIndependent ↥(algebraicClosure ℚ K) g₄ :=
    algIndep_of_card_le_trdeg_adjoin g₄ htr_algCl
  have ht₃ℓ_tr : Transcendental ℚ (t₃ * ℓ_K) := by
    let pair : Fin 2 → K := ![ℓ_K, t₃]
    let ι : Fin 2 → Fin 4 := ![0, 3]
    have hι : Function.Injective ι := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | simp [ι] at hab
    have hcomp : g₄ ∘ ι = pair := by ext j; fin_cases j <;> rfl
    have hpair_ind : AlgebraicIndependent ℚ pair := hcomp ▸ hindQ.comp ι hι
    exact transcendental_mul_of_algIndep_pair hpair_ind
  -- Construct the `ℚ`-linear unipotent shear along `ℓ_K` fixing `ℚ̄` and `{i_K * π_K, ℓ_K, π_K * ℓ_K, t₂ * ℓ_K}`.
  have hnot_mem : t₃ * ℓ_K ∉ lock3Tet4FixedSubspace K i_K π_K ℓ_K t₂ :=
    t3_mul_ell_not_mem_lock3Tet4FixedSubspace hi_sq hindQBar
  obtain ⟨f, hf_zero, hf_one⟩ :=
    exists_rat_linear_functional_vanishing_on_subspace
      (lock3Tet4FixedSubspace K i_K π_K ℓ_K t₂) hnot_mem
  have hmem_qbar : ∀ x ∈ algebraicClosure ℚ K, x ∈ lock3Tet4FixedSubspace K i_K π_K ℓ_K t₂ :=
    fun _ hx => Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left hx)))
  have hmem_iπ : i_K * π_K ∈ lock3Tet4FixedSubspace K i_K π_K ℓ_K t₂ :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (i_K * π_K)))))
  have hmem_ℓ : ℓ_K ∈ lock3Tet4FixedSubspace K i_K π_K ℓ_K t₂ :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self ℓ_K)))
  have hmem_πℓ : π_K * ℓ_K ∈ lock3Tet4FixedSubspace K i_K π_K ℓ_K t₂ :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (π_K * ℓ_K)))
  have hmem_t₂ℓ : t₂ * ℓ_K ∈ lock3Tet4FixedSubspace K i_K π_K ℓ_K t₂ :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self (t₂ * ℓ_K))
  have hf_qbar : ∀ x ∈ algebraicClosure ℚ K, f x = 0 := fun x hx => hf_zero x (hmem_qbar x hx)
  have hf_iπ : f (i_K * π_K) = 0 := hf_zero (i_K * π_K) hmem_iπ
  have hf_ℓ : f ℓ_K = 0 := hf_zero ℓ_K hmem_ℓ
  have hf_πℓ : f (π_K * ℓ_K) = 0 := hf_zero (π_K * ℓ_K) hmem_πℓ
  have hf_t₂ℓ : f (t₂ * ℓ_K) = 0 := hf_zero (t₂ * ℓ_K) hmem_t₂ℓ
  let τ₁ : K := 2 * i_K * π_K
  have hker₁ : ∀ z : K, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₁ := hker_base
  have hf_τ₁ : f τ₁ = 0 := by
    have hsmul : τ₁ = (2 : ℚ) • (i_K * π_K) := by
      dsimp [τ₁]
      rw [Rat.smul_def]
      push_cast
      ring
    rw [hsmul, f.map_smul, hf_iπ, smul_zero]
  obtain ⟨hE₂_0, hE₂_add, hE₂_surj, hE₂_ker, hE₂_fix⟩ :=
    shear_exp_hom_data E₁ h0 hadd hsurj τ₁ hker₁ f ℓ_K hf_ℓ
  let E₂ : K → Kˣ := fun x => E₁ (x + (f x : K) * ℓ_K)
  let τ₂ : K := τ₁ - (f τ₁ : K) * ℓ_K
  have hτ₂_eq : τ₂ = 2 * i_K * π_K := by
    dsimp [τ₂, τ₁]
    rw [hf_τ₁]
    simp
  have hagree_qbar : ∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x := fun x hx =>
    (hE₂_fix x (hf_qbar x hx)).symm
  have hE₂_iπ : ((E₂ (i_K * π_K) : Kˣ) : K) = -1 := by
    rw [show E₂ (i_K * π_K) = E₁ (i_K * π_K) from hE₂_fix _ hf_iπ, hE0]
  have hE₂_ℓ : ((E₂ ℓ_K : Kˣ) : K) = π_K := by
    rw [show E₂ ℓ_K = E₁ ℓ_K from hE₂_fix _ hf_ℓ, hE1]
  have hE₂_πℓ : ((E₂ (π_K * ℓ_K) : Kˣ) : K) = t₂ := by
    rw [show E₂ (π_K * ℓ_K) = E₁ (π_K * ℓ_K) from hE₂_fix _ hf_πℓ, hE2]
  have hE₂_t₂ℓ : ((E₂ (t₂ * ℓ_K) : Kˣ) : K) = t₃ := by
    rw [show E₂ (t₂ * ℓ_K) = E₁ (t₂ * ℓ_K) from hE₂_fix _ hf_t₂ℓ, hE3]
  have hE₁_nested :
      ((E₁ (((E₁ (((E₁ (((E₁ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) * ℓ_K) : Kˣ) : K) * ℓ_K) : Kˣ) : K) =
        (N : K) := by
    rw [hE1, hE2, hE3, hE4]
  have hE₂_val : ((E₂ (t₃ * ℓ_K) : Kˣ) : K) = (N : K) * π_K := by
    have harg : t₃ * ℓ_K + (f (t₃ * ℓ_K) : K) * ℓ_K = t₃ * ℓ_K + ℓ_K := by
      rw [hf_one]
      simp
    change ((E₁ (t₃ * ℓ_K + (f (t₃ * ℓ_K) : K) * ℓ_K) : Kˣ) : K) = (N : K) * π_K
    rw [harg, hadd, Units.val_mul, hE4, hE1]
  obtain ⟨hE₂_tr, hE₂_ne⟩ := transcendental_intCast_mul_of_transcendental hN_ne hπ_tr
  have hE₂_ne_N : ((E₂ (t₃ * ℓ_K) : Kˣ) : K) ≠ (N : K) := by
    rw [hE₂_val]
    exact hE₂_ne
  have hE₂_nested_ne :
      ((E₂ (((E₂ (((E₂ (((E₂ ℓ_K : Kˣ) : K) * ℓ_K) : Kˣ) : K) * ℓ_K) : Kˣ) : K) * ℓ_K) : Kˣ) : K) ≠
        (N : K) := by
    rw [hE₂_ℓ, hE₂_πℓ, hE₂_t₂ℓ]
    exact hE₂_ne_N
  exact ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, τ₁, τ₂, i_K, π_K, ℓ_K, t₂, t₃,
    h0, hadd, hsurj, hE₂_0, hE₂_add, hE₂_surj, hker₁, hE₂_ker, rfl, hτ₂_eq,
    hS4F, h6, hGS, hHL, hAIL, hSle4, hi_sq, hπ_tr, ht₃ℓ_tr, hindQ, hagree_qbar,
    hE0, hE₂_iπ, hE1, hE₂_ℓ, hE2, hE₂_πℓ, hE3, hE₂_t₂ℓ, hE4, hE₁_nested,
    hE₂_val, hE₂_val ▸ hE₂_tr, hE₂_ne_N, hE₂_nested_ne⟩

/-- Concrete `N = 10` specialization of `lock3_same_field_non_transfer_tet4`. -/
theorem lock3_same_field_non_transfer_tet4_ten :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (τ₁ τ₂ i_K π_K ℓ_K t₂ t₃ : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₁) ∧
      (∀ z : K, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₂) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧ Transcendental ℚ (t₃ * ℓ_K) ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ (i_K * π_K) : Kˣ) : K) = -1 ∧ ((E₂ (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E₁ ℓ_K : Kˣ) : K) = π_K ∧ ((E₂ ℓ_K : Kˣ) : K) = π_K ∧
      ((E₁ (π_K * ℓ_K) : Kˣ) : K) = t₂ ∧ ((E₂ (π_K * ℓ_K) : Kˣ) : K) = t₂ ∧
      ((E₁ (t₂ * ℓ_K) : Kˣ) : K) = t₃ ∧ ((E₂ (t₂ * ℓ_K) : Kˣ) : K) = t₃ ∧
      ((E₁ (t₃ * ℓ_K) : Kˣ) : K) = (10 : K) ∧
      ((E₂ (t₃ * ℓ_K) : Kˣ) : K) ≠ (10 : K) := by
  obtain ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, τ₁, τ₂, i_K, π_K, ℓ_K, t₂, t₃,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hker₁, hker₂, _, _,
    _, _, _, _, _, _, hi_sq, hπ_tr, ht₃ℓ_tr, _, hagree,
    hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₂_πℓ, hE₁_t₂ℓ, hE₂_t₂ℓ, hE₁_t₃ℓ, _,
    _, _, hE₂_ne, _⟩ :=
    lock3_same_field_non_transfer_tet4 10 (by decide)
  exact ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, τ₁, τ₂, i_K, π_K, ℓ_K, t₂, t₃,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hker₁, hker₂,
    hi_sq, hπ_tr, ht₃ℓ_tr, hagree,
    hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₂_πℓ, hE₁_t₂ℓ, hE₂_t₂ℓ,
    by simpa using hE₁_t₃ℓ, by simpa using hE₂_ne⟩

/-- Concrete `N = 2` specialization of `lock3_same_field_non_transfer_tet4`. -/
theorem lock3_same_field_non_transfer_tet4_two :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (τ₁ τ₂ i_K π_K ℓ_K t₂ t₃ : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₁) ∧
      (∀ z : K, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₂) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧ Transcendental ℚ (t₃ * ℓ_K) ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ (i_K * π_K) : Kˣ) : K) = -1 ∧ ((E₂ (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E₁ ℓ_K : Kˣ) : K) = π_K ∧ ((E₂ ℓ_K : Kˣ) : K) = π_K ∧
      ((E₁ (π_K * ℓ_K) : Kˣ) : K) = t₂ ∧ ((E₂ (π_K * ℓ_K) : Kˣ) : K) = t₂ ∧
      ((E₁ (t₂ * ℓ_K) : Kˣ) : K) = t₃ ∧ ((E₂ (t₂ * ℓ_K) : Kˣ) : K) = t₃ ∧
      ((E₁ (t₃ * ℓ_K) : Kˣ) : K) = (2 : K) ∧
      ((E₂ (t₃ * ℓ_K) : Kˣ) : K) ≠ (2 : K) := by
  obtain ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, τ₁, τ₂, i_K, π_K, ℓ_K, t₂, t₃,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hker₁, hker₂, _, _,
    _, _, _, _, _, _, hi_sq, hπ_tr, ht₃ℓ_tr, _, hagree,
    hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₂_πℓ, hE₁_t₂ℓ, hE₂_t₂ℓ, hE₁_t₃ℓ, _,
    _, _, hE₂_ne, _⟩ :=
    lock3_same_field_non_transfer_tet4 2 (by decide)
  exact ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, τ₁, τ₂, i_K, π_K, ℓ_K, t₂, t₃,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hker₁, hker₂,
    hi_sq, hπ_tr, ht₃ℓ_tr, hagree,
    hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₂_πℓ, hE₁_t₂ℓ, hE₂_t₂ℓ,
    by simpa using hE₁_t₃ℓ, by simpa using hE₂_ne⟩

/-- **Two-Field Lock-3 Non-Transfer for `${}^4 π = N` (`lock3_two_exp_fields_non_transfer_tet4`):**
Two-field `(QBar, K₁, K₂, σ : K₁ ≃ₐ[QBar] K₂)` formulation matching `E₁, E₂` on `QBar` and on
the entire height-3 Euler–tetration chain `{i₀ * π_K, ℓ_K, π_K * ℓ_K, t₂ * ℓ_K}`, yet
`E₁(t₃ * ℓ_K) = N` while `E₂(σ t₃ * σ ℓ_K) ≠ N`. -/
theorem lock3_two_exp_fields_non_transfer_tet4 (N : ℤ) (hN : 2 ≤ N) :
    ∃ (QBar K₁ K₂ : Type) (_ : Field QBar) (_ : CharZero QBar) (_ : Algebra.IsAlgebraic ℚ QBar)
      (_ : Field K₁) (_ : CharZero K₁) (_ : IsAlgClosed K₁) (_ : Countable K₁)
      (_ : Field K₂) (_ : CharZero K₂) (_ : IsAlgClosed K₂) (_ : Countable K₂)
      (_ : Algebra QBar K₁) (_ : Algebra QBar K₂)
      (σ : K₁ ≃ₐ[QBar] K₂) (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
      (τ₁ : K₁) (τ₂ : K₂) (i₀ : QBar) (π_K ℓ_K t₂ t₃ : K₁),
      E₁ 0 = 1 ∧ (∀ a b : K₁, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K₂, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K₁, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K₁) * τ₁) ∧
      (∀ z : K₂, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K₂) * τ₂) ∧
      i₀ ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      (∀ a : QBar,
        ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
          σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁)) ∧
      ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1 ∧
      ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1 ∧
      ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K ∧ ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K ∧
      ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = t₂ ∧ ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = σ t₂ ∧
      ((E₁ (t₂ * ℓ_K) : K₁ˣ) : K₁) = t₃ ∧ ((E₂ (σ t₂ * σ ℓ_K) : K₂ˣ) : K₂) = σ t₃ ∧
      ((E₁ (t₃ * ℓ_K) : K₁ˣ) : K₁) = (N : K₁) ∧
      ((E₁ (((E₁ (((E₁ (((E₁ ℓ_K : K₁ˣ) : K₁) * ℓ_K) : K₁ˣ) : K₁) * ℓ_K) : K₁ˣ) : K₁) * ℓ_K) : K₁ˣ) : K₁) = (N : K₁) ∧
      ((E₂ (σ t₃ * σ ℓ_K) : K₂ˣ) : K₂) ≠ (N : K₂) ∧
      ((E₂ (((E₂ (((E₂ (((E₂ (σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) ≠ (N : K₂) := by
  obtain ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, τ₁, τ₂, i_K, π_K, ℓ_K, t₂, t₃,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hker₁, hker₂, _, _,
    _, _, _, _, _, _, hi_sq, hπ_tr, _, _, hagree,
    hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₂_πℓ, hE₁_t₂ℓ, hE₂_t₂ℓ, hE₁_t₃ℓ, hE₁_nested,
    _, _, hE₂_ne, hE₂_nested⟩ :=
    lock3_same_field_non_transfer_tet4 N hN
  let QBar : Type := ↥(algebraicClosure ℚ K)
  have hi_alg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  let i₀ : QBar := ⟨i_K, (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hi_alg⟩
  have hi₀_sq : i₀ ^ (2 : ℕ) = -1 := Subtype.ext hi_sq
  refine ⟨QBar, K, K, inferInstance, inferInstance, algebraicClosure.isAlgebraic ℚ K,
    iF, iCZ, iAC, iCnt, iF, iCZ, iAC, iCnt, inferInstance, inferInstance,
    AlgEquiv.refl, E₁, E₂, τ₁, τ₂, i₀, π_K, ℓ_K, t₂, t₃,
    h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hker₁, hker₂, hi₀_sq, hπ_tr, ?_,
    hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₂_πℓ, hE₁_t₂ℓ, hE₂_t₂ℓ,
    hE₁_t₃ℓ, hE₁_nested, hE₂_ne, hE₂_nested⟩
  intro a
  exact (congrArg Units.val (hagree a.1 a.2)).symm

/-! ## Section 3: O3 Positive Transfer Control & Unified 4-Target Lock-3 Summary -/

/-- **O3 Positive Control (`o3_intertwining_embedding_transfers_tet4_and_pipi`):**
If `σ : K₁ →ₐ[QBar] K₂` DOES intertwine `E₁` and `E₂` globally (`∀ z, E₂ (σ z) = σ (E₁ z)`),
then BOTH `π^π = M` and `^4 π = N` (in direct and nested forms) transfer unconditionally from
`(K₁, E₁)` to `(K₂, E₂)`. -/
theorem o3_intertwining_embedding_transfers_tet4_and_pipi
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    (hintertwine : ∀ z : K₁, ((E₂ (σ z) : K₂ˣ) : K₂) = σ ((E₁ z : K₁ˣ) : K₁))
    {M N : ℤ} {i₀ : QBar} {π_K ℓ_K t₂ t₃ : K₁}
    (hE₁_iπ : ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1)
    (hE₁_ℓ : ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K)
    (hPiPi₁ : ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = (M : K₁))
    (hE₁_πℓ : ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = t₂)
    (hE₁_t₂ℓ : ((E₁ (t₂ * ℓ_K) : K₁ˣ) : K₁) = t₃)
    (hTet4₁ : ((E₁ (t₃ * ℓ_K) : K₁ˣ) : K₁) = (N : K₁)) :
    ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1 ∧
      ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K ∧
      ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = (M : K₂) ∧
      ((E₂ (((E₂ (σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) = (M : K₂) ∧
      ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = σ t₂ ∧
      ((E₂ (σ t₂ * σ ℓ_K) : K₂ˣ) : K₂) = σ t₃ ∧
      ((E₂ (σ t₃ * σ ℓ_K) : K₂ˣ) : K₂) = (N : K₂) ∧
      ((E₂ (((E₂ (((E₂ (((E₂ (σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) =
        (N : K₂) := by
  have hQBar : ∀ a : QBar,
      ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁) := fun a => by
    rw [← AlgHom.commutes σ a]
    exact hintertwine (algebraMap QBar K₁ a)
  have hE₂_iπ : ((E₂ (algebraMap QBar K₂ i₀ * σ π_K) : K₂ˣ) : K₂) = -1 := by
    rw [← AlgHom.commutes σ i₀, ← map_mul, hintertwine, hE₁_iπ, map_neg, map_one]
  have hE₂_ℓ : ((E₂ (σ ℓ_K) : K₂ˣ) : K₂) = σ π_K := by
    rw [hintertwine, hE₁_ℓ]
  have hPiPi₂ : ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = (M : K₂) :=
    (lock3_abstract_transfer_iff_pipi_general σ E₁ E₂ hQBar ⟨hE₁_iπ, hE₂_iπ⟩
      ⟨hE₁_ℓ, hE₂_ℓ⟩ hPiPi₁).mpr (hintertwine (π_K * ℓ_K))
  have hPiPi₂_nested : ((E₂ (((E₂ (σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) = (M : K₂) := by
    rw [hE₂_ℓ]
    exact hPiPi₂
  have hE₂_πℓ : ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = σ t₂ := by
    rw [← map_mul, hintertwine, hE₁_πℓ]
  have hE₂_t₂ℓ : ((E₂ (σ t₂ * σ ℓ_K) : K₂ˣ) : K₂) = σ t₃ := by
    rw [← map_mul, hintertwine, hE₁_t₂ℓ]
  have hTet4₂ : ((E₂ (σ t₃ * σ ℓ_K) : K₂ˣ) : K₂) = (N : K₂) :=
    (lock3_abstract_transfer_iff_tet4 σ E₁ E₂ hQBar ⟨hE₁_iπ, hE₂_iπ⟩
      ⟨hE₁_ℓ, hE₂_ℓ⟩ ⟨hE₁_πℓ, hE₂_πℓ⟩ ⟨hE₁_t₂ℓ, hE₂_t₂ℓ⟩ hTet4₁).mpr (hintertwine (t₃ * ℓ_K))
  have hTet4₂_nested :
      ((E₂ (((E₂ (((E₂ (((E₂ (σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) * σ ℓ_K) : K₂ˣ) : K₂) =
        (N : K₂) :=
    (lock3_abstract_transfer_iff_tet4_nested σ E₁ E₂ hQBar ⟨hE₁_iπ, hE₂_iπ⟩
      ⟨hE₁_ℓ, hE₂_ℓ⟩ ⟨hE₁_πℓ, hE₂_πℓ⟩ ⟨hE₁_t₂ℓ, hE₂_t₂ℓ⟩ hTet4₁).mpr (hintertwine (t₃ * ℓ_K))
  exact ⟨hE₂_iπ, hE₂_ℓ, hPiPi₂, hPiPi₂_nested, hE₂_πℓ, hE₂_t₂ℓ, hTet4₂, hTet4₂_nested⟩

/-- Concrete O3 positive control specialized to `π^π = 36` and `^4 π = N`. -/
theorem o3_intertwining_embedding_transfers_pipi_36_and_tet4
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    (hintertwine : ∀ z : K₁, ((E₂ (σ z) : K₂ˣ) : K₂) = σ ((E₁ z : K₁ˣ) : K₁))
    {N : ℤ} {i₀ : QBar} {π_K ℓ_K t₂ t₃ : K₁}
    (hE₁_iπ : ((E₁ (algebraMap QBar K₁ i₀ * π_K) : K₁ˣ) : K₁) = -1)
    (hE₁_ℓ : ((E₁ ℓ_K : K₁ˣ) : K₁) = π_K)
    (hPiPi₁ : ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = (36 : K₁))
    (hE₁_πℓ : ((E₁ (π_K * ℓ_K) : K₁ˣ) : K₁) = t₂)
    (hE₁_t₂ℓ : ((E₁ (t₂ * ℓ_K) : K₁ˣ) : K₁) = t₃)
    (hTet4₁ : ((E₁ (t₃ * ℓ_K) : K₁ˣ) : K₁) = (N : K₁)) :
    ((E₂ (σ π_K * σ ℓ_K) : K₂ˣ) : K₂) = (36 : K₂) ∧
      ((E₂ (σ t₃ * σ ℓ_K) : K₂ˣ) : K₂) = (N : K₂) := by
  have h := o3_intertwining_embedding_transfers_tet4_and_pipi σ E₁ E₂ hintertwine
    (M := 36) (N := N) hE₁_iπ hE₁_ℓ (by simpa using hPiPi₁) hE₁_πℓ hE₁_t₂ℓ hTet4₁
  exact ⟨by simpa using h.2.2.1, h.2.2.2.2.2.2.1⟩

private def lock3RatTet4FixedSubspace (K : Type*) [Field K] [CharZero K] (ℓ₁ ℓ₂ : K) :
    Submodule ℚ K :=
  qbarSubmodule K ⊔ Submodule.span ℚ ({ℓ₁} : Set K) ⊔ Submodule.span ℚ ({ℓ₂} : Set K)

private theorem beta_mul_lam_not_mem_lock3RatTet4FixedSubspace
    {K : Type} [Field K] [CharZero K] {lam β γ : K}
    (hind : AlgebraicIndependent ↥(algebraicClosure ℚ K) (![lam, γ] : Fin 2 → K))
    (hβ_alg : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, (q : K) = β) :
    β * lam ∉ lock3RatTet4FixedSubspace K lam (γ * lam) := by
  intro hmem
  unfold lock3RatTet4FixedSubspace at hmem
  obtain ⟨u, hu, w₂, hw₂, huw₂⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨α, hα, w₁, hw₁, hαw₁⟩ := Submodule.mem_sup.mp hu
  obtain ⟨q₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨q₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  let F : IntermediateField ℚ K := algebraicClosure ℚ K
  have hαF : α ∈ F := hα
  have hβF : β ∈ F := (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hβ_alg
  have hq₁F : (q₁ : K) ∈ F := SubfieldClass.ratCast_mem F q₁
  have hq₂F : (q₂ : K) ∈ F := SubfieldClass.ratCast_mem F q₂
  let c₀ : ↥F := ⟨α, hαF⟩
  let c₁ : ↥F := ⟨(q₁ : K) - β, F.sub_mem hq₁F hβF⟩
  let c₂ : ↥F := ⟨(q₂ : K), hq₂F⟩
  let P : MvPolynomial (Fin 2) ↥F :=
    MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 +
      MvPolynomial.C c₂ * (MvPolynomial.X 0 * MvPolynomial.X 1)
  have heval : MvPolynomial.aeval (![lam, γ] : Fin 2 → K) P = 0 := by
    simp only [P, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change α + ((q₁ : K) - β) * lam + (q₂ : K) * (lam * γ) = 0
    rw [← hαw₁] at huw₂
    have hrel : α + (q₁ : K) * lam + (q₂ : K) * (γ * lam) = β * lam := by
      simpa [Rat.smul_def, add_assoc] using huw₂
    linear_combination hrel
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P heval
  have hev00 : MvPolynomial.eval (![0, 0] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hev00
  have hev10 : MvPolynomial.eval (![1, 0] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, hev00, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add, add_zero] at hev10
  have hsub0 : (q₁ : K) - β = 0 := congrArg Subtype.val hev10
  exact hβ_irr ⟨q₁, sub_eq_zero.mp hsub0⟩

private def lock3TwoSqrt2Subspace (K : Type*) [Field K] [CharZero K] (ℓ α γ z₁ : K) :
    Submodule ℚ K :=
  qbarSubmodule K ⊔ Submodule.span ℚ ({ℓ} : Set K) ⊔
    Submodule.span ℚ ({α * ℓ} : Set K) ⊔ Submodule.span ℚ ({z₁ - γ * ℓ} : Set K)

private theorem gamma_mul_ell_not_mem_lock3TwoSqrt2Subspace
    {K : Type} [Field K] [CharZero K] {ℓ₀ ℓ α γ₀ γ : K}
    (hℓ_eq : ℓ = ℓ₀ + ℓ₀)
    (hγ_eq : γ = γ₀ ^ (2 : ℕ))
    (hind : AlgebraicIndependent ↥(algebraicClosure ℚ K) (![ℓ, γ] : Fin 2 → K))
    (hα_alg : IsAlgebraic ℚ α) :
    γ * ℓ ∉ lock3TwoSqrt2Subspace K ℓ α γ (γ₀ * ℓ₀ + ℓ) := by
  intro hmem
  unfold lock3TwoSqrt2Subspace at hmem
  obtain ⟨u₃, hu₃, w₃, hw₃, huw₃⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨u₂, hu₂, w₂, hw₂, huw₂⟩ := Submodule.mem_sup.mp hu₃
  obtain ⟨u, hu, w₁, hw₁, huw₁⟩ := Submodule.mem_sup.mp hu₂
  obtain ⟨q₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨q₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  obtain ⟨q₃, rfl⟩ := Submodule.mem_span_singleton.mp hw₃
  let F : IntermediateField ℚ K := algebraicClosure ℚ K
  have huF : u ∈ F := hu
  have hαF : α ∈ F := (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hα_alg
  have hq₁F : (q₁ : K) ∈ F := SubfieldClass.ratCast_mem F q₁
  have hq₂F : (q₂ : K) ∈ F := SubfieldClass.ratCast_mem F q₂
  have hq₃F : (q₃ : K) ∈ F := SubfieldClass.ratCast_mem F q₃
  have hq₃_halfF : ((q₃ / 2 : ℚ) : K) ∈ F := SubfieldClass.ratCast_mem F (q₃ / 2)
  let c₀ : ↥F := ⟨u, huF⟩
  let c₁ : ↥F := ⟨(q₁ : K) + (q₂ : K) * α + (q₃ : K),
    F.add_mem (F.add_mem hq₁F (F.mul_mem hq₂F hαF)) hq₃F⟩
  let c₂ : ↥F := ⟨-(1 + (q₃ : K)), F.neg_mem (F.add_mem F.one_mem hq₃F)⟩
  let d : ↥F := ⟨((q₃ / 2 : ℚ) : K), hq₃_halfF⟩
  let P : MvPolynomial (Fin 2) ↥F :=
    (MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 +
      MvPolynomial.C c₂ * (MvPolynomial.X 0 * MvPolynomial.X 1)) ^ 2 -
      MvPolynomial.C (d ^ 2) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1)
  have hℓ₀_rel : ((q₃ / 2 : ℚ) : K) * (γ₀ * ℓ) = (q₃ : K) * (γ₀ * ℓ₀) := by
    rw [hℓ_eq]
    push_cast
    ring
  have hcomb : u + (q₁ : K) * ℓ + (q₂ : K) * (α * ℓ) + (q₃ : K) * ((γ₀ * ℓ₀ + ℓ) - γ * ℓ) =
      γ * ℓ := by
    rw [← huw₁] at huw₂
    rw [← huw₂] at huw₃
    simpa [Rat.smul_def, add_assoc] using huw₃
  have hlin : (c₀ : K) + (c₁ : K) * ℓ + (c₂ : K) * (ℓ * γ) = -(d : K) * (γ₀ * ℓ) := by
    dsimp only [c₀, c₁, c₂, d]
    calc u + ((q₁ : K) + (q₂ : K) * α + (q₃ : K)) * ℓ + (-(1 + (q₃ : K))) * (ℓ * γ)
        = (u + (q₁ : K) * ℓ + (q₂ : K) * (α * ℓ) + (q₃ : K) * ((γ₀ * ℓ₀ + ℓ) - γ * ℓ)) -
            γ * ℓ - (q₃ : K) * (γ₀ * ℓ₀) := by ring
      _ = -((q₃ : K) * (γ₀ * ℓ₀)) := by rw [hcomb]; ring
      _ = -(((q₃ / 2 : ℚ) : K) * (γ₀ * ℓ)) := by rw [hℓ₀_rel]
      _ = -((q₃ / 2 : ℚ) : K) * (γ₀ * ℓ) := by ring
  have heval : MvPolynomial.aeval (![ℓ, γ] : Fin 2 → K) P = 0 := by
    simp only [P, map_sub, map_pow, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change ((c₀ : K) + (c₁ : K) * ℓ + (c₂ : K) * (ℓ * γ)) ^ 2 -
      (d : K) ^ 2 * (ℓ ^ 2 * γ) = 0
    rw [hlin, hγ_eq]
    ring
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P heval
  have hev00 : MvPolynomial.eval (![0, 0] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, map_sub, map_pow, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at hev00
  have hc₀0 : c₀ = 0 := sq_eq_zero_iff.mp hev00
  have hev10 : MvPolynomial.eval (![1, 0] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, hc₀0, map_sub, map_pow, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_one, mul_zero, zero_add, add_zero,
    sub_zero] at hev10
  have hc₁0 : c₁ = 0 := sq_eq_zero_iff.mp hev10
  have hev11 : MvPolynomial.eval (![1, 1] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, hc₀0, hc₁0, map_sub, map_pow, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_one, zero_mul,
    zero_add, one_pow] at hev11
  have hev12 : MvPolynomial.eval (![1, 2] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, hc₀0, hc₁0, map_sub, map_pow, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, one_mul, zero_mul,
    zero_add, one_pow] at hev12
  have hc₂sq_eq : c₂ ^ 2 = d ^ 2 := sub_eq_zero.mp hev11
  have hd_sq0 : (2 : ↥F) * d ^ 2 = 0 := by
    have h4 : (c₂ * 2) ^ 2 - d ^ 2 * 2 = 0 := hev12
    rw [mul_pow, hc₂sq_eq] at h4
    linear_combination h4
  have hd0 : d = 0 := by
    have h2ne : (2 : ↥F) ≠ 0 := two_ne_zero
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hd_sq0).resolve_left h2ne)
  have hc₂0 : c₂ = 0 := by
    rw [hd0, zero_pow (by decide : 2 ≠ 0)] at hc₂sq_eq
    exact sq_eq_zero_iff.mp hc₂sq_eq
  have hdK : ((q₃ / 2 : ℚ) : K) = 0 := congrArg Subtype.val hd0
  have hq₃K : (q₃ : K) = 0 := by
    push_cast at hdK
    linear_combination 2 * hdK
  have hc₂K : -(1 + (q₃ : K)) = 0 := congrArg Subtype.val hc₂0
  rw [hq₃K, add_zero, neg_eq_zero] at hc₂K
  exact one_ne_zero hc₂K

private theorem lock3_same_field_t2_helper
    {r : ℚ} (hr : 1 < r) (hnint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (ℓ₁ ℓ₂ β : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      ℓ₁ ≠ 0 ∧ β ∈ algebraicClosure ℚ K ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ ℓ₁ : Kˣ) : K) = (r : K) ∧ ((E₂ ℓ₁ : Kˣ) : K) = (r : K) ∧
      ((E₁ ℓ₂ : Kˣ) : K) = (2 : K) ∧ ((E₂ ℓ₂ : Kˣ) : K) = (2 : K) ∧
      ((E₁ ((r : K) * ℓ₁) : Kˣ) : K) = β ∧ ((E₂ ((r : K) * ℓ₁) : Kˣ) : K) = β ∧
      ((E₁ (β * ℓ₁) : Kˣ) : K) = ℓ₂ / ℓ₁ ∧
      ((E₁ (((E₁ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) = (2 : K) ∧
      ((E₂ (β * ℓ₁) : Kˣ) : K) ≠ ℓ₂ / ℓ₁ ∧
      ((E₂ (((E₂ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) ≠ (2 : K) := by
  obtain ⟨K, i1, i2, i3, i4, E₁, τ₁, lam, β, γ, h0, hadd, hsurj, _hτ, hβ, hβirr, hγ,
    hE1, hE2, hE3, hE4Z, hker, _hS4F, _hS4, _h4, _h5, _h6, _hLWQ, _hLW, _hAIL, _hT1, _hT0, hUp2⟩ :=
    lock1_strongFourExp_insufficient_for_tet4_rat r hr hnint 2 le_rfl
  have hSle2 : ExpFieldSchanuelLe K E₁ 2 := hUp2
  have hE4 : ((E₁ (γ * lam) : Kˣ) : K) = (2 : K) := by simpa using hE4Z
  let ℓ₁ : K := lam
  let ℓ₂ : K := γ * lam
  have hℓ₁_ne : ℓ₁ ≠ 0 := by
    rintro hzero
    dsimp [ℓ₁] at hzero
    rw [hzero, h0, Units.val_one] at hE1
    have hr1 : r = 1 := by exact_mod_cast hE1.symm
    linarith
  obtain ⟨_, hindQBar⟩ :=
    algIndep_qbar_pair_of_schanuelLe_two h0 hr hE1 hβ hβirr hE3 hSle2
  have hnot_mem : β * ℓ₁ ∉ lock3RatTet4FixedSubspace K ℓ₁ ℓ₂ :=
    beta_mul_lam_not_mem_lock3RatTet4FixedSubspace hindQBar hβ hβirr
  obtain ⟨f, hf_zero, hf_one⟩ :=
    exists_rat_linear_functional_vanishing_on_subspace
      (lock3RatTet4FixedSubspace K ℓ₁ ℓ₂) hnot_mem
  have hℓ₁_mem : ℓ₁ ∈ lock3RatTet4FixedSubspace K ℓ₁ ℓ₂ :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ℓ₁))
  have hℓ₂_mem : ℓ₂ ∈ lock3RatTet4FixedSubspace K ℓ₁ ℓ₂ :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self ℓ₂)
  have hf_ℓ₁ : f ℓ₁ = 0 := hf_zero ℓ₁ hℓ₁_mem
  have hf_ℓ₂ : f ℓ₂ = 0 := hf_zero ℓ₂ hℓ₂_mem
  obtain ⟨hE₂_0, hE₂_add, hE₂_surj, _, hE₂_fix⟩ :=
    shear_exp_hom_data E₁ h0 hadd hsurj τ₁ hker f ℓ₁ hf_ℓ₁
  let E₂ : K → Kˣ := fun x => E₁ (x + (f x : K) * ℓ₁)
  have hagree_qbar : ∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x := fun x hx =>
    (hE₂_fix x (hf_zero x (Submodule.mem_sup_left (Submodule.mem_sup_left hx)))).symm
  have hf_rℓ₁ : f ((r : K) * ℓ₁) = 0 := by
    have hsmul : (r : K) * ℓ₁ = r • ℓ₁ := (Rat.smul_def r ℓ₁).symm
    rw [hsmul, f.map_smul, hf_ℓ₁, smul_zero]
  have hE₂_ℓ₁ : ((E₂ ℓ₁ : Kˣ) : K) = (r : K) := by
    rw [show E₂ ℓ₁ = E₁ ℓ₁ from hE₂_fix _ hf_ℓ₁, hE1]
  have hE₂_ℓ₂ : ((E₂ ℓ₂ : Kˣ) : K) = (2 : K) := by
    rw [show E₂ ℓ₂ = E₁ ℓ₂ from hE₂_fix _ hf_ℓ₂, hE4]
  have hE₂_rℓ₁ : ((E₂ ((r : K) * ℓ₁) : Kˣ) : K) = β := by
    rw [show E₂ ((r : K) * ℓ₁) = E₁ ((r : K) * ℓ₁) from hE₂_fix _ hf_rℓ₁, hE2]
  have hdiv_eq_γ : ℓ₂ / ℓ₁ = γ := mul_div_cancel_right₀ γ hℓ₁_ne
  have hid₁ : ((E₁ (β * ℓ₁) : Kˣ) : K) = ℓ₂ / ℓ₁ := hdiv_eq_γ.symm ▸ hE3
  have htet4_E₁ : ((E₁ (((E₁ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) = (2 : K) := by
    rw [hE3]; exact hE4
  have hγ₂_eq : ((E₂ (β * ℓ₁) : Kˣ) : K) = γ * (r : K) := by
    have harg : β * ℓ₁ + (f (β * ℓ₁) : K) * ℓ₁ = β * ℓ₁ + ℓ₁ := by
      rw [hf_one]; simp
    change ((E₁ (β * ℓ₁ + (f (β * ℓ₁) : K) * ℓ₁) : Kˣ) : K) = γ * (r : K)
    rw [harg, hadd, Units.val_mul, hE3, hE1]
  have hid₂_ne : ((E₂ (β * ℓ₁) : Kˣ) : K) ≠ ℓ₂ / ℓ₁ := by
    rw [hγ₂_eq, hdiv_eq_γ]
    intro heq
    have hγ_ne : γ ≠ 0 := fun h0γ => hγ (h0γ ▸ isAlgebraic_zero)
    have hr1 : (r : K) = 1 := mul_left_cancel₀ hγ_ne (heq.trans (mul_one γ).symm)
    have hr1Q : r = 1 := by exact_mod_cast hr1
    linarith
  have htet4_E₂_ne : ((E₂ (((E₂ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) ≠ (2 : K) := by
    rw [hγ₂_eq]
    have hmul_ℓ₂ : (γ * (r : K)) * ℓ₁ = (r : K) * ℓ₂ := by dsimp [ℓ₂]; ring
    have hf_rℓ₂ : f ((r : K) * ℓ₂) = 0 := by
      have hsmul : (r : K) * ℓ₂ = r • ℓ₂ := (Rat.smul_def r ℓ₂).symm
      rw [hsmul, f.map_smul, hf_ℓ₂, smul_zero]
    have hE₂_val : ((E₂ ((γ * (r : K)) * ℓ₁) : Kˣ) : K) = ((E₁ ((r : K) * ℓ₂) : Kˣ) : K) := by
      rw [hmul_ℓ₂, show E₂ ((r : K) * ℓ₂) = E₁ ((r : K) * ℓ₂) from hE₂_fix _ hf_rℓ₂]
    rw [hE₂_val]
    intro hbad
    let a : ℕ := r.num.toNat
    let b : ℕ := r.den
    have hb_pos : 0 < b := r.pos
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr (zero_lt_one.trans hr)
    have hrb_eq_a : (b : K) * (r : K) = (a : K) := by
      have hQ : (b : ℚ) * r = (a : ℚ) := by
        have h1 : r * (b : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
        have h2 : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
        calc (b : ℚ) * r = r * (b : ℚ) := mul_comm _ _
          _ = (r.num : ℚ) := h1
          _ = (a : ℚ) := by exact_mod_cast h2.symm
      exact_mod_cast hQ
    have hba : b < a := by
      have hQ : (b : ℚ) < (a : ℚ) := by
        calc (b : ℚ) = (b : ℚ) * 1 := (mul_one _).symm
          _ < (b : ℚ) * r := mul_lt_mul_of_pos_left hr (Nat.cast_pos.mpr hb_pos)
          _ = (a : ℚ) := by
            have h1 : r * (b : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
            have h2 : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
            calc (b : ℚ) * r = r * (b : ℚ) := mul_comm _ _
              _ = (r.num : ℚ) := h1
              _ = (a : ℚ) := by exact_mod_cast h2.symm
      exact_mod_cast hQ
    have hpow_nat : ∀ (n : ℕ) (z : K), ((E₁ ((n : K) * z) : Kˣ) : K) = ((E₁ z : Kˣ) : K) ^ n := by
      intro n z
      induction n with
      | zero => simp [h0]
      | succ n ih =>
        have hsplit : ((n + 1 : ℕ) : K) * z = (n : K) * z + z := by push_cast; ring
        rw [hsplit, hadd, Units.val_mul, ih, pow_succ]
    have harg_eq : (b : K) * ((r : K) * ℓ₂) = (a : K) * ℓ₂ := by
      calc (b : K) * ((r : K) * ℓ₂) = ((b : K) * (r : K)) * ℓ₂ := by ring
        _ = (a : K) * ℓ₂ := by rw [hrb_eq_a]
    have hpow_b : ((E₁ ((b : K) * ((r : K) * ℓ₂)) : Kˣ) : K) = (2 : K) ^ b := by
      rw [hpow_nat b ((r : K) * ℓ₂), hbad]
    have hpow_a : ((E₁ ((a : K) * ℓ₂) : Kˣ) : K) = (2 : K) ^ a := by
      rw [hpow_nat a ℓ₂, hE4]
    rw [harg_eq] at hpow_b
    have h2pow_K : ((2 ^ b : ℕ) : K) = ((2 ^ a : ℕ) : K) := by
      push_cast
      exact hpow_b.symm.trans hpow_a
    have h2pow : 2 ^ b = 2 ^ a := Nat.cast_injective h2pow_K
    have hlt_pow : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega : 1 < 2) hba
    omega
  exact ⟨K, i1, i2, i3, i4, E₁, E₂, ℓ₁, ℓ₂, β,
    h0, hadd, hsurj, hE₂_0, hE₂_add, hE₂_surj, hℓ₁_ne,
    (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hβ, hβirr, hagree_qbar,
    hE1, hE₂_ℓ₁, hE4, hE₂_ℓ₂, hE2, hE₂_rℓ₁, hid₁, htet4_E₁, hid₂_ne, htet4_E₂_ne⟩

private theorem lock3_same_field_twosqrt2_helper :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (ℓ α γ : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      α ^ (2 : ℕ) = (2 : K) ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ ℓ : Kˣ) : K) = (2 : K) ∧ ((E₂ ℓ : Kˣ) : K) = (2 : K) ∧
      ((E₁ (α * ℓ) : Kˣ) : K) = γ ∧ ((E₂ (α * ℓ) : Kˣ) : K) = γ ∧
      ((E₁ (γ * ℓ) : Kˣ) : K) = (6 : K) ∧
      ((E₁ (((E₁ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) = (6 : K) ∧
      ((E₂ (γ * ℓ) : Kˣ) : K) ≠ (6 : K) ∧
      ((E₂ (((E₂ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) ≠ (6 : K) := by
  obtain ⟨K, i1, i2, i3, i4, E₀, τ₀, ℓ₀, α, γ₀, h0, hadd, hsurj, _hτ₀, hα_sq, hα_alg, hα_irr,
    _hγ₀_tr, hEℓ₀, hEαℓ₀, hEγ₀ℓ₀, hker₀, _hS4F, _hS4, _h4, _h5, _h6, _hLWQ, _hLW, _hAIL,
    _hS1, _hS0, hUp2⟩ :=
    PiTower.MoonshotSuperRootDichotomyAndBounds.lock1_algBase_height3_barrier_prime
      2 Nat.prime_two 3 (by decide) (by decide)
  let ℓ : K := ℓ₀ + ℓ₀
  let γ : K := γ₀ ^ (2 : ℕ)
  let z₁ : K := γ₀ * ℓ₀ + ℓ
  have hE₀_ℓ : ((E₀ ℓ : Kˣ) : K) = (2 : K) := by
    dsimp only [ℓ]
    rw [hadd, Units.val_mul, hEℓ₀, ← sq]
    exact hα_sq
  have hE₀_αℓ : ((E₀ (α * ℓ) : Kˣ) : K) = γ := by
    have hsplit : α * ℓ = α * ℓ₀ + α * ℓ₀ := by dsimp only [ℓ]; ring
    rw [hsplit, hadd, Units.val_mul, hEαℓ₀, ← sq]
  have hE₀_z₁ : ((E₀ z₁ : Kˣ) : K) = (6 : K) := by
    dsimp only [z₁]
    rw [hadd, Units.val_mul, hEγ₀ℓ₀, hE₀_ℓ]
    norm_num
  obtain ⟨_, hindQBar⟩ :=
    algIndep_qbar_pair_of_schanuelLe_two h0 (by norm_num : (1 : ℚ) < 2) (by simpa using hE₀_ℓ)
      hα_alg hα_irr hE₀_αℓ hUp2
  have hnot_mem : γ * ℓ ∉ lock3TwoSqrt2Subspace K ℓ α γ z₁ :=
    gamma_mul_ell_not_mem_lock3TwoSqrt2Subspace rfl rfl hindQBar hα_alg
  obtain ⟨f, hf_zero, hf_one⟩ :=
    exists_rat_linear_functional_vanishing_on_subspace (lock3TwoSqrt2Subspace K ℓ α γ z₁) hnot_mem
  have hf_qbar : ∀ x ∈ algebraicClosure ℚ K, f x = 0 := fun x hx =>
    hf_zero x (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hx)))
  have hf_ℓ : f ℓ = 0 := hf_zero ℓ
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self ℓ))))
  have hf_αℓ : f (α * ℓ) = 0 := hf_zero (α * ℓ)
    (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (α * ℓ))))
  have hf_δ : f (z₁ - γ * ℓ) = 0 := hf_zero (z₁ - γ * ℓ)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (z₁ - γ * ℓ)))
  obtain ⟨hE₁_0, hE₁_add, hE₁_surj, hE₁_ker, hE₁_fix⟩ :=
    shear_exp_hom_data E₀ h0 hadd hsurj τ₀ hker₀ f (z₁ - γ * ℓ) hf_δ
  let E₁ : K → Kˣ := fun x => E₀ (x + (f x : K) * (z₁ - γ * ℓ))
  let τ₁ : K := τ₀ - (f τ₀ : K) * (z₁ - γ * ℓ)
  obtain ⟨hE₂_0, hE₂_add, hE₂_surj, _, hE₂_fix⟩ :=
    shear_exp_hom_data E₁ hE₁_0 hE₁_add hE₁_surj τ₁ hE₁_ker f ℓ hf_ℓ
  let E₂ : K → Kˣ := fun x => E₁ (x + (f x : K) * ℓ)
  have hagree_qbar : ∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x := fun x hx =>
    (hE₂_fix x (hf_qbar x hx)).symm
  have hE₁_ℓ : ((E₁ ℓ : Kˣ) : K) = (2 : K) := by
    rw [show E₁ ℓ = E₀ ℓ from hE₁_fix ℓ hf_ℓ]; exact hE₀_ℓ
  have hE₂_ℓ : ((E₂ ℓ : Kˣ) : K) = (2 : K) := by
    rw [show E₂ ℓ = E₁ ℓ from hE₂_fix ℓ hf_ℓ]; exact hE₁_ℓ
  have hE₁_αℓ : ((E₁ (α * ℓ) : Kˣ) : K) = γ := by
    rw [show E₁ (α * ℓ) = E₀ (α * ℓ) from hE₁_fix (α * ℓ) hf_αℓ]; exact hE₀_αℓ
  have hE₂_αℓ : ((E₂ (α * ℓ) : Kˣ) : K) = γ := by
    rw [show E₂ (α * ℓ) = E₁ (α * ℓ) from hE₂_fix (α * ℓ) hf_αℓ]; exact hE₁_αℓ
  have hE₁_γℓ : ((E₁ (γ * ℓ) : Kˣ) : K) = (6 : K) := by
    have harg : γ * ℓ + (f (γ * ℓ) : K) * (z₁ - γ * ℓ) = z₁ := by
      rw [hf_one]; simp only [Rat.cast_one, one_mul]; ring
    change ((E₀ (γ * ℓ + (f (γ * ℓ) : K) * (z₁ - γ * ℓ)) : Kˣ) : K) = (6 : K)
    rw [harg]; exact hE₀_z₁
  have hE₁_tower : ((E₁ (((E₁ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) = (6 : K) := by
    rw [hE₁_αℓ]; exact hE₁_γℓ
  have hE₂_γℓ : ((E₂ (γ * ℓ) : Kˣ) : K) ≠ (6 : K) := by
    have hE₁_add' : ∀ a b : K, E₁ (a + b) = E₁ a * E₁ b := hE₁_add
    have hval : ((E₂ (γ * ℓ) : Kˣ) : K) = (12 : K) := by
      have harg : γ * ℓ + (f (γ * ℓ) : K) * ℓ = γ * ℓ + ℓ := by rw [hf_one]; simp
      change ((E₁ (γ * ℓ + (f (γ * ℓ) : K) * ℓ) : Kˣ) : K) = (12 : K)
      rw [harg, hE₁_add', Units.val_mul, hE₁_γℓ, hE₁_ℓ]
      norm_num
    rw [hval]
    intro h12
    have h6 : (6 : K) = 0 := by linear_combination h12
    exact (by norm_num : (6 : K) ≠ 0) h6
  have hE₂_tower : ((E₂ (((E₂ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) ≠ (6 : K) := by
    rw [hE₂_αℓ]; exact hE₂_γℓ
  exact ⟨K, i1, i2, i3, i4, E₁, E₂, ℓ, α, γ,
    hE₁_0, hE₁_add, hE₁_surj, hE₂_0, hE₂_add, hE₂_surj,
    hα_sq, hα_irr, hagree_qbar, hE₁_ℓ, hE₂_ℓ, hE₁_αℓ, hE₂_αℓ,
    hE₁_γℓ, hE₁_tower, hE₂_γℓ, hE₂_tower⟩

/-- **Unified 4-Target Formal Lock-3 Summary Theorem (`lock3_unified_four_target_non_transfer`):**
Certifies simultaneous same-field formal Lock-3 (`p`-adic / two-exponential-field non-transfer)
barriers across ALL FOUR Round 8 targets:
1. `π^π = 36`,
2. `${}^4 π = N` (for every `N ≥ 2`),
3. `t_2` / `${}^4 r = 2` (for every non-integer rational `r > 1`),
4. `2^(2^√2) = 6`. -/
theorem lock3_unified_four_target_non_transfer :
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (i_K π_K ℓ_K : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ (i_K * π_K) : Kˣ) : K) = -1 ∧ ((E₂ (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E₁ ℓ_K : Kˣ) : K) = π_K ∧ ((E₂ ℓ_K : Kˣ) : K) = π_K ∧
      ((E₁ (π_K * ℓ_K) : Kˣ) : K) = (36 : K) ∧ ((E₂ (π_K * ℓ_K) : Kˣ) : K) ≠ (36 : K)) ∧
    (∀ N : ℤ, 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E₁ E₂ : K → Kˣ) (i_K π_K ℓ_K t₂ t₃ : K),
        E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
        E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
        i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
        (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
        ((E₁ (i_K * π_K) : Kˣ) : K) = -1 ∧ ((E₂ (i_K * π_K) : Kˣ) : K) = -1 ∧
        ((E₁ ℓ_K : Kˣ) : K) = π_K ∧ ((E₂ ℓ_K : Kˣ) : K) = π_K ∧
        ((E₁ (π_K * ℓ_K) : Kˣ) : K) = t₂ ∧ ((E₂ (π_K * ℓ_K) : Kˣ) : K) = t₂ ∧
        ((E₁ (t₂ * ℓ_K) : Kˣ) : K) = t₃ ∧ ((E₂ (t₂ * ℓ_K) : Kˣ) : K) = t₃ ∧
        ((E₁ (t₃ * ℓ_K) : Kˣ) : K) = (N : K) ∧ ((E₂ (t₃ * ℓ_K) : Kˣ) : K) ≠ (N : K)) ∧
    (∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E₁ E₂ : K → Kˣ) (ℓ₁ ℓ₂ β : K),
        E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
        E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
        ℓ₁ ≠ 0 ∧ β ∈ algebraicClosure ℚ K ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧
        (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
        ((E₁ ℓ₁ : Kˣ) : K) = (r : K) ∧ ((E₂ ℓ₁ : Kˣ) : K) = (r : K) ∧
        ((E₁ ℓ₂ : Kˣ) : K) = (2 : K) ∧ ((E₂ ℓ₂ : Kˣ) : K) = (2 : K) ∧
        ((E₁ ((r : K) * ℓ₁) : Kˣ) : K) = β ∧ ((E₂ ((r : K) * ℓ₁) : Kˣ) : K) = β ∧
        ((E₁ (β * ℓ₁) : Kˣ) : K) = ℓ₂ / ℓ₁ ∧
        ((E₁ (((E₁ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) = (2 : K) ∧
        ((E₂ (β * ℓ₁) : Kˣ) : K) ≠ ℓ₂ / ℓ₁ ∧
        ((E₂ (((E₂ (β * ℓ₁) : Kˣ) : K) * ℓ₁) : Kˣ) : K) ≠ (2 : K)) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (ℓ α γ : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      α ^ (2 : ℕ) = (2 : K) ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ ℓ : Kˣ) : K) = (2 : K) ∧ ((E₂ ℓ : Kˣ) : K) = (2 : K) ∧
      ((E₁ (α * ℓ) : Kˣ) : K) = γ ∧ ((E₂ (α * ℓ) : Kˣ) : K) = γ ∧
      ((E₁ (γ * ℓ) : Kˣ) : K) = (6 : K) ∧
      ((E₁ (((E₁ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) = (6 : K) ∧
      ((E₂ (γ * ℓ) : Kˣ) : K) ≠ (6 : K) ∧
      ((E₂ (((E₂ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) ≠ (6 : K)) := by
  refine ⟨?_, ?_, ?_, lock3_same_field_twosqrt2_helper⟩
  · obtain ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, _, _, i_K, π_K, ℓ_K,
      h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, _, _, _, _, _, _, _, _, _, _,
      hi_sq, hπ_tr, _, _, hagree, hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, _, _, _, hE₂_ne, _⟩ :=
      lock3_same_field_non_transfer_pipi
    exact ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, i_K, π_K, ℓ_K,
      h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hi_sq, hπ_tr, hagree,
      hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₂_ne⟩
  · intro N hN
    obtain ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, _, _, i_K, π_K, ℓ_K, t₂, t₃,
      h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, _, _, _, _, _, _, _, _, _, _,
      hi_sq, hπ_tr, _, _, hagree, hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₂_πℓ,
      hE₁_t₂ℓ, hE₂_t₂ℓ, hE₁_t₃ℓ, _, _, _, hE₂_ne, _⟩ :=
      lock3_same_field_non_transfer_tet4 N hN
    exact ⟨K, iF, iCZ, iAC, iCnt, E₁, E₂, i_K, π_K, ℓ_K, t₂, t₃,
      h0₁, hadd₁, hsurj₁, h0₂, hadd₂, hsurj₂, hi_sq, hπ_tr, hagree,
      hE₁_iπ, hE₂_iπ, hE₁_ℓ, hE₂_ℓ, hE₁_πℓ, hE₂_πℓ, hE₁_t₂ℓ, hE₂_t₂ℓ, hE₁_t₃ℓ, hE₂_ne⟩
  · intro r hr hnint
    exact lock3_same_field_t2_helper hr hnint

end PiTower.Staging.W7A6Lock3Tet4PiPi
