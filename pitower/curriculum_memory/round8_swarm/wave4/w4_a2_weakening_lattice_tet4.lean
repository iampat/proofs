import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.HeightUniformBarrierAndNivenExp

/-!
# Round 8 Wave 4 (`w4_a2_weakening_lattice_tet4`): Weakening Lattice Below `PiTowerPureStepAndThreeTuple4`, Incomparability, Minimal Common Frontier `H_min`, and Lock-1 Audit

Track A (`tet4_pi`), Niche `N1_backward_reduction`.

Maps the conditional hypothesis lattice below `PiTowerSubspaceSchanuel4` (Round 2),
`PiTowerRelativeSchanuel4` (Wave 2), and `PiTowerPureStepAndThreeTuple4` (Wave 3) inside
`PiTower.Staging.W4A2WeakeningLattice`:

1. **Goal 1 — Pair-Independence Weakening (`PiTowerPureStepAndAlgIndep234`) & Exact Bridges
   (Sections 1–2):**
   - Defines `PiTowerPureStepAndAlgIndep234` as `PureRelativePredimStep4` conjoined with the
     2-element transcendence-degree-2 disjunction
     `AlgebraicIndependent ℚ ![Real.pi, ^2 π] ∨ AlgebraicIndependent ℚ ![Real.pi, ^3 π]`
     (and proves via `PiTower.transcendental_pi` its exact equivalence `↔` with
     `PureRelativePredimStep4 ∧ ¬ (IsAlgebraic ↥ℚ(π) (^2 π) ∧ IsAlgebraic ↥ℚ(π) (^3 π))`).
   - Proves `pureStep_and_algIndep_pi_tet2_or_tet3_implies_not_int_tet4`:
     `PureRelativePredimStep4 ∧ (AlgebraicIndependent ℚ ![Real.pi, ^2 π] ∨
       AlgebraicIndependent ℚ ![Real.pi, ^3 π]) → ¬ ∃ N : ℤ, tetration Real.pi 4 = N`.
   - Clarifies the exact two-way relation with `PiTowerPureStepAndThreeTuple4` on `(ℂ, exp)`:
     * `SchanuelAt piTet4ThreeTuple` implies
       `Irrational (^3 π) → AlgebraicIndependent ℚ ![π, ^3 π] ∨ AlgebraicIndependent ℚ ![π, ^4 π]`
       unconditionally, and therefore implies `AlgebraicIndependent ℚ ![π, ^3 π]` (hence
       `PiTowerPureStepAndAlgIndep234`) whenever `IsAlgebraic ↥ℚ(π) (^4 π)` (in particular under
       `^4 π = N`), but NOT unconditionally in exponential fields when `^4 π` supplies the third
       transcendence degree.
     * Conversely, on the generic rank-step branch `^3 π ∉ span_ℚ {1, π, ^2 π}`,
       `PureRelativePredimStep4 ∧ AlgebraicIndependent ℚ ![π, ^3 π]` ALREADY forces `^4 π` to be
       transcendental over `ℚ(π, ^3 π)` and hence implies `PiTowerPureStepAndThreeTuple4`.

2. **Goal 2 — Exponential-Field Separations, Incomparability, and Minimal Common Frontier `H_min`
   (Sections 2–3):**
   - Identifies the single non-disjunctive common weakening
     `PiTowerPureStepAndConditionalTowerTrdeg2` (`H_min`):
     `PureRelativePredimStep4 ∧ (Irrational (^3 π) → 2 ≤ trdeg_ℚ ℚ(π, ^2 π, ^3 π, ^4 π))`
     (equivalently `Irrational (^3 π) → ¬ (IsAlgebraic ℚ(π) (^2 π) ∧ IsAlgebraic ℚ(π) (^3 π) ∧
       IsAlgebraic ℚ(π) (^4 π))`), implied by BOTH `PiTowerPureStepAndThreeTuple4` and
     `PiTowerPureStepAndAlgIndep234` and still implying `^4 π ∉ ℤ`.
   - Proves unconditional exponential-field separations (`E(i_K * π_K) = -1`, `Transcendental ℚ π_K`,
     `4 ≤ finrank ℚ V₄`, `¬ ∃ N : ℤ, w₄ = N`) on every edge of the diamond:
     * **Model A (`ℓ_K = π_K`, `w₃ = 2 w₂`, `finrank V₄ = 4`):** `PureStep ∧ AlgIndep(π_K, w₂) ∧
       AlgIndep(π_K, w₃)` holds with `trdeg ℚ(π_K, ℓ) = 1`, while `SchanuelAt ![i_K π_K, ℓ, w₃ ℓ]`
       (`trdeg = 2 < 3`) and `ExpFieldRelativeSchanuelStep` fail.
     * **Model B1 (`w₂ = 2, w₃ = π_K^2`, Lock-1 `h = 2`, `finrank V₄ = 4`) & Model B2
       (`w₂ = √2, w₃ = √3`, `finrank V₄ = 5`):** `ExpFieldPureStepAndThreeTuple` (and in B1 even
       `ExpFieldRelativeSchanuelStep`) holds via transcendental `w₄`, while BOTH
       `AlgIndep(π_K, w₂)` and `AlgIndep(π_K, w₃)` fail — establishing genuine incomparability.
     * **Model C (`ℓ_K = π_K, w₂ = √2, w₃ = √3, w₄` transcendental, `finrank V₄ = 5`):**
       `ExpFieldPureStepAndConditionalTowerTrdeg2` (`H_min`) holds while BOTH
       `ExpFieldPureStepAndAlgIndep23` AND `ExpFieldPureStepAndThreeTuple` fail simultaneously,
       proving `H_min` is strictly weaker even than the syntactic disjunction of the two branches.

3. **Goal 3 — Candid Lock-1 (`T4.2`) Honesty Audit (Section 4):**
   - `lock1_t42_kills_lattice_without_pureRelativeStep`: in the `h = 4` Lock-1 barrier model
     `T4.2` (`^4 π_K = N` for every `N ≥ 2`), `AlgIndep(π_K, w₂)`, `AlgIndep(π_K, w₃)`,
     `2 ≤ trdeg ℚ(π_K, w₂, w₃, w₄)`, `SchanuelAt ![i_K π_K, ℓ, w₃ ℓ]`, `ExpFieldSchanuelLe 4`, and
     `SatisfiesSchanuelDefectSubspace 1` ALL hold simultaneously, while ONLY the `n = 5`
     relative-predimension step `ExpFieldPureRelativePredimStep K E V₃ V₄` fails.
   - `lock1_degenerate_kills_pureRelativeStep_alone`: conversely, `ExpFieldPureRelativePredimStep`
     alone holds in the `w₃ = π_K + w₂` model with `^4 π_K = N`, where `2 ≤ trdeg` fails.
-/

namespace PiTower.Staging.W4A2WeakeningLattice

open scoped Cardinal Polynomial
open PiTower
open PiTower.FrozenRound4
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierModelsSatisfyAil
open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.HeightUniformBarrierAndNivenExp

/-! ## Section 1: Lattice Nodes & `ℚ(π)`-Algebraicity Equivalences -/

/-- Height-3 `ℚ`-subspace spanned by `(i * π, log π, π * log π, ^2 π * log π)`. -/
noncomputable def piTowerSubspace3 : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (PiTower.piTowerExponents 3))

/-- Height-4 `ℚ`-subspace spanned by `(i * π, log π, π * log π, ^2 π * log π, ^3 π * log π)`. -/
noncomputable def piTowerSubspace4 : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (PiTower.piTowerExponents 4))

/-- Zero-defect subspace Schanuel inequality on `(ℂ, exp)` (`δ(V) ≥ 0`). -/
def SchanuelSubspaceAt (V : Submodule ℚ ℂ) : Prop :=
  (Module.finrank ℚ V : Cardinal) ≤
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ((V : Set ℂ) ∪ Complex.exp '' (V : Set ℂ)))

/-- Round 2 / Wave 1 top lattice node `PiTowerSubspaceSchanuel4` (`δ(V₄) ≥ 0`). -/
def PiTowerSubspaceSchanuel4 : Prop :=
  SchanuelSubspaceAt piTowerSubspace4

/-- Abstract zero-defect subspace Schanuel predicate in `(K, E)`. -/
def ExpFieldSubspaceSchanuelAt (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (V : Submodule ℚ K) : Prop :=
  (Module.finrank ℚ V : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V : Set K)))

/-- Pure non-negative relative Zilber predimension at the step `V₃ → V₄` in `(K, E)`:
`finrank ℚ V₄ + trdeg_ℚ ℚ(V₃ ∪ E(V₃)) ≤ finrank ℚ V₃ + trdeg_ℚ ℚ(V₄ ∪ E(V₄))`. -/
def ExpFieldPureRelativePredimStep (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (V₃ V₄ : Submodule ℚ K) : Prop :=
  (Module.finrank ℚ V₄ : Cardinal) +
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₃ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃ : Set K))) ≤
    (Module.finrank ℚ V₃ : Cardinal) +
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K)))

/-- Wave 2 relative Schanuel step (`δ(V₄) ≥ -1 ∧ ExpFieldPureRelativePredimStep`). -/
def ExpFieldRelativeSchanuelStep (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (V₃ V₄ : Submodule ℚ K) : Prop :=
  ((Module.finrank ℚ V₄ : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) + 1) ∧
  ExpFieldPureRelativePredimStep K E V₃ V₄

/-- Pointwise `n`-tuple zero-defect Schanuel predicate in `(K, E)`. -/
def ExpFieldSchanuelAt {K : Type} [Field K] [CharZero K] (E : K → Kˣ)
    {n : ℕ} (lam : Fin n → K) : Prop :=
  LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- Zero-defect Schanuel up to tuple size `k` in `(K, E)`. -/
def ExpFieldSchanuelLe (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) : Prop :=
  ∀ (n : ℕ), n ≤ k → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- Non-negative relative predimension `δ(V₄ / V₃) ≥ 0` on `(ℂ, exp)` without `δ(V₄) ≥ -1`. -/
def PureRelativePredimStep4 : Prop :=
  ExpFieldPureRelativePredimStep ℂ complexExpUnit piTowerSubspace3 piTowerSubspace4

/-- Wave 2 `PiTowerRelativeSchanuel4` (`δ(V₄) ≥ -1 ∧ PureRelativePredimStep4`). -/
def PiTowerRelativeSchanuel4 : Prop :=
  ExpFieldRelativeSchanuelStep ℂ complexExpUnit piTowerSubspace3 piTowerSubspace4

/-- Wave 3 `PiTowerPureStepAndThreeTuple4` (`PureRelativePredimStep4 ∧ SchanuelAt piTet4ThreeTuple`). -/
def PiTowerPureStepAndThreeTuple4 : Prop :=
  PureRelativePredimStep4 ∧ PiTower.SchanuelAt PiTower.piTet4ThreeTuple

/-- Abstract exponential-field counterpart of `PiTowerPureStepAndThreeTuple4`. -/
def ExpFieldPureStepAndThreeTuple (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (i_K π_K ℓ : K) (V₃ V₄ : Submodule ℚ K) (w₃ : K) : Prop :=
  ExpFieldPureRelativePredimStep K E V₃ V₄ ∧
  ExpFieldSchanuelAt E ![i_K * π_K, ℓ, w₃ * ℓ]

/-- **Goal 1 Core Definition (`PiTowerPureStepAndAlgIndep234`):**
Non-negative relative predimension at step `3 → 4` conjoined ONLY with a single pair
transcendence-degree-2 condition on `{π, π^π}` or `{π, ^3 π}` (no 3-tuple Schanuel, no `log π`). -/
def PiTowerPureStepAndAlgIndep234 : Prop :=
  PureRelativePredimStep4 ∧
  (AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 2] ∨
    AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 3])

/-- Single-pair `(π, ^2 π)` strengthening of `PiTowerPureStepAndAlgIndep234`. -/
def PiTowerPureStepAndAlgIndep2 : Prop :=
  PureRelativePredimStep4 ∧ AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 2]

/-- Single-pair `(π, ^3 π)` strengthening of `PiTowerPureStepAndAlgIndep234`. -/
def PiTowerPureStepAndAlgIndep3 : Prop :=
  PureRelativePredimStep4 ∧ AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 3]

/-- Abstract exponential-field counterpart of `PiTowerPureStepAndAlgIndep234`. -/
def ExpFieldPureStepAndAlgIndep23 (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (V₃ V₄ : Submodule ℚ K) (π_K w₂ w₃ : K) : Prop :=
  ExpFieldPureRelativePredimStep K E V₃ V₄ ∧
  (AlgebraicIndependent ℚ ![π_K, w₂] ∨ AlgebraicIndependent ℚ ![π_K, w₃])

/-- Syntactic join of Wave 3 (`PiTowerPureStepAndThreeTuple4`) and Wave 4
(`PiTowerPureStepAndAlgIndep234`). -/
def PiTowerPureStepAndThreeTupleOrAlgIndep234 : Prop :=
  PureRelativePredimStep4 ∧
  (AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 2] ∨
    AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 3] ∨
    PiTower.SchanuelAt PiTower.piTet4ThreeTuple)

/-- Abstract exponential-field counterpart of the syntactic join. -/
def ExpFieldPureStepAndThreeTupleOrAlgIndep23 (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (i_K π_K ℓ : K) (V₃ V₄ : Submodule ℚ K) (w₂ w₃ : K) : Prop :=
  ExpFieldPureRelativePredimStep K E V₃ V₄ ∧
  (AlgebraicIndependent ℚ ![π_K, w₂] ∨
    AlgebraicIndependent ℚ ![π_K, w₃] ∨
    ExpFieldSchanuelAt E ![i_K * π_K, ℓ, w₃ * ℓ])

/-- **Minimal Common Frontier (`PiTowerPureStepAndConditionalTowerTrdeg2`, `H_min`):**
Single non-disjunctive common consequence of `PiTowerRelativeSchanuel4`,
`PiTowerPureStepAndThreeTuple4`, and `PiTowerPureStepAndAlgIndep234`:
`PureRelativePredimStep4` together with `Irrational (^3 π) → 2 ≤ trdeg_ℚ ℚ(π, ^2 π, ^3 π, ^4 π)`. -/
def PiTowerPureStepAndConditionalTowerTrdeg2 : Prop :=
  PureRelativePredimStep4 ∧
  (Irrational (PiTower.tetration Real.pi 3) →
    ((2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ({Real.pi, PiTower.tetration Real.pi 2,
            PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4} : Set ℝ)))

/-- Abstract exponential-field counterpart of `PiTowerPureStepAndConditionalTowerTrdeg2`. -/
def ExpFieldPureStepAndConditionalTowerTrdeg2 (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (V₃ V₄ : Submodule ℚ K) (π_K w₂ w₃ w₄ : K) : Prop :=
  ExpFieldPureRelativePredimStep K E V₃ V₄ ∧
  ((¬ ∃ q : ℚ, (q : K) = w₃) →
    ((2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({π_K, w₂, w₃, w₄} : Set K)))

private theorem card_le_trdeg_adjoin_range_of_algIndep {K : Type} [Field K] [CharZero K]
    {m : ℕ} {f : Fin m → K} (hf : AlgebraicIndependent ℚ f) :
    ((m : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f)) := by
  let F := IntermediateField.adjoin ℚ (Set.range f)
  let fF : Fin m → F := fun i => ⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hfF : AlgebraicIndependent ℚ fF := by
    rw [algebraicIndependent_iff] at hf ⊢
    intro P hP; apply hf P
    have hcomp : F.val.comp (MvPolynomial.aeval fF) = MvPolynomial.aeval f :=
      MvPolynomial.algHom_ext fun i => by simp [fF]
    have hEq := congrArg (fun φ => φ P) hcomp
    change F.val (MvPolynomial.aeval fF P) = MvPolynomial.aeval f P at hEq
    rw [← hEq, hP, map_zero]
  simpa using hfF.cardinalMk_le_trdeg

private theorem algIndep_singleton_of_transcendental {K : Type} [Field K] [CharZero K] {x : K}
    (hx : Transcendental ℚ x) : AlgebraicIndependent ℚ ![x] := by
  rw [algebraicIndependent_iff]
  intro P hP
  let φ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ := MvPolynomial.aeval ![Polynomial.X]
  let ψ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ := Polynomial.aeval (MvPolynomial.X 0)
  have hψφ : ψ.comp φ = AlgHom.id ℚ _ :=
    MvPolynomial.algHom_ext fun i => by fin_cases i; simp [φ, ψ]
  have hev : (Polynomial.aeval x).comp φ = MvPolynomial.aeval ![x] :=
    MvPolynomial.algHom_ext fun i => by fin_cases i; simp [φ]
  have hφ0 : φ P = 0 := by
    by_contra hne
    apply hx ⟨φ P, hne, ?_⟩
    have h1 := congrArg (fun f => f P) hev
    simpa using h1.trans hP
  have h1 := congrArg (fun f => f P) hψφ
  change ψ (φ P) = P at h1
  rw [hφ0, map_zero] at h1
  exact h1.symm

/-- For any transcendental `x` over `ℚ` in a characteristic-zero field `K`, algebraic independence
of `![x, y]` over `ℚ` is equivalent to `y` being transcendental over `ℚ(x)`. -/
theorem algIndep_pair_iff_not_isAlgebraic_over_first {K : Type} [Field K] [CharZero K]
    {x y : K} (hx : Transcendental ℚ x) :
    AlgebraicIndependent ℚ ![x, y] ↔
      ¬ IsAlgebraic ↥(IntermediateField.adjoin ℚ ({x} : Set K)) y := by
  let F₁ := IntermediateField.adjoin ℚ ({x} : Set K)
  constructor
  · intro hind halg
    have h2_le := card_le_trdeg_adjoin_range_of_algIndep hind
    have halg_pair : ∀ u ∈ Set.range ![x, y], IsAlgebraic ↥F₁ u := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact isAlgebraic_algebraMap (R := ↥F₁) (A := K)
          ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x)⟩
      · exact halg
    have hF₁_le1 : Algebra.trdeg ℚ F₁ ≤ ((1 : ℕ) : Cardinal) := by
      have hcard : #({x} : Set K) = 1 := Cardinal.mk_singleton x
      exact (trdeg_adjoin_le_card ({x} : Set K)).trans_eq hcard
    have h21 : (2 : ℕ) ≤ 1 := by
      exact_mod_cast h2_le.trans ((trdeg_adjoin_le_of_forall_isAlgebraic F₁ halg_pair).trans hF₁_le1)
    omega
  · intro hnot_alg
    by_contra hnot_ind
    rw [algebraicIndependent_iff] at hnot_ind
    push Not at hnot_ind
    rcases hnot_ind with ⟨P, hP_eval, hP_ne⟩
    let xF : ↥F₁ := ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x)⟩
    let α : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
      MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
    let β : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
      Polynomial.eval₂RingHom (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))).toRingHom
        (MvPolynomial.X 1)
    have hβα : β.comp α.toRingHom = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro q; simp [α, β]
      · intro i; fin_cases i <;> simp [α, β]
    have hα_ne : α P ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f => f P) hβα
      change β (α P) = P at h1
      rw [h0, map_zero] at h1
      exact hP_ne h1.symm
    let evX : Polynomial ℚ →+* ↥F₁ := (Polynomial.aeval xF).toRingHom
    have hevX_inj : Function.Injective evX := by
      intro p₁ p₂ hp
      apply sub_eq_zero.mp
      by_contra hsub_ne
      apply hx ⟨p₁ - p₂, hsub_ne, ?_⟩
      have hsub0 : evX (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
      have hval := congrArg (Subtype.val : ↥F₁ → K) hsub0
      change ((Polynomial.aeval xF (p₁ - p₂) : ↥F₁) : K) = 0 at hval
      have hcomp := Polynomial.aeval_algHom_apply F₁.val xF (p₁ - p₂)
      exact hcomp.trans hval
    let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ↥F₁ :=
      MvPolynomial.aeval ![Polynomial.C xF, Polynomial.X]
    have hmap_eq : (Polynomial.mapRingHom evX).comp α.toRingHom = φ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro q
        simp [α, φ, evX, Polynomial.algebraMap_apply]
      · intro i; fin_cases i <;> simp [α, φ, evX]
    have hφ_eq : φ P = (α P).map evX := (congrArg (fun f => f P) hmap_eq).symm
    have hφ_ne : φ P ≠ 0 := by
      rw [hφ_eq]
      exact Polynomial.map_ne_zero_iff hevX_inj |>.mpr hα_ne
    have hev_comp : ((Polynomial.aeval (R := ↥F₁) y).restrictScalars ℚ).comp φ =
        MvPolynomial.aeval ![x, y] :=
      MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [φ, xF]
    have hφ_eval : Polynomial.aeval y (φ P) = 0 := by
      have h1 := congrArg (fun f => f P) hev_comp
      exact h1.trans hP_eval
    exact hnot_alg ⟨φ P, hφ_ne, hφ_eval⟩

/-- Three-element lift: if `![x, y]` is `ℚ`-algebraically independent and `z` is transcendental over
`ℚ(x, y)`, then `![x, y, z]` is `ℚ`-algebraically independent. -/
theorem algIndep_triple_of_algIndep_pair_and_not_isAlgebraic {K : Type} [Field K] [CharZero K]
    {x y z : K} (hxy : AlgebraicIndependent ℚ ![x, y])
    (hz : ¬ IsAlgebraic ↥(IntermediateField.adjoin ℚ ({x, y} : Set K)) z) :
    AlgebraicIndependent ℚ ![x, y, z] := by
  let F₂ := IntermediateField.adjoin ℚ ({x, y} : Set K)
  by_contra hnot3
  rw [algebraicIndependent_iff] at hnot3
  push Not at hnot3
  rcases hnot3 with ⟨P, hP_eval, hP_ne⟩
  let xF : ↥F₂ := ⟨x, IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)⟩
  let yF : ↥F₂ := ⟨y, IntermediateField.subset_adjoin ℚ _ (Or.inr (Set.mem_singleton y))⟩
  let α : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.aeval
      ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X]
  let β : Polynomial (MvPolynomial (Fin 2) ℚ) →+* MvPolynomial (Fin 3) ℚ :=
    Polynomial.eval₂RingHom
      (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 3), MvPolynomial.X 1]).toRingHom
      (MvPolynomial.X 2)
  have hβα : β.comp α.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [α, β]
    · intro i; fin_cases i <;> simp [α, β]
  have hα_ne : α P ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f => f P) hβα
    change β (α P) = P at h1
    rw [h0, map_zero] at h1
    exact hP_ne h1.symm
  let evXY : MvPolynomial (Fin 2) ℚ →+* ↥F₂ := (MvPolynomial.aeval ![xF, yF]).toRingHom
  have hevXY_inj : Function.Injective evXY := by
    intro p₁ p₂ hp
    apply sub_eq_zero.mp
    apply (algebraicIndependent_iff.mp hxy) (p₁ - p₂)
    have hsub0 : evXY (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
    have hval := congrArg (Subtype.val : ↥F₂ → K) hsub0
    change ((MvPolynomial.aeval ![xF, yF] (p₁ - p₂) : ↥F₂) : K) = 0 at hval
    have hcomp : F₂.val.comp (MvPolynomial.aeval ![xF, yF]) = MvPolynomial.aeval ![x, y] :=
      MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [xF, yF]
    have h1 := congrArg (fun f => f (p₁ - p₂)) hcomp
    exact h1.symm.trans hval
  let φ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ↥F₂ :=
    MvPolynomial.aeval ![Polynomial.C xF, Polynomial.C yF, Polynomial.X]
  have hmap_eq : (Polynomial.mapRingHom evXY).comp α.toRingHom = φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [α, φ, evXY, Polynomial.algebraMap_apply]
    · intro i; fin_cases i <;> simp [α, φ, evXY]
  have hφ_eq : φ P = (α P).map evXY := (congrArg (fun f => f P) hmap_eq).symm
  have hφ_ne : φ P ≠ 0 := by
    rw [hφ_eq]
    exact Polynomial.map_ne_zero_iff hevXY_inj |>.mpr hα_ne
  have hev_comp : ((Polynomial.aeval (R := ↥F₂) z).restrictScalars ℚ).comp φ =
      MvPolynomial.aeval ![x, y, z] :=
    MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [φ, xF, yF]
  have hφ_eval : Polynomial.aeval z (φ P) = 0 := by
    have h1 := congrArg (fun f => f P) hev_comp
    exact h1.trans hP_eval
  exact hz ⟨φ P, hφ_ne, hφ_eval⟩

/-- Unconditional specialization of `algIndep_pair_iff_not_isAlgebraic_over_first` at `Real.pi`. -/
theorem algIndep_pi_pair_iff_not_isAlgebraic_over_pi (y : ℝ) :
    AlgebraicIndependent ℚ ![Real.pi, y] ↔
      ¬ IsAlgebraic ↥(IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ)) y :=
  algIndep_pair_iff_not_isAlgebraic_over_first PiTower.transcendental_pi

/-- **Exact Equivalence (`PiTowerPureStepAndAlgIndep234` ↔ Not-Both-Algebraic-Over-`ℚ(π)`):**
Because `Transcendental ℚ Real.pi` holds unconditionally, `PiTowerPureStepAndAlgIndep234` is
kernel-equivalent (`↔`) to
`PureRelativePredimStep4 ∧ ¬ (IsAlgebraic ↥ℚ(π) (^2 π) ∧ IsAlgebraic ↥ℚ(π) (^3 π))`. -/
theorem piTowerPureStepAndAlgIndep234_iff_not_both_isAlgebraic :
    PiTowerPureStepAndAlgIndep234 ↔
      PureRelativePredimStep4 ∧
        ¬ (IsAlgebraic ↥(IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ))
            (PiTower.tetration Real.pi 2) ∧
          IsAlgebraic ↥(IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ))
            (PiTower.tetration Real.pi 3)) := by
  unfold PiTowerPureStepAndAlgIndep234
  rw [algIndep_pi_pair_iff_not_isAlgebraic_over_pi,
    algIndep_pi_pair_iff_not_isAlgebraic_over_pi, not_and_or]

/-- For any transcendental `π_K` over `ℚ`, `2 ≤ trdeg_ℚ ℚ(π_K, w₂, w₃, w₄)` is equivalent to at
least one of `(π_K, w₂)`, `(π_K, w₃)`, `(π_K, w₄)` being algebraically independent over `ℚ`. -/
theorem tower_trdeg_ge_two_iff_algIndep_disjunction {K : Type} [Field K] [CharZero K]
    {π_K w₂ w₃ w₄ : K} (hπ : Transcendental ℚ π_K) :
    ((2 : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({π_K, w₂, w₃, w₄} : Set K)) ↔
      (AlgebraicIndependent ℚ ![π_K, w₂] ∨
        AlgebraicIndependent ℚ ![π_K, w₃] ∨
        AlgebraicIndependent ℚ ![π_K, w₄]) := by
  let S : Set K := {π_K, w₂, w₃, w₄}
  let F₁ := IntermediateField.adjoin ℚ ({π_K} : Set K)
  constructor
  · intro h2
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hn2, hn3, hn4⟩
    have ha2 : IsAlgebraic ↥F₁ w₂ :=
      not_not.mp ((algIndep_pair_iff_not_isAlgebraic_over_first hπ).not.mp hn2)
    have ha3 : IsAlgebraic ↥F₁ w₃ :=
      not_not.mp ((algIndep_pair_iff_not_isAlgebraic_over_first hπ).not.mp hn3)
    have ha4 : IsAlgebraic ↥F₁ w₄ :=
      not_not.mp ((algIndep_pair_iff_not_isAlgebraic_over_first hπ).not.mp hn4)
    have halgS : ∀ u ∈ S, IsAlgebraic ↥F₁ u := by
      rintro u (hu | hu | hu | hu)
      · rw [hu]
        exact isAlgebraic_algebraMap (R := ↥F₁) (A := K)
          ⟨π_K, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton π_K)⟩
      · rw [hu]; exact ha2
      · rw [hu]; exact ha3
      · rw [hu]; exact ha4
    have hF₁_le1 : Algebra.trdeg ℚ F₁ ≤ ((1 : ℕ) : Cardinal) := by
      have hcard : #({π_K} : Set K) = 1 := Cardinal.mk_singleton π_K
      exact (trdeg_adjoin_le_card ({π_K} : Set K)).trans_eq hcard
    have h21 : (2 : ℕ) ≤ 1 := by
      exact_mod_cast h2.trans ((trdeg_adjoin_le_of_forall_isAlgebraic F₁ halgS).trans hF₁_le1)
    omega
  · rintro (h2 | h3 | h4)
    · refine (card_le_trdeg_adjoin_range_of_algIndep h2).trans (trdeg_adjoin_mono ℚ ?_)
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · refine (card_le_trdeg_adjoin_range_of_algIndep h3).trans (trdeg_adjoin_mono ℚ ?_)
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · refine (card_le_trdeg_adjoin_range_of_algIndep h4).trans (trdeg_adjoin_mono ℚ ?_)
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))

/-- Equivalence of `PiTowerPureStepAndConditionalTowerTrdeg2` (`H_min`) with the not-all-three
algebraic-over-`ℚ(π)` condition. -/
theorem piTowerPureStepAndConditionalTowerTrdeg2_iff_not_all_isAlgebraic :
    PiTowerPureStepAndConditionalTowerTrdeg2 ↔
      PureRelativePredimStep4 ∧
        (Irrational (PiTower.tetration Real.pi 3) →
          ¬ (IsAlgebraic ↥(IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ))
              (PiTower.tetration Real.pi 2) ∧
            IsAlgebraic ↥(IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ))
              (PiTower.tetration Real.pi 3) ∧
            IsAlgebraic ↥(IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ))
              (PiTower.tetration Real.pi 4))) := by
  unfold PiTowerPureStepAndConditionalTowerTrdeg2
  rw [tower_trdeg_ge_two_iff_algIndep_disjunction PiTower.transcendental_pi,
    algIndep_pi_pair_iff_not_isAlgebraic_over_pi,
    algIndep_pi_pair_iff_not_isAlgebraic_over_pi,
    algIndep_pi_pair_iff_not_isAlgebraic_over_pi]
  constructor
  · rintro ⟨hpure, h⟩
    refine ⟨hpure, fun hirr ⟨h2, h3, h4⟩ => ?_⟩
    rcases h hirr with hn2 | hn3 | hn4
    · exact hn2 h2
    · exact hn3 h3
    · exact hn4 h4
  · rintro ⟨hpure, h⟩
    refine ⟨hpure, fun hirr => ?_⟩
    by_contra hnone
    push Not at hnone
    exact h hirr ⟨hnone.1, hnone.2.1, hnone.2.2⟩

/-! ## Section 2: Forward Diamond Implications, Exact Bridges, and `^4 π ∉ ℤ` Reductions on `(ℂ, exp)` -/

private theorem complexExpUnit_zero : complexExpUnit 0 = 1 :=
  Units.ext (by simp [complexExpUnit])

private theorem complexExpUnit_add (a b : ℂ) :
    complexExpUnit (a + b) = complexExpUnit a * complexExpUnit b :=
  Units.ext (by simp [complexExpUnit, Complex.exp_add])

private theorem trdeg_adjoin_eq_of_set_eq {K : Type} [Field K] [CharZero K]
    {S T : Set K} (hST : S = T) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) =
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) :=
  le_antisymm (trdeg_adjoin_mono ℚ hST.subset) (trdeg_adjoin_mono ℚ hST.symm.subset)

private theorem trdeg_complexExpUnit_eq (V : Submodule ℚ ℂ) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((V : Set ℂ) ∪ (fun x : ℂ => ((complexExpUnit x : ℂˣ) : ℂ)) '' (V : Set ℂ))) =
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ ((V : Set ℂ) ∪ Complex.exp '' (V : Set ℂ))) :=
  trdeg_adjoin_eq_of_set_eq (by ext z; simp [complexExpUnit])

private theorem expGraphSet_round4_complexExpUnit_eq (V : Submodule ℚ ℂ) :
    PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => complexExpUnit x.1) V le_top =
      (V : Set ℂ) ∪ Complex.exp '' (V : Set ℂ) := by
  ext z
  simp [PiTower.FrozenRound4.expGraphSet, complexExpUnit]

private theorem trdeg_piTowerSubspace_eq_tuple (k : ℕ) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (((Submodule.span ℚ (Set.range (PiTower.piTowerExponents k)) : Submodule ℚ ℂ) : Set ℂ) ∪
            Complex.exp ''
              ((Submodule.span ℚ (Set.range (PiTower.piTowerExponents k)) : Submodule ℚ ℂ) : Set ℂ))) =
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (PiTower.piTowerExponents k) ∪
            Set.range (Complex.exp ∘ PiTower.piTowerExponents k))) := by
  have htr := trdeg_expGraphSet_span_eq complexExpUnit complexExpUnit_zero complexExpUnit_add
    (PiTower.piTowerExponents k)
  rw [trdeg_adjoin_algCl_eq, trdeg_adjoin_algCl_eq,
    expGraphSet_round4_complexExpUnit_eq] at htr
  exact htr

private noncomputable def mulLogPiLinear : ℝ →ₗ[ℚ] ℂ where
  toFun x := (x : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)
  map_add' x y := by push_cast; ring
  map_smul' q x := by
    simp only [Rat.smul_def, RingHom.id_apply]
    push_cast; ring

private theorem mulLogPiLinear_injective : Function.Injective mulLogPiLinear := by
  intro x y hxy
  have hlog : ((Real.log Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr PiTower.log_pi_ne_zero
  exact Complex.ofReal_injective (mul_right_cancel₀ hlog hxy)

private theorem finrank_piTowerSubspace_eq_succ (k : ℕ) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (PiTower.piTowerExponents k))) =
      Module.finrank ℚ
        (Submodule.span ℚ (Set.range fun j : Fin k => PiTower.tetration Real.pi j.1)) + 1 := by
  let v₀ : ℂ := Complex.I * (Real.pi : ℂ)
  let W : Submodule ℚ ℝ :=
    Submodule.span ℚ (Set.range fun j : Fin k => PiTower.tetration Real.pi j.1)
  have : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  let V₀ : Submodule ℚ ℂ := ℚ ∙ v₀
  let V₁ : Submodule ℚ ℂ := W.map mulLogPiLinear
  have hv₀_ne : v₀ ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsup : Submodule.span ℚ (Set.range (PiTower.piTowerExponents k)) = V₀ ⊔ V₁ := by
    have hV₁ : V₁ = Submodule.span ℚ
        (mulLogPiLinear '' Set.range fun j : Fin k => PiTower.tetration Real.pi j.1) :=
      Submodule.map_span mulLogPiLinear _
    dsimp only [V₀]
    rw [hV₁, ← Submodule.span_union]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inl rfl
      · exact Or.inr ⟨PiTower.tetration Real.pi j.1, ⟨j, rfl⟩, rfl⟩
    · rintro (rfl | ⟨x, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  have hinf : V₀ ⊓ V₁ = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz0, hz1⟩
    change z ∈ ℚ ∙ v₀ at hz0
    rw [Submodule.mem_span_singleton] at hz0
    rcases hz0 with ⟨q, rfl⟩
    rcases hz1 with ⟨x, _, hxz⟩
    have him1 : (mulLogPiLinear x).im = 0 := by
      have hcast : mulLogPiLinear x = ((x * Real.log Real.pi : ℝ) : ℂ) := by
        simp [mulLogPiLinear]
      rw [hcast, Complex.ofReal_im]
    have him0 : (q • v₀).im = (q : ℝ) * Real.pi := by
      simp [v₀, Rat.smul_def]
    have hq_pi : (q : ℝ) * Real.pi = 0 := by
      rw [← him0, ← hxz, him1]
    have hq0 : q = 0 := by
      have hR : (q : ℝ) = 0 := (mul_eq_zero.mp hq_pi).resolve_right Real.pi_ne_zero
      exact_mod_cast hR
    simp [hq0]
  have hfin_eq := Submodule.finrank_sup_add_finrank_inf_eq V₀ V₁
  have hbot : Module.finrank ℚ (⊥ : Submodule ℚ ℂ) = 0 := by simp
  rw [← hsup, hinf, hbot, add_zero] at hfin_eq
  have hV₀_rank : Module.finrank ℚ V₀ = 1 := finrank_span_singleton hv₀_ne
  have hV₁_rank : Module.finrank ℚ V₁ = Module.finrank ℚ W :=
    (Submodule.equivMapOfInjective mulLogPiLinear mulLogPiLinear_injective W).finrank_eq.symm
  calc Module.finrank ℚ (Submodule.span ℚ (Set.range (PiTower.piTowerExponents k)))
      = Module.finrank ℚ V₀ + Module.finrank ℚ V₁ := hfin_eq
    _ = 1 + Module.finrank ℚ W := by rw [hV₀_rank, hV₁_rank]
    _ = Module.finrank ℚ W + 1 := Nat.add_comm _ _

private theorem range_tet_three_eq :
    (Set.range fun j : Fin 3 => PiTower.tetration Real.pi j.1) =
      Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2] := by
  ext x
  simp only [Set.mem_range]
  constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, rfl⟩

private theorem range_tet_four_eq :
    (Set.range fun j : Fin 4 => PiTower.tetration Real.pi j.1) =
      Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3] := by
  ext x
  simp only [Set.mem_range]
  constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private theorem pureRelativePredimStep4_iff :
    PureRelativePredimStep4 ↔
      (Module.finrank ℚ piTowerSubspace4 : Cardinal) +
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ((piTowerSubspace3 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace3 : Set ℂ))) ≤
        (Module.finrank ℚ piTowerSubspace3 : Cardinal) +
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) := by
  unfold PureRelativePredimStep4 ExpFieldPureRelativePredimStep
  rw [trdeg_complexExpUnit_eq piTowerSubspace3, trdeg_complexExpUnit_eq piTowerSubspace4]

private theorem linIndep_one_pi : LinearIndependent ℚ ![(1 : ℝ), Real.pi] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hg
  have hg1 : g 1 = 0 := by
    by_contra hne
    apply PiTower.transcendental_pi.irrational
    refine ⟨-(g 0 / g 1), ?_⟩
    have hneR : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    push_cast; field_simp [hneR]; linarith
  have hg0 : g 0 = 0 := by
    have hR : (g 0 : ℝ) = 0 := by simpa [hg1] using hsum
    exact_mod_cast hR
  intro i; fin_cases i
  · exact hg0
  · exact hg1

private theorem mem_span_pair_exists {a b x : ℝ}
    (hx : x ∈ Submodule.span ℚ (Set.range ![a, b])) :
    ∃ q₀ q₁ : ℚ, x = (q₀ : ℝ) * a + (q₁ : ℝ) * b := by
  induction hx using Submodule.span_induction with
  | mem s hs =>
    rcases hs with ⟨i, rfl⟩; fin_cases i
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add u v _ _ hu hv =>
    rcases hu with ⟨u0, u1, rfl⟩; rcases hv with ⟨v0, v1, rfl⟩
    exact ⟨u0 + v0, u1 + v1, by push_cast; ring⟩
  | smul q u _ hu =>
    rcases hu with ⟨u0, u1, rfl⟩
    exact ⟨q * u0, q * u1, by simp only [Rat.smul_def]; push_cast; ring⟩

private theorem mem_span_triple_exists {a b c x : ℝ}
    (hx : x ∈ Submodule.span ℚ (Set.range ![a, b, c])) :
    ∃ q₀ q₁ q₂ : ℚ, x = (q₀ : ℝ) * a + (q₁ : ℝ) * b + (q₂ : ℝ) * c := by
  induction hx using Submodule.span_induction with
  | mem s hs =>
    rcases hs with ⟨i, rfl⟩; fin_cases i
    · exact ⟨1, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp⟩
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add u v _ _ hu hv =>
    rcases hu with ⟨u0, u1, u2, rfl⟩; rcases hv with ⟨v0, v1, v2, rfl⟩
    exact ⟨u0 + v0, u1 + v1, u2 + v2, by push_cast; ring⟩
  | smul q u _ hu =>
    rcases hu with ⟨u0, u1, u2, rfl⟩
    exact ⟨q * u0, q * u1, q * u2, by simp only [Rat.smul_def]; push_cast; ring⟩

private theorem finrank_subspace4_eq_succ_of_tet3_not_mem_span
    (hw3 : PiTower.tetration Real.pi 3 ∉
      Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2])) :
    Module.finrank ℚ piTowerSubspace4 = Module.finrank ℚ piTowerSubspace3 + 1 := by
  let W₃ : Submodule ℚ ℝ :=
    Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2])
  let W₄ : Submodule ℚ ℝ :=
    Submodule.span ℚ
      (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3])
  have hfin3 : Module.finrank ℚ piTowerSubspace3 = Module.finrank ℚ W₃ + 1 := by
    rw [piTowerSubspace3, finrank_piTowerSubspace_eq_succ 3, range_tet_three_eq]
  have hfin4 : Module.finrank ℚ piTowerSubspace4 = Module.finrank ℚ W₄ + 1 := by
    rw [piTowerSubspace4, finrank_piTowerSubspace_eq_succ 4, range_tet_four_eq]
  have : FiniteDimensional ℚ W₃ := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hw3_ne : PiTower.tetration Real.pi 3 ≠ 0 := (PiTower.tetration_pi_pos 3).ne'
  have hsupW : W₄ = W₃ ⊔ (ℚ ∙ PiTower.tetration Real.pi 3) := by
    dsimp only [W₃, W₄]
    rw [← Submodule.span_union]
    congr 1
    ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨j, rfl⟩ | rfl)
      · fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hinfW : W₃ ⊓ (ℚ ∙ PiTower.tetration Real.pi 3) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx3, hx1⟩
    change x ∈ ℚ ∙ PiTower.tetration Real.pi 3 at hx1
    rw [Submodule.mem_span_singleton] at hx1
    rcases hx1 with ⟨q, rfl⟩
    by_cases hq : q = 0
    · simp [hq]
    · exfalso
      apply hw3
      have hmem := Submodule.smul_mem W₃ q⁻¹ hx3
      rwa [inv_smul_smul₀ hq] at hmem
  have hfinW := Submodule.finrank_sup_add_finrank_inf_eq W₃ (ℚ ∙ PiTower.tetration Real.pi 3)
  have hbotR : Module.finrank ℚ (⊥ : Submodule ℚ ℝ) = 0 := by simp
  rw [← hsupW, hinfW, hbotR, add_zero, finrank_span_singleton hw3_ne] at hfinW
  omega

private theorem pureRelativePredimStep4_and_tet3_not_mem_span_implies_not_int_tet4 :
    PureRelativePredimStep4 ∧
      PiTower.tetration Real.pi 3 ∉
        Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2]) →
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨hstep, hw3⟩ ⟨N, hN⟩
  rw [pureRelativePredimStep4_iff] at hstep
  have hfin_succ := finrank_subspace4_eq_succ_of_tet3_not_mem_span hw3
  let F₃ := IntermediateField.adjoin ℚ
    (Set.range (PiTower.piTowerExponents 3) ∪
      Set.range (Complex.exp ∘ PiTower.piTowerExponents 3))
  have hsubF : IntermediateField.adjoin ℚ
      (Set.range (PiTower.piTowerExponents 4) ∪
        Set.range (Complex.exp ∘ PiTower.piTowerExponents 4)) ≤ F₃ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨1, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨2, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨3, rfl⟩)
      · have hlog_F3 : ((Real.log Real.pi : ℝ) : ℂ) ∈ F₃ :=
          IntermediateField.subset_adjoin ℚ _
            (Or.inl ⟨1, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents]⟩)
        have hw3_F3 : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) ∈ F₃ :=
          IntermediateField.subset_adjoin ℚ _
            (Or.inr ⟨3, PiTower.exp_piSchanuelExponents_succ 3 2 (by decide)⟩)
        simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
          F₃.mul_mem hw3_F3 hlog_F3
    · simp only [Function.comp_apply]
      fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨0, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨1, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨2, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨3, rfl⟩)
      · change Complex.exp (PiTower.piSchanuelExponents 4 ⟨3 + 1, by decide⟩) ∈ F₃
        rw [PiTower.exp_piSchanuelExponents_succ 4 3 (by decide), hN]
        exact F₃.intCast_mem N
  have htr_le : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piTowerSubspace3 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace3 : Set ℂ))) := by
    rw [piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4,
      piTowerSubspace3, trdeg_piTowerSubspace_eq_tuple 3]
    exact trdeg_le_of_injective (IntermediateField.inclusion hsubF)
      (IntermediateField.inclusion_injective hsubF)
  have htr3_fin : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((piTowerSubspace3 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace3 : Set ℂ))) <
      Cardinal.aleph0 := by
    rw [piTowerSubspace3, trdeg_piTowerSubspace_eq_tuple 3]
    have hcard_le : Algebra.trdeg ℚ F₃ ≤
        #(Set.range (PiTower.piTowerExponents 3) ∪
          Set.range (Complex.exp ∘ PiTower.piTowerExponents 3) : Set ℂ) :=
      trdeg_adjoin_le_card _
    have hset_fin : (Set.range (PiTower.piTowerExponents 3) ∪
        Set.range (Complex.exp ∘ PiTower.piTowerExponents 3)).Finite :=
      (Set.finite_range _).union (Set.finite_range _)
    exact lt_of_le_of_lt hcard_le (Cardinal.lt_aleph0_iff_set_finite.mpr hset_fin)
  obtain ⟨m3, hm3⟩ := Cardinal.lt_aleph0.mp htr3_fin
  obtain ⟨m4, hm4⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt htr_le htr3_fin)
  rw [hm3, hm4] at htr_le hstep
  rw [hfin_succ] at hstep
  have hm_le : m4 ≤ m3 := by exact_mod_cast htr_le
  have hstep_nat : (Module.finrank ℚ piTowerSubspace3 + 1) + m3 ≤
      Module.finrank ℚ piTowerSubspace3 + m4 := by exact_mod_cast hstep
  omega

private theorem isAlgebraic_tet2_over_pi_of_tet3_linear_and_tet4_int {N : ℤ}
    (htet4 : PiTower.tetration Real.pi 4 = (N : ℝ))
    {q₀ q₁ q₂ : ℚ}
    (ht3_eq : PiTower.tetration Real.pi 3 =
      (q₀ : ℝ) + (q₁ : ℝ) * Real.pi + (q₂ : ℝ) * PiTower.tetration Real.pi 2) :
    IsAlgebraic ↥(IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ))
      (PiTower.tetration Real.pi 2) := by
  have hN_gt3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N htet4
  let t : ℝ := Real.pi
  have ht_pos : 0 < t := Real.pi_pos
  have ht_ne : t ≠ 0 := Real.pi_ne_zero
  have ht2_pos : 0 < PiTower.tetration t 2 := PiTower.tetration_pi_pos 2
  have ht3_pos : 0 < PiTower.tetration t 3 := PiTower.tetration_pi_pos 3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  let q : ℕ := q₀.den * q₁.den * q₂.den
  let p₁ : ℤ := q₀.num * ((q₁.den * q₂.den : ℕ) : ℤ)
  let p₂ : ℤ := q₁.num * ((q₀.den * q₂.den : ℕ) : ℤ)
  let p₃ : ℤ := q₂.num * ((q₀.den * q₁.den : ℕ) : ℤ)
  have hq_pos : 0 < q := Nat.mul_pos (Nat.mul_pos q₀.pos q₁.pos) q₂.pos
  have hqa : (q : ℚ) * q₀ = (p₁ : ℚ) := by
    dsimp only [q, p₁]; push_cast
    linear_combination ((q₁.den : ℚ) * (q₂.den : ℚ)) * Rat.mul_den_eq_num q₀
  have hqb : (q : ℚ) * q₁ = (p₂ : ℚ) := by
    dsimp only [q, p₂]; push_cast
    linear_combination ((q₀.den : ℚ) * (q₂.den : ℚ)) * Rat.mul_den_eq_num q₁
  have hqc : (q : ℚ) * q₂ = (p₃ : ℚ) := by
    dsimp only [q, p₃]; push_cast
    linear_combination ((q₀.den : ℚ) * (q₁.den : ℚ)) * Rat.mul_den_eq_num q₂
  have rpow_zpow : ∀ {x : ℝ} (_ : 0 < x) {u : ℚ} {p : ℤ},
      (q : ℚ) * u = (p : ℚ) → (x ^ (u : ℝ)) ^ q = x ^ p := by
    intro x hx u p hqu
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_comm]
    have hR : (q : ℝ) * (u : ℝ) = (p : ℝ) := by exact_mod_cast hqu
    rw [hR, Real.rpow_intCast]
  have hpow : (N : ℝ) ^ q =
      t ^ p₁ * (PiTower.tetration t 2) ^ p₂ *
        ((q₀ : ℝ) + (q₁ : ℝ) * t + (q₂ : ℝ) * PiTower.tetration t 2) ^ p₃ := by
    have h4 : (N : ℝ) = t ^ ((q₀ : ℝ) + (q₁ : ℝ) * t + (q₂ : ℝ) * PiTower.tetration t 2) := by
      rw [← htet4, PiTower.tetration_succ, ht3_eq]
    have hexp_sum : t ^ ((q₀ : ℝ) + (q₁ : ℝ) * t + (q₂ : ℝ) * PiTower.tetration t 2) =
        t ^ (q₀ : ℝ) * (PiTower.tetration t 2) ^ (q₁ : ℝ) *
          (PiTower.tetration t 3) ^ (q₂ : ℝ) := by
      rw [Real.rpow_add ht_pos, Real.rpow_add ht_pos]
      congr 1
      · congr 1
        rw [PiTower.tetration_two, ← Real.rpow_mul ht_pos.le, mul_comm]
      · rw [PiTower.tetration_succ t 2, ← Real.rpow_mul ht_pos.le, mul_comm]
    rw [h4, hexp_sum, mul_pow, mul_pow,
      rpow_zpow ht_pos hqa, rpow_zpow ht2_pos hqb, rpow_zpow ht3_pos hqc, ht3_eq]
  let posZ : ℤ → ℕ := fun z => z.toNat
  let negZ : ℤ → ℕ := fun z => (-z).toNat
  have zpow_split : ∀ {x : ℝ} (hx : x ≠ 0) (z : ℤ),
      x ^ z = x ^ posZ z / x ^ negZ z := by
    intro x hx z
    have hz : (posZ z : ℤ) - (negZ z : ℤ) = z := by dsimp only [posZ, negZ]; omega
    conv_lhs => rw [← hz]
    rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]
  have h3_ne : ((q₀ : ℝ) + (q₁ : ℝ) * t + (q₂ : ℝ) * PiTower.tetration t 2) ≠ 0 := by
    rw [← ht3_eq]; exact ht3_pos.ne'
  rw [zpow_split ht_ne p₁, zpow_split ht2_pos.ne' p₂, zpow_split h3_ne p₃] at hpow
  have hd1 : t ^ negZ p₁ ≠ 0 := pow_ne_zero _ ht_ne
  have hd2 : (PiTower.tetration t 2) ^ negZ p₂ ≠ 0 := pow_ne_zero _ ht2_pos.ne'
  have hd3 : ((q₀ : ℝ) + (q₁ : ℝ) * t + (q₂ : ℝ) * PiTower.tetration t 2) ^ negZ p₃ ≠ 0 :=
    pow_ne_zero _ h3_ne
  have hidN : (N : ℝ) ^ q * t ^ negZ p₁ * (PiTower.tetration t 2) ^ negZ p₂ *
      ((q₀ : ℝ) + (q₁ : ℝ) * t + (q₂ : ℝ) * PiTower.tetration t 2) ^ negZ p₃ =
      t ^ posZ p₁ * (PiTower.tetration t 2) ^ posZ p₂ *
      ((q₀ : ℝ) + (q₁ : ℝ) * t + (q₂ : ℝ) * PiTower.tetration t 2) ^ posZ p₃ := by
    have hmul := congrArg (fun u =>
      u * (t ^ negZ p₁ * (PiTower.tetration t 2) ^ negZ p₂ *
        ((q₀ : ℝ) + (q₁ : ℝ) * t + (q₂ : ℝ) * PiTower.tetration t 2) ^ negZ p₃)) hpow
    field_simp [hd1, hd2, hd3] at hmul
    linarith
  let F := IntermediateField.adjoin ℚ ({t} : Set ℝ)
  let tF : F := ⟨t, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let αF : F := ⟨(q₀ : ℝ) + (q₁ : ℝ) * t,
    F.add_mem (F.algebraMap_mem q₀) (F.mul_mem (F.algebraMap_mem q₁) tF.2)⟩
  let NF : F := algebraMap ℚ F (N : ℚ)
  let cF : F := algebraMap ℚ F q₂
  have htF_ne : tF ≠ 0 := fun h => ht_ne (congrArg Subtype.val h)
  have hNF_ne : NF ≠ 0 := fun h => hN_pos.ne' (by simpa [NF] using congrArg Subtype.val h)
  let Q : Polynomial F :=
    Polynomial.C (NF ^ q * tF ^ negZ p₁) * Polynomial.X ^ negZ p₂ *
      (Polynomial.C αF + Polynomial.C cF * Polynomial.X) ^ negZ p₃ -
    Polynomial.C (tF ^ posZ p₁) * Polynomial.X ^ posZ p₂ *
      (Polynomial.C αF + Polynomial.C cF * Polynomial.X) ^ posZ p₃
  have hQ_eval : Polynomial.aeval (PiTower.tetration t 2) Q = 0 := by
    dsimp only [Q]
    simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X]
    convert sub_eq_zero.mpr hidN using 1
    simp [NF, tF, αF, cF]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hEq := sub_eq_zero.mp hQ0
    by_cases hc0 : q₂ = 0
    · have hp3_zero : p₃ = 0 := by
        have : (p₃ : ℚ) = 0 := by rw [← hqc, hc0, mul_zero]
        exact_mod_cast this
      have hp3_pos0 : posZ p₃ = 0 := by simp [posZ, hp3_zero]
      have hp3_neg0 : negZ p₃ = 0 := by simp [negZ, hp3_zero]
      rw [hp3_pos0, hp3_neg0] at hEq
      simp only [pow_zero, mul_one] at hEq
      by_cases hp2_zero : p₂ = 0
      · have hb0 : q₁ = 0 := by
          have : (q : ℚ) * q₁ = 0 := by rw [hqb, hp2_zero]; simp
          exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hq_pos.ne')
        have hirr3 : Irrational (PiTower.tetration Real.pi 3) :=
          PiTower.tet4_int_implies_irrational_tet3 ⟨N, htet4⟩
        exact hirr3 ⟨q₀, by simpa [hb0, hc0] using ht3_eq.symm⟩
      · have hev0 := congrArg (Polynomial.eval (0 : F)) hEq
        rcases lt_or_gt_of_ne hp2_zero with hp2_lt | hp2_gt
        · have hpos2 : posZ p₂ = 0 := by dsimp only [posZ]; omega
          have hneg2 : 0 < negZ p₂ := by dsimp only [negZ]; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X, hpos2, pow_zero, mul_one, zero_pow hneg2.ne', mul_zero] at hev0
          exact pow_ne_zero _ htF_ne hev0.symm
        · have hpos2 : 0 < posZ p₂ := by dsimp only [posZ]; omega
          have hneg2 : negZ p₂ = 0 := by dsimp only [negZ]; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X, hneg2, pow_zero, mul_one, zero_pow hpos2.ne', mul_zero] at hev0
          exact mul_ne_zero (pow_ne_zero _ hNF_ne) (pow_ne_zero _ htF_ne) hev0
    · have hcF_ne : cF ≠ 0 := fun h0 => hc0 (by simpa [cF] using congrArg Subtype.val h0)
      have hp3_ne : p₃ ≠ 0 := by
        intro h0
        have : (q : ℚ) * q₂ = 0 := by rw [hqc, h0]; simp
        exact hc0 ((mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hq_pos.ne'))
      by_cases hα0 : αF = 0
      · have hab_R : (q₀ : ℝ) + (q₁ : ℝ) * t = 0 := congrArg Subtype.val hα0
        have hb0 : q₁ = 0 := by
          by_contra hne
          apply PiTower.transcendental_pi.irrational
          refine ⟨-(q₀ / q₁), ?_⟩
          have hneR : (q₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
          push_cast; field_simp [hneR]; linarith
        have ha0 : q₀ = 0 := by
          rw [hb0, Rat.cast_zero, zero_mul, add_zero] at hab_R
          exact Rat.cast_eq_zero.mp hab_R
        have hp1_zero : p₁ = 0 := by
          have : (p₁ : ℚ) = 0 := by rw [← hqa, ha0, mul_zero]
          exact_mod_cast this
        have hp2_zero : p₂ = 0 := by
          have : (p₂ : ℚ) = 0 := by rw [← hqb, hb0, mul_zero]
          exact_mod_cast this
        have hev0 := congrArg (Polynomial.eval (0 : F)) hEq
        have hpos1 : posZ p₁ = 0 := by simp [posZ, hp1_zero]
        have hneg1 : negZ p₁ = 0 := by simp [negZ, hp1_zero]
        have hpos2 : posZ p₂ = 0 := by simp [posZ, hp2_zero]
        have hneg2 : negZ p₂ = 0 := by simp [negZ, hp2_zero]
        rw [hα0, hpos1, hneg1, hpos2, hneg2] at hev0
        rcases lt_or_gt_of_ne hp3_ne with hp3_lt | hp3_gt
        · have hpos3 : posZ p₃ = 0 := by dsimp only [posZ]; omega
          have hneg3 : 0 < negZ p₃ := by dsimp only [negZ]; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, hpos3, pow_zero, mul_one, zero_add,
            mul_zero, zero_pow hneg3.ne'] at hev0
          exact zero_ne_one hev0
        · have hpos3 : 0 < posZ p₃ := by dsimp only [posZ]; omega
          have hneg3 : negZ p₃ = 0 := by dsimp only [negZ]; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, hneg3, pow_zero, mul_one, zero_add,
            mul_zero, zero_pow hpos3.ne'] at hev0
          exact pow_ne_zero _ hNF_ne hev0
      · let r0 : F := -(αF / cF)
        have hr0_ne : r0 ≠ 0 := neg_ne_zero.mpr (div_ne_zero hα0 hcF_ne)
        have hlin_r0 : αF + cF * r0 = 0 := by dsimp only [r0]; field_simp [hcF_ne]; ring
        have hevr := congrArg (Polynomial.eval r0) hEq
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, hlin_r0] at hevr
        rcases lt_or_gt_of_ne hp3_ne with hp3_lt | hp3_gt
        · have hpos3 : posZ p₃ = 0 := by dsimp only [posZ]; omega
          have hneg3 : 0 < negZ p₃ := by dsimp only [negZ]; omega
          rw [hpos3, pow_zero, mul_one, zero_pow hneg3.ne', mul_zero] at hevr
          exact mul_ne_zero (pow_ne_zero _ htF_ne) (pow_ne_zero _ hr0_ne) hevr.symm
        · have hpos3 : 0 < posZ p₃ := by dsimp only [posZ]; omega
          have hneg3 : negZ p₃ = 0 := by dsimp only [negZ]; omega
          rw [hneg3, pow_zero, mul_one, zero_pow hpos3.ne', mul_zero] at hevr
          exact mul_ne_zero
            (mul_ne_zero (pow_ne_zero _ hNF_ne) (pow_ne_zero _ htF_ne))
            (pow_ne_zero _ hr0_ne) hevr
  exact ⟨Q, hQ_ne, hQ_eval⟩

/-- **Minimal Common Frontier Sufficiency (`H_min → ^4 π ∉ ℤ`):**
`PiTowerPureStepAndConditionalTowerTrdeg2` implies `¬ ∃ N : ℤ, tetration Real.pi 4 = N`. -/
theorem conditionalTowerTrdeg2_implies_not_int_tet4
    (h : PiTowerPureStepAndConditionalTowerTrdeg2) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  let W₃ : Submodule ℚ ℝ :=
    Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2])
  by_cases hw3 : PiTower.tetration Real.pi 3 ∈ W₃
  · rcases mem_span_triple_exists hw3 with ⟨q₀, q₁, q₂, hq⟩
    have ht3_eq : PiTower.tetration Real.pi 3 =
        (q₀ : ℝ) + (q₁ : ℝ) * Real.pi + (q₂ : ℝ) * PiTower.tetration Real.pi 2 := by
      rw [hq]; ring
    let F_pi := IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ)
    have hpi_mem : Real.pi ∈ F_pi := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    have hmemAlg : ∀ z ∈ F_pi, IsAlgebraic ↥F_pi z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥F_pi) (A := ℝ) ⟨z, hz⟩
    have hw2_alg : IsAlgebraic ↥F_pi (PiTower.tetration Real.pi 2) :=
      isAlgebraic_tet2_over_pi_of_tet3_linear_and_tet4_int hN ht3_eq
    have hw3_alg : IsAlgebraic ↥F_pi (PiTower.tetration Real.pi 3) := by
      rw [ht3_eq]
      exact (hmemAlg _ (F_pi.add_mem (F_pi.algebraMap_mem q₀)
        (F_pi.mul_mem (F_pi.algebraMap_mem q₁) hpi_mem))).add
        ((hmemAlg _ (F_pi.algebraMap_mem q₂)).mul hw2_alg)
    have hw4_alg : IsAlgebraic ↥F_pi (PiTower.tetration Real.pi 4) := by
      rw [hN]; exact hmemAlg _ (F_pi.intCast_mem N)
    have hirr3 : Irrational (PiTower.tetration Real.pi 3) :=
      PiTower.tet4_int_implies_irrational_tet3 ⟨N, hN⟩
    have hnot_all :=
      (piTowerPureStepAndConditionalTowerTrdeg2_iff_not_all_isAlgebraic.mp h).2 hirr3
    exact hnot_all ⟨hw2_alg, hw3_alg, hw4_alg⟩
  · exact pureRelativePredimStep4_and_tet3_not_mem_span_implies_not_int_tet4 ⟨h.1, hw3⟩ ⟨N, hN⟩

/-- `PiTowerPureStepAndAlgIndep234` implies `PiTowerPureStepAndConditionalTowerTrdeg2` (`H_min`). -/
theorem pureStepAndAlgIndep234_implies_conditionalTowerTrdeg2
    (h : PiTowerPureStepAndAlgIndep234) : PiTowerPureStepAndConditionalTowerTrdeg2 := by
  refine ⟨h.1, fun _ => ?_⟩
  rw [tower_trdeg_ge_two_iff_algIndep_disjunction PiTower.transcendental_pi]
  rcases h.2 with h2 | h3
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)

/-- **Goal 1 Main Reduction (`pureStep_and_algIndep_pi_tet2_or_tet3_implies_not_int_tet4`):**
`PureRelativePredimStep4` together with a single pair algebraic-independence condition on
`![Real.pi, ^2 π]` OR `![Real.pi, ^3 π]` suffices to prove `^4 π ∉ ℤ`. -/
theorem pureStep_and_algIndep_pi_tet2_or_tet3_implies_not_int_tet4 :
    PureRelativePredimStep4 ∧
      (AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 2] ∨
        AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 3]) →
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) :=
  fun h => conditionalTowerTrdeg2_implies_not_int_tet4
    (pureStepAndAlgIndep234_implies_conditionalTowerTrdeg2 h)

/-- Single-pair `(π, π^π)` corollary: `PureRelativePredimStep4 ∧ AlgIndep(π, ^2 π) → ^4 π ∉ ℤ`. -/
theorem pureStep_and_algIndep_pi_tet2_implies_not_int_tet4
    (h : PiTowerPureStepAndAlgIndep2) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) :=
  pureStep_and_algIndep_pi_tet2_or_tet3_implies_not_int_tet4 ⟨h.1, Or.inl h.2⟩

/-- Single-pair `(π, ^3 π)` corollary: `PureRelativePredimStep4 ∧ AlgIndep(π, ^3 π) → ^4 π ∉ ℤ`. -/
theorem pureStep_and_algIndep_pi_tet3_implies_not_int_tet4
    (h : PiTowerPureStepAndAlgIndep3) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) :=
  pureStep_and_algIndep_pi_tet2_or_tet3_implies_not_int_tet4 ⟨h.1, Or.inr h.2⟩

private theorem linIndep_piTet4ThreeTuple_of_irrational_tet3
    (hirr : Irrational (PiTower.tetration Real.pi 3)) :
    LinearIndependent ℚ PiTower.piTet4ThreeTuple := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) +
      (g 1 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) +
      (g 2 : ℂ) * ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) = 0 := by
    simpa [PiTower.piTet4ThreeTuple, Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  have him := congrArg Complex.im hsum
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero, mul_zero,
    one_mul, Complex.zero_im] at him
  have hg0 : g 0 = 0 := by
    have h1 : (g 0 : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right Real.pi_ne_zero
    exact_mod_cast h1
  have hre := congrArg Complex.re hsum
  simp only [hg0, Rat.cast_zero, zero_mul, zero_add, Complex.add_re, Complex.mul_re,
    Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.zero_re] at hre
  have hfac : ((g 1 : ℝ) + (g 2 : ℝ) * PiTower.tetration Real.pi 3) * Real.log Real.pi = 0 := by
    linarith
  have hlin : (g 1 : ℝ) + (g 2 : ℝ) * PiTower.tetration Real.pi 3 = 0 :=
    (mul_eq_zero.mp hfac).resolve_right PiTower.log_pi_ne_zero
  have hg2 : g 2 = 0 := by
    by_contra hg2_ne
    have hg2_R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg2_ne
    apply hirr
    refine ⟨-(g 1 / g 2), ?_⟩
    push_cast; field_simp [hg2_R]; linarith
  have hg1 : g 1 = 0 := by simpa [hg2] using hlin
  intro i; fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- **Non-Vacuous Consequence of `SchanuelAt piTet4ThreeTuple`:**
Whenever `Irrational (^3 π)` holds, `SchanuelAt piTet4ThreeTuple` implies that AT LEAST ONE of
`![Real.pi, ^3 π]` or `![Real.pi, ^4 π]` is algebraically independent over `ℚ`
(`^4 π` may supply the third transcendence degree when `^3 π` is algebraic over `ℚ(π)`). -/
theorem schanuel3_implies_algIndep_tet3_or_tet4_of_irrational_tet3
    (hirr : Irrational (PiTower.tetration Real.pi 3))
    (hS3 : PiTower.SchanuelAt PiTower.piTet4ThreeTuple) :
    AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 3] ∨
      AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 4] := by
  have hli3 := linIndep_piTet4ThreeTuple_of_irrational_tet3 hirr
  have h3_le := hS3 hli3
  let S_R : Set ℝ :=
    {Real.pi, PiTower.tetration Real.pi 3,
      PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4}
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let S_C : Set ℂ := ι '' S_R
  let logC : ℂ := ((Real.log Real.pi : ℝ) : ℂ)
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (insert Complex.I (insert logC S_C))
  have hI_L : Complex.I ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hlog_L : logC ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hpi_L : (Real.pi : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Real.pi, Or.inl rfl, rfl⟩))
  have hw3_L : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ ⟨PiTower.tetration Real.pi 3, Or.inr (Or.inl rfl), rfl⟩))
  have hw4_L : ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _
          ⟨PiTower.tetration Real.pi 4, Or.inr (Or.inr (Or.inr rfl)), rfl⟩))
  have hsub_L : IntermediateField.adjoin ℚ
      (Set.range PiTower.piTet4ThreeTuple ∪ Set.range (Complex.exp ∘ PiTower.piTet4ThreeTuple)) ≤
      L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact L.mul_mem hI_L hpi_L
      · exact hlog_L
      · simpa [PiTower.piTet4ThreeTuple, Complex.ofReal_mul] using L.mul_mem hw3_L hlog_L
    · simp only [Function.comp_apply]
      fin_cases i
      · change Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ L
        rw [mul_comm, Complex.exp_pi_mul_I]
        exact L.neg_mem L.one_mem
      · change Complex.exp ((Real.log Real.pi : ℝ) : ℂ) ∈ L
        rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
        exact hpi_L
      · change Complex.exp ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) ∈ L
        rw [← Complex.ofReal_exp, ← PiTower.tetration_exp_log Real.pi_pos 3]
        exact hw4_L
  have h3_le_ins : ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_C) + 1 := by
    calc ((3 : ℕ) : Cardinal)
        ≤ Algebra.trdeg ℚ L :=
          h3_le.trans (trdeg_le_of_injective (IntermediateField.inclusion hsub_L)
            (IntermediateField.inclusion_injective hsub_L))
      _ ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert logC S_C)) :=
          PiTower.trdeg_adjoin_insert_I_le _
      _ ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_C) + 1 :=
          trdeg_adjoin_insert_le_add_one logC S_C
  let F_R := IntermediateField.adjoin ℚ S_R
  let F_C := IntermediateField.adjoin ℚ S_C
  have hFC_le_map : F_C ≤ F_R.map ι := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, IntermediateField.subset_adjoin ℚ S_R hs, rfl⟩
  let ψ : ↥F_C →ₐ[ℚ] ↥F_R :=
    (F_R.equivMap ι).symm.toAlgHom.comp (IntermediateField.inclusion hFC_le_map)
  have hFC_le_FR : Algebra.trdeg ℚ F_C ≤ Algebra.trdeg ℚ F_R :=
    trdeg_le_of_injective ψ
      ((F_R.equivMap ι).symm.injective.comp (IntermediateField.inclusion_injective hFC_le_map))
  have hFR_fin : Algebra.trdeg ℚ F_R < Cardinal.aleph0 := by
    have hfin : S_R.Finite := by
      exact (Set.finite_singleton _).insert _ |>.insert _ |>.insert _
    exact lt_of_le_of_lt (trdeg_adjoin_le_card S_R) (Cardinal.lt_aleph0_iff_set_finite.mpr hfin)
  have h3_le_FR : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F_R + 1 :=
    h3_le_ins.trans (add_le_add_left hFC_le_FR 1)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hFR_fin
  rw [hm] at h3_le_FR
  have hm_ge : 3 ≤ m + 1 := by exact_mod_cast h3_le_FR
  have h2_le_FR : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F_R := by
    rw [hm]; exact_mod_cast (show 2 ≤ m by omega)
  have hdisj :=
    (tower_trdeg_ge_two_iff_algIndep_disjunction PiTower.transcendental_pi).mp h2_le_FR
  rcases hdisj with h3 | h3 | h4
  · exact Or.inl h3
  · exact Or.inl h3
  · exact Or.inr h4

/-- **Conditional Implication (`PiTowerPureStepAndThreeTuple4 → PiTowerPureStepAndAlgIndep234`
when `^4 π` is algebraic over `ℚ(π)` and `^3 π` is irrational):**
If `IsAlgebraic ↥ℚ(π) (^4 π)` (in particular if `^4 π = N ∈ ℤ`), `^4 π` cannot supply the third
transcendence degree, so `PiTowerPureStepAndThreeTuple4` forces `AlgebraicIndependent ℚ ![π, ^3 π]`
and hence `PiTowerPureStepAndAlgIndep234`. -/
theorem pureStepAndThreeTuple_implies_pureStepAndAlgIndep23_of_tet4_alg_over_pi
    (hirr : Irrational (PiTower.tetration Real.pi 3))
    (halg4 : IsAlgebraic ↥(IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ))
      (PiTower.tetration Real.pi 4))
    (h : PiTowerPureStepAndThreeTuple4) :
    PiTowerPureStepAndAlgIndep234 := by
  refine ⟨h.1, ?_⟩
  rcases schanuel3_implies_algIndep_tet3_or_tet4_of_irrational_tet3 hirr h.2 with h3 | h4
  · exact Or.inr h3
  · exact absurd halg4 ((algIndep_pi_pair_iff_not_isAlgebraic_over_pi _).mp h4)

/-- `PiTowerPureStepAndThreeTuple4` unconditionally implies `PiTowerPureStepAndConditionalTowerTrdeg2`
(`H_min`) on `(ℂ, exp)`. -/
theorem pureStepAndThreeTuple_implies_conditionalTowerTrdeg2
    (h : PiTowerPureStepAndThreeTuple4) : PiTowerPureStepAndConditionalTowerTrdeg2 := by
  refine ⟨h.1, fun hirr => ?_⟩
  rw [tower_trdeg_ge_two_iff_algIndep_disjunction PiTower.transcendental_pi]
  rcases schanuel3_implies_algIndep_tet3_or_tet4_of_irrational_tet3 hirr h.2 with h3 | h4
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)

/-- The syntactic join `PiTowerPureStepAndThreeTupleOrAlgIndep234` implies the single non-disjunctive
frontier `PiTowerPureStepAndConditionalTowerTrdeg2` (`H_min`). -/
theorem syntacticJoin_implies_conditionalTowerTrdeg2
    (h : PiTowerPureStepAndThreeTupleOrAlgIndep234) :
    PiTowerPureStepAndConditionalTowerTrdeg2 := by
  rcases h with ⟨hpure, h2 | h3 | hS3⟩
  · exact pureStepAndAlgIndep234_implies_conditionalTowerTrdeg2 ⟨hpure, Or.inl h2⟩
  · exact pureStepAndAlgIndep234_implies_conditionalTowerTrdeg2 ⟨hpure, Or.inr h3⟩
  · exact pureStepAndThreeTuple_implies_conditionalTowerTrdeg2 ⟨hpure, hS3⟩

/-- **Generic-Branch Reverse Bridge (`PureStep ∧ AlgIndep(π, ^3 π) ∧ ^3 π ∉ span → ThreeTuple`):**
Whenever `^3 π ∉ span_ℚ {1, π, ^2 π}` (`finrank V₄ = finrank V₃ + 1`), `PureRelativePredimStep4`
forces `^4 π` to be transcendental over `ℚ(V₃ ∪ exp(V₃))`, so combining with
`AlgebraicIndependent ℚ ![π, ^3 π]` yields `AlgebraicIndependent ℚ ![π, ^3 π, ^4 π]` and hence
`PiTowerPureStepAndThreeTuple4`! Thus any separation of `PureStep ∧ AlgIndep(π, ^3 π)` from
`SchanuelAt piTet4ThreeTuple` MUST collapse BOTH `V₄ = V₃` and `ℓ_K` over `ℚ(π_K, w₃)`. -/
theorem pureStep_and_algIndep3_and_tet3_not_mem_span_implies_threeTuple
    (hpure : PureRelativePredimStep4)
    (hind3 : AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 3])
    (hw3_not_mem : PiTower.tetration Real.pi 3 ∉
      Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2])) :
    PiTowerPureStepAndThreeTuple4 := by
  refine ⟨hpure, fun _ => ?_⟩
  have hstep := pureRelativePredimStep4_iff.mp hpure
  have hfin_succ := finrank_subspace4_eq_succ_of_tet3_not_mem_span hw3_not_mem
  let S_exp3 : Set ℂ := Set.range (PiTower.piTowerExponents 3) ∪
    Set.range (Complex.exp ∘ PiTower.piTowerExponents 3)
  let F₃ := IntermediateField.adjoin ℚ S_exp3
  let w₄C : ℂ := ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)
  have hsub_ins : Set.range (PiTower.piTowerExponents 4) ∪
      Set.range (Complex.exp ∘ PiTower.piTowerExponents 4) ⊆
      (IntermediateField.adjoin ℚ (insert w₄C S_exp3) : Set ℂ) := by
    let F_ins := IntermediateField.adjoin ℚ (insert w₄C S_exp3)
    have hle_ins : F₃ ≤ F_ins := IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert _ _)
    have hw4_ins : w₄C ∈ F_ins := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hle_ins (IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩))
      · exact hle_ins (IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨1, rfl⟩))
      · exact hle_ins (IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨2, rfl⟩))
      · exact hle_ins (IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨3, rfl⟩))
      · have hlog_F3 : ((Real.log Real.pi : ℝ) : ℂ) ∈ F₃ :=
          IntermediateField.subset_adjoin ℚ _
            (Or.inl ⟨1, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents]⟩)
        have hw3_F3 : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) ∈ F₃ :=
          IntermediateField.subset_adjoin ℚ _
            (Or.inr ⟨3, PiTower.exp_piSchanuelExponents_succ 3 2 (by decide)⟩)
        simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
          hle_ins (F₃.mul_mem hw3_F3 hlog_F3)
    · simp only [Function.comp_apply]
      fin_cases i
      · exact hle_ins (IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨0, rfl⟩))
      · exact hle_ins (IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨1, rfl⟩))
      · exact hle_ins (IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨2, rfl⟩))
      · exact hle_ins (IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨3, rfl⟩))
      · change Complex.exp (PiTower.piSchanuelExponents 4 ⟨3 + 1, by decide⟩) ∈ F_ins
        rw [PiTower.exp_piSchanuelExponents_succ 4 3 (by decide)]
        exact hw4_ins
  have htr3_fin : Algebra.trdeg ℚ F₃ < Cardinal.aleph0 := by
    have hfin : S_exp3.Finite := (Set.finite_range _).union (Set.finite_range _)
    exact lt_of_le_of_lt (trdeg_adjoin_le_card S_exp3) (Cardinal.lt_aleph0_iff_set_finite.mpr hfin)
  have htr4_fin : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) <
      Cardinal.aleph0 := by
    rw [piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4]
    have hsubF := IntermediateField.adjoin_le_iff.mpr hsub_ins
    have hle := (trdeg_le_of_injective (IntermediateField.inclusion hsubF)
      (IntermediateField.inclusion_injective hsubF)).trans (trdeg_adjoin_insert_le_add_one w₄C S_exp3)
    exact lt_of_le_of_lt hle (Cardinal.add_lt_aleph0 htr3_fin (Cardinal.natCast_lt_aleph0))
  have hw4_not_alg_F3 : ¬ IsAlgebraic ↥F₃ w₄C := by
    intro halg4
    have halg_ins : ∀ u ∈ insert w₄C S_exp3, IsAlgebraic ↥F₃ u := by
      rintro u (rfl | hu)
      · exact halg4
      · exact isAlgebraic_algebraMap (R := ↥F₃) (A := ℂ)
          ⟨u, IntermediateField.subset_adjoin ℚ S_exp3 hu⟩
    have htr_le : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) ≤
        Algebra.trdeg ℚ F₃ := by
      rw [piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4]
      have hsubF := IntermediateField.adjoin_le_iff.mpr hsub_ins
      exact (trdeg_le_of_injective (IntermediateField.inclusion hsubF)
        (IntermediateField.inclusion_injective hsubF)).trans
        (trdeg_adjoin_le_of_forall_isAlgebraic F₃ halg_ins)
    have htr3_eq : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piTowerSubspace3 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace3 : Set ℂ))) =
        Algebra.trdeg ℚ F₃ := by
      rw [piTowerSubspace3, trdeg_piTowerSubspace_eq_tuple 3]
    rw [htr3_eq] at hstep
    obtain ⟨m3, hm3⟩ := Cardinal.lt_aleph0.mp htr3_fin
    obtain ⟨m4, hm4⟩ := Cardinal.lt_aleph0.mp htr4_fin
    rw [hm3, hm4] at htr_le hstep
    rw [hfin_succ] at hstep
    have hm_le : m4 ≤ m3 := by exact_mod_cast htr_le
    have hstep_nat : (Module.finrank ℚ piTowerSubspace3 + 1) + m3 ≤
        Module.finrank ℚ piTowerSubspace3 + m4 := by exact_mod_cast hstep
    omega
  let πC : ℂ := (Real.pi : ℂ)
  let w₃C : ℂ := ((PiTower.tetration Real.pi 3 : ℝ) : ℂ)
  let F₂C := IntermediateField.adjoin ℚ ({πC, w₃C} : Set ℂ)
  have hF2_le_F3 : F₂C ≤ F₃ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro u (rfl | rfl)
    · simpa [πC] using IntermediateField.subset_adjoin ℚ S_exp3
        (Or.inr ⟨1, PiTower.exp_piSchanuelExponents_succ 3 0 (by decide)⟩)
    · exact IntermediateField.subset_adjoin ℚ S_exp3
        (Or.inr ⟨3, PiTower.exp_piSchanuelExponents_succ 3 2 (by decide)⟩)
  have hw4_not_alg_F2 : ¬ IsAlgebraic ↥F₂C w₄C := by
    rintro ⟨p, hp_ne, hp_eval⟩
    let ι := (IntermediateField.inclusion hF2_le_F3).toRingHom
    refine hw4_not_alg_F3 ⟨p.map ι,
      (Polynomial.map_ne_zero_iff (IntermediateField.inclusion_injective hF2_le_F3)).mpr hp_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp_eval
  have hind3C : AlgebraicIndependent ℚ ![πC, w₃C] := by
    have hmap := hind3.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective
    convert hmap using 1
    ext i; fin_cases i <;> rfl
  have hind_triple : AlgebraicIndependent ℚ ![πC, w₃C, w₄C] :=
    algIndep_triple_of_algIndep_pair_and_not_isAlgebraic hind3C hw4_not_alg_F2
  let S_S3 : Set ℂ := Set.range PiTower.piTet4ThreeTuple ∪
    Set.range (Complex.exp ∘ PiTower.piTet4ThreeTuple)
  let F_S3 := IntermediateField.adjoin ℚ S_S3
  have htriple_sub : IntermediateField.adjoin ℚ (Set.range ![πC, w₃C, w₄C]) ≤ F_S3 := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩; fin_cases i
    · have hexp : Complex.exp (PiTower.piTet4ThreeTuple 1) = πC := by
        change Complex.exp ((Real.log Real.pi : ℝ) : ℂ) = (Real.pi : ℂ)
        rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
      rw [← hexp]
      exact IntermediateField.subset_adjoin ℚ S_S3 (Or.inr ⟨1, rfl⟩)
    · have hlog_mem : ((Real.log Real.pi : ℝ) : ℂ) ∈ F_S3 :=
        IntermediateField.subset_adjoin ℚ S_S3 (Or.inl ⟨1, rfl⟩)
      have hw3log_mem : ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) ∈ F_S3 :=
        IntermediateField.subset_adjoin ℚ S_S3 (Or.inl ⟨2, rfl⟩)
      have hlog_ne : ((Real.log Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr PiTower.log_pi_ne_zero
      have hdiv : w₃C = ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) /
          ((Real.log Real.pi : ℝ) : ℂ) := by
        dsimp only [w₃C]; push_cast; exact (mul_div_cancel_right₀ _ hlog_ne).symm
      rw [hdiv]
      exact F_S3.div_mem hw3log_mem hlog_mem
    · have hexp : Complex.exp (PiTower.piTet4ThreeTuple 2) = w₄C := by
        change Complex.exp ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) = _
        rw [← Complex.ofReal_exp, ← PiTower.tetration_exp_log Real.pi_pos 3]
      rw [← hexp]
      exact IntermediateField.subset_adjoin ℚ S_S3 (Or.inr ⟨2, rfl⟩)
  exact (card_le_trdeg_adjoin_range_of_algIndep hind_triple).trans
    (trdeg_le_of_injective (IntermediateField.inclusion htriple_sub)
      (IntermediateField.inclusion_injective htriple_sub))

/-- Wave 3 bridge on `(ℂ, exp)`: `PiTowerRelativeSchanuel4 → PiTowerPureStepAndThreeTuple4`. -/
theorem relative_schanuel4_implies_pureStep_and_threeTuple
    (hrel : PiTowerRelativeSchanuel4) : PiTowerPureStepAndThreeTuple4 := by
  refine ⟨hrel.2, fun hli3 => ?_⟩
  have hdef1 := hrel.1
  rw [trdeg_complexExpUnit_eq piTowerSubspace4] at hdef1
  let S₃ : Set ℂ := Set.range PiTower.piTet4ThreeTuple ∪
    Set.range (Complex.exp ∘ PiTower.piTet4ThreeTuple)
  let F₃_top : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S₃
  have hipi_mem : Complex.I * (Real.pi : ℂ) ∈ F₃_top :=
    IntermediateField.subset_adjoin ℚ S₃ (Or.inl ⟨0, rfl⟩)
  have hlog_mem : ((Real.log Real.pi : ℝ) : ℂ) ∈ F₃_top :=
    IntermediateField.subset_adjoin ℚ S₃ (Or.inl ⟨1, rfl⟩)
  have hw3log_mem : ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) ∈ F₃_top :=
    IntermediateField.subset_adjoin ℚ S₃ (Or.inl ⟨2, rfl⟩)
  have hpi_mem : (Real.pi : ℂ) ∈ F₃_top := by
    have hexp : Complex.exp (PiTower.piTet4ThreeTuple 1) = (Real.pi : ℂ) := by
      change Complex.exp ((Real.log Real.pi : ℝ) : ℂ) = (Real.pi : ℂ)
      rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
    rw [← hexp]
    exact IntermediateField.subset_adjoin ℚ S₃ (Or.inr ⟨1, rfl⟩)
  have hw4_mem : ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) ∈ F₃_top := by
    have hexp : Complex.exp (PiTower.piTet4ThreeTuple 2) =
        ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) := by
      change Complex.exp ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) = _
      rw [← Complex.ofReal_exp, ← PiTower.tetration_exp_log Real.pi_pos 3]
    rw [← hexp]
    exact IntermediateField.subset_adjoin ℚ S₃ (Or.inr ⟨2, rfl⟩)
  have hlog_ne : ((Real.log Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr PiTower.log_pi_ne_zero
  have hw3_mem : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) ∈ F₃_top := by
    have hdiv : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) =
        ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) /
          ((Real.log Real.pi : ℝ) : ℂ) := by
      push_cast; exact (mul_div_cancel_right₀ _ hlog_ne).symm
    rw [hdiv]
    exact F₃_top.div_mem hw3log_mem hlog_mem
  let w₂C : ℂ := ((PiTower.tetration Real.pi 2 : ℝ) : ℂ)
  have hsub_ins : Set.range (PiTower.piTowerExponents 4) ∪
      Set.range (Complex.exp ∘ PiTower.piTowerExponents 4) ⊆
      (IntermediateField.adjoin ℚ (insert w₂C S₃) : Set ℂ) := by
    let F_ins := IntermediateField.adjoin ℚ (insert w₂C S₃)
    have hle_ins : F₃_top ≤ F_ins :=
      IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert w₂C S₃)
    have hw2_ins : w₂C ∈ F_ins := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hle_ins hipi_mem
      · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using hle_ins hlog_mem
      · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
          F_ins.mul_mem (hle_ins hpi_mem) (hle_ins hlog_mem)
      · change w₂C * ((Real.log Real.pi : ℝ) : ℂ) ∈ F_ins
        exact F_ins.mul_mem hw2_ins (hle_ins hlog_mem)
      · change ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) ∈ F_ins
        exact F_ins.mul_mem (hle_ins hw3_mem) (hle_ins hlog_mem)
    · change Complex.exp (PiTower.piSchanuelExponents 4 i) ∈ F_ins
      fin_cases i
      · rw [PiTower.exp_piSchanuelExponents_zero]
        exact F_ins.neg_mem F_ins.one_mem
      · rw [PiTower.exp_piSchanuelExponents_succ 4 0 (by decide)]
        simpa [PiTower.tetration] using hle_ins hpi_mem
      · rw [PiTower.exp_piSchanuelExponents_succ 4 1 (by decide)]
        exact hw2_ins
      · rw [PiTower.exp_piSchanuelExponents_succ 4 2 (by decide)]
        exact hle_ins hw3_mem
      · rw [PiTower.exp_piSchanuelExponents_succ 4 3 (by decide)]
        exact hle_ins hw4_mem
  have htr4_le_add1 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) ≤
      Algebra.trdeg ℚ F₃_top + 1 := by
    rw [piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4]
    have hsubF := IntermediateField.adjoin_le_iff.mpr hsub_ins
    exact (trdeg_le_of_injective (IntermediateField.inclusion hsubF)
      (IntermediateField.inclusion_injective hsubF)).trans
      (trdeg_adjoin_insert_le_add_one w₂C S₃)
  have htr3_fin : Algebra.trdeg ℚ F₃_top < Cardinal.aleph0 := by
    have hfin : S₃.Finite := (Set.finite_range _).union (Set.finite_range _)
    exact lt_of_le_of_lt (trdeg_adjoin_le_card S₃) (Cardinal.lt_aleph0_iff_set_finite.mpr hfin)
  have hge4 : 4 ≤ Module.finrank ℚ piTowerSubspace4 := by
    have heq : Set.range (PiTower.piTowerExponents 4) =
        Set.range (PiTower.CoupledComplexTowerRank4.coupledTowerLogs Real.pi) := by
      ext z; simp only [Set.mem_range]
      constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
          PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
      · exact ⟨2, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
          PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
      · exact ⟨3, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
          PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
      · exact ⟨4, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
          PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
          PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
      · exact ⟨2, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
          PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
      · exact ⟨3, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
          PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
      · exact ⟨4, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
          PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
    rw [piTowerSubspace4, heq]
    exact PiTower.CoupledComplexTowerRank4.coupled_pi_tower_logs_finrank_ge_four
  by_cases h5 : 5 ≤ Module.finrank ℚ piTowerSubspace4
  · have h5_le : ((5 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F₃_top + 1 + 1 :=
      (Nat.cast_le.mpr h5).trans (hdef1.trans (add_le_add_left htr4_le_add1 1))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp htr3_fin
    rw [hm] at h5_le ⊢
    have hm_ge : 5 ≤ m + 1 + 1 := by exact_mod_cast h5_le
    exact_mod_cast (show 3 ≤ m by omega)
  · have hnot_li4 : ¬ LinearIndependent ℚ
        ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3] := by
      intro hli4
      have hexp4 := PiTower.linearIndependent_piTowerExponents_four_of_linIndep_tet3 hli4
      have hrank5 : Module.finrank ℚ piTowerSubspace4 = 5 := by
        rw [piTowerSubspace4, finrank_span_eq_card hexp4, Fintype.card_fin]
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot_li4
    obtain ⟨g, hg, idx, hidx⟩ := hnot_li4
    have hsumR : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi +
        (g 2 : ℝ) * PiTower.tetration Real.pi 2 +
        (g 3 : ℝ) * PiTower.tetration Real.pi 3 = 0 := by
      simpa [Fin.sum_univ_four, Rat.smul_def, add_assoc] using hg
    have hw2_alg : IsAlgebraic ↥F₃_top w₂C := by
      by_cases hg2 : g 2 = 0
      · have hg3 : g 3 ≠ 0 := by
          intro hg3
          have hsum2 : ∑ i : Fin 2, (fun j : Fin 2 => g ⟨j.1, by omega⟩) i •
              (![(1 : ℝ), Real.pi] i) = 0 := by
            rw [Fin.sum_univ_two]; simpa [hg2, hg3, Rat.smul_def] using hsumR
          have hg01 := Fintype.linearIndependent_iff.mp linIndep_one_pi _ hsum2
          fin_cases idx
          · exact hidx (hg01 0)
          · exact hidx (hg01 1)
          · exact hidx hg2
          · exact hidx hg3
        let q₀ : ℚ := -(g 0 / g 3)
        let q₁ : ℚ := -(g 1 / g 3)
        have ht3_eq : PiTower.tetration Real.pi 3 = (q₀ : ℝ) + (q₁ : ℝ) * Real.pi := by
          have hg3R : (g 3 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg3
          have h1 : (g 3 : ℝ) * PiTower.tetration Real.pi 3 =
              -((g 0 : ℝ) + (g 1 : ℝ) * Real.pi) := by
            have hg2R : (g 2 : ℝ) * PiTower.tetration Real.pi 2 = 0 := by simp [hg2]
            linarith
          dsimp only [q₀, q₁]; push_cast; field_simp [hg3R]; linear_combination h1
        have hq₁ : q₁ ≠ 0 := by
          intro hq₁0
          have ht3_rat : PiTower.tetration Real.pi 3 = (q₀ : ℝ) := by
            rw [ht3_eq, hq₁0]; simp
          have hzero3 : ∑ i : Fin 3, (![(0 : ℚ), q₀, -1] i) • PiTower.piTet4ThreeTuple i = 0 := by
            rw [Fin.sum_univ_three]
            change (0 : ℚ) • (Complex.I * (Real.pi : ℂ)) +
              q₀ • ((Real.log Real.pi : ℝ) : ℂ) +
              (-1 : ℚ) • ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) = 0
            rw [ht3_rat]; simp only [Rat.smul_def]; push_cast; ring
          have hdep := Fintype.linearIndependent_iff.mp hli3 ![(0 : ℚ), q₀, -1] hzero3 2
          norm_num at hdep
        let D : ℕ := q₀.den * q₁.den
        have hD_pos : 0 < D := Nat.mul_pos q₀.pos q₁.pos
        let p₀ : ℤ := q₀.num * (q₁.den : ℤ)
        let p₁ : ℤ := q₁.num * (q₀.den : ℤ)
        have hp₀ : (D : ℚ) * q₀ = (p₀ : ℚ) := by
          dsimp only [D, p₀]; push_cast
          linear_combination (q₁.den : ℚ) * Rat.mul_den_eq_num q₀
        have hp₁ : (D : ℚ) * q₁ = (p₁ : ℚ) := by
          dsimp only [D, p₁]; push_cast
          linear_combination (q₀.den : ℚ) * Rat.mul_den_eq_num q₁
        have hp₁_ne : p₁ ≠ 0 := by
          intro h0
          rw [h0, Int.cast_zero] at hp₁
          exact hq₁ ((mul_eq_zero.mp hp₁).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
        have hpowR : (PiTower.tetration Real.pi 4) ^ D =
            Real.pi ^ p₀ * (PiTower.tetration Real.pi 2) ^ p₁ := by
          have h4_eq : PiTower.tetration Real.pi 4 =
              Real.pi ^ (q₀ : ℝ) * (PiTower.tetration Real.pi 2) ^ (q₁ : ℝ) := by
            rw [PiTower.tetration_succ, ht3_eq, Real.rpow_add Real.pi_pos,
              PiTower.tetration_two, ← Real.rpow_mul Real.pi_pos.le, mul_comm (q₁ : ℝ) Real.pi]
          rw [h4_eq, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
            ← Real.rpow_natCast, ← Real.rpow_mul (PiTower.tetration_pi_pos 2).le]
          have hp₀R : (D : ℝ) * (q₀ : ℝ) = (p₀ : ℝ) := by exact_mod_cast hp₀
          have hp₁R : (D : ℝ) * (q₁ : ℝ) = (p₁ : ℝ) := by exact_mod_cast hp₁
          have h0R : (q₀ : ℝ) * (D : ℝ) = (p₀ : ℝ) := by linarith
          have h1R : (q₁ : ℝ) * (D : ℝ) = (p₁ : ℝ) := by linarith
          rw [h0R, h1R, Real.rpow_intCast, Real.rpow_intCast]
        have hpowC : w₂C ^ p₁ =
            ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) ^ D / (Real.pi : ℂ) ^ p₀ := by
          have hpi_z_ne : (Real.pi : ℂ) ^ p₀ ≠ 0 :=
            zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          have hcast : (((PiTower.tetration Real.pi 4 : ℝ) : ℂ)) ^ D =
              (Real.pi : ℂ) ^ p₀ * w₂C ^ p₁ := by
            dsimp only [w₂C]; exact_mod_cast hpowR
          rw [hcast, mul_div_cancel_left₀ _ hpi_z_ne]
        have hw2_zpow_mem : w₂C ^ p₁ ∈ F₃_top := by
          rw [hpowC]
          exact F₃_top.div_mem (pow_mem hw4_mem D) (zpow_mem hpi_mem p₀)
        have hw2_nat_mem : w₂C ^ p₁.natAbs ∈ F₃_top := by
          rcases lt_trichotomy p₁ 0 with hlt | hp0 | hgt
          · have habs : (p₁.natAbs : ℤ) = -p₁ := Int.ofNat_natAbs_of_nonpos hlt.le
            have hinv : w₂C ^ p₁.natAbs = (w₂C ^ p₁)⁻¹ := by
              rw [← zpow_natCast, habs, zpow_neg]
            rw [hinv]; exact F₃_top.inv_mem hw2_zpow_mem
          · exact absurd hp0 hp₁_ne
          · have habs : (p₁.natAbs : ℤ) = p₁ := Int.natAbs_of_nonneg hgt.le
            rwa [← zpow_natCast, habs]
        exact IsAlgebraic.of_pow (Int.natAbs_pos.mpr hp₁_ne)
          (isAlgebraic_algebraMap (R := ↥F₃_top) (A := ℂ) ⟨_, hw2_nat_mem⟩)
      · have hw2_eq : w₂C = -((g 0 : ℂ) + (g 1 : ℂ) * (Real.pi : ℂ) +
            (g 3 : ℂ) * ((PiTower.tetration Real.pi 3 : ℝ) : ℂ)) / (g 2 : ℂ) := by
          have hg2C : (g 2 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hg2
          have hsumC : (g 0 : ℂ) + (g 1 : ℂ) * (Real.pi : ℂ) +
              (g 2 : ℂ) * w₂C + (g 3 : ℂ) * ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) = 0 := by
            dsimp only [w₂C]; exact_mod_cast hsumR
          field_simp [hg2C]; linear_combination hsumC
        have hw2_mem : w₂C ∈ F₃_top := by
          rw [hw2_eq]
          exact F₃_top.div_mem (F₃_top.neg_mem (F₃_top.add_mem
            (F₃_top.add_mem (F₃_top.algebraMap_mem (g 0))
              (F₃_top.mul_mem (F₃_top.algebraMap_mem (g 1)) hpi_mem))
            (F₃_top.mul_mem (F₃_top.algebraMap_mem (g 3)) hw3_mem)))
            (F₃_top.algebraMap_mem (g 2))
        exact isAlgebraic_algebraMap (R := ↥F₃_top) (A := ℂ) ⟨w₂C, hw2_mem⟩
    have halg_ins : ∀ x ∈ insert w₂C S₃, IsAlgebraic ↥F₃_top x := by
      rintro x (rfl | hxS)
      · exact hw2_alg
      · exact isAlgebraic_algebraMap (R := ↥F₃_top) (A := ℂ)
          ⟨x, IntermediateField.subset_adjoin ℚ S₃ hxS⟩
    have htr4_le_F3 : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) ≤
        Algebra.trdeg ℚ F₃_top := by
      rw [piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4]
      have hsubF := IntermediateField.adjoin_le_iff.mpr hsub_ins
      exact (trdeg_le_of_injective (IntermediateField.inclusion hsubF)
        (IntermediateField.inclusion_injective hsubF)).trans
        (trdeg_adjoin_le_of_forall_isAlgebraic F₃_top halg_ins)
    have h4_le : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F₃_top + 1 :=
      (Nat.cast_le.mpr hge4).trans (hdef1.trans (add_le_add_left htr4_le_F3 1))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp htr3_fin
    rw [hm] at h4_le ⊢
    have hm_ge : 4 ≤ m + 1 := by exact_mod_cast h4_le
    exact_mod_cast (show 3 ≤ m by omega)

/-- **Full Diamond Convergence Summary on `(ℂ, exp)`:**
Both Wave 3 (`PiTowerRelativeSchanuel4 → PiTowerPureStepAndThreeTuple4`) and Wave 4
(`PiTowerPureStepAndAlgIndep234`) imply the minimal non-disjunctive frontier
`PiTowerPureStepAndConditionalTowerTrdeg2` (`H_min`), which implies `^4 π ∉ ℤ`. -/
theorem weakening_diamond_tet4_pi :
    (PiTowerRelativeSchanuel4 → PiTowerPureStepAndThreeTuple4) ∧
    (PiTowerPureStepAndThreeTuple4 → PiTowerPureStepAndConditionalTowerTrdeg2) ∧
    (PiTowerPureStepAndAlgIndep234 → PiTowerPureStepAndConditionalTowerTrdeg2) ∧
    (PiTowerPureStepAndConditionalTowerTrdeg2 → ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) :=
  ⟨relative_schanuel4_implies_pureStep_and_threeTuple,
    pureStepAndThreeTuple_implies_conditionalTowerTrdeg2,
    pureStepAndAlgIndep234_implies_conditionalTowerTrdeg2,
    conditionalTowerTrdeg2_implies_not_int_tet4⟩

private theorem trdeg_piTowerSubspace4_le_of_tower_algebraic {k : ℕ} (g : Fin k → ℂ)
    (hlog : ((Real.log Real.pi : ℝ) : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range g))
    (hpi : (Real.pi : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range g))
    (hw2 : ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range g))
    (hw3 : IsAlgebraic ↥(IntermediateField.adjoin ℚ (Set.range g))
      ((PiTower.tetration Real.pi 3 : ℝ) : ℂ))
    (hw4 : IsAlgebraic ↥(IntermediateField.adjoin ℚ (Set.range g))
      ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) ≤ k := by
  let G : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g)
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := ℂ) ⟨z, hz⟩
  have hI_alg : IsAlgebraic ↥G Complex.I := isAlgebraic_I.tower_top ↥G
  have halg : ∀ x ∈ Set.range (PiTower.piTowerExponents 4) ∪
      Set.range (fun i => ((complexExpUnit (PiTower.piTowerExponents 4 i) : ℂˣ) : ℂ)),
      IsAlgebraic ↥G x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hI_alg.mul (hmemAlg _ hpi)
      · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using hmemAlg _ hlog
      · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
          hmemAlg _ (G.mul_mem hpi hlog)
      · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
          hmemAlg _ (G.mul_mem hw2 hlog)
      · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
          hw3.mul (hmemAlg _ hlog)
    · change IsAlgebraic ↥G (Complex.exp (PiTower.piSchanuelExponents 4 i))
      fin_cases i
      · rw [PiTower.exp_piSchanuelExponents_zero]
        exact hmemAlg _ (G.neg_mem G.one_mem)
      · rw [PiTower.exp_piSchanuelExponents_succ 4 0 (by decide)]
        simpa using hmemAlg _ hpi
      · rw [PiTower.exp_piSchanuelExponents_succ 4 1 (by decide)]
        exact hmemAlg _ hw2
      · rw [PiTower.exp_piSchanuelExponents_succ 4 2 (by decide)]
        exact hw3
      · rw [PiTower.exp_piSchanuelExponents_succ 4 3 (by decide)]
        exact hw4
  have hle := trdeg_tupleSet_le_of_isAlgebraic complexExpUnit (PiTower.piTowerExponents 4) g halg
  rw [trdeg_adjoin_algCl_eq] at hle
  rwa [piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4]

private theorem ofReal_mem_of_mem_span {G : IntermediateField ℚ ℂ} {S : Set ℝ}
    (hS : ∀ s ∈ S, ((s : ℝ) : ℂ) ∈ G) {x : ℝ} (hx : x ∈ Submodule.span ℚ S) :
    ((x : ℝ) : ℂ) ∈ G := by
  induction hx using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => simp [G.zero_mem]
  | add a b _ _ ha hb => simpa [Complex.ofReal_add] using G.add_mem ha hb
  | smul q a _ ha =>
    rw [Rat.smul_def, Complex.ofReal_mul, Complex.ofReal_ratCast]
    exact G.mul_mem (SubfieldClass.ratCast_mem G q) ha

private theorem isAlgebraic_exp_mul_log_of_mem_span
    (G : IntermediateField ℚ ℂ) {S : Set ℝ} {x : ℝ}
    (hx : x ∈ Submodule.span ℚ S)
    (hexp : ∀ s ∈ S, Complex.exp ((s : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G) :
    IsAlgebraic ↥G (Complex.exp ((x : ℂ) * ((Real.log Real.pi : ℝ) : ℂ))) := by
  have hx_map : mulLogPiLinear x ∈ Submodule.span ℚ (mulLogPiLinear '' S) := by
    rw [← Submodule.map_span]
    exact ⟨x, hx, rfl⟩
  exact isAlgebraic_E_of_mem_span_over complexExpUnit_zero complexExpUnit_add G
    (by
      rintro _ ⟨s, hs, rfl⟩
      simpa [mulLogPiLinear, complexExpUnit] using hexp s hs)
    hx_map

private theorem linIndep_three_of_not_mem {a b c : ℝ}
    (h2 : LinearIndependent ℚ ![a, b])
    (hc : c ∉ Submodule.span ℚ (Set.range ![a, b])) :
    LinearIndependent ℚ ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • a + g 1 • b + g 2 • c = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hg
  have hg2 : g 2 = 0 := by
    by_contra hne
    apply hc
    have hc_eq : c = (-(g 0 / g 2)) • a + (-(g 1 / g 2)) • b := by
      have hneR : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      simp only [Rat.smul_def] at hsum ⊢
      push_cast; field_simp [hneR]; linarith
    rw [hc_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hsum2 : ∑ i : Fin 2, (fun j : Fin 2 => g ⟨j.1, by omega⟩) i • (![a, b] i) = 0 := by
    rw [Fin.sum_univ_two]; simpa [hg2] using hsum
  have hg01 := Fintype.linearIndependent_iff.mp h2 _ hsum2
  intro i; fin_cases i
  · exact hg01 0
  · exact hg01 1
  · exact hg2

private theorem span_four_eq_span_three_of_mem_pair {M : Type} [AddCommGroup M] [Module ℚ M]
    {a b c d : M} (hc : c ∈ Submodule.span ℚ (Set.range ![a, b])) :
    Submodule.span ℚ (Set.range ![a, b, c, d]) = Submodule.span ℚ (Set.range ![a, b, d]) := by
  have hsub12 : Set.range ![a, b] ⊆ Set.range ![a, b, d] := by
    rintro _ ⟨j, rfl⟩; fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.span_mono hsub12 hc
    · exact Submodule.subset_span ⟨2, rfl⟩
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

private theorem span_four_eq_span_three_of_mem_triple {M : Type} [AddCommGroup M] [Module ℚ M]
    {a b c d : M} (hd : d ∈ Submodule.span ℚ (Set.range ![a, b, c])) :
    Submodule.span ℚ (Set.range ![a, b, c, d]) = Submodule.span ℚ (Set.range ![a, b, c]) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact hd
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem mem_span_three_of_not_linIndep_four {a b c d : ℝ}
    (h3 : LinearIndependent ℚ ![a, b, c])
    (hnot4 : ¬ LinearIndependent ℚ ![a, b, c, d]) :
    d ∈ Submodule.span ℚ (Set.range ![a, b, c]) := by
  by_contra hd
  apply hnot4
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • a + g 1 • b + g 2 • c + g 3 • d = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hg
  have hg3 : g 3 = 0 := by
    by_contra hne
    apply hd
    have hd_eq : d = (-(g 0 / g 3)) • a + (-(g 1 / g 3)) • b + (-(g 2 / g 3)) • c := by
      have hneR : (g 3 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      simp only [Rat.smul_def] at hsum ⊢
      push_cast; field_simp [hneR]; linarith
    rw [hd_eq]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hsum3 : ∑ i : Fin 3, (fun j : Fin 3 => g ⟨j.1, by omega⟩) i • (![a, b, c] i) = 0 := by
    rw [Fin.sum_univ_three]; simpa [hg3, add_assoc] using hsum
  have hg012 := Fintype.linearIndependent_iff.mp h3 _ hsum3
  intro i; fin_cases i
  · exact hg012 0
  · exact hg012 1
  · exact hg012 2
  · exact hg3

private theorem subspace_schanuel4_implies_linIndep_tet3
    (hsub : PiTowerSubspaceSchanuel4) :
    LinearIndependent ℚ
      ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3] := by
  by_contra hnot4
  let W₄ : Submodule ℚ ℝ := Submodule.span ℚ
    (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3])
  have hfin_split : Module.finrank ℚ piTowerSubspace4 = Module.finrank ℚ W₄ + 1 := by
    rw [piTowerSubspace4, finrank_piTowerSubspace_eq_succ 4, range_tet_four_eq]
  have hexp_one : Complex.exp (1 * ((Real.log Real.pi : ℝ) : ℂ)) = (Real.pi : ℂ) := by
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
  have hexp_pi : Complex.exp ((Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) =
      ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) := by
    simpa [PiTower.piSchanuelExponents] using PiTower.exp_piSchanuelExponents_succ 4 1 (by decide)
  have hexp_tet2 :
      Complex.exp (((PiTower.tetration Real.pi 2 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) =
        ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) := by
    simpa [PiTower.piSchanuelExponents] using PiTower.exp_piSchanuelExponents_succ 4 2 (by decide)
  have hexp_tet3 :
      Complex.exp (((PiTower.tetration Real.pi 3 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) =
        ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) := by
    simpa [PiTower.piSchanuelExponents] using PiTower.exp_piSchanuelExponents_succ 4 3 (by decide)
  by_cases hw2 : PiTower.tetration Real.pi 2 ∈ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi])
  · have hw3 : PiTower.tetration Real.pi 3 ∉ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi]) := by
      intro hw3_in
      rcases mem_span_pair_exists hw2 with ⟨a0, a1, ha_eq⟩
      rcases mem_span_pair_exists hw3_in with ⟨b0, b1, hb_eq⟩
      have h2_eq : Real.pi ^ Real.pi = (a0 : ℝ) + (a1 : ℝ) * Real.pi := by
        rw [← PiTower.tetration_two, ha_eq]; ring
      have h3_eq : Real.pi ^ (Real.pi ^ Real.pi) = (b0 : ℝ) + (b1 : ℝ) * Real.pi := by
        rw [← PiTower.tetration_three, hb_eq]; ring
      exact PiTower.CauchyRiemannAndDim3.not_linear_tower_of_transcendental
        PiTower.one_lt_pi PiTower.transcendental_pi a0 a1 b0 b1 h2_eq h3_eq
    have hli3 : LinearIndependent ℚ ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 3] :=
      linIndep_three_of_not_mem linIndep_one_pi hw3
    have hW_eq : W₄ =
        Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 3]) :=
      span_four_eq_span_three_of_mem_pair hw2
    have hrankW : Module.finrank ℚ W₄ = 3 := by
      rw [hW_eq, finrank_span_eq_card hli3, Fintype.card_fin]
    let g : Fin 3 → ℂ :=
      ![(Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ), ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)]
    let G : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g)
    have hpiG : (Real.pi : ℂ) ∈ G := IntermediateField.subset_adjoin ℚ (Set.range g) ⟨0, rfl⟩
    have hlogG : ((Real.log Real.pi : ℝ) : ℂ) ∈ G :=
      IntermediateField.subset_adjoin ℚ (Set.range g) ⟨1, rfl⟩
    have hw4G : ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) ∈ G :=
      IntermediateField.subset_adjoin ℚ (Set.range g) ⟨2, rfl⟩
    have h1piG : ∀ s ∈ Set.range ![(1 : ℝ), Real.pi], ((s : ℝ) : ℂ) ∈ G := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · simp [G.one_mem]
      · exact hpiG
    have hw2G : ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) ∈ G := ofReal_mem_of_mem_span h1piG hw2
    have hw3Alg : IsAlgebraic ↥G ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) := by
      rw [← hexp_tet2]
      refine isAlgebraic_exp_mul_log_of_mem_span G hw2 ?_
      rintro _ ⟨i, rfl⟩; fin_cases i
      · change Complex.exp (1 * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_one]; exact hpiG
      · change Complex.exp ((Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_pi]; exact hw2G
    have hup := trdeg_piTowerSubspace4_le_of_tower_algebraic g hlogG hpiG hw2G hw3Alg
      (isAlgebraic_algebraMap (R := ↥G) (A := ℂ) ⟨_, hw4G⟩)
    have hle : (Module.finrank ℚ piTowerSubspace4 : Cardinal) ≤ (3 : ℕ) := hsub.trans hup
    rw [hfin_split, hrankW] at hle
    have hnat : (4 : ℕ) ≤ 3 := by exact_mod_cast hle
    omega
  · have hli3 : LinearIndependent ℚ ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2] :=
      linIndep_three_of_not_mem linIndep_one_pi hw2
    have hw3 : PiTower.tetration Real.pi 3 ∈
        Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2]) :=
      mem_span_three_of_not_linIndep_four hli3 hnot4
    have hW_eq : W₄ =
        Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2]) :=
      span_four_eq_span_three_of_mem_triple hw3
    have hrankW : Module.finrank ℚ W₄ = 3 := by
      rw [hW_eq, finrank_span_eq_card hli3, Fintype.card_fin]
    let g : Fin 3 → ℂ :=
      ![(Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ), ((PiTower.tetration Real.pi 2 : ℝ) : ℂ)]
    let G : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g)
    have hpiG : (Real.pi : ℂ) ∈ G := IntermediateField.subset_adjoin ℚ (Set.range g) ⟨0, rfl⟩
    have hlogG : ((Real.log Real.pi : ℝ) : ℂ) ∈ G :=
      IntermediateField.subset_adjoin ℚ (Set.range g) ⟨1, rfl⟩
    have hw2G : ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) ∈ G :=
      IntermediateField.subset_adjoin ℚ (Set.range g) ⟨2, rfl⟩
    have h1piw2G : ∀ s ∈ Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2],
        ((s : ℝ) : ℂ) ∈ G := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · simp [G.one_mem]
      · exact hpiG
      · exact hw2G
    have hw3G : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) ∈ G := ofReal_mem_of_mem_span h1piw2G hw3
    have hw4Alg : IsAlgebraic ↥G ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) := by
      rw [← hexp_tet3]
      refine isAlgebraic_exp_mul_log_of_mem_span G hw3 ?_
      rintro _ ⟨i, rfl⟩; fin_cases i
      · change Complex.exp (1 * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_one]; exact hpiG
      · change Complex.exp ((Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_pi]; exact hw2G
      · change Complex.exp
            (((PiTower.tetration Real.pi 2 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_tet2]; exact hw3G
    have hup := trdeg_piTowerSubspace4_le_of_tower_algebraic g hlogG hpiG hw2G
      (isAlgebraic_algebraMap (R := ↥G) (A := ℂ) ⟨_, hw3G⟩) hw4Alg
    have hle : (Module.finrank ℚ piTowerSubspace4 : Cardinal) ≤ (3 : ℕ) := hsub.trans hup
    rw [hfin_split, hrankW] at hle
    have hnat : (4 : ℕ) ≤ 3 := by exact_mod_cast hle
    omega

/-- Top-node descent from Round 2 (`PiTowerSubspaceSchanuel4`): implies BOTH
`PiTowerRelativeSchanuel4` AND `PiTowerPureStepAndAlgIndep2` / `PiTowerPureStepAndAlgIndep3`
(hence `PiTowerPureStepAndAlgIndep234`). -/
theorem subspace_schanuel4_implies_both_branches
    (hsub : PiTowerSubspaceSchanuel4) :
    PiTowerRelativeSchanuel4 ∧
      PiTowerPureStepAndAlgIndep2 ∧
      PiTowerPureStepAndAlgIndep3 ∧
      PiTowerPureStepAndAlgIndep234 := by
  have hlin4 := subspace_schanuel4_implies_linIndep_tet3 hsub
  have hexp4 := PiTower.linearIndependent_piTowerExponents_four_of_linIndep_tet3 hlin4
  have hrank4 : Module.finrank ℚ piTowerSubspace4 = 5 := by
    rw [piTowerSubspace4, finrank_span_eq_card hexp4, Fintype.card_fin]
  have hS4 : PiTower.SchanuelAtPiTower 4 := by
    intro _
    have h := hsub
    unfold PiTowerSubspaceSchanuel4 SchanuelSubspaceAt at h
    rwa [hrank4, piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4] at h
  have hindC := PiTower.linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four hlin4 hS4
  let v5 : Fin 5 → ℝ :=
    ![Real.log Real.pi, Real.pi, PiTower.tetration Real.pi 2,
      PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4]
  have hv5C : (fun i : Fin 5 => ((v5 i : ℝ) : ℂ)) = PiTower.piTowerFamily 4 := by
    ext i; fin_cases i
    · rfl
    · simp [v5, PiTower.piTowerFamily]
    · rfl
    · rfl
    · rfl
  rw [← hv5C] at hindC
  have hind5 := PiTower.algIndep_real_of_ofReal hindC
  have hind_tet2 : AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 2] := by
    let idx2 : Fin 2 → Fin 5 := ![1, 2]
    have hidx2 : Function.Injective idx2 := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | simp [idx2] at hij
    convert hind5.comp idx2 hidx2 using 1
    ext i; fin_cases i <;> rfl
  have hind_tet3 : AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 3] := by
    let idx3 : Fin 2 → Fin 5 := ![1, 3]
    have hidx3 : Function.Injective idx3 := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | simp [idx3] at hij
    convert hind5.comp idx3 hidx3 using 1
    ext i; fin_cases i <;> rfl
  have hlin3 : LinearIndependent ℚ ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2] := by
    have hcomp := hlin4.comp (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc_injective 3)
    convert hcomp using 1
    ext i; fin_cases i <;> rfl
  have hrank3 : Module.finrank ℚ piTowerSubspace3 = 4 := by
    rw [piTowerSubspace3, finrank_piTowerSubspace_eq_succ 3, range_tet_three_eq,
      finrank_span_eq_card hlin3, Fintype.card_fin]
  let g4 : Fin 4 → ℂ :=
    ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ),
      ((PiTower.tetration Real.pi 2 : ℝ) : ℂ), ((PiTower.tetration Real.pi 3 : ℝ) : ℂ)]
  let G4 := IntermediateField.adjoin ℚ (Set.range g4)
  have hmemAlg : ∀ z ∈ G4, IsAlgebraic ↥G4 z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G4) (A := ℂ) ⟨z, hz⟩
  have hI_alg : IsAlgebraic ↥G4 Complex.I := isAlgebraic_I.tower_top ↥G4
  have hlog4 : ((Real.log Real.pi : ℝ) : ℂ) ∈ G4 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hpi4 : (Real.pi : ℂ) ∈ G4 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hw2_4 : ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) ∈ G4 :=
    IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
  have hw3_4 : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) ∈ G4 :=
    IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩
  have halg3 : ∀ x ∈ Set.range (PiTower.piTowerExponents 3) ∪
      Set.range (fun i => ((complexExpUnit (PiTower.piTowerExponents 3 i) : ℂˣ) : ℂ)),
      IsAlgebraic ↥G4 x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hI_alg.mul (hmemAlg _ hpi4)
      · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using hmemAlg _ hlog4
      · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
          hmemAlg _ (G4.mul_mem hpi4 hlog4)
      · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
          hmemAlg _ (G4.mul_mem hw2_4 hlog4)
    · change IsAlgebraic ↥G4 (Complex.exp (PiTower.piSchanuelExponents 3 i))
      fin_cases i
      · rw [PiTower.exp_piSchanuelExponents_zero]
        exact hmemAlg _ (G4.neg_mem G4.one_mem)
      · rw [PiTower.exp_piSchanuelExponents_succ 3 0 (by decide)]
        simpa using hmemAlg _ hpi4
      · rw [PiTower.exp_piSchanuelExponents_succ 3 1 (by decide)]
        exact hmemAlg _ hw2_4
      · rw [PiTower.exp_piSchanuelExponents_succ 3 2 (by decide)]
        exact hmemAlg _ hw3_4
  have htr3_le : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((piTowerSubspace3 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace3 : Set ℂ))) ≤
      ((4 : ℕ) : Cardinal) := by
    have h := trdeg_tupleSet_le_of_isAlgebraic complexExpUnit (PiTower.piTowerExponents 3) g4 halg3
    rw [trdeg_adjoin_algCl_eq] at h
    rwa [piTowerSubspace3, trdeg_piTowerSubspace_eq_tuple 3]
  have h5_le_trdeg4 : ((5 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) := by
    have h := hsub
    unfold PiTowerSubspaceSchanuel4 SchanuelSubspaceAt at h
    rwa [hrank4] at h
  have hrel : PiTowerRelativeSchanuel4 := by
    unfold PiTowerRelativeSchanuel4 ExpFieldRelativeSchanuelStep ExpFieldPureRelativePredimStep
    rw [trdeg_complexExpUnit_eq piTowerSubspace4, trdeg_complexExpUnit_eq piTowerSubspace3,
      hrank4, hrank3]
    refine ⟨h5_le_trdeg4.trans le_self_add, ?_⟩
    calc ((5 : ℕ) : Cardinal) + Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ((piTowerSubspace3 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace3 : Set ℂ)))
        ≤ ((5 : ℕ) : Cardinal) + ((4 : ℕ) : Cardinal) := add_le_add_right htr3_le _
      _ = ((4 : ℕ) : Cardinal) + ((5 : ℕ) : Cardinal) := add_comm _ _
      _ ≤ ((4 : ℕ) : Cardinal) + Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) :=
        add_le_add_right h5_le_trdeg4 _
  exact ⟨hrel, ⟨hrel.2, hind_tet2⟩, ⟨hrel.2, hind_tet3⟩, ⟨hrel.2, Or.inl hind_tet2⟩⟩

/-! ## Section 3: Exact Exponential-Field Separation Models — Mapping Every Edge of the Lattice -/

private theorem trdeg_subspace_image_eq_algCl {K : Type} [Field K] [CharZero K]
    (E : K → Kˣ) (V : Submodule ℚ K) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((V : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V : Set K))) =
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top)) := by
  rw [trdeg_adjoin_algCl_eq]
  exact trdeg_adjoin_eq_of_set_eq (by ext z; simp [PiTower.FrozenRound4.expGraphSet])

private theorem quad_poly_ne_zero {R : Type*} [CommRing R] [CharZero R] (a b : R) :
    (Polynomial.X ^ (2 : ℕ) + Polynomial.C a * Polynomial.X - Polynomial.C b : Polynomial R) ≠ 0 := by
  intro hp0
  have h0 := congrArg (Polynomial.eval 0) hp0
  have h1 := congrArg (Polynomial.eval 1) hp0
  have hm1 := congrArg (Polynomial.eval (-1)) hp0
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at h0 h1 hm1
  have h2 : (2 : R) = 0 := by linear_combination h1 + hm1 - 2 * h0
  exact two_ne_zero h2

private theorem isAlgebraic_i_of_sq_eq_neg_one {K : Type} [Field K] [CharZero K]
    {i_K : K} (hi : i_K ^ (2 : ℕ) = -1) : IsAlgebraic ℚ i_K :=
  IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi]; exact (isAlgebraic_one (R := ℚ) (A := K)).neg)

/-- Opaque ELA model builder from any finite `ℚ`-linearly independent seed `lam_C : Fin (r + 1) → ℂ`
and non-zero target values `ev_C : Fin (r + 1) → ℂ` with `ev_C 0 = -1` inside a countable
relatively algebraically closed subfield `Ω_sub`. Keeping `K` existential avoids unfolding
`elaField` / `algCl` during downstream typechecking. -/
private theorem exists_ela_model_from_seed
    (Ω_sub : IntermediateField ℚ ℂ)
    (hΩ_count : Countable ↥Ω_sub)
    (hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub)
    (hI_Ω : Complex.I ∈ Ω_sub)
    {r : ℕ} (lam_C ev_C : Fin (r + 1) → ℂ)
    (hlam_li : LinearIndependent ℚ lam_C)
    (hlam_Ω : ∀ j, lam_C j ∈ Ω_sub)
    (hev_Ω : ∀ j, ev_C j ∈ Ω_sub)
    (hev_ne : ∀ j, ev_C j ≠ 0)
    (hev0 : ev_C 0 = -1) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (ι : K →ₐ[ℚ] ℂ) (i_K : K) (lam_K ev_K : Fin (r + 1) → K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Function.Injective ι ∧
      i_K ^ (2 : ℕ) = -1 ∧ ι i_K = Complex.I ∧
      (∀ j, ι (lam_K j) = lam_C j) ∧ (∀ j, ι (ev_K j) = ev_C j) ∧
      LinearIndependent ℚ lam_K ∧
      (∀ j, ((E (lam_K j) : Kˣ) : K) = ev_K j) := by
  classical
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range lam_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hlam_Ω j
    · exact Ω_sub.zero_mem
    · intro a b _ _ ha hb; exact Ω_sub.add_mem ha hb
    · intro q a _ ha; rw [Rat.smul_def]; exact Ω_sub.mul_mem (Ω_sub.algebraMap_mem q) ha
  let bD₀ : Module.Basis (Fin (r + 1)) ℚ D₀ := Module.Basis.span hlam_li
  have hbD₀_val : ∀ j : Fin (r + 1), (bD₀ j : ℂ) = lam_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hlam_li j)
  let U : Fin (r + 1) → ℚ → ℂˣ := fun j t =>
    if j.val = 0 then qRootUnit t else qPowUnit (ev_C j) t
  have hU_zero : ∀ j, U j 0 = 1 := by
    intro j; apply Units.ext; simp only [U]
    split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_zero, qPow_zero]
  have hU_add : ∀ j t₁ t₂, U j (t₁ + t₂) = U j t₁ * U j t₂ := by
    intro j t₁ t₂; apply Units.ext; simp only [U]
    split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_add, qPow_add]
  have hU_one : ∀ j, ((U j 1 : ℂˣ) : ℂ) = ev_C j := by
    intro j; simp only [U]
    split_ifs with h0
    · have hj0 : j = 0 := Fin.ext h0
      subst hj0; simp [qRootUnit, qRoot_one, hev0]
    · simp [qPowUnit, qPow_one (hev_ne j)]
  have hU_mem : ∀ j t, ((U j t : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro j t; simp only [U]
    split_ifs
    · exact qRoot_mem_of_relAlgClosed hΩ_algCl t
    · exact qPow_mem_of_relAlgClosed hΩ_algCl (hev_Ω j) (hev_ne j) t
  let E₀ : D₀ → ℂˣ := fun d => ∏ j, U j (bD₀.repr d j)
  have hE₀_zero : E₀ 0 = 1 := by simp [E₀, hU_zero]
  have hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b := by
    intro a b
    simp only [E₀, map_add, Finsupp.add_apply, hU_add]
    exact Finset.prod_mul_distrib
  have hE₀_mem : ∀ d : D₀, ((E₀ d : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro d; simp only [E₀, Units.coe_prod]; exact prod_mem fun j _ => hU_mem j _
  have hE₀_single : ∀ (j : Fin (r + 1)) (t : ℚ), E₀ (t • bD₀ j) = U j t := by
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
  have hE₀_basis : ∀ j : Fin (r + 1), ((E₀ (bD₀ j) : ℂˣ) : ℂ) = ev_C j := by
    intro j
    have h1 : bD₀ j = (1 : ℚ) • bD₀ j := (one_smul ℚ _).symm
    rw [h1, hE₀_single, hU_one]
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  let E : K → Kˣ := elaExp P₀
  let ι : K →ₐ[ℚ] ℂ := K_sub.val
  have hF_le : P₀.F ≤ K_sub := elaChain_F_le_elaField P₀ 0
  let i_K : K := ⟨Complex.I, hF_le hI_Ω⟩
  let lam_K : Fin (r + 1) → K := fun j => ⟨lam_C j, hF_le (hlam_Ω j)⟩
  let ev_K : Fin (r + 1) → K := fun j => ⟨ev_C j, hF_le (hev_Ω j)⟩
  have hlamK_comp : (Submodule.subtype K_sub.toSubmodule ∘ lam_K) = lam_C := rfl
  have hlamK_li : LinearIndependent ℚ lam_K :=
    LinearIndependent.of_comp (Submodule.subtype K_sub.toSubmodule) (hlamK_comp ▸ hlam_li)
  have hE_lam : ∀ j : Fin (r + 1), ((E (lam_K j) : Kˣ) : K) = ev_K j := by
    intro j
    apply Subtype.ext
    have hx : (lam_K j).1 ∈ D₀ := Submodule.subset_span ⟨j, rfl⟩
    change ((elaExpC P₀ (lam_K j) : ℂˣ) : ℂ) = ev_C j
    have hstage : ((elaExpC P₀ (lam_K j) : ℂˣ) : ℂ) = ((E₀ ⟨(lam_K j).1, hx⟩ : ℂˣ) : ℂ) :=
      congrArg (fun u : ℂˣ => (u : ℂ)) (elaExpC_eq_stage P₀ (lam_K j) 0 hx)
    rw [hstage, show (⟨(lam_K j).1, hx⟩ : D₀) = bD₀ j from Subtype.ext (hbD₀_val j).symm,
      hE₀_basis j]
  exact ⟨K, inferInstance, inferInstance, isAlgClosed_elaField P₀, countable_elaField P₀,
    E, ι, i_K, lam_K, ev_K, elaExp_zero P₀, elaExp_add P₀, elaExp_surjective P₀,
    Subtype.val_injective, Subtype.ext Complex.I_sq, rfl, fun _ => rfl, fun _ => rfl,
    hlamK_li, hE_lam⟩

private theorem linIndep_one_sqrt2_sqrt3 :
    LinearIndependent ℚ ![(1 : ℝ), Real.sqrt 2, Real.sqrt 3] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 + (c 2 : ℝ) * Real.sqrt 3 = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hc
  have hiso : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 = -(c 2 : ℝ) * Real.sqrt 3 := by linarith
  have h2 : (Real.sqrt 2) ^ (2 : ℕ) = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ (2 : ℕ) = 3 := Real.sq_sqrt (by norm_num)
  have hrel_sqrt2 : ((c 0 : ℝ) ^ (2 : ℕ) + 2 * (c 1 : ℝ) ^ (2 : ℕ) - 3 * (c 2 : ℝ) ^ (2 : ℕ)) +
      (2 * (c 0 : ℝ) * (c 1 : ℝ)) * Real.sqrt 2 = 0 := by
    calc ((c 0 : ℝ) ^ (2 : ℕ) + 2 * (c 1 : ℝ) ^ (2 : ℕ) - 3 * (c 2 : ℝ) ^ (2 : ℕ)) +
          (2 * (c 0 : ℝ) * (c 1 : ℝ)) * Real.sqrt 2
        = ((c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2) ^ (2 : ℕ) -
          (c 1 : ℝ) ^ (2 : ℕ) * ((Real.sqrt 2) ^ (2 : ℕ) - 2) -
          3 * (c 2 : ℝ) ^ (2 : ℕ) := by ring
      _ = (-(c 2 : ℝ) * Real.sqrt 3) ^ (2 : ℕ) - 0 - 3 * (c 2 : ℝ) ^ (2 : ℕ) := by
          rw [hiso, h2, sub_self, mul_zero]
      _ = (c 2 : ℝ) ^ (2 : ℕ) * ((Real.sqrt 3) ^ (2 : ℕ) - 3) := by ring
      _ = 0 := by rw [h3, sub_self, mul_zero]
  have hc01 : c 0 * c 1 = 0 := by
    by_contra hne
    apply irrational_sqrt_two
    let numQ : ℚ := c 0 ^ (2 : ℕ) + 2 * c 1 ^ (2 : ℕ) - 3 * c 2 ^ (2 : ℕ)
    let denQ : ℚ := 2 * c 0 * c 1
    refine ⟨-(numQ / denQ), ?_⟩
    have hdenQ : denQ ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (left_ne_zero_of_mul hne)) (right_ne_zero_of_mul hne)
    have hdenR : (denQ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hdenQ
    rw [Rat.cast_neg, Rat.cast_div]
    field_simp [hdenR]
    dsimp only [numQ, denQ]
    push_cast; linarith
  have hrat_sq : c 0 ^ (2 : ℕ) + 2 * c 1 ^ (2 : ℕ) - 3 * c 2 ^ (2 : ℕ) = 0 := by
    have h0R : (c 0 : ℝ) ^ (2 : ℕ) + 2 * (c 1 : ℝ) ^ (2 : ℕ) - 3 * (c 2 : ℝ) ^ (2 : ℕ) = 0 := by
      have hm0 : (c 0 : ℝ) * (c 1 : ℝ) = 0 := by exact_mod_cast hc01
      have hm : (2 * (c 0 : ℝ) * (c 1 : ℝ)) * Real.sqrt 2 = 0 := by
        rw [show 2 * (c 0 : ℝ) * (c 1 : ℝ) = 2 * ((c 0 : ℝ) * (c 1 : ℝ)) by ring,
          hm0, mul_zero, zero_mul]
      linarith [hrel_sqrt2, hm]
    exact_mod_cast h0R
  have hirr_sqrt3 : Irrational (Real.sqrt 3) :=
    Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)
  rcases mul_eq_zero.mp hc01 with hc0 | hc1
  · have hmod3 : ∀ u : ℕ, 3 ∣ 2 * (u * u) → 3 ∣ u := by
      intro u ⟨k, hk⟩
      have hrem : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
      have hmul : (2 * (u * u)) % 3 = (2 * ((u % 3) * (u % 3))) % 3 := by
        rw [Nat.mul_mod, Nat.mul_mod u u, ← Nat.mul_mod]
      have hk3 : (2 * (u * u)) % 3 = 0 := by omega
      rcases hrem with h0 | h1 | h2
      · exact Nat.dvd_of_mod_eq_zero h0
      · rw [h1] at hmul; omega
      · rw [h2] at hmul; omega
    have hc2_0 : c 2 = 0 := by
      by_contra hc2_ne
      let r : ℚ := c 1 / c 2
      have hr_sq : 2 * r ^ (2 : ℕ) = 3 := by
        have hsq' : 2 * c 1 ^ (2 : ℕ) - 3 * c 2 ^ (2 : ℕ) = 0 := by simpa [hc0] using hrat_sq
        dsimp only [r]; field_simp [hc2_ne]; linear_combination hsq'
      have hnum_denQ : 2 * (r.num : ℚ) ^ (2 : ℕ) = 3 * (r.den : ℚ) ^ (2 : ℕ) := by
        have hd : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
        calc 2 * (r.num : ℚ) ^ (2 : ℕ)
            = 2 * (r * (r.den : ℚ)) ^ (2 : ℕ) := by rw [hd]
          _ = (2 * r ^ (2 : ℕ)) * (r.den : ℚ) ^ (2 : ℕ) := by ring
          _ = 3 * (r.den : ℚ) ^ (2 : ℕ) := by rw [hr_sq]
      have hnum_denZ : 2 * r.num ^ (2 : ℕ) = 3 * (r.den : ℤ) ^ (2 : ℕ) := by
        exact_mod_cast hnum_denQ
      rw [← Int.natAbs_sq r.num] at hnum_denZ
      have hnat : 2 * (r.num.natAbs * r.num.natAbs) = 3 * (r.den * r.den) := by
        have hpowN : 2 * r.num.natAbs ^ (2 : ℕ) = 3 * r.den ^ (2 : ℕ) := by
          exact_mod_cast hnum_denZ
        simpa [sq] using hpowN
      obtain ⟨k, hk⟩ := hmod3 r.num.natAbs ⟨r.den * r.den, hnat⟩
      have hn_dvd : 3 ∣ r.den := by
        have h3eq : 3 * (r.den * r.den) = 3 * (6 * (k * k)) := by rw [← hnat, hk]; ring
        have hden6 : r.den * r.den = 6 * (k * k) := by omega
        exact hmod3 r.den ⟨4 * (k * k), by rw [hden6]; ring⟩
      have hgcd : 3 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨k, hk⟩ hn_dvd
      rw [r.reduced.gcd_eq_one] at hgcd
      omega
    have hc1_0 : c 1 = 0 := by
      have h2c1 : 2 * c 1 ^ (2 : ℕ) = 0 := by simpa [hc0, hc2_0] using hrat_sq
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2c1).resolve_left (by norm_num))
    intro i; fin_cases i
    · exact hc0
    · exact hc1_0
    · exact hc2_0
  · have hc2_0 : c 2 = 0 := by
      by_contra hc2_ne
      apply hirr_sqrt3
      refine ⟨-(c 0 / c 2), ?_⟩
      have hc2R : (c 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc2_ne
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
      push_cast; field_simp [hc2R]; linarith
    have hc0_0 : c 0 = 0 := by rw [hc1, hc2_0] at hsum; simpa using hsum
    intro i; fin_cases i
    · exact hc0_0
    · exact hc1
    · exact hc2_0

/-- **Separation Model A (`ℓ_K`-Collapsed Direction: `PureStep ∧ AlgIndep(π_K, w₂) ∧ AlgIndep(π_K, w₃)`
Does NOT Imply `SchanuelAt ![i_K * π_K, ℓ, w₃ * ℓ]`):**
Unconditionally, there exists a countable algebraically closed characteristic-zero exponential field
`(K, E)` with surjective `E`, `i_K ^ 2 = -1`, `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`,
`4 ≤ Module.finrank ℚ V₄` (`finrank V₃ = finrank V₄ = 4`), `ℓ = π_K` (`trdeg ℚ(π_K, ℓ) = 1`),
`w₃ = 2 * w₂`, `w₄ = 4 * w₂ ^ 2` (`¬ ∃ N : ℤ, w₄ = N`), in which:
- `ExpFieldPureRelativePredimStep K E V₃ V₄` AND BOTH `AlgebraicIndependent ℚ ![π_K, w₂]` and
  `AlgebraicIndependent ℚ ![π_K, w₃]` (`ExpFieldPureStepAndAlgIndep23`) **HOLD**,
- `LinearIndependent ℚ ![i_K * π_K, ℓ, w₃ * ℓ]` holds while `trdeg ℚ(z₃ ∪ E(z₃)) = 2 < 3`, so
  **`¬ ExpFieldSchanuelAt E ![i_K * π_K, ℓ, w₃ * ℓ]`** (`¬ ExpFieldPureStepAndThreeTuple`) AND
  **`¬ ExpFieldRelativeSchanuelStep K E V₃ V₄`**! -/
theorem pureStep_and_algIndep23_not_implies_threeTuple_model :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ w₄ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = w₄ ∧
      ℓ = π_K ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({π_K, ℓ} : Set K)) = ((1 : ℕ) : Cardinal) ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      Module.finrank ℚ V₃ = 4 ∧ Module.finrank ℚ V₄ = 4 ∧
      AlgebraicIndependent ℚ ![π_K, w₂] ∧
      AlgebraicIndependent ℚ ![π_K, w₃] ∧
      ExpFieldPureStepAndAlgIndep23 K E V₃ V₄ π_K w₂ w₃ ∧
      ¬ ExpFieldSchanuelAt E ![i_K * π_K, ℓ, w₃ * ℓ] ∧
      ¬ ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃ ∧
      ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ ∧
      (¬ ∃ N : ℤ, w₄ = (N : K)) := by
  classical
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot 2
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  have hgenQ : AlgebraicIndependent ℚ gen :=
    hgen.restrictScalars (algebraMap ℚ ↥B₀).injective
  let π_C : ℂ := gen 0
  let w₂_C : ℂ := gen 1
  let w₃_C : ℂ := 2 * w₂_C
  have hπ_ne : π_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 0 (by rw [show gen 0 = 0 from h0]; exact isAlgebraic_zero)
  have hw₂_ne : w₂_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 1 (by rw [show gen 1 = 0 from h0]; exact isAlgebraic_zero)
  have hw₃_ne : w₃_C ≠ 0 := mul_ne_zero two_ne_zero hw₂_ne
  let lam_C : Fin 4 → ℂ := ![Complex.I * π_C, π_C, π_C ^ (2 : ℕ), w₂_C * π_C]
  have hlam_li : LinearIndependent ℚ lam_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℂ) * (Complex.I * π_C) + (c 1 : ℂ) * π_C +
        (c 2 : ℂ) * π_C ^ (2 : ℕ) + (c 3 : ℂ) * (w₂_C * π_C) = 0 := by
      simpa [lam_C, Fin.sum_univ_four, Rat.smul_def, add_assoc] using hc
    have hdiv : ((c 0 : ℂ) * Complex.I + (c 1 : ℂ) +
        (c 2 : ℂ) * gen 0 + (c 3 : ℂ) * gen 1) = 0 := by
      apply mul_right_cancel₀ hπ_ne
      calc ((c 0 : ℂ) * Complex.I + (c 1 : ℂ) + (c 2 : ℂ) * gen 0 + (c 3 : ℂ) * gen 1) * π_C
          = (c 0 : ℂ) * (Complex.I * π_C) + (c 1 : ℂ) * π_C +
              (c 2 : ℂ) * π_C ^ (2 : ℕ) + (c 3 : ℂ) * (w₂_C * π_C) := by
            dsimp only [π_C, w₂_C]; ring
        _ = 0 * π_C := by rw [hsum, zero_mul]
    let i_B : ↥B₀ := ⟨Complex.I, I_mem_algCl_bot⟩
    let P : MvPolynomial (Fin 2) ↥B₀ :=
      MvPolynomial.C ((c 0 : ↥B₀) * i_B + (c 1 : ↥B₀)) +
        MvPolynomial.C (c 2 : ↥B₀) * MvPolynomial.X 0 +
        MvPolynomial.C (c 3 : ↥B₀) * MvPolynomial.X 1
    have hP_eval : MvPolynomial.aeval gen P = 0 := by
      dsimp only [P]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      exact hdiv
    have hP_zero : P = 0 := (algebraicIndependent_iff.mp hgen) P hP_eval
    have hev : ∀ x₀ x₁ : ℚ,
        (c 0 : ℂ) * Complex.I + (c 1 : ℂ) + (c 2 : ℂ) * (x₀ : ℂ) + (c 3 : ℂ) * (x₁ : ℂ) = 0 := by
      intro x₀ x₁
      have hB := congrArg (MvPolynomial.eval ![(x₀ : ↥B₀), (x₁ : ↥B₀)]) hP_zero
      simpa [P] using congrArg (Subtype.val : ↥B₀ → ℂ) hB
    have hc01 := hev 0 0
    simp only [Rat.cast_zero, mul_zero, add_zero] at hc01
    have hc2 : c 2 = 0 := by
      have h10 := hev 1 0
      simp only [Rat.cast_one, Rat.cast_zero, mul_one, mul_zero, add_zero] at h10
      exact_mod_cast (show (c 2 : ℂ) = 0 by linear_combination h10 - hc01)
    have hc3 : c 3 = 0 := by
      have h01 := hev 0 1
      simp only [Rat.cast_zero, Rat.cast_one, mul_zero, mul_one, add_zero] at h01
      exact_mod_cast (show (c 3 : ℂ) = 0 by linear_combination h01 - hc01)
    have him := congrArg Complex.im hc01
    simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.zero_im] at him
    have hc0 : c 0 = 0 := by exact_mod_cast him
    have hc1 : c 1 = 0 := by
      rw [hc0, Rat.cast_zero, zero_mul, zero_add] at hc01
      exact_mod_cast hc01
    intro j; fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hI_Ω : Complex.I ∈ Ω_sub := by
    apply hΩ_algCl
    refine ⟨Polynomial.X ^ (2 : ℕ) + 1, ?_, by simp⟩
    intro h0; have := congrArg (fun p : Polynomial ↥Ω_sub => p.eval 0) h0; simp at this
  have hπ_Ω : π_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
  have hw₂_Ω : w₂_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
  have hw₃_Ω : w₃_C ∈ Ω_sub := Ω_sub.mul_mem (Ω_sub.natCast_mem 2) hw₂_Ω
  have hlam_Ω : ∀ j : Fin 4, lam_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.mul_mem hI_Ω hπ_Ω
    · exact hπ_Ω
    · exact pow_mem hπ_Ω 2
    · exact Ω_sub.mul_mem hw₂_Ω hπ_Ω
  let ev_C : Fin 4 → ℂ := ![-1, π_C, w₂_C, w₃_C]
  have hev_Ω : ∀ j : Fin 4, ev_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.neg_mem Ω_sub.one_mem
    · exact hπ_Ω
    · exact hw₂_Ω
    · exact hw₃_Ω
  have hev_ne : ∀ j : Fin 4, ev_C j ≠ 0 := by
    intro j; fin_cases j
    · norm_num [ev_C]
    · exact hπ_ne
    · exact hw₂_ne
    · exact hw₃_ne
  obtain ⟨K, i1, i2, i3, i4, E, ι, i_K, lam_K, ev_K, h0, hadd, hsurj, hι_inj,
    hi_sq, hι_i, hι_lam, hι_ev, hlamK_li, hE_lam⟩ :=
    exists_ela_model_from_seed Ω_sub hΩ_count hΩ_algCl hI_Ω lam_C ev_C
      hlam_li hlam_Ω hev_Ω hev_ne rfl
  let π_K : K := ev_K 1
  let ℓ : K := π_K
  let w₂ : K := ev_K 2
  let w₃ : K := ev_K 3
  let w₄ : K := ((E (w₃ * ℓ) : Kˣ) : K)
  have hlam0 : lam_K 0 = i_K * π_K :=
    hι_inj (by simp [map_mul, π_K, hι_lam 0, hι_i, hι_ev 1, lam_C, ev_C])
  have hlam1 : lam_K 1 = ℓ :=
    hι_inj (by simp [ℓ, π_K, hι_lam 1, hι_ev 1, lam_C, ev_C])
  have hlam2 : lam_K 2 = π_K * ℓ :=
    hι_inj (by simp [map_mul, ℓ, π_K, hι_lam 2, hι_ev 1, lam_C, ev_C, sq])
  have hlam3 : lam_K 3 = w₂ * ℓ :=
    hι_inj (by simp [map_mul, ℓ, π_K, w₂, hι_lam 3, hι_ev 1, hι_ev 2, lam_C, ev_C])
  have hw₃_eq : w₃ = 2 * w₂ :=
    hι_inj (by simp [map_mul, map_ofNat, w₃, w₂, hι_ev 3, hι_ev 2, ev_C, w₃_C])
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    rw [← hlam0, hE_lam 0]; exact hι_inj (by simp [hι_ev 0, ev_C])
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by rw [← hlam1, hE_lam 1]
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ := by rw [← hlam2, hE_lam 2]
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ := by rw [← hlam3, hE_lam 3]
  have hw₄_eq : w₄ = 4 * w₂ ^ (2 : ℕ) := by
    have h2m : w₃ * ℓ = w₂ * ℓ + w₂ * ℓ := by rw [hw₃_eq]; ring
    dsimp only [w₄]
    rw [h2m, hadd, Units.val_mul, hE3, hw₃_eq]
    ring
  have hind_πw₂ : AlgebraicIndependent ℚ ![π_K, w₂] := by
    have hcomp : (ι ∘ ![π_K, w₂]) = gen := by
      ext i; fin_cases i <;> simp [π_K, w₂, hι_ev 1, hι_ev 2, ev_C, π_C, w₂_C]
    exact AlgebraicIndependent.of_comp ι (hcomp ▸ hgenQ)
  have hπ_tr : Transcendental ℚ π_K := hind_πw₂.transcendental 0
  have hind_πw₃ : AlgebraicIndependent ℚ ![π_K, w₃] := by
    rw [hw₃_eq, algebraicIndependent_iff]
    intro P hP
    let ψ₁ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C 2 * MvPolynomial.X 1]
    let ψ₂ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C (2⁻¹ : ℚ) * MvPolynomial.X 1]
    have hψ₂₁ : ψ₂.comp ψ₁ = AlgHom.id ℚ _ :=
      MvPolynomial.algHom_ext fun i => by
        fin_cases i <;> simp [ψ₁, ψ₂, ← mul_assoc, ← MvPolynomial.C_mul]
    have hev : (MvPolynomial.aeval ![π_K, w₂]).comp ψ₁ = MvPolynomial.aeval ![π_K, 2 * w₂] :=
      MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [ψ₁]
    have hψ₁0 : ψ₁ P = 0 :=
      (algebraicIndependent_iff.mp hind_πw₂) (ψ₁ P) ((congrArg (fun f => f P) hev).trans hP)
    have h1 := congrArg (fun f => f P) hψ₂₁
    change ψ₂ (ψ₁ P) = P at h1
    rw [hψ₁0, map_zero] at h1
    exact h1.symm
  have htr_πℓ : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({π_K, ℓ} : Set K)) =
      ((1 : ℕ) : Cardinal) := by
    have hset : ({π_K, ℓ} : Set K) = {π_K} := by ext x; simp [ℓ]
    rw [trdeg_adjoin_eq_of_set_eq hset]
    apply le_antisymm
    · exact (trdeg_adjoin_le_card ({π_K} : Set K)).trans_eq (Cardinal.mk_singleton π_K)
    · refine (card_le_trdeg_adjoin_range_of_algIndep
        (algIndep_singleton_of_transcendental hπ_tr)).trans (trdeg_adjoin_mono ℚ ?_)
      rintro _ ⟨i, rfl⟩; fin_cases i; exact Set.mem_singleton π_K
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ])
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ])
  have hlamK_eq : lam_K = ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ] := by
    ext j; fin_cases j
    · exact hlam0
    · exact hlam1
    · exact hlam2
    · exact hlam3
  have hV3_span : Submodule.span ℚ (Set.range lam_K) = V₃ := by
    dsimp only [V₃]; rw [hlamK_eq]
  have hV4_eq_V3 : V₄ = V₃ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩; fin_cases j
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
      · change w₃ * ℓ ∈ V₃
        have hsmul : (2 : ℚ) • (w₂ * ℓ) = w₃ * ℓ := by simp [Rat.smul_def, hw₃_eq, mul_assoc]
        rw [← hsmul]
        exact Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span ⟨3, rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩; fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hrank3 : Module.finrank ℚ V₃ = 4 := by
    rw [← hV3_span, finrank_span_eq_card hlamK_li, Fintype.card_fin]
  have hrank4 : Module.finrank ℚ V₄ = 4 := by rw [hV4_eq_V3, hrank3]
  have hpure : ExpFieldPureRelativePredimStep K E V₃ V₄ := by
    unfold ExpFieldPureRelativePredimStep; rw [hV4_eq_V3]
  let g2 : Fin 2 → K := ![π_K, w₂]
  let G2 := IntermediateField.adjoin ℚ (Set.range g2)
  have hmem2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
  have hπ2 : π_K ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hw₂2 : w₂ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hi_alg2 : IsAlgebraic ↥G2 i_K := (isAlgebraic_i_of_sq_eq_neg_one hi_sq).tower_top ↥G2
  have htrV4_le2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) ≤
      ((2 : ℕ) : Cardinal) := by
    have halg4 : ∀ x ∈ Set.range lam_K ∪ Set.range (fun j => ((E (lam_K j) : Kˣ) : K)),
        IsAlgebraic ↥G2 x := by
      rw [hlamK_eq]
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · exact hi_alg2.mul (hmem2 _ hπ2)
        · exact hmem2 _ hπ2
        · exact hmem2 _ (G2.mul_mem hπ2 hπ2)
        · exact hmem2 _ (G2.mul_mem hw₂2 hπ2)
      · fin_cases j
        · change IsAlgebraic ↥G2 ((E (i_K * π_K) : Kˣ) : K)
          rw [hE0]; exact hmem2 _ (G2.neg_mem G2.one_mem)
        · change IsAlgebraic ↥G2 ((E ℓ : Kˣ) : K)
          rw [hE1]; exact hmem2 _ hπ2
        · change IsAlgebraic ↥G2 ((E (π_K * ℓ) : Kˣ) : K)
          rw [hE2]; exact hmem2 _ hw₂2
        · change IsAlgebraic ↥G2 ((E (w₂ * ℓ) : Kˣ) : K)
          rw [hE3, hw₃_eq]; exact hmem2 _ (G2.mul_mem (G2.natCast_mem 2) hw₂2)
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam_K g2 halg4
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam_K, hV3_span, ← hV4_eq_V3,
      ← trdeg_subspace_image_eq_algCl E V₄] at h1
    exact h1
  let z₃ : Fin 3 → K := ![i_K * π_K, ℓ, w₃ * ℓ]
  have hz3_li : LinearIndependent ℚ z₃ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum4 : ∑ j : Fin 4, (![c 0, c 1, 0, 2 * c 2] j) • lam_K j = 0 := by
      rw [Fin.sum_univ_four, hlam0, hlam1, hlam2, hlam3]
      have hsum3 : c 0 • (i_K * π_K) + c 1 • ℓ + c 2 • (w₃ * ℓ) = 0 := by
        simpa [z₃, Fin.sum_univ_three, add_assoc] using hc
      simp only [Rat.smul_def, hw₃_eq] at hsum3 ⊢
      push_cast; linear_combination hsum3
    have h0_all := Fintype.linearIndependent_iff.mp hlamK_li ![c 0, c 1, 0, 2 * c 2] hsum4
    intro i; fin_cases i
    · exact h0_all 0
    · exact h0_all 1
    · have h2c : 2 * c 2 = 0 := h0_all 3
      exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
  have hnot_S3 : ¬ ExpFieldSchanuelAt E z₃ := by
    intro hS3
    have h3_le := hS3 hz3_li
    have halg_z3 : ∀ x ∈ Set.range z₃ ∪ Set.range (fun i => ((E (z₃ i) : Kˣ) : K)),
        IsAlgebraic ↥G2 x := by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact hi_alg2.mul (hmem2 _ hπ2)
        · exact hmem2 _ hπ2
        · change IsAlgebraic ↥G2 (w₃ * ℓ)
          rw [hw₃_eq]; exact hmem2 _ (G2.mul_mem (G2.mul_mem (G2.natCast_mem 2) hw₂2) hπ2)
      · fin_cases i
        · change IsAlgebraic ↥G2 ((E (i_K * π_K) : Kˣ) : K)
          rw [hE0]; exact hmem2 _ (G2.neg_mem G2.one_mem)
        · change IsAlgebraic ↥G2 ((E ℓ : Kˣ) : K)
          rw [hE1]; exact hmem2 _ hπ2
        · change IsAlgebraic ↥G2 ((E (w₃ * ℓ) : Kˣ) : K)
          change IsAlgebraic ↥G2 w₄
          rw [hw₄_eq]; exact hmem2 _ (G2.mul_mem (G2.natCast_mem 4) (pow_mem hw₂2 2))
    have hG2_le2 : Algebra.trdeg ℚ G2 ≤ ((2 : ℕ) : Cardinal) :=
      (trdeg_adjoin_le_card (Set.range g2)).trans (by simpa using Cardinal.mk_range_le (f := g2))
    have h32 : (3 : ℕ) ≤ 2 := by
      exact_mod_cast h3_le.trans ((trdeg_adjoin_le_of_forall_isAlgebraic G2 halg_z3).trans hG2_le2)
    omega
  have hnot_rel : ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ := by
    rintro ⟨hdef1, _⟩
    rw [hrank4] at hdef1
    have h43 : ((4 : ℕ) : Cardinal) ≤ ((2 : ℕ) : Cardinal) + 1 :=
      hdef1.trans (add_le_add_left htrV4_le2 1)
    have : (4 : ℕ) ≤ 3 := by exact_mod_cast h43
    omega
  have hnot_int4 : ¬ ∃ N : ℤ, w₄ = (N : K) := by
    rintro ⟨N, hNw4⟩
    have hw₂_tr : Transcendental ℚ w₂ := hind_πw₂.transcendental 1
    apply hw₂_tr
    refine ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C 0 * Polynomial.X -
        Polynomial.C ((N : ℚ) / 4), quad_poly_ne_zero 0 ((N : ℚ) / 4), ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      map_zero, zero_mul, add_zero, eq_ratCast]
    push_cast
    have h4 : (4 : K) ≠ 0 := by norm_num
    field_simp [h4]
    linear_combination hw₄_eq.symm.trans hNw4
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hsurj,
    hi_sq, hπ_tr, hE0, hE1, hE2, hE3, rfl, rfl, htr_πℓ, rfl, rfl, hrank3, hrank4,
    hind_πw₂, hind_πw₃, ⟨hpure, Or.inl hind_πw₂⟩, hnot_S3, fun h => hnot_S3 h.2,
    hnot_rel, hnot_int4⟩

/-- **Separation Model B1 (Reverse Direction even from `RelativeSchanuel`: `w₂ = 2, w₃ = π_K ^ 2`
Lock-1 `h = 2` Model):**
Unconditionally, there exists a countable algebraically closed characteristic-zero exponential field
`(K, E)` with surjective `E`, `i_K ^ 2 = -1`, `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`,
`finrank V₃ = 3`, `finrank V₄ = 4` (`4 ≤ finrank V₄`), `w₂ = 2`, `w₃ = π_K ^ 2`, and
`¬ ∃ N : ℤ, w₄ = N`, in which:
- **BOTH** `ExpFieldRelativeSchanuelStep K E V₃ V₄` (`PiTowerRelativeSchanuel4`) **AND**
  `ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃` (`PiTowerPureStepAndThreeTuple4`) **HOLD**,
- while `w₂, w₃ ∈ ℚ(π_K)`, so **BOTH `AlgebraicIndependent ℚ ![π_K, w₂]` AND
  `AlgebraicIndependent ℚ ![π_K, w₃]` FAIL** (`¬ ExpFieldPureStepAndAlgIndep23`), AND
  `¬ ExpFieldSubspaceSchanuelAt K E V₄`! -/
theorem relative_schanuel_and_threeTuple_not_implies_algIndep23_model :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ w₄ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = w₄ ∧
      w₂ = (2 : K) ∧ w₃ = π_K ^ (2 : ℕ) ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      Module.finrank ℚ V₃ = 3 ∧ Module.finrank ℚ V₄ = 4 ∧
      ¬ ExpFieldSubspaceSchanuelAt K E V₄ ∧
      ExpFieldRelativeSchanuelStep K E V₃ V₄ ∧
      ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃ ∧
      ¬ AlgebraicIndependent ℚ ![π_K, w₂] ∧
      ¬ AlgebraicIndependent ℚ ![π_K, w₃] ∧
      ¬ ExpFieldPureStepAndAlgIndep23 K E V₃ V₄ π_K w₂ w₃ ∧
      (¬ ∃ N : ℤ, w₄ = (N : K)) := by
  obtain ⟨K, i1, i2, i3, i4, E, i_K, g, D₀, h0, hadd, hsurj, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core 0 2 (by omega)
  let ℓ : K := g 0
  let π_K : K := g 1
  let w₂ : K := (2 : K)
  let w₃ : K := ((E (w₂ * ℓ) : Kˣ) : K)
  let w₄ : K := ((E (w₃ * ℓ) : Kˣ) : K)
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    simpa [towerY, towerEv, towerXn, π_K] using hEv 0
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 1
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K, w₂] using hEv 2
  have hw3_sq : w₃ = π_K ^ (2 : ℕ) := by
    have h2l : w₂ * ℓ = ℓ + ℓ := by dsimp only [w₂]; ring
    dsimp only [w₃]; rw [h2l, hadd, Units.val_mul, hE1, sq]
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  have hD_eq : D₀ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ]) := by
    rw [hD]; congr 1; ext x; simp only [Set.mem_range]
    constructor <;> rintro ⟨j, rfl⟩ <;> fin_cases j
    · exact ⟨0, by simp [towerY, towerXn, π_K]⟩
    · exact ⟨1, by simp [towerY, towerXn, ℓ]⟩
    · exact ⟨2, by simp [towerY, towerXn, ℓ, π_K]⟩
    · exact ⟨0, by simp [towerY, towerXn, π_K]⟩
    · exact ⟨1, by simp [towerY, towerXn, ℓ]⟩
    · exact ⟨2, by simp [towerY, towerXn, ℓ, π_K]⟩
  have hrankD : Module.finrank ℚ D₀ = 3 := by
    rw [hD, finrank_span_eq_card hy_ind, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hD_ne : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨towerY i_K g 0, hD ▸ Submodule.subset_span ⟨0, rfl⟩, hy_ind.ne_zero 0⟩
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD_ne hpred
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ])
  have hV3_eq_D : V₃ = D₀ := by
    rw [hD_eq]; apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · change (2 : K) * ℓ ∈ Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ])
        have hsmul : (2 : ℚ) • ℓ = (2 : K) * ℓ := by simp [Rat.smul_def]
        rw [← hsmul]
        exact Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span ⟨1, rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hrank3 : Module.finrank ℚ V₃ = 3 := by rw [hV3_eq_D, hrankD]
  have htrD_le2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((D₀ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (D₀ : Set K))) ≤
      ((2 : ℕ) : Cardinal) := by
    let G := IntermediateField.adjoin ℚ (Set.range g)
    have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
    have hialgG : IsAlgebraic ↥G i_K := (isAlgebraic_i_of_sq_eq_neg_one hi).tower_top ↥G
    have halg_y : ∀ x ∈ Set.range (towerY i_K g) ∪
        Set.range (fun i => ((E (towerY i_K g i) : Kˣ) : K)), IsAlgebraic ↥G x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · simpa [towerY, towerXn] using
            hialgG.mul (hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩))
        · simpa [towerY, towerXn] using
            hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
        · simpa [towerY, towerXn] using hmemAlg _ (G.mul_mem
            (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
            (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩))
      · fin_cases j
        · change IsAlgebraic ↥G ((E (towerY i_K g 0) : Kˣ) : K)
          rw [hEv 0]; simpa [towerEv] using hmemAlg _ (G.neg_mem G.one_mem)
        · change IsAlgebraic ↥G ((E (towerY i_K g 1) : Kˣ) : K)
          rw [hEv 1]; simpa [towerEv, towerXn] using
            hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
        · change IsAlgebraic ↥G ((E (towerY i_K g 2) : Kˣ) : K)
          rw [hEv 2]; simpa [towerEv] using hmemAlg _ (G.natCast_mem 2)
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E (towerY i_K g) g halg_y
    rw [← trdeg_expGraphSet_span_eq E h0 hadd (towerY i_K g), ← hD,
      ← trdeg_subspace_image_eq_algCl E D₀] at h1
    exact h1
  let lam₄' : Fin 4 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₃ * ℓ]
  have hlam4'_li : LinearIndependent ℚ lam₄' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : K) * (i_K * π_K) +
        ((c 1 : K) + (c 2 : K) * π_K + (c 3 : K) * π_K ^ (2 : ℕ)) * ℓ = 0 := by
      have h1 : c 0 • lam₄' 0 + c 1 • lam₄' 1 + c 2 • lam₄' 2 + c 3 • lam₄' 3 = 0 := by
        simpa [Fin.sum_univ_four, add_assoc] using hc
      change (c 0 : ℚ) • (i_K * π_K) + (c 1 : ℚ) • ℓ +
        (c 2 : ℚ) • (π_K * ℓ) + (c 3 : ℚ) • (w₃ * ℓ) = 0 at h1
      simp only [Rat.smul_def, hw3_sq] at h1
      linear_combination h1
    have hsq_eq : ((c 1 : K) + (c 2 : K) * π_K + (c 3 : K) * π_K ^ (2 : ℕ)) ^ (2 : ℕ) *
        ℓ ^ (2 : ℕ) + (c 0 : K) ^ (2 : ℕ) * π_K ^ (2 : ℕ) = 0 := by
      have hiso : ((c 1 : K) + (c 2 : K) * π_K + (c 3 : K) * π_K ^ (2 : ℕ)) * ℓ =
          -(c 0 : K) * i_K * π_K := by linear_combination hsum
      have hsq := congrArg (fun z : K => z ^ (2 : ℕ)) hiso
      have hrhs : (-(c 0 : K) * i_K * π_K) ^ (2 : ℕ) = -((c 0 : K) ^ (2 : ℕ) * π_K ^ (2 : ℕ)) := by
        calc (-(c 0 : K) * i_K * π_K) ^ (2 : ℕ)
            = (c 0 : K) ^ (2 : ℕ) * i_K ^ (2 : ℕ) * π_K ^ (2 : ℕ) := by ring
          _ = -((c 0 : K) ^ (2 : ℕ) * π_K ^ (2 : ℕ)) := by rw [hi]; ring
      rw [mul_pow, hrhs] at hsq
      linear_combination hsq
    let P : MvPolynomial (Fin 2) ℚ :=
      (MvPolynomial.C (c 1) + MvPolynomial.C (c 2) * MvPolynomial.X 1 +
        MvPolynomial.C (c 3) * MvPolynomial.X 1 ^ (2 : ℕ)) ^ (2 : ℕ) *
        MvPolynomial.X 0 ^ (2 : ℕ) +
      MvPolynomial.C (c 0 ^ (2 : ℕ)) * MvPolynomial.X 1 ^ (2 : ℕ)
    have hP_eval : MvPolynomial.aeval g P = 0 := by
      simp only [P, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      exact hsq_eq
    have hP_zero : P = 0 := (algebraicIndependent_iff.mp hg_ind) P hP_eval
    have hev01 := congrArg (MvPolynomial.eval ![0, 1]) hP_zero
    simp only [P, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_zero] at hev01
    have hc0 : c 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hℓ_ne : ℓ ≠ 0 := fun hℓ0 =>
      (hg_ind.transcendental 0) (by rw [show g 0 = 0 from hℓ0]; exact isAlgebraic_zero)
    rw [hc0, Rat.cast_zero, zero_mul, zero_add] at hsum
    have hpoly_pi : (c 1 : K) + (c 2 : K) * π_K + (c 3 : K) * π_K ^ (2 : ℕ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_right hℓ_ne
    let Qp : Polynomial ℚ :=
      Polynomial.C (c 1) + Polynomial.C (c 2) * Polynomial.X +
        Polynomial.C (c 3) * Polynomial.X ^ (2 : ℕ)
    have hQp_zero : Qp = 0 := by
      by_contra hne
      exact hπ ⟨Qp, hne, by simpa [Qp] using hpoly_pi⟩
    have hc1 : c 1 = 0 := by simpa [Qp] using congrArg (fun p : Polynomial ℚ => p.coeff 0) hQp_zero
    have hc2 : c 2 = 0 := by simpa [Qp] using congrArg (fun p : Polynomial ℚ => p.coeff 1) hQp_zero
    have hc3 : c 3 = 0 := by simpa [Qp] using congrArg (fun p : Polynomial ℚ => p.coeff 2) hQp_zero
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ])
  have hV4_eq : V₄ = Submodule.span ℚ (Set.range lam₄') := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · change (2 : K) * ℓ ∈ Submodule.span ℚ (Set.range lam₄')
        have hsmul : (2 : ℚ) • ℓ = (2 : K) * ℓ := by simp [Rat.smul_def]
        rw [← hsmul]
        exact Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.subset_span ⟨3, rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
  have hrank4 : Module.finrank ℚ V₄ = 4 := by
    rw [hV4_eq, finrank_span_eq_card hlam4'_li, Fintype.card_fin]
  have : FiniteDimensional ℚ V₄ := Module.finite_of_finrank_pos (by omega)
  let g3 : Fin 3 → K := ![π_K, ℓ, w₄]
  let G3 := IntermediateField.adjoin ℚ (Set.range g3)
  have htr4_le_G3 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) ≤
      Algebra.trdeg ℚ G3 := by
    have hmemAlg : ∀ z ∈ G3, IsAlgebraic ↥G3 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G3) (A := K) ⟨z, hz⟩
    have hialg3 : IsAlgebraic ↥G3 i_K := (isAlgebraic_i_of_sq_eq_neg_one hi).tower_top ↥G3
    have hpi3 : π_K ∈ G3 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hℓ3 : ℓ ∈ G3 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hw4_3 : w₄ ∈ G3 := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
    have halg4' : ∀ x ∈ Set.range lam₄' ∪ Set.range (fun i => ((E (lam₄' i) : Kˣ) : K)),
        IsAlgebraic ↥G3 x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · exact hialg3.mul (hmemAlg _ hpi3)
        · exact hmemAlg _ hℓ3
        · exact hmemAlg _ (G3.mul_mem hpi3 hℓ3)
        · change IsAlgebraic ↥G3 (w₃ * ℓ)
          rw [hw3_sq]; exact hmemAlg _ (G3.mul_mem (pow_mem hpi3 2) hℓ3)
      · fin_cases j
        · change IsAlgebraic ↥G3 ((E (i_K * π_K) : Kˣ) : K)
          rw [hE0]; exact hmemAlg _ (G3.neg_mem G3.one_mem)
        · change IsAlgebraic ↥G3 ((E ℓ : Kˣ) : K)
          rw [hE1]; exact hmemAlg _ hpi3
        · change IsAlgebraic ↥G3 ((E (π_K * ℓ) : Kˣ) : K)
          rw [hE2]; exact hmemAlg _ (G3.natCast_mem 2)
        · exact hmemAlg _ hw4_3
    have h1 := trdeg_adjoin_le_of_forall_isAlgebraic G3 halg4'
    have h2 := trdeg_expGraphSet_span_eq E h0 hadd lam₄'
    rw [← hV4_eq, ← trdeg_subspace_image_eq_algCl E V₄, trdeg_adjoin_algCl_eq] at h2
    rwa [h2]
  have hG3_le3 : Algebra.trdeg ℚ G3 ≤ ((3 : ℕ) : Cardinal) :=
    (trdeg_adjoin_le_card (Set.range g3)).trans (by simpa using Cardinal.mk_range_le (f := g3))
  have htr4_le3 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) ≤
      ((3 : ℕ) : Cardinal) := htr4_le_G3.trans hG3_le3
  have htr4_ge3 : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) := by
    have hge := hS1 V₄ inferInstance
    rw [hrank4, ← trdeg_subspace_image_eq_algCl E V₄] at hge
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt htr4_le3 Cardinal.natCast_lt_aleph0)
    rw [hm] at hge ⊢
    have hm_ge : 4 ≤ m + 1 := by exact_mod_cast hge
    exact_mod_cast (show 3 ≤ m by omega)
  have htr4_eq3 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) =
      ((3 : ℕ) : Cardinal) := le_antisymm htr4_le3 htr4_ge3
  have h3_le_G3 : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ G3 := htr4_ge3.trans htr4_le_G3
  have hrel_step : ExpFieldRelativeSchanuelStep K E V₃ V₄ := by
    unfold ExpFieldRelativeSchanuelStep ExpFieldPureRelativePredimStep
    rw [hrank4, htr4_eq3, hV3_eq_D, hrankD]
    refine ⟨by norm_num, ?_⟩
    calc ((4 : ℕ) : Cardinal) + Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ((D₀ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (D₀ : Set K)))
        ≤ ((4 : ℕ) : Cardinal) + ((2 : ℕ) : Cardinal) := add_le_add_right htrD_le2 _
      _ = ((3 : ℕ) : Cardinal) + ((3 : ℕ) : Cardinal) := by norm_num
  let z₃ : Fin 3 → K := ![i_K * π_K, ℓ, w₃ * ℓ]
  have hpure_and_3 : ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃ := by
    refine ⟨hrel_step.2, fun _ => ?_⟩
    have hsub : Set.range g3 ⊆
        Set.range z₃ ∪ Set.range (fun i => ((E (z₃ i) : Kˣ) : K)) := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Or.inr ⟨1, hE1⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
    exact h3_le_G3.trans (trdeg_adjoin_mono ℚ hsub)
  have hnot_sub4 : ¬ ExpFieldSubspaceSchanuelAt K E V₄ := by
    unfold ExpFieldSubspaceSchanuelAt; rw [hrank4, htr4_eq3]
    intro h43
    have hnat : (4 : ℕ) ≤ 3 := by exact_mod_cast h43
    exact absurd hnat (by decide)
  let F_pi := IntermediateField.adjoin ℚ ({π_K} : Set K)
  have hnot_ind2 : ¬ AlgebraicIndependent ℚ ![π_K, w₂] := by
    rw [algIndep_pair_iff_not_isAlgebraic_over_first hπ, not_not]
    exact isAlgebraic_algebraMap (R := ↥F_pi) (A := K) ⟨2, F_pi.natCast_mem 2⟩
  have hnot_ind3 : ¬ AlgebraicIndependent ℚ ![π_K, w₃] := by
    rw [algIndep_pair_iff_not_isAlgebraic_over_first hπ, not_not, hw3_sq]
    exact isAlgebraic_algebraMap (R := ↥F_pi) (A := K)
      ⟨π_K ^ (2 : ℕ), pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton π_K)) 2⟩
  have hnot_int4 : ¬ ∃ N : ℤ, w₄ = (N : K) := by
    rintro ⟨N, hNw4⟩
    let F_πℓ := IntermediateField.adjoin ℚ ({π_K, ℓ} : Set K)
    have hG3_le_F2 : Algebra.trdeg ℚ G3 ≤ Algebra.trdeg ℚ F_πℓ := by
      refine trdeg_adjoin_le_of_forall_isAlgebraic F_πℓ ?_
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact isAlgebraic_algebraMap (R := ↥F_πℓ) (A := K)
          ⟨π_K, IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)⟩
      · exact isAlgebraic_algebraMap (R := ↥F_πℓ) (A := K)
          ⟨ℓ, IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)⟩
      · change IsAlgebraic ↥F_πℓ w₄
        rw [hNw4]
        exact isAlgebraic_algebraMap (R := ↥F_πℓ) (A := K) ⟨(N : K), F_πℓ.intCast_mem N⟩
    have hF2_le2 : Algebra.trdeg ℚ F_πℓ ≤ ((2 : ℕ) : Cardinal) := by
      have hset : ({π_K, ℓ} : Set K) = Set.range ![π_K, ℓ] := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i; exact Or.inl rfl; exact Or.inr rfl
      dsimp only [F_πℓ]; rw [trdeg_adjoin_eq_of_set_eq hset]
      exact (trdeg_adjoin_le_card _).trans (by simpa using Cardinal.mk_range_le (f := ![π_K, ℓ]))
    have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast h3_le_G3.trans (hG3_le_F2.trans hF2_le2)
    omega
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hsurj,
    hi, hπ, hE0, hE1, hE2, rfl, rfl, rfl, hw3_sq, rfl, rfl, hrank3, hrank4,
    hnot_sub4, hrel_step, hpure_and_3, hnot_ind2, hnot_ind3,
    fun h => h.2.elim hnot_ind2 hnot_ind3, hnot_int4⟩

/-- **Separation Model B2 (Reverse Direction at Full Rank `finrank V₄ = 5` with `δ(V₄) = -2`:
`w₂ = √2, w₃ = √3` Model):**
Unconditionally, there exists a countable algebraically closed characteristic-zero exponential field
`(K, E)` with surjective `E`, `i_K ^ 2 = -1`, `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`,
`finrank V₃ = 4`, `finrank V₄ = 5`, `w₂ ^ 2 = 2`, `w₃ ^ 2 = 3`, and `¬ ∃ N : ℤ, w₄ = N`, in which:
- `ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃` **HOLDS** (`5 + 2 ≤ 4 + 3` and
  `3 ≤ trdeg ℚ(z₃ ∪ E(z₃))`),
- while **BOTH** `ExpFieldRelativeSchanuelStep K E V₃ V₄` **AND**
  `ExpFieldPureStepAndAlgIndep23 K E V₃ V₄ π_K w₂ w₃` **FAIL**! -/
theorem threeTuple_not_implies_relative_nor_algIndep23_rank5_model :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ w₄ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = w₄ ∧
      w₂ ^ (2 : ℕ) = 2 ∧ w₃ ^ (2 : ℕ) = 3 ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      Module.finrank ℚ V₃ = 4 ∧ Module.finrank ℚ V₄ = 5 ∧
      ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃ ∧
      ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ ∧
      ¬ ExpFieldPureStepAndAlgIndep23 K E V₃ V₄ π_K w₂ w₃ ∧
      (¬ ∃ N : ℤ, w₄ = (N : K)) := by
  classical
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot 3
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  have hgenQ : AlgebraicIndependent ℚ gen :=
    hgen.restrictScalars (algebraMap ℚ ↥B₀).injective
  let ℓ_C : ℂ := gen 0
  let π_C : ℂ := gen 1
  let w₄_C : ℂ := gen 2
  let w₂_C : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let w₃_C : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hπ_ne : π_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 1 (by rw [show gen 1 = 0 from h0]; exact isAlgebraic_zero)
  have hw₄_ne : w₄_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 2 (by rw [show gen 2 = 0 from h0]; exact isAlgebraic_zero)
  have hw₂_ne : w₂_C ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hw₃_ne : w₃_C ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hw₂_B₀ : w₂_C ∈ B₀ := by
    apply algCl_relAlgClosed ⊥
    refine ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C 0 * Polynomial.X - Polynomial.C 2,
      quad_poly_ne_zero 0 (2 : ↥B₀), ?_⟩
    have hsq : w₂_C ^ (2 : ℕ) = 2 := by
      dsimp only [w₂_C]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, map_zero, zero_mul, add_zero, map_ofNat, hsq, sub_self]
  have hw₃_B₀ : w₃_C ∈ B₀ := by
    apply algCl_relAlgClosed ⊥
    refine ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C 0 * Polynomial.X - Polynomial.C 3,
      quad_poly_ne_zero 0 (3 : ↥B₀), ?_⟩
    have hsq : w₃_C ^ (2 : ℕ) = 3 := by
      dsimp only [w₃_C]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, map_zero, zero_mul, add_zero, map_ofNat, hsq, sub_self]
  let lam5_C : Fin 5 → ℂ := ![Complex.I * π_C, ℓ_C, π_C * ℓ_C, w₂_C * ℓ_C, w₃_C * ℓ_C]
  have hlam5_li : LinearIndependent ℚ lam5_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℂ) * (Complex.I * π_C) +
        ((c 1 : ℂ) + (c 2 : ℂ) * π_C + (c 3 : ℂ) * w₂_C + (c 4 : ℂ) * w₃_C) * ℓ_C = 0 := by
      have h1 : ∑ i : Fin 5, (c i : ℂ) * lam5_C i = 0 := by simpa [Rat.smul_def] using hc
      rw [Fin.sum_univ_five] at h1
      dsimp only [lam5_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      linear_combination h1
    let i_B : ↥B₀ := ⟨Complex.I, I_mem_algCl_bot⟩
    let w₂_B : ↥B₀ := ⟨w₂_C, hw₂_B₀⟩
    let w₃_B : ↥B₀ := ⟨w₃_C, hw₃_B₀⟩
    let P : MvPolynomial (Fin 3) ↥B₀ :=
      MvPolynomial.C ((c 0 : ↥B₀) * i_B) * MvPolynomial.X 1 +
      (MvPolynomial.C ((c 1 : ↥B₀) + (c 3 : ↥B₀) * w₂_B + (c 4 : ↥B₀) * w₃_B) +
        MvPolynomial.C (c 2 : ↥B₀) * MvPolynomial.X 1) * MvPolynomial.X 0
    have hP_eval : MvPolynomial.aeval gen P = 0 := by
      dsimp only [P]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change (c 0 : ℂ) * Complex.I * π_C +
        ((c 1 : ℂ) + (c 3 : ℂ) * w₂_C + (c 4 : ℂ) * w₃_C + (c 2 : ℂ) * π_C) * ℓ_C = 0
      linear_combination hsum
    have hP_zero : P = 0 := (algebraicIndependent_iff.mp hgen) P hP_eval
    have hevalC : ∀ x₀ x₁ : ℚ,
        (c 0 : ℂ) * Complex.I * (x₁ : ℂ) +
        ((c 1 : ℂ) + (c 3 : ℂ) * w₂_C + (c 4 : ℂ) * w₃_C + (c 2 : ℂ) * (x₁ : ℂ)) * (x₀ : ℂ) = 0 := by
      intro x₀ x₁
      have hevB := congrArg (MvPolynomial.eval ![(x₀ : ↥B₀), (x₁ : ↥B₀), 0]) hP_zero
      simpa [P] using congrArg (Subtype.val : ↥B₀ → ℂ) hevB
    have hc0 : c 0 = 0 := by
      have h01 := hevalC 0 1
      simp only [Rat.cast_zero, Rat.cast_one, mul_one, mul_zero, add_zero] at h01
      exact_mod_cast (mul_eq_zero.mp h01).resolve_right Complex.I_ne_zero
    have hc2 : c 2 = 0 := by
      have h10 := hevalC 1 0
      have h11 := hevalC 1 1
      simp only [hc0, Rat.cast_zero, Rat.cast_one, zero_mul, zero_add, mul_zero, add_zero,
        mul_one] at h10 h11
      exact_mod_cast (show (c 2 : ℂ) = 0 by linear_combination h11 - h10)
    have h134 : (c 1 : ℝ) + (c 3 : ℝ) * Real.sqrt 2 + (c 4 : ℝ) * Real.sqrt 3 = 0 := by
      have h10 := hevalC 1 0
      simp only [hc0, hc2, Rat.cast_zero, Rat.cast_one, zero_mul, zero_add, add_zero,
        mul_one] at h10
      dsimp only [w₂_C, w₃_C] at h10
      exact_mod_cast h10
    have hli_r := Fintype.linearIndependent_iff.mp linIndep_one_sqrt2_sqrt3 ![c 1, c 3, c 4] (by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using h134)
    intro i; fin_cases i
    · exact hc0
    · exact hli_r 0
    · exact hc2
    · exact hli_r 1
    · exact hli_r 2
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hB₀_le_Ω : B₀ ≤ Ω_sub := by
    intro z hz; rw [mem_algCl_iff] at hz ⊢
    let ιB := (IntermediateField.inclusion
      (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ IntermediateField.adjoin ℚ (Set.range gen))).toRingHom
    rcases hz with ⟨p, hp_ne, hp_eval⟩
    refine ⟨p.map ιB, Polynomial.map_ne_zero hp_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp_eval
  have hI_Ω : Complex.I ∈ Ω_sub := hB₀_le_Ω I_mem_algCl_bot
  have hℓ_Ω : ℓ_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
  have hπ_Ω : π_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
  have hw₄_Ω : w₄_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩)
  have hw₂_Ω : w₂_C ∈ Ω_sub := hB₀_le_Ω hw₂_B₀
  have hw₃_Ω : w₃_C ∈ Ω_sub := hB₀_le_Ω hw₃_B₀
  have hlam5_Ω : ∀ j : Fin 5, lam5_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.mul_mem hI_Ω hπ_Ω
    · exact hℓ_Ω
    · exact Ω_sub.mul_mem hπ_Ω hℓ_Ω
    · exact Ω_sub.mul_mem hw₂_Ω hℓ_Ω
    · exact Ω_sub.mul_mem hw₃_Ω hℓ_Ω
  let ev_C : Fin 5 → ℂ := ![-1, π_C, w₂_C, w₃_C, w₄_C]
  have hev_Ω : ∀ j : Fin 5, ev_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.neg_mem Ω_sub.one_mem
    · exact hπ_Ω
    · exact hw₂_Ω
    · exact hw₃_Ω
    · exact hw₄_Ω
  have hev_ne : ∀ j : Fin 5, ev_C j ≠ 0 := by
    intro j; fin_cases j
    · norm_num [ev_C]
    · exact hπ_ne
    · exact hw₂_ne
    · exact hw₃_ne
    · exact hw₄_ne
  obtain ⟨K, i1, i2, i3, i4, E, ι, i_K, lam5_K, ev_K, h0, hadd, hsurj, hι_inj,
    hi_sq, hι_i, hι_lam, hι_ev, hlam5K_li, hE_lam⟩ :=
    exists_ela_model_from_seed Ω_sub hΩ_count hΩ_algCl hI_Ω lam5_C ev_C
      hlam5_li hlam5_Ω hev_Ω hev_ne rfl
  let ℓ : K := lam5_K 1
  let π_K : K := ev_K 1
  let w₂ : K := ev_K 2
  let w₃ : K := ev_K 3
  let w₄ : K := ev_K 4
  have hlam0 : lam5_K 0 = i_K * π_K :=
    hι_inj (by simp [map_mul, π_K, hι_lam 0, hι_i, hι_ev 1, lam5_C, ev_C])
  have hlam1 : lam5_K 1 = ℓ := rfl
  have hlam2 : lam5_K 2 = π_K * ℓ :=
    hι_inj (by simp [map_mul, π_K, ℓ, hι_lam 2, hι_lam 1, hι_ev 1, lam5_C, ev_C])
  have hlam3 : lam5_K 3 = w₂ * ℓ :=
    hι_inj (by simp [map_mul, w₂, ℓ, hι_lam 3, hι_lam 1, hι_ev 2, lam5_C, ev_C])
  have hlam4 : lam5_K 4 = w₃ * ℓ :=
    hι_inj (by simp [map_mul, w₃, ℓ, hι_lam 4, hι_lam 1, hι_ev 3, lam5_C, ev_C])
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    rw [← hlam0, hE_lam 0]; exact hι_inj (by simp [hι_ev 0, ev_C])
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := hE_lam 1
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ := by rw [← hlam2, hE_lam 2]
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ := by rw [← hlam3, hE_lam 3]
  have hE4 : ((E (w₃ * ℓ) : Kˣ) : K) = w₄ := by rw [← hlam4, hE_lam 4]
  have hw₂_sq : w₂ ^ (2 : ℕ) = 2 := hι_inj (by
    simp only [map_pow, map_ofNat, w₂, hι_ev 2, ev_C, Matrix.cons_val, w₂_C]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hw₃_sq : w₃ ^ (2 : ℕ) = 3 := hι_inj (by
    simp only [map_pow, map_ofNat, w₃, hι_ev 3, ev_C, Matrix.cons_val, w₃_C]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hgenK_ind : AlgebraicIndependent ℚ ![ℓ, π_K, w₄] := by
    have hcomp : (ι ∘ ![ℓ, π_K, w₄]) = gen := by
      ext r; fin_cases r <;> simp [ℓ, π_K, w₄, hι_lam 1, hι_ev 1, hι_ev 4, lam5_C, ev_C, ℓ_C, π_C, w₄_C]
    exact AlgebraicIndependent.of_comp ι (hcomp ▸ hgenQ)
  have hπ_tr : Transcendental ℚ π_K := hgenK_ind.transcendental 1
  have hlam5K_eq : lam5_K = ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ] := by
    ext j; fin_cases j
    · exact hlam0
    · exact hlam1
    · exact hlam2
    · exact hlam3
    · exact hlam4
  let lam4_K : Fin 4 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]
  have hlam4K_comp : lam4_K = lam5_K ∘ Fin.castSucc := by
    ext j; fin_cases j <;> simp [lam4_K, hlam5K_eq]
  have hlam4K_li : LinearIndependent ℚ lam4_K := by
    rw [hlam4K_comp]; exact hlam5K_li.comp Fin.castSucc (Fin.castSucc_injective 4)
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range lam4_K)
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ])
  have hV4_span : Submodule.span ℚ (Set.range lam5_K) = V₄ := by rw [hlam5K_eq]
  have hrank3 : Module.finrank ℚ V₃ = 4 := by
    rw [finrank_span_eq_card hlam4K_li, Fintype.card_fin]
  have hrank4 : Module.finrank ℚ V₄ = 5 := by
    rw [← hV4_span, finrank_span_eq_card hlam5K_li, Fintype.card_fin]
  have hi_alg : IsAlgebraic ℚ i_K := isAlgebraic_i_of_sq_eq_neg_one hi_sq
  have hw₂_alg : IsAlgebraic ℚ w₂ :=
    IsAlgebraic.of_pow (n := 2) two_pos
      (by rw [hw₂_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) (2 : ℚ))
  have hw₃_alg : IsAlgebraic ℚ w₃ :=
    IsAlgebraic.of_pow (n := 2) two_pos
      (by rw [hw₃_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) (3 : ℚ))
  let g2 : Fin 2 → K := ![ℓ, π_K]
  let G2 := IntermediateField.adjoin ℚ (Set.range g2)
  have htrV3_le2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₃ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃ : Set K))) ≤
      ((2 : ℕ) : Cardinal) := by
    have hmem2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
    have hℓ2 : ℓ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hπ2 : π_K ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have halg4 : ∀ x ∈ Set.range lam4_K ∪ Set.range (fun i => ((E (lam4_K i) : Kˣ) : K)),
        IsAlgebraic ↥G2 x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · exact (hi_alg.tower_top ↥G2).mul (hmem2 _ hπ2)
        · exact hmem2 _ hℓ2
        · exact hmem2 _ (G2.mul_mem hπ2 hℓ2)
        · exact (hw₂_alg.tower_top ↥G2).mul (hmem2 _ hℓ2)
      · fin_cases j
        · change IsAlgebraic ↥G2 ((E (i_K * π_K) : Kˣ) : K); rw [hE0]; exact hmem2 _ (G2.neg_mem G2.one_mem)
        · change IsAlgebraic ↥G2 ((E ℓ : Kˣ) : K); rw [hE1]; exact hmem2 _ hπ2
        · change IsAlgebraic ↥G2 ((E (π_K * ℓ) : Kˣ) : K); rw [hE2]; exact hw₂_alg.tower_top ↥G2
        · change IsAlgebraic ↥G2 ((E (w₂ * ℓ) : Kˣ) : K); rw [hE3]; exact hw₃_alg.tower_top ↥G2
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam4_K g2 halg4
    have hV3_def : Submodule.span ℚ (Set.range lam4_K) = V₃ := rfl
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam4_K, hV3_def,
      ← trdeg_subspace_image_eq_algCl E V₃] at h1
    exact h1
  let g3 : Fin 3 → K := ![ℓ, π_K, w₄]
  let G3 := IntermediateField.adjoin ℚ (Set.range g3)
  have htrV4_le3 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) ≤
      ((3 : ℕ) : Cardinal) := by
    have hmem3 : ∀ z ∈ G3, IsAlgebraic ↥G3 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G3) (A := K) ⟨z, hz⟩
    have hℓ3 : ℓ ∈ G3 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hπ3 : π_K ∈ G3 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hw₄3 : w₄ ∈ G3 := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
    have halg5 : ∀ x ∈ Set.range lam5_K ∪ Set.range (fun i => ((E (lam5_K i) : Kˣ) : K)),
        IsAlgebraic ↥G3 x := by
      rw [hlam5K_eq]
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · exact (hi_alg.tower_top ↥G3).mul (hmem3 _ hπ3)
        · exact hmem3 _ hℓ3
        · exact hmem3 _ (G3.mul_mem hπ3 hℓ3)
        · exact (hw₂_alg.tower_top ↥G3).mul (hmem3 _ hℓ3)
        · exact (hw₃_alg.tower_top ↥G3).mul (hmem3 _ hℓ3)
      · fin_cases j
        · change IsAlgebraic ↥G3 ((E (i_K * π_K) : Kˣ) : K)
          rw [hE0]; exact hmem3 _ (G3.neg_mem G3.one_mem)
        · change IsAlgebraic ↥G3 ((E ℓ : Kˣ) : K)
          rw [hE1]; exact hmem3 _ hπ3
        · change IsAlgebraic ↥G3 ((E (π_K * ℓ) : Kˣ) : K)
          rw [hE2]; exact hw₂_alg.tower_top ↥G3
        · change IsAlgebraic ↥G3 ((E (w₂ * ℓ) : Kˣ) : K)
          rw [hE3]; exact hw₃_alg.tower_top ↥G3
        · change IsAlgebraic ↥G3 ((E (w₃ * ℓ) : Kˣ) : K)
          rw [hE4]; exact hmem3 _ hw₄3
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam5_K g3 halg5
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam5_K, hV4_span,
      ← trdeg_subspace_image_eq_algCl E V₄] at h1
    exact h1
  let z₃ : Fin 3 → K := ![i_K * π_K, ℓ, w₃ * ℓ]
  have hz3_trdeg_ge3 : ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range z₃ ∪ Set.range (fun i => ((E (z₃ i) : Kˣ) : K)))) := by
    have h3_le_G3 := card_le_trdeg_adjoin_range_of_algIndep hgenK_ind
    have hsub : Set.range g3 ⊆
        Set.range z₃ ∪ Set.range (fun i => ((E (z₃ i) : Kˣ) : K)) := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inr ⟨1, hE1⟩
      · exact Or.inr ⟨2, hE4⟩
    exact h3_le_G3.trans (trdeg_adjoin_mono ℚ hsub)
  have htrV4_ge3 : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) := by
    have hsub : Set.range z₃ ∪ Set.range (fun i => ((E (z₃ i) : Kˣ) : K)) ⊆
        (V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K) := by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact Or.inl (Submodule.subset_span ⟨0, rfl⟩)
        · exact Or.inl (Submodule.subset_span ⟨1, rfl⟩)
        · exact Or.inl (Submodule.subset_span ⟨4, rfl⟩)
      · fin_cases i
        · exact Or.inr ⟨z₃ 0, Submodule.subset_span ⟨0, rfl⟩, rfl⟩
        · exact Or.inr ⟨z₃ 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩
        · exact Or.inr ⟨z₃ 2, Submodule.subset_span ⟨4, rfl⟩, rfl⟩
    exact hz3_trdeg_ge3.trans (trdeg_adjoin_mono ℚ hsub)
  have htrV4_eq3 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) =
      ((3 : ℕ) : Cardinal) := le_antisymm htrV4_le3 htrV4_ge3
  have hpure_and_3 : ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃ := by
    refine ⟨?_, fun _ => hz3_trdeg_ge3⟩
    unfold ExpFieldPureRelativePredimStep
    rw [hrank4, hrank3, htrV4_eq3]
    calc ((5 : ℕ) : Cardinal) + Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ((V₃ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃ : Set K)))
        ≤ ((5 : ℕ) : Cardinal) + ((2 : ℕ) : Cardinal) := add_le_add_right htrV3_le2 _
      _ = ((4 : ℕ) : Cardinal) + ((3 : ℕ) : Cardinal) := by norm_num
  have hnot_rel : ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ := by
    rintro ⟨hdef1, _⟩
    rw [hrank4, htrV4_eq3] at hdef1
    have hnat : (5 : ℕ) ≤ 3 + 1 := by exact_mod_cast hdef1
    omega
  let F_pi := IntermediateField.adjoin ℚ ({π_K} : Set K)
  have hnot_algIndep23 : ¬ ExpFieldPureStepAndAlgIndep23 K E V₃ V₄ π_K w₂ w₃ := by
    rintro ⟨_, h2 | h3⟩
    · exact ((algIndep_pair_iff_not_isAlgebraic_over_first hπ_tr).mp h2) (hw₂_alg.tower_top ↥F_pi)
    · exact ((algIndep_pair_iff_not_isAlgebraic_over_first hπ_tr).mp h3) (hw₃_alg.tower_top ↥F_pi)
  have hnot_int4 : ¬ ∃ N : ℤ, w₄ = (N : K) := by
    rintro ⟨N, hNw4⟩
    exact (hgenK_ind.transcendental 2)
      (by rw [show ![ℓ, π_K, w₄] 2 = (N : K) from hNw4]
          simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hsurj,
    hi_sq, hπ_tr, hE0, hE1, hE2, hE3, hE4, hw₂_sq, hw₃_sq, rfl, rfl, hrank3, hrank4,
    hpure_and_3, hnot_rel, hnot_algIndep23, hnot_int4⟩

/-- **Separation Model C (`H_min` Strictly Weaker Even Than the Syntactic Disjunction
`(PureStep ∧ AlgIndep23) ∨ (PureStep ∧ SchanuelAt_3)`!):**
Unconditionally, there exists a countable algebraically closed characteristic-zero exponential field
`(K, E)` with surjective `E`, `i_K ^ 2 = -1`, `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`,
`ℓ = π_K`, `w₂ ^ 2 = 2`, `w₃ ^ 2 = 3`, `finrank V₃ = 4`, `finrank V₄ = 5` (`4 ≤ finrank V₄`),
`trdeg V₃ ≤ 1`, `trdeg V₄ = 2`, and `¬ ∃ N : ℤ, w₄ = N`, in which:
- **`ExpFieldPureStepAndConditionalTowerTrdeg2 K E V₃ V₄ π_K w₂ w₃ w₄` (`H_min`) HOLDS**
  (`5 + 1 ≤ 4 + 2` and `AlgebraicIndependent ℚ ![π_K, w₄]` supplies `2 ≤ trdeg ℚ(π_K, w₂, w₃, w₄)`),
- while **BOTH** `ExpFieldPureStepAndAlgIndep23` **AND** `ExpFieldPureStepAndThreeTuple` (i.e. the
  entire syntactic disjunction `ExpFieldPureStepAndThreeTupleOrAlgIndep23`) **FAIL** simultaneously! -/
theorem conditionalTowerTrdeg2_strictly_weaker_than_disjunction_model :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ w₄ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = w₄ ∧
      ℓ = π_K ∧ w₂ ^ (2 : ℕ) = 2 ∧ w₃ ^ (2 : ℕ) = 3 ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      Module.finrank ℚ V₃ = 4 ∧ Module.finrank ℚ V₄ = 5 ∧
      ExpFieldPureStepAndConditionalTowerTrdeg2 K E V₃ V₄ π_K w₂ w₃ w₄ ∧
      ¬ ExpFieldPureStepAndThreeTupleOrAlgIndep23 K E i_K π_K ℓ V₃ V₄ w₂ w₃ ∧
      ¬ ExpFieldPureStepAndAlgIndep23 K E V₃ V₄ π_K w₂ w₃ ∧
      ¬ ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃ ∧
      ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ ∧
      (¬ ∃ N : ℤ, w₄ = (N : K)) := by
  classical
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot 2
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  have hgenQ : AlgebraicIndependent ℚ gen :=
    hgen.restrictScalars (algebraMap ℚ ↥B₀).injective
  let π_C : ℂ := gen 0
  let w₄_C : ℂ := gen 1
  let w₂_C : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let w₃_C : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hπ_ne : π_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 0 (by rw [show gen 0 = 0 from h0]; exact isAlgebraic_zero)
  have hw₄_ne : w₄_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 1 (by rw [show gen 1 = 0 from h0]; exact isAlgebraic_zero)
  have hw₂_ne : w₂_C ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hw₃_ne : w₃_C ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hw₂_B₀ : w₂_C ∈ B₀ := by
    apply algCl_relAlgClosed ⊥
    refine ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C 0 * Polynomial.X - Polynomial.C 2,
      quad_poly_ne_zero 0 (2 : ↥B₀), ?_⟩
    have hsq : w₂_C ^ (2 : ℕ) = 2 := by
      dsimp only [w₂_C]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, map_zero, zero_mul, add_zero, map_ofNat, hsq, sub_self]
  have hw₃_B₀ : w₃_C ∈ B₀ := by
    apply algCl_relAlgClosed ⊥
    refine ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C 0 * Polynomial.X - Polynomial.C 3,
      quad_poly_ne_zero 0 (3 : ↥B₀), ?_⟩
    have hsq : w₃_C ^ (2 : ℕ) = 3 := by
      dsimp only [w₃_C]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, map_zero, zero_mul, add_zero, map_ofNat, hsq, sub_self]
  let lam5_C : Fin 5 → ℂ := ![Complex.I * π_C, π_C, π_C ^ (2 : ℕ), w₂_C * π_C, w₃_C * π_C]
  have hlam5_li : LinearIndependent ℚ lam5_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℂ) * (Complex.I * π_C) + (c 1 : ℂ) * π_C +
        (c 2 : ℂ) * π_C ^ (2 : ℕ) + (c 3 : ℂ) * (w₂_C * π_C) + (c 4 : ℂ) * (w₃_C * π_C) = 0 := by
      have h1 : ∑ i : Fin 5, (c i : ℂ) * lam5_C i = 0 := by simpa [Rat.smul_def] using hc
      rw [Fin.sum_univ_five] at h1
      dsimp only [lam5_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      linear_combination h1
    have hdiv : ((c 0 : ℂ) * Complex.I + (c 1 : ℂ) + (c 3 : ℂ) * w₂_C + (c 4 : ℂ) * w₃_C) +
        (c 2 : ℂ) * gen 0 = 0 := by
      apply mul_right_cancel₀ hπ_ne
      calc (((c 0 : ℂ) * Complex.I + (c 1 : ℂ) + (c 3 : ℂ) * w₂_C + (c 4 : ℂ) * w₃_C) +
            (c 2 : ℂ) * gen 0) * π_C
          = (c 0 : ℂ) * (Complex.I * π_C) + (c 1 : ℂ) * π_C +
              (c 2 : ℂ) * π_C ^ (2 : ℕ) + (c 3 : ℂ) * (w₂_C * π_C) + (c 4 : ℂ) * (w₃_C * π_C) := by
            dsimp only [π_C]; ring
        _ = 0 * π_C := by rw [hsum, zero_mul]
    let i_B : ↥B₀ := ⟨Complex.I, I_mem_algCl_bot⟩
    let w₂_B : ↥B₀ := ⟨w₂_C, hw₂_B₀⟩
    let w₃_B : ↥B₀ := ⟨w₃_C, hw₃_B₀⟩
    let P : MvPolynomial (Fin 2) ↥B₀ :=
      MvPolynomial.C ((c 0 : ↥B₀) * i_B + (c 1 : ↥B₀) + (c 3 : ↥B₀) * w₂_B + (c 4 : ↥B₀) * w₃_B) +
        MvPolynomial.C (c 2 : ↥B₀) * MvPolynomial.X 0
    have hP_eval : MvPolynomial.aeval gen P = 0 := by
      dsimp only [P]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      exact hdiv
    have hP_zero : P = 0 := (algebraicIndependent_iff.mp hgen) P hP_eval
    have hev : ∀ x₀ : ℚ,
        ((c 0 : ℂ) * Complex.I + (c 1 : ℂ) + (c 3 : ℂ) * w₂_C + (c 4 : ℂ) * w₃_C) +
          (c 2 : ℂ) * (x₀ : ℂ) = 0 := by
      intro x₀
      have hB := congrArg (MvPolynomial.eval ![(x₀ : ↥B₀), 0]) hP_zero
      simpa [P] using congrArg (Subtype.val : ↥B₀ → ℂ) hB
    have h0 := hev 0
    simp only [Rat.cast_zero, mul_zero, add_zero] at h0
    have hc2 : c 2 = 0 := by
      have h1 := hev 1
      simp only [Rat.cast_one, mul_one] at h1
      exact_mod_cast (show (c 2 : ℂ) = 0 by linear_combination h1 - h0)
    have him := congrArg Complex.im h0
    simp only [w₂_C, w₃_C, Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_one, mul_zero, add_zero, Complex.zero_im] at him
    have hc0 : c 0 = 0 := by
      have hc0R : (c 0 : ℝ) = 0 := by linarith [him]
      exact_mod_cast hc0R
    have h134 : (c 1 : ℝ) + (c 3 : ℝ) * Real.sqrt 2 + (c 4 : ℝ) * Real.sqrt 3 = 0 := by
      rw [hc0, Rat.cast_zero, zero_mul, zero_add] at h0
      dsimp only [w₂_C, w₃_C] at h0
      exact_mod_cast h0
    have hli_r := Fintype.linearIndependent_iff.mp linIndep_one_sqrt2_sqrt3 ![c 1, c 3, c 4] (by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using h134)
    intro i; fin_cases i
    · exact hc0
    · exact hli_r 0
    · exact hc2
    · exact hli_r 1
    · exact hli_r 2
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hB₀_le_Ω : B₀ ≤ Ω_sub := by
    intro z hz; rw [mem_algCl_iff] at hz ⊢
    let ιB := (IntermediateField.inclusion
      (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ IntermediateField.adjoin ℚ (Set.range gen))).toRingHom
    rcases hz with ⟨p, hp_ne, hp_eval⟩
    refine ⟨p.map ιB, Polynomial.map_ne_zero hp_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp_eval
  have hI_Ω : Complex.I ∈ Ω_sub := hB₀_le_Ω I_mem_algCl_bot
  have hπ_Ω : π_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
  have hw₄_Ω : w₄_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
  have hw₂_Ω : w₂_C ∈ Ω_sub := hB₀_le_Ω hw₂_B₀
  have hw₃_Ω : w₃_C ∈ Ω_sub := hB₀_le_Ω hw₃_B₀
  have hlam5_Ω : ∀ j : Fin 5, lam5_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.mul_mem hI_Ω hπ_Ω
    · exact hπ_Ω
    · exact pow_mem hπ_Ω 2
    · exact Ω_sub.mul_mem hw₂_Ω hπ_Ω
    · exact Ω_sub.mul_mem hw₃_Ω hπ_Ω
  let ev_C : Fin 5 → ℂ := ![-1, π_C, w₂_C, w₃_C, w₄_C]
  have hev_Ω : ∀ j : Fin 5, ev_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.neg_mem Ω_sub.one_mem
    · exact hπ_Ω
    · exact hw₂_Ω
    · exact hw₃_Ω
    · exact hw₄_Ω
  have hev_ne : ∀ j : Fin 5, ev_C j ≠ 0 := by
    intro j; fin_cases j
    · norm_num [ev_C]
    · exact hπ_ne
    · exact hw₂_ne
    · exact hw₃_ne
    · exact hw₄_ne
  obtain ⟨K, i1, i2, i3, i4, E, ι, i_K, lam5_K, ev_K, h0, hadd, hsurj, hι_inj,
    hi_sq, hι_i, hι_lam, hι_ev, hlam5K_li, hE_lam⟩ :=
    exists_ela_model_from_seed Ω_sub hΩ_count hΩ_algCl hI_Ω lam5_C ev_C
      hlam5_li hlam5_Ω hev_Ω hev_ne rfl
  let π_K : K := ev_K 1
  let ℓ : K := π_K
  let w₂ : K := ev_K 2
  let w₃ : K := ev_K 3
  let w₄ : K := ev_K 4
  have hlam0 : lam5_K 0 = i_K * π_K :=
    hι_inj (by simp [map_mul, π_K, hι_lam 0, hι_i, hι_ev 1, lam5_C, ev_C])
  have hlam1 : lam5_K 1 = ℓ :=
    hι_inj (by simp [ℓ, π_K, hι_lam 1, hι_ev 1, lam5_C, ev_C])
  have hlam2 : lam5_K 2 = π_K * ℓ :=
    hι_inj (by simp [map_mul, ℓ, π_K, hι_lam 2, hι_ev 1, lam5_C, ev_C, sq])
  have hlam3 : lam5_K 3 = w₂ * ℓ :=
    hι_inj (by simp [map_mul, w₂, ℓ, π_K, hι_lam 3, hι_ev 1, hι_ev 2, lam5_C, ev_C])
  have hlam4 : lam5_K 4 = w₃ * ℓ :=
    hι_inj (by simp [map_mul, w₃, ℓ, π_K, hι_lam 4, hι_ev 1, hι_ev 3, lam5_C, ev_C])
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    rw [← hlam0, hE_lam 0]; exact hι_inj (by simp [hι_ev 0, ev_C])
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by rw [← hlam1, hE_lam 1]
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ := by rw [← hlam2, hE_lam 2]
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ := by rw [← hlam3, hE_lam 3]
  have hE4 : ((E (w₃ * ℓ) : Kˣ) : K) = w₄ := by rw [← hlam4, hE_lam 4]
  have hw₂_sq : w₂ ^ (2 : ℕ) = 2 := hι_inj (by
    simp only [map_pow, map_ofNat, w₂, hι_ev 2, ev_C, Matrix.cons_val, w₂_C]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hw₃_sq : w₃ ^ (2 : ℕ) = 3 := hι_inj (by
    simp only [map_pow, map_ofNat, w₃, hι_ev 3, ev_C, Matrix.cons_val, w₃_C]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hind_πw₄ : AlgebraicIndependent ℚ ![π_K, w₄] := by
    have hcomp : (ι ∘ ![π_K, w₄]) = gen := by
      ext r; fin_cases r <;> simp [π_K, w₄, hι_ev 1, hι_ev 4, ev_C, π_C, w₄_C]
    exact AlgebraicIndependent.of_comp ι (hcomp ▸ hgenQ)
  have hπ_tr : Transcendental ℚ π_K := hind_πw₄.transcendental 0
  have hlam5K_eq : lam5_K = ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ] := by
    ext j; fin_cases j
    · exact hlam0
    · exact hlam1
    · exact hlam2
    · exact hlam3
    · exact hlam4
  let lam4_K : Fin 4 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]
  have hlam4K_comp : lam4_K = lam5_K ∘ Fin.castSucc := by
    ext j; fin_cases j <;> simp [lam4_K, hlam5K_eq]
  have hlam4K_li : LinearIndependent ℚ lam4_K := by
    rw [hlam4K_comp]; exact hlam5K_li.comp Fin.castSucc (Fin.castSucc_injective 4)
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range lam4_K)
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ])
  have hV4_span : Submodule.span ℚ (Set.range lam5_K) = V₄ := by rw [hlam5K_eq]
  have hrank3 : Module.finrank ℚ V₃ = 4 := by
    rw [finrank_span_eq_card hlam4K_li, Fintype.card_fin]
  have hrank4 : Module.finrank ℚ V₄ = 5 := by
    rw [← hV4_span, finrank_span_eq_card hlam5K_li, Fintype.card_fin]
  have hi_alg : IsAlgebraic ℚ i_K := isAlgebraic_i_of_sq_eq_neg_one hi_sq
  have hw₂_alg : IsAlgebraic ℚ w₂ :=
    IsAlgebraic.of_pow (n := 2) two_pos
      (by rw [hw₂_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) (2 : ℚ))
  have hw₃_alg : IsAlgebraic ℚ w₃ :=
    IsAlgebraic.of_pow (n := 2) two_pos
      (by rw [hw₃_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) (3 : ℚ))
  let g1 : Fin 1 → K := ![π_K]
  let G1 := IntermediateField.adjoin ℚ (Set.range g1)
  have htrV3_le1 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₃ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃ : Set K))) ≤
      ((1 : ℕ) : Cardinal) := by
    have hmem1 : ∀ z ∈ G1, IsAlgebraic ↥G1 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G1) (A := K) ⟨z, hz⟩
    have hπ1 : π_K ∈ G1 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have halg4 : ∀ x ∈ Set.range lam4_K ∪ Set.range (fun i => ((E (lam4_K i) : Kˣ) : K)),
        IsAlgebraic ↥G1 x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · exact (hi_alg.tower_top ↥G1).mul (hmem1 _ hπ1)
        · exact hmem1 _ hπ1
        · exact hmem1 _ (G1.mul_mem hπ1 hπ1)
        · exact (hw₂_alg.tower_top ↥G1).mul (hmem1 _ hπ1)
      · fin_cases j
        · change IsAlgebraic ↥G1 ((E (i_K * π_K) : Kˣ) : K); rw [hE0]; exact hmem1 _ (G1.neg_mem G1.one_mem)
        · change IsAlgebraic ↥G1 ((E ℓ : Kˣ) : K); rw [hE1]; exact hmem1 _ hπ1
        · change IsAlgebraic ↥G1 ((E (π_K * ℓ) : Kˣ) : K); rw [hE2]; exact hw₂_alg.tower_top ↥G1
        · change IsAlgebraic ↥G1 ((E (w₂ * ℓ) : Kˣ) : K); rw [hE3]; exact hw₃_alg.tower_top ↥G1
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam4_K g1 halg4
    have hV3_def : Submodule.span ℚ (Set.range lam4_K) = V₃ := rfl
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam4_K, hV3_def,
      ← trdeg_subspace_image_eq_algCl E V₃] at h1
    exact h1
  let g2 : Fin 2 → K := ![π_K, w₄]
  let G2 := IntermediateField.adjoin ℚ (Set.range g2)
  have htrV4_le2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) ≤
      ((2 : ℕ) : Cardinal) := by
    have hmem2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
    have hπ2 : π_K ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hw₄2 : w₄ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have halg5 : ∀ x ∈ Set.range lam5_K ∪ Set.range (fun i => ((E (lam5_K i) : Kˣ) : K)),
        IsAlgebraic ↥G2 x := by
      rw [hlam5K_eq]
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · exact (hi_alg.tower_top ↥G2).mul (hmem2 _ hπ2)
        · exact hmem2 _ hπ2
        · exact hmem2 _ (G2.mul_mem hπ2 hπ2)
        · exact (hw₂_alg.tower_top ↥G2).mul (hmem2 _ hπ2)
        · exact (hw₃_alg.tower_top ↥G2).mul (hmem2 _ hπ2)
      · fin_cases j
        · change IsAlgebraic ↥G2 ((E (i_K * π_K) : Kˣ) : K)
          rw [hE0]; exact hmem2 _ (G2.neg_mem G2.one_mem)
        · change IsAlgebraic ↥G2 ((E ℓ : Kˣ) : K)
          rw [hE1]; exact hmem2 _ hπ2
        · change IsAlgebraic ↥G2 ((E (π_K * ℓ) : Kˣ) : K)
          rw [hE2]; exact hw₂_alg.tower_top ↥G2
        · change IsAlgebraic ↥G2 ((E (w₂ * ℓ) : Kˣ) : K)
          rw [hE3]; exact hw₃_alg.tower_top ↥G2
        · change IsAlgebraic ↥G2 ((E (w₃ * ℓ) : Kˣ) : K)
          rw [hE4]; exact hmem2 _ hw₄2
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam5_K g2 halg5
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam5_K, hV4_span,
      ← trdeg_subspace_image_eq_algCl E V₄] at h1
    exact h1
  have htrV4_ge2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) := by
    have hsub : Set.range g2 ⊆
        (V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K) := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Or.inl (Submodule.subset_span ⟨1, rfl⟩)
      · exact Or.inr ⟨w₃ * ℓ, Submodule.subset_span ⟨4, rfl⟩, hE4⟩
    exact (card_le_trdeg_adjoin_range_of_algIndep hind_πw₄).trans (trdeg_adjoin_mono ℚ hsub)
  have htrV4_eq2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) =
      ((2 : ℕ) : Cardinal) := le_antisymm htrV4_le2 htrV4_ge2
  have hpure : ExpFieldPureRelativePredimStep K E V₃ V₄ := by
    unfold ExpFieldPureRelativePredimStep
    rw [hrank4, hrank3, htrV4_eq2]
    calc ((5 : ℕ) : Cardinal) + Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ((V₃ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃ : Set K)))
        ≤ ((5 : ℕ) : Cardinal) + ((1 : ℕ) : Cardinal) := add_le_add_right htrV3_le1 _
      _ = ((4 : ℕ) : Cardinal) + ((2 : ℕ) : Cardinal) := by norm_num
  have hHmin : ExpFieldPureStepAndConditionalTowerTrdeg2 K E V₃ V₄ π_K w₂ w₃ w₄ := by
    refine ⟨hpure, fun _ => ?_⟩
    rw [tower_trdeg_ge_two_iff_algIndep_disjunction hπ_tr]
    exact Or.inr (Or.inr hind_πw₄)
  let F_pi := IntermediateField.adjoin ℚ ({π_K} : Set K)
  have hnot_ind2 : ¬ AlgebraicIndependent ℚ ![π_K, w₂] := fun h2 =>
    ((algIndep_pair_iff_not_isAlgebraic_over_first hπ_tr).mp h2) (hw₂_alg.tower_top ↥F_pi)
  have hnot_ind3 : ¬ AlgebraicIndependent ℚ ![π_K, w₃] := fun h3 =>
    ((algIndep_pair_iff_not_isAlgebraic_over_first hπ_tr).mp h3) (hw₃_alg.tower_top ↥F_pi)
  let z₃ : Fin 3 → K := ![i_K * π_K, ℓ, w₃ * ℓ]
  have hz3_li : LinearIndependent ℚ z₃ := by
    let idx3 : Fin 3 → Fin 5 := ![0, 1, 4]
    have hidx3 : Function.Injective idx3 := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | simp [idx3] at hij
    have hcomp : lam5_K ∘ idx3 = z₃ := by ext i; fin_cases i <;> simp [idx3, z₃, hlam5K_eq]
    rw [← hcomp]
    exact hlam5K_li.comp idx3 hidx3
  have hnot_S3 : ¬ ExpFieldSchanuelAt E z₃ := by
    intro hS3
    have h3_le := hS3 hz3_li
    have hsub : Set.range z₃ ∪ Set.range (fun i => ((E (z₃ i) : Kˣ) : K)) ⊆
        (V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K) := by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact Or.inl (Submodule.subset_span ⟨0, rfl⟩)
        · exact Or.inl (Submodule.subset_span ⟨1, rfl⟩)
        · exact Or.inl (Submodule.subset_span ⟨4, rfl⟩)
      · fin_cases i
        · exact Or.inr ⟨z₃ 0, Submodule.subset_span ⟨0, rfl⟩, rfl⟩
        · exact Or.inr ⟨z₃ 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩
        · exact Or.inr ⟨z₃ 2, Submodule.subset_span ⟨4, rfl⟩, rfl⟩
    have h32 : ((3 : ℕ) : Cardinal) ≤ ((2 : ℕ) : Cardinal) :=
      h3_le.trans ((trdeg_adjoin_mono ℚ hsub).trans htrV4_le2)
    have : (3 : ℕ) ≤ 2 := by exact_mod_cast h32
    omega
  have hnot_join : ¬ ExpFieldPureStepAndThreeTupleOrAlgIndep23 K E i_K π_K ℓ V₃ V₄ w₂ w₃ := by
    rintro ⟨_, h2 | h3 | hS3⟩
    · exact hnot_ind2 h2
    · exact hnot_ind3 h3
    · exact hnot_S3 hS3
  have hnot_rel : ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ := by
    rintro ⟨hdef1, _⟩
    rw [hrank4, htrV4_eq2] at hdef1
    have hnat : (5 : ℕ) ≤ 2 + 1 := by exact_mod_cast hdef1
    omega
  have hnot_int4 : ¬ ∃ N : ℤ, w₄ = (N : K) := by
    rintro ⟨N, hNw4⟩
    exact (hind_πw₄.transcendental 1)
      (by rw [show ![π_K, w₄] 1 = (N : K) from hNw4]
          simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hsurj,
    hi_sq, hπ_tr, hE0, hE1, hE2, hE3, hE4, rfl, hw₂_sq, hw₃_sq, rfl, rfl, hrank3, hrank4,
    hHmin, hnot_join, fun h => h.2.elim hnot_ind2 hnot_ind3, fun h => hnot_S3 h.2,
    hnot_rel, hnot_int4⟩

/-- **Exact Two-Way Incomparability in Exponential Fields (`4 ≤ finrank V₄`):**
`ExpFieldPureStepAndThreeTuple` and `ExpFieldPureStepAndAlgIndep23` are strictly incomparable across
countable algebraically closed exponential fields `(K, E)` with `E(i_K * π_K) = -1`,
`Transcendental ℚ π_K`, `4 ≤ finrank ℚ V₄`, and `w₄ ∉ ℤ`. -/
theorem incomparability_threeTuple_vs_algIndep23_in_expFields :
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ w₄ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = w₄ ∧
      4 ≤ Module.finrank ℚ V₄ ∧
      ExpFieldPureStepAndAlgIndep23 K E V₃ V₄ π_K w₂ w₃ ∧
      ¬ ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃ ∧
      (¬ ∃ N : ℤ, w₄ = (N : K))) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ w₄ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = w₄ ∧
      4 ≤ Module.finrank ℚ V₄ ∧
      ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃ ∧
      ¬ ExpFieldPureStepAndAlgIndep23 K E V₃ V₄ π_K w₂ w₃ ∧
      (¬ ∃ N : ℤ, w₄ = (N : K))) := by
  constructor
  · obtain ⟨K, i1, i2, i3, _, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, _,
      hi_sq, hπ, hE0, hE1, hE2, hE3, hE4, _, _, _, _, _, hrank4, _, _, halg23, _, hnot3, _, hnotN⟩ :=
      pureStep_and_algIndep23_not_implies_threeTuple_model
    exact ⟨K, i1, i2, i3, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hi_sq, hπ,
      hE0, hE1, hE2, hE3, hE4, by omega, halg23, hnot3, hnotN⟩
  · obtain ⟨K, i1, i2, i3, _, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, _,
      hi_sq, hπ, hE0, hE1, hE2, hE3, hE4, _, _, _, _, _, hrank4, _, _, hpure3, _, _, hnot23, hnotN⟩ :=
      relative_schanuel_and_threeTuple_not_implies_algIndep23_model
    exact ⟨K, i1, i2, i3, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hi_sq, hπ,
      hE0, hE1, hE2, hE3, hE4, by omega, hpure3, hnot23, hnotN⟩

/-! ## Section 4: Candid Lock-1 (`T4.2`) Honesty Check — Necessity of Both Conjuncts -/

/-- **Goal 3A (`T4.2` Lock-1 Barrier Audit: Necessity of the `n = 5` Relative-Predimension Step):**
For EVERY integer `N ≥ 2`, the height-4 Lock-1 barrier model (`tower_barrier_core 2 N`) satisfies
`^4 π_K = N`, `finrank V₃ = 4`, `finrank V₄ = 5`, AND simultaneously satisfies EVERY second-conjunct
condition in our lattice:
- `AlgebraicIndependent ℚ ![π_K, w₂]`,
- `AlgebraicIndependent ℚ ![π_K, w₃]`,
- `((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ℚ(π_K, w₂, w₃, N)` (in fact `trdeg = 3`),
- `ExpFieldSchanuelAt E ![i_K * π_K, ℓ, w₃ * ℓ]` and full `ExpFieldSchanuelLe K E 4`,
- `SatisfiesSchanuelDefectSubspace K E 1`,
while ONLY `ExpFieldPureRelativePredimStep K E V₃ V₄` (`δ(V₄ / V₃) ≥ 0`) FAILS (`5 + 4 ≰ 4 + 4`).
Thus NO node in the lattice crosses Lock 1 (`T4.2`) without the `n = 5` relative-predimension step. -/
theorem lock1_t42_kills_lattice_without_pureRelativeStep (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      Module.finrank ℚ V₃ = 4 ∧ Module.finrank ℚ V₄ = 5 ∧
      AlgebraicIndependent ℚ ![π_K, w₂] ∧
      AlgebraicIndependent ℚ ![π_K, w₃] ∧
      ((2 : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({π_K, w₂, w₃, (N : K)} : Set K)) ∧
      ExpFieldSchanuelAt E ![i_K * π_K, ℓ, w₃ * ℓ] ∧
      ExpFieldSchanuelLe K E 4 ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧
      ¬ ExpFieldPureRelativePredimStep K E V₃ V₄ := by
  obtain ⟨K, i1, i2, i3, i4, E, i_K, g, D₀, h0, hadd, hsurj, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core 2 N (by omega)
  let ℓ : K := g 0
  let π_K : K := g 1
  let w₂ : K := g 2
  let w₃ : K := g 3
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    simpa [towerY, towerEv, towerXn, π_K] using hEv 0
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 1
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K, w₂] using hEv 2
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ := by
    simpa [towerY, towerEv, towerXn, ℓ, w₂, w₃] using hEv 3
  have hE4 : ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) := by
    simpa [towerY, towerEv, towerXn, ℓ, w₃] using hEv 4
  have hπ_tr : Transcendental ℚ π_K := hg_ind.transcendental 1
  have hind_πw₂ : AlgebraicIndependent ℚ ![π_K, w₂] := by
    let idx2 : Fin 2 → Fin 4 := ![1, 2]
    have hidx2 : Function.Injective idx2 := by
      intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | simp [idx2] at hab
    convert hg_ind.comp idx2 hidx2 using 1
    ext a; fin_cases a <;> rfl
  have hind_πw₃ : AlgebraicIndependent ℚ ![π_K, w₃] := by
    let idx3 : Fin 2 → Fin 4 := ![1, 3]
    have hidx3 : Function.Injective idx3 := by
      intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | simp [idx3] at hab
    convert hg_ind.comp idx3 hidx3 using 1
    ext a; fin_cases a <;> rfl
  have h2_le_tower : ((2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({π_K, w₂, w₃, (N : K)} : Set K)) := by
    rw [tower_trdeg_ge_two_iff_algIndep_disjunction hπ_tr]
    exact Or.inl hind_πw₂
  have hy_eq : towerY i_K g = ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ] := by
    ext j; fin_cases j <;> simp [towerY, towerXn, ℓ, π_K, w₂, w₃]
  let lam4 : Fin 4 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]
  have hlam4_comp : lam4 = towerY i_K g ∘ Fin.castSucc := by
    ext j; fin_cases j <;> simp [lam4, hy_eq]
  have hlam4_li : LinearIndependent ℚ lam4 := by
    rw [hlam4_comp]; exact hy_ind.comp Fin.castSucc (Fin.castSucc_injective 4)
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range lam4)
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ])
  have hV4_eq_D : V₄ = D₀ := by rw [hD, hy_eq]
  have hrankD : Module.finrank ℚ D₀ = 5 := by
    rw [hD, finrank_span_eq_card hy_ind, Fintype.card_fin]
  have hrank3 : Module.finrank ℚ V₃ = 4 := by
    rw [finrank_span_eq_card hlam4_li, Fintype.card_fin]
  have hrank4 : Module.finrank ℚ V₄ = 5 := by rw [hV4_eq_D, hrankD]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℚ V₃ := Module.finite_of_finrank_pos (by omega)
  have hD_ne : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨towerY i_K g 0, hD ▸ Submodule.subset_span ⟨0, rfl⟩, hy_ind.ne_zero 0⟩
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD_ne hpred
  have hSle4 : ExpFieldSchanuelLe K E 4 := by
    intro n hn lam hli
    let V : Submodule ℚ K := Submodule.span ℚ (Set.range lam)
    have hV_fd : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range lam)
    have hrankV : Module.finrank ℚ V = n := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hnot_D_le_V : ¬ D₀ ≤ V := by
      intro hle
      have := Submodule.finrank_mono hle
      omega
    have hge := hpred V hV_fd hnot_D_le_V
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar at hge
    rw [← Module.finrank_eq_rank ℚ V, hrankV,
      trdeg_expGraphSet_span_eq E h0 hadd lam, trdeg_adjoin_algCl_eq] at hge
    exact hge
  have hS3_at : ExpFieldSchanuelAt E ![i_K * π_K, ℓ, w₃ * ℓ] :=
    hSle4 3 (by decide) ![i_K * π_K, ℓ, w₃ * ℓ]
  have hnot_D_le_V3 : ¬ D₀ ≤ V₃ := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  have htrV3_ge4 : ((4 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((V₃ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃ : Set K))) := by
    have hge := hpred V₃ inferInstance hnot_D_le_V3
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar at hge
    rwa [← Module.finrank_eq_rank ℚ V₃, hrank3, ← trdeg_subspace_image_eq_algCl E V₃] at hge
  have htrV4_le4 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) ≤
      ((4 : ℕ) : Cardinal) := by
    let G4 := IntermediateField.adjoin ℚ (Set.range g)
    have hmem4 : ∀ z ∈ G4, IsAlgebraic ↥G4 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G4) (A := K) ⟨z, hz⟩
    have hialg4 : IsAlgebraic ↥G4 i_K := (isAlgebraic_i_of_sq_eq_neg_one hi).tower_top ↥G4
    have halg_y : ∀ x ∈ Set.range (towerY i_K g) ∪
        Set.range (fun i => ((E (towerY i_K g i) : Kˣ) : K)), IsAlgebraic ↥G4 x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · simpa [towerY, towerXn] using
            hialg4.mul (hmem4 _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩))
        · simpa [towerY, towerXn] using
            hmem4 _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
        · simpa [towerY, towerXn] using hmem4 _ (G4.mul_mem
            (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
            (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩))
        · simpa [towerY, towerXn] using hmem4 _ (G4.mul_mem
            (IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩)
            (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩))
        · simpa [towerY, towerXn] using hmem4 _ (G4.mul_mem
            (IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩)
            (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩))
      · fin_cases j
        · change IsAlgebraic ↥G4 ((E (towerY i_K g 0) : Kˣ) : K)
          rw [hEv 0]; simpa [towerEv] using hmem4 _ (G4.neg_mem G4.one_mem)
        · change IsAlgebraic ↥G4 ((E (towerY i_K g 1) : Kˣ) : K)
          rw [hEv 1]; simpa [towerEv, towerXn] using
            hmem4 _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
        · change IsAlgebraic ↥G4 ((E (towerY i_K g 2) : Kˣ) : K)
          rw [hEv 2]; simpa [towerEv, towerXn] using
            hmem4 _ (IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩)
        · change IsAlgebraic ↥G4 ((E (towerY i_K g 3) : Kˣ) : K)
          rw [hEv 3]; simpa [towerEv, towerXn] using
            hmem4 _ (IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩)
        · change IsAlgebraic ↥G4 ((E (towerY i_K g 4) : Kˣ) : K)
          rw [hEv 4]; simpa [towerEv] using hmem4 _ (G4.intCast_mem N)
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E (towerY i_K g) g halg_y
    rw [← trdeg_expGraphSet_span_eq E h0 hadd (towerY i_K g), ← hD, ← hV4_eq_D,
      ← trdeg_subspace_image_eq_algCl E V₄] at h1
    exact h1
  have hnot_pure : ¬ ExpFieldPureRelativePredimStep K E V₃ V₄ := by
    intro hpure
    unfold ExpFieldPureRelativePredimStep at hpure
    rw [hrank4, hrank3] at hpure
    have h98 : ((5 : ℕ) : Cardinal) + ((4 : ℕ) : Cardinal) ≤
        ((4 : ℕ) : Cardinal) + ((4 : ℕ) : Cardinal) :=
      (add_le_add_right htrV3_ge4 _).trans (hpure.trans (add_le_add_right htrV4_le4 _))
    have : (9 : ℕ) ≤ 8 := by exact_mod_cast h98
    omega
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, V₃, V₄, h0, hadd, hsurj,
    hi, hπ_tr, hE0, hE1, hE2, hE3, hE4, rfl, rfl, hrank3, hrank4,
    hind_πw₂, hind_πw₃, h2_le_tower, hS3_at, hSle4, hS1, hnot_pure⟩

/-- **Goal 3B (Degenerate Lock-1 Audit: Necessity of the `2 ≤ trdeg` Guard Alongside
`PureRelativePredimStep4`):**
For EVERY integer `N ≥ 2`, there exists a countable algebraically closed characteristic-zero
exponential field `(K, E)` with surjective `E`, `i_K ^ 2 = -1`, `E(i_K * π_K) = -1`,
`Transcendental ℚ π_K`, `w₃ = π_K + w₂`, `4 ≤ finrank ℚ V₄` (`finrank V₃ = finrank V₄ = 4`), and
**`^4 π_K = N`**, in which `ExpFieldPureRelativePredimStep K E V₃ V₄` HOLDS (`V₄ = V₃`), while
`¬ ∃ q : ℚ, (q : K) = w₃` and `trdeg ℚ(π_K, w₂, w₃, N) = 1 < 2` (so
`ExpFieldPureStepAndConditionalTowerTrdeg2` FAILS). -/
theorem lock1_degenerate_kills_pureRelativeStep_alone (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      Module.finrank ℚ V₃ = 4 ∧ Module.finrank ℚ V₄ = 4 ∧
      ExpFieldPureRelativePredimStep K E V₃ V₄ ∧
      (¬ ∃ q : ℚ, (q : K) = w₃) ∧
      ¬ ExpFieldPureStepAndConditionalTowerTrdeg2 K E V₃ V₄ π_K w₂ w₃ (N : K) := by
  classical
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot 2
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  have hgenQ : AlgebraicIndependent ℚ gen :=
    hgen.restrictScalars (algebraMap ℚ ↥B₀).injective
  let ℓ_C : ℂ := gen 0
  let w₂_C : ℂ := gen 1
  have hℓ_ne : ℓ_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 0 (by rw [show gen 0 = 0 from h0]; exact isAlgebraic_zero)
  have hw₂_ne : w₂_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 1 (by rw [show gen 1 = 0 from h0]; exact isAlgebraic_zero)
  have hN_ne : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  let π_C : ℂ := (N : ℂ) / w₂_C - w₂_C
  let w₃_C : ℂ := (N : ℂ) / w₂_C
  have hw₃_ne : w₃_C ≠ 0 := div_ne_zero hN_ne hw₂_ne
  have hπ_ne : π_C ≠ 0 := by
    intro h0
    have hw2_sq : gen 1 ^ (2 : ℕ) = (N : ℂ) := by
      have h1 : (N : ℂ) / w₂_C = w₂_C := sub_eq_zero.mp h0
      have h2 := congrArg (fun z => z * w₂_C) h1
      rw [div_mul_cancel₀ _ hw₂_ne, ← sq] at h2
      exact h2.symm
    refine hgenQ.transcendental 1 ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C 0 * Polynomial.X -
      Polynomial.C (N : ℚ), quad_poly_ne_zero 0 (N : ℚ), ?_⟩
    simp [hw2_sq]
  let lam_C : Fin 4 → ℂ := ![Complex.I * π_C, ℓ_C, π_C * ℓ_C, w₂_C * ℓ_C]
  have hlam_li : LinearIndependent ℚ lam_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℂ) * (Complex.I * π_C) + (c 1 : ℂ) * ℓ_C +
        (c 2 : ℂ) * (π_C * ℓ_C) + (c 3 : ℂ) * (w₂_C * ℓ_C) = 0 := by
      simpa [lam_C, Fin.sum_univ_four, Rat.smul_def, add_assoc] using hc
    have hmul_w₂ : (c 0 : ℂ) * Complex.I * ((N : ℂ) - w₂_C ^ (2 : ℕ)) +
        ((c 1 : ℂ) * w₂_C + (c 2 : ℂ) * ((N : ℂ) - w₂_C ^ (2 : ℕ)) +
          (c 3 : ℂ) * w₂_C ^ (2 : ℕ)) * ℓ_C = 0 := by
      have hm := congrArg (fun z : ℂ => z * w₂_C) hsum
      dsimp only [π_C] at hm; field_simp [hw₂_ne] at hm; linear_combination hm
    let i_B : ↥B₀ := ⟨Complex.I, I_mem_algCl_bot⟩
    let P : MvPolynomial (Fin 2) ↥B₀ :=
      MvPolynomial.C ((c 0 : ↥B₀) * i_B) * (MvPolynomial.C (N : ↥B₀) - MvPolynomial.X 1 ^ (2 : ℕ)) +
      (MvPolynomial.C (c 1 : ↥B₀) * MvPolynomial.X 1 +
        MvPolynomial.C (c 2 : ↥B₀) * (MvPolynomial.C (N : ↥B₀) - MvPolynomial.X 1 ^ (2 : ℕ)) +
        MvPolynomial.C (c 3 : ↥B₀) * MvPolynomial.X 1 ^ (2 : ℕ)) * MvPolynomial.X 0
    have hP_eval : MvPolynomial.aeval gen P = 0 := by
      dsimp only [P]
      simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      exact hmul_w₂
    have hP_zero : P = 0 := (algebraicIndependent_iff.mp hgen) P hP_eval
    have hevalC : ∀ x₀ x₁ : ℚ,
        (c 0 : ℂ) * Complex.I * ((N : ℂ) - (x₁ : ℂ) ^ (2 : ℕ)) +
        ((c 1 : ℂ) * (x₁ : ℂ) + (c 2 : ℂ) * ((N : ℂ) - (x₁ : ℂ) ^ (2 : ℕ)) +
          (c 3 : ℂ) * (x₁ : ℂ) ^ (2 : ℕ)) * (x₀ : ℂ) = 0 := by
      intro x₀ x₁
      have hevB := congrArg (MvPolynomial.eval ![(x₀ : ↥B₀), (x₁ : ↥B₀)]) hP_zero
      simpa [P] using congrArg (Subtype.val : ↥B₀ → ℂ) hevB
    have hc0 : c 0 = 0 := by
      have h00 := hevalC 0 0
      simp only [Rat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        mul_zero, add_zero] at h00
      have hI_N : Complex.I * (N : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hN_ne
      have hc0C : (c 0 : ℂ) = 0 :=
        (mul_eq_zero.mp (show (c 0 : ℂ) * (Complex.I * (N : ℂ)) = 0 by linear_combination h00)).resolve_right hI_N
      exact_mod_cast hc0C
    have hc2 : c 2 = 0 := by
      have h10 := hevalC 1 0
      simp only [hc0, Rat.cast_zero, Rat.cast_one, zero_mul, zero_add, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one] at h10
      have hc2C : (c 2 : ℂ) = 0 :=
        (mul_eq_zero.mp (show (c 2 : ℂ) * (N : ℂ) = 0 by linear_combination h10)).resolve_right hN_ne
      exact_mod_cast hc2C
    have h11 : c 1 + c 3 = 0 := by
      have h := hevalC 1 1
      simp only [hc0, hc2, Rat.cast_zero, Rat.cast_one, zero_mul, zero_add, add_zero, one_pow,
        mul_one] at h
      have hC : ((c 1 + c 3 : ℚ) : ℂ) = 0 := by push_cast; linear_combination h
      exact_mod_cast hC
    have h1m1 : -c 1 + c 3 = 0 := by
      have h := hevalC 1 (-1)
      simp only [hc0, hc2, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, zero_mul, zero_add,
        add_zero, even_two, Even.neg_pow, one_pow, mul_one, mul_neg] at h
      have hC : ((-c 1 + c 3 : ℚ) : ℂ) = 0 := by push_cast; linear_combination h
      exact_mod_cast hC
    have hc1 : c 1 = 0 := by linarith [h11, h1m1]
    have hc3 : c 3 = 0 := by linarith [h11, h1m1]
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hI_Ω : Complex.I ∈ Ω_sub := by
    apply hΩ_algCl
    refine ⟨Polynomial.X ^ (2 : ℕ) + 1, ?_, by simp⟩
    intro h0; have := congrArg (fun p : Polynomial ↥Ω_sub => p.eval 0) h0; simp at this
  have hℓ_Ω : ℓ_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
  have hw₂_Ω : w₂_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
  have hw₃_Ω : w₃_C ∈ Ω_sub := Ω_sub.div_mem (Ω_sub.intCast_mem N) hw₂_Ω
  have hπ_Ω : π_C ∈ Ω_sub := Ω_sub.sub_mem hw₃_Ω hw₂_Ω
  have hlam_Ω : ∀ j : Fin 4, lam_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.mul_mem hI_Ω hπ_Ω
    · exact hℓ_Ω
    · exact Ω_sub.mul_mem hπ_Ω hℓ_Ω
    · exact Ω_sub.mul_mem hw₂_Ω hℓ_Ω
  let ev_C : Fin 4 → ℂ := ![-1, π_C, w₂_C, w₃_C]
  have hev_Ω : ∀ j : Fin 4, ev_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.neg_mem Ω_sub.one_mem
    · exact hπ_Ω
    · exact hw₂_Ω
    · exact hw₃_Ω
  have hev_ne : ∀ j : Fin 4, ev_C j ≠ 0 := by
    intro j; fin_cases j
    · norm_num [ev_C]
    · exact hπ_ne
    · exact hw₂_ne
    · exact hw₃_ne
  obtain ⟨K, i1, i2, i3, i4, E, ι, i_K, lam_K, ev_K, h0, hadd, hsurj, hι_inj,
    hi_sq, hι_i, hι_lam, hι_ev, hlamK_li, hE_lam⟩ :=
    exists_ela_model_from_seed Ω_sub hΩ_count hΩ_algCl hI_Ω lam_C ev_C
      hlam_li hlam_Ω hev_Ω hev_ne rfl
  let ℓ : K := lam_K 1
  let π_K : K := ev_K 1
  let w₂ : K := ev_K 2
  let w₃ : K := ev_K 3
  have hlam0 : lam_K 0 = i_K * π_K :=
    hι_inj (by simp [map_mul, π_K, hι_lam 0, hι_i, hι_ev 1, lam_C, ev_C])
  have hlam2 : lam_K 2 = π_K * ℓ :=
    hι_inj (by simp [map_mul, π_K, ℓ, hι_lam 2, hι_lam 1, hι_ev 1, lam_C, ev_C])
  have hlam3 : lam_K 3 = w₂ * ℓ :=
    hι_inj (by simp [map_mul, w₂, ℓ, hι_lam 3, hι_lam 1, hι_ev 2, lam_C, ev_C])
  have hw₃_sum : w₃ = π_K + w₂ := hι_inj (by
    simp only [map_add, w₃, π_K, w₂, hι_ev 3, hι_ev 1, hι_ev 2, ev_C, Matrix.cons_val, π_C, w₃_C]
    exact (sub_add_cancel _ _).symm)
  have hw₂_mul_w₃ : w₂ * w₃ = (N : K) := hι_inj (by
    simp only [map_mul, map_intCast, w₂, w₃, hι_ev 2, hι_ev 3, ev_C, Matrix.cons_val, w₃_C]
    exact mul_div_cancel₀ _ hw₂_ne)
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    rw [← hlam0, hE_lam 0]; exact hι_inj (by simp [hι_ev 0, ev_C])
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := hE_lam 1
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ := by rw [← hlam2, hE_lam 2]
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ := by rw [← hlam3, hE_lam 3]
  have hE4 : ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) := by
    have hlin : w₃ * ℓ = π_K * ℓ + w₂ * ℓ := by rw [hw₃_sum, add_mul]
    rw [hlin, hadd, Units.val_mul, hE2, hE3, hw₂_mul_w₃]
  have hw₂_tr : Transcendental ℚ w₂ := by
    intro ⟨p, hp_ne, hp_eval⟩
    refine hgenQ.transcendental 1 ⟨p, hp_ne, ?_⟩
    have h1 := Polynomial.aeval_algHom_apply ι w₂ p
    rw [hp_eval, map_zero] at h1
    simpa [w₂, hι_ev 2, ev_C, w₂_C] using h1
  let F_pi := IntermediateField.adjoin ℚ ({π_K} : Set K)
  have hw₂_alg_pi : IsAlgebraic ↥F_pi w₂ := by
    let πF : ↥F_pi := ⟨π_K, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton π_K)⟩
    let NF : ↥F_pi := (N : ↥F_pi)
    refine ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C πF * Polynomial.X - Polynomial.C NF,
      quad_poly_ne_zero πF NF, ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change w₂ ^ (2 : ℕ) + π_K * w₂ - (N : K) = 0
    have hprod := hw₂_mul_w₃
    rw [hw₃_sum] at hprod
    linear_combination hprod
  have hπ_tr : Transcendental ℚ π_K := by
    intro ⟨p, hp_ne, hp_eval⟩
    let B_bot : IntermediateField ℚ K := ⊥
    have hπ_bot : IsAlgebraic ↥B_bot π_K := by
      let ιQ : ℚ →+* ↥B_bot := algebraMap ℚ ↥B_bot
      refine ⟨p.map ιQ, Polynomial.map_ne_zero hp_ne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp_eval
    have hF_le0 : Algebra.trdeg ℚ F_pi ≤ Algebra.trdeg ℚ B_bot :=
      trdeg_adjoin_le_of_forall_isAlgebraic B_bot (by rintro u rfl; exact hπ_bot)
    have hbot0 : Algebra.trdeg ℚ B_bot ≤ ((0 : ℕ) : Cardinal) := by
      have hset : (B_bot : IntermediateField ℚ K) = IntermediateField.adjoin ℚ (∅ : Set K) := by
        simp [B_bot]
      rw [hset]
      simpa using trdeg_adjoin_le_card (∅ : Set K)
    have h1_le_F : ((1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F_pi :=
      (card_le_trdeg_adjoin_range_of_algIndep (algIndep_singleton_of_transcendental hw₂_tr)).trans
        (trdeg_adjoin_le_of_forall_isAlgebraic F_pi
          (by rintro _ ⟨j, rfl⟩; fin_cases j; exact hw₂_alg_pi))
    have h10 : (1 : ℕ) ≤ 0 := by exact_mod_cast h1_le_F.trans (hF_le0.trans hbot0)
    omega
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ])
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ])
  have hlamK_eq : lam_K = ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ] := by
    ext j; fin_cases j
    · exact hlam0
    · rfl
    · exact hlam2
    · exact hlam3
  have hV4_eq_V3 : V₄ = V₃ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩; fin_cases j
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
      · change w₃ * ℓ ∈ V₃
        rw [hw₃_sum, add_mul]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨2, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩; fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hV3_span : Submodule.span ℚ (Set.range lam_K) = V₃ := by
    dsimp only [V₃]; rw [hlamK_eq]
  have hrank3 : Module.finrank ℚ V₃ = 4 := by
    rw [← hV3_span, finrank_span_eq_card hlamK_li, Fintype.card_fin]
  have hrank4 : Module.finrank ℚ V₄ = 4 := by rw [hV4_eq_V3, hrank3]
  have hpure : ExpFieldPureRelativePredimStep K E V₃ V₄ := by
    unfold ExpFieldPureRelativePredimStep; rw [hV4_eq_V3]
  have hw₃_not_rat : ¬ ∃ q : ℚ, (q : K) = w₃ := by
    rintro ⟨q, hqw₃⟩
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hw30 : w₃ = 0 := by rw [← hqw₃, hq0, Rat.cast_zero]
      have hN0 : (N : K) = 0 := by rw [← hw₂_mul_w₃, hw30, mul_zero]
      have : N = 0 := Int.cast_eq_zero.mp hN0
      omega
    have hw₂_rat : w₂ = (((N : ℚ) / q : ℚ) : K) := by
      have hqK_ne : (q : K) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
      rw [← hqw₃] at hw₂_mul_w₃
      push_cast; field_simp [hqK_ne]; linear_combination hw₂_mul_w₃
    exact hw₂_tr (by rw [hw₂_rat]; exact isAlgebraic_algebraMap (R := ℚ) (A := K) ((N : ℚ) / q))
  have hnot_Hmin : ¬ ExpFieldPureStepAndConditionalTowerTrdeg2 K E V₃ V₄ π_K w₂ w₃ (N : K) := by
    rintro ⟨_, hcond⟩
    have h2_le := hcond hw₃_not_rat
    rw [tower_trdeg_ge_two_iff_algIndep_disjunction hπ_tr] at h2_le
    have hmemF : ∀ z ∈ F_pi, IsAlgebraic ↥F_pi z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥F_pi) (A := K) ⟨z, hz⟩
    have hπF : π_K ∈ F_pi := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton π_K)
    rcases h2_le with h2 | h3 | h4
    · exact ((algIndep_pair_iff_not_isAlgebraic_over_first hπ_tr).mp h2) hw₂_alg_pi
    · exact ((algIndep_pair_iff_not_isAlgebraic_over_first hπ_tr).mp h3)
        (by rw [hw₃_sum]; exact (hmemF _ hπF).add hw₂_alg_pi)
    · exact ((algIndep_pair_iff_not_isAlgebraic_over_first hπ_tr).mp h4)
        (hmemF _ (F_pi.intCast_mem N))
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, V₃, V₄, h0, hadd, hsurj,
    hi_sq, hπ_tr, hE0, hE1, hE2, hE3, hE4, rfl, rfl, hrank3, hrank4,
    hpure, hw₃_not_rat, hnot_Hmin⟩

end PiTower.Staging.W4A2WeakeningLattice
