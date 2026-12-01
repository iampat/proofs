import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.RealSuperRootBarrier
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.HeightUniformBarrierAndNivenExp

/-!
# Round 8 Wave 2 (`w2_a1_ipi_necessity_and_weakening`): Necessity of `i * π` and Strict Weakening of `PiTowerSubspaceSchanuel4`

Track A (`tet4_pi`), Niche `N6_recombination` / `N1_backward_reduction`.

Establishes two interlocking results in `PiTower.Staging.W2A1IpiNecessity`:

1. **Goal 1 — Exact Necessity of `i * π` in the Round 2 Schanuel Tuple (Section 1):**
   Dropping `i * π` from the Round 2 5-tuple leaves the real 4-tuple
   `realTowerFourTuple b = ![log b, b * log b, ^2 b * log b, ^3 b * log b]`.
   - `realTowerFourTuple_zero_defect_of_tet4_int_and_trdeg4`: for every real `b > 1` and `N : ℤ`
     with `tetration b 4 = N` and `trdeg_ℚ ℚ(log b, b, ^2 b, ^3 b) = 4`, `realTowerFourTuple b` is
     `ℚ`-linearly independent, generates a Schanuel field of transcendence degree `4` (`dim = 4`,
     `trdeg = 4`, zero Zilber defect), and **satisfies** `RealSchanuelAt (realTowerFourTuple b)`.
     At `b = π` (`piRealFourTuple_and_subspace_satisfied_of_tet4_int_and_trdeg4`), BOTH
     `RealSchanuelAt piRealFourTuple` AND `SchanuelSubspaceAt piRealFourSubspace` hold!
   - `realSchanuel4_consistent_with_superRoot4_in_three_four`: under full 4-tuple Real Schanuel
     (`RealSchanuelProp 4`), every integer `N` strictly between `^4 3` and `^4 4` has a unique
     transcendental real fourth super-root `b ∈ (3, 4)` with `tetration b 4 = N` and
     `RealSchanuelAt (realTowerFourTuple b)` holding with zero defect (`4 = 4`).
   - `unconditional_model_four_tuple_without_ipi_zero_defect`: unconditionally (zero conjectures),
     for every `N ≥ 2` there is an algebraically closed exponential field `(K, E)` with
     `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, `^4 π_K = N`, and zero-defect Schanuel on ALL
     `n`-tuples for `n ≤ 4` — in particular `![ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]` has `dim = 4, trdeg = 4`,
     whereas adjoining `i_K * π_K` raises `dim` to `5` while `trdeg` stays `4`.

2. **Goal 2 — Exact Strength of `PiTowerSubspaceSchanuel4` & Strictly Weaker Sufficient Conditions
   `PiTowerRelativeSchanuel4` and `PiTowerTopFourRelation` (Sections 2–4):**
   - `piTowerSubspaceSchanuel4_iff_algIndep_five`: `PiTowerSubspaceSchanuel4` (and hence Round 2)
     is **kernel-equivalent (`↔`)** to full 5-element algebraic independence
     `AlgebraicIndependent ℚ ![log π, π, ^2 π, ^3 π, ^4 π]`, so it forces BOTH `π^π ∉ ℚ` and `^3 π ∉ ℚ̄`.
   - **Predimension-level strict weakening (`PiTowerRelativeSchanuel4`):** combines Defect-1 on
     `piTowerSubspace4` (`finrank V₄ ≤ trdeg V₄ + 1`) with non-negative relative predimension at
     the final step `3 → 4` (`finrank V₄ + trdeg V₃ ≤ finrank V₃ + trdeg V₄`).
     Proves `PiTowerSubspaceSchanuel4 → PiTowerRelativeSchanuel4 → ¬ ∃ N : ℤ, tetration Real.pi 4 = N`.
   - **Pure `(^4 π, ^3 π, log π, π)` relation (`PiTowerTopFourRelation`):**
     `(¬ ∃ q : ℚ, q = ^3 π) → ¬ IsAlgebraic ↥ℚ(π, log π, ^3 π) (^4 π)` (zero mention of `^2 π`).
     Proves `PiTowerSubspaceSchanuel4 → PiTowerTopFourRelation → ¬ ∃ N : ℤ, tetration Real.pi 4 = N`.
   - **Complete Lock 1 model separation (`h = 2, 3, 4`):** proves unconditionally in Lean 4 that
     BOTH `ExpFieldRelativeSchanuelStep` AND `TopFourTowerRelation`:
     * **HOLD** in the `h = 2` Lock-1 exponential field where `π_K^{π_K} = 2 ∈ ℚ` (so neither implies
       `π^π ∉ ℚ`, whereas `ExpFieldSubspaceSchanuelAt` fails there);
     * **HOLD** in the `h = 3` Lock-1 exponential field where `^3 π_K = 2 ∈ ℤ ⊆ ℚ̄` (so neither
       implies `^3 π ∉ ℚ̄`, whereas `ExpFieldSubspaceSchanuelAt` fails there);
     * **FAIL** in the `h = 4` Lock-1 barrier model `T4.2` (`^4 π_K = N` for every `N ≥ 2`).
-/

namespace PiTower.Staging.W2A1IpiNecessity

open scoped Cardinal Polynomial
open PiTower
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.HeightUniformBarrierAndNivenExp

/-! ## Section 1: Exact Necessity of `i * π` in the Round 2 Schanuel Tuple -/

/-- The real 4-tuple `(log b, b * log b, ^2 b * log b, ^3 b * log b)` obtained by omitting `i * π`. -/
noncomputable def realTowerFourTuple (b : ℝ) : Fin 4 → ℝ :=
  ![Real.log b,
    b * Real.log b,
    PiTower.tetration b 2 * Real.log b,
    PiTower.tetration b 3 * Real.log b]

/-- The real 4-element tower generator tuple `(log b, b, ^2 b, ^3 b)`. -/
noncomputable def realTowerFourGenerators (b : ℝ) : Fin 4 → ℝ :=
  ![Real.log b, b, PiTower.tetration b 2, PiTower.tetration b 3]

/-- Concrete specialization of `realTowerFourTuple` to `b = Real.pi` (Round 2 tuple without `i * π`). -/
noncomputable def piRealFourTuple : Fin 4 → ℝ :=
  realTowerFourTuple Real.pi

/-- Complex `ℚ`-subspace spanned by `(log π, π * log π, ^2 π * log π, ^3 π * log π)` without `i * π`. -/
noncomputable def piRealFourSubspace : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range fun i : Fin 4 => ((piRealFourTuple i : ℝ) : ℂ))

/-- Single-subspace Schanuel predimension inequality over `ℚ` for `V ≤ ℂ`:
`finrank ℚ V ≤ trdeg ℚ ℚ(V ∪ exp(V))` (matching Wave 1 `w1_a1_subspace_schanuel.lean`). -/
def SchanuelSubspaceAt (V : Submodule ℚ ℂ) : Prop :=
  (Module.finrank ℚ V : Cardinal) ≤
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ((V : Set ℂ) ∪ Complex.exp '' (V : Set ℂ)))

/-- Equivalence between `trdeg_ℚ ℚ(log b, b, ^2 b, ^3 b) = 4` and algebraic independence of
`realTowerFourGenerators b` over `ℚ`. -/
theorem trdeg_realTowerFourGenerators_eq_four_iff (b : ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (realTowerFourGenerators b))) =
        ((4 : ℕ) : Cardinal) ↔
      AlgebraicIndependent ℚ (realTowerFourGenerators b) := by
  constructor
  · intro htr
    exact PiTower.RealSuperRootBarrier.algIndep_of_card_le_trdeg_adjoin_real
      (realTowerFourGenerators b) htr.symm.le
  · intro hind
    let K := IntermediateField.adjoin ℚ (Set.range (realTowerFourGenerators b))
    let fK : Fin 4 → K := fun i => ⟨realTowerFourGenerators b i,
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have hfK_ind : AlgebraicIndependent ℚ fK := by
      rw [algebraicIndependent_iff] at hind ⊢
      intro P hP
      apply hind P
      have hcomp : K.val.comp (MvPolynomial.aeval fK) =
          MvPolynomial.aeval (realTowerFourGenerators b) :=
        MvPolynomial.algHom_ext fun i => by simp [fK]
      have h1 := congrArg (fun φ => φ P) hcomp
      change K.val (MvPolynomial.aeval fK P) =
        MvPolynomial.aeval (realTowerFourGenerators b) P at h1
      rw [← h1, hP, map_zero]
    have hge : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ K := by
      simpa using hfK_ind.cardinalMk_le_trdeg
    have hle : Algebra.trdeg ℚ K ≤ ((4 : ℕ) : Cardinal) :=
      PiTower.RationalTowers.trdeg_adjoin_range_real_le (realTowerFourGenerators b)
    exact le_antisymm hle hge

/-- Algebraic independence of `(log b, b, ^2 b, ^3 b)` implies `ℚ`-linear independence of
`(1, b, ^2 b, ^3 b)`. -/
private theorem linIndep_one_b_tet2_tet3_of_algIndep {b : ℝ}
    (hind : AlgebraicIndependent ℚ (realTowerFourGenerators b)) :
    LinearIndependent ℚ ![(1 : ℝ), b, PiTower.tetration b 2, PiTower.tetration b 3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) + (g 1 : ℝ) * b + (g 2 : ℝ) * PiTower.tetration b 2 +
      (g 3 : ℝ) * PiTower.tetration b 3 = 0 := by
    simpa [Fin.sum_univ_four, Rat.smul_def, add_assoc] using hg
  let P : MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.C (g 0) +
      MvPolynomial.C (g 1) * MvPolynomial.X 1 +
      MvPolynomial.C (g 2) * MvPolynomial.X 2 +
      MvPolynomial.C (g 3) * MvPolynomial.X 3
  have hP_eval : MvPolynomial.aeval (realTowerFourGenerators b) P = 0 := by
    simp only [P, realTowerFourGenerators, map_add, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change (g 0 : ℝ) + (g 1 : ℝ) * b + (g 2 : ℝ) * PiTower.tetration b 2 +
      (g 3 : ℝ) * PiTower.tetration b 3 = 0
    exact hsum
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hind) P hP_eval
  have hg0 : g 0 = 0 := by
    have hc := congrArg (fun p : MvPolynomial (Fin 4) ℚ => p.coeff 0) hP_zero
    simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
    exact hc
  have hg_idx : ∀ (k : Fin 3), g k.succ = 0 := by
    intro k
    have hc := congrArg (fun p : MvPolynomial (Fin 4) ℚ => p.coeff (Finsupp.single k.succ 1)) hP_zero
    fin_cases k
    · have h0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h; simp at this
      have h21 : Finsupp.single (2 : Fin 4) (1 : ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h; simp at this
      have h31 : Finsupp.single (3 : Fin 4) (1 : ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h; simp at this
      simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h0, h21, h31] at hc
      exact hc
    · have h0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 2 1 := by
        intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h; simp at this
      have h12 : Finsupp.single (1 : Fin 4) (1 : ℕ) ≠ Finsupp.single 2 1 := by
        intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h; simp at this
      have h32 : Finsupp.single (3 : Fin 4) (1 : ℕ) ≠ Finsupp.single 2 1 := by
        intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h; simp at this
      simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h0, h12, h32] at hc
      exact hc
    · have h0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h; simp at this
      have h13 : Finsupp.single (1 : Fin 4) (1 : ℕ) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h; simp at this
      have h23 : Finsupp.single (2 : Fin 4) (1 : ℕ) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h; simp at this
      simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h0, h13, h23] at hc
      exact hc
  intro i
  exact Fin.cases hg0 hg_idx i

/-- **Goal 1A (Exact Real Zero-Defect Theorem Without `i * π`):**
For EVERY real base `b > 1` and integer `N` with `tetration b 4 = N` and
`trdeg_ℚ ℚ(log b, b, ^2 b, ^3 b) = 4`, the real 4-tuple
`realTowerFourTuple b = ![log b, b * log b, ^2 b * log b, ^3 b * log b]` is `ℚ`-linearly independent,
its Schanuel field equals `ℚ(log b, b, ^2 b, ^3 b)` of transcendence degree `4` (`dim = 4, trdeg = 4`,
zero Zilber defect), and `RealSchanuelAt (realTowerFourTuple b)` (`4 ≤ 4`) is **satisfied**. -/
theorem realTowerFourTuple_zero_defect_of_tet4_int_and_trdeg4 {b : ℝ} {N : ℤ}
    (hb1 : 1 < b) (htet4 : PiTower.tetration b 4 = (N : ℝ))
    (htr4 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (realTowerFourGenerators b))) =
      ((4 : ℕ) : Cardinal)) :
    LinearIndependent ℚ (realTowerFourTuple b) ∧
    IntermediateField.adjoin ℚ
        (Set.range (realTowerFourTuple b) ∪ Set.range (Real.exp ∘ realTowerFourTuple b)) =
      IntermediateField.adjoin ℚ (Set.range (realTowerFourGenerators b)) ∧
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (realTowerFourTuple b) ∪ Set.range (Real.exp ∘ realTowerFourTuple b))) =
      ((4 : ℕ) : Cardinal) ∧
    RealSchanuelAt (realTowerFourTuple b) := by
  have hb_pos : 0 < b := lt_trans zero_lt_one hb1
  have hlogb_ne : Real.log b ≠ 0 := (Real.log_pos hb1).ne'
  have hind : AlgebraicIndependent ℚ (realTowerFourGenerators b) :=
    (trdeg_realTowerFourGenerators_eq_four_iff b).mp htr4
  have hlin_base := linIndep_one_b_tet2_tet3_of_algIndep hind
  have hlin : LinearIndependent ℚ (realTowerFourTuple b) := by
    have hmul := PiTower.RealSuperRootBarrier.linearIndependent_mul_right_of_ne_zero hlogb_ne hlin_base
    convert hmul using 1
    ext i
    fin_cases i <;>
      dsimp only [realTowerFourTuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    · exact (one_mul _).symm
    · rfl
    · rfl
    · rfl
  have hexp0 : Real.exp (Real.log b) = b := Real.exp_log hb_pos
  have hexp1 : Real.exp (b * Real.log b) = PiTower.tetration b 2 := by
    have h := (PiTower.tetration_exp_log hb_pos 1).symm
    rwa [PiTower.tetration_one] at h
  have hexp2 : Real.exp (PiTower.tetration b 2 * Real.log b) = PiTower.tetration b 3 :=
    (PiTower.tetration_exp_log hb_pos 2).symm
  have hexp3 : Real.exp (PiTower.tetration b 3 * Real.log b) = (N : ℝ) := by
    rw [← htet4]
    exact (PiTower.tetration_exp_log hb_pos 3).symm
  let F := IntermediateField.adjoin ℚ
    (Set.range (realTowerFourTuple b) ∪ Set.range (Real.exp ∘ realTowerFourTuple b))
  let G := IntermediateField.adjoin ℚ (Set.range (realTowerFourGenerators b))
  have hFG : F = G := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      have hg0 : Real.log b ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
      have hg1 : b ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
      have hg2 : PiTower.tetration b 2 ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
      have hg3 : PiTower.tetration b 3 ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact hg0
        · exact G.mul_mem hg1 hg0
        · exact G.mul_mem hg2 hg0
        · exact G.mul_mem hg3 hg0
      · simp only [Function.comp_apply]
        fin_cases i
        · change Real.exp (Real.log b) ∈ G
          rw [hexp0]; exact hg1
        · change Real.exp (b * Real.log b) ∈ G
          rw [hexp1]; exact hg2
        · change Real.exp (PiTower.tetration b 2 * Real.log b) ∈ G
          rw [hexp2]; exact hg3
        · change Real.exp (PiTower.tetration b 3 * Real.log b) ∈ G
          rw [hexp3]; exact G.intCast_mem N
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨0, hexp0⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨1, hexp1⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨2, hexp2⟩)
  have htrF : Algebra.trdeg ℚ F = ((4 : ℕ) : Cardinal) := by
    rw [hFG]; exact htr4
  have hRS : RealSchanuelAt (realTowerFourTuple b) := fun _ => htrF.symm.le
  exact ⟨hlin, hFG, htrF, hRS⟩

/-- **Specialization to `b = Real.pi` (Tuple & Subspace Schanuel Without `i * π`):**
If `tetration Real.pi 4 = N` (`N : ℤ`) and `trdeg_ℚ ℚ(log π, π, ^2 π, ^3 π) = 4`, then BOTH
`RealSchanuelAt piRealFourTuple` AND the complex subspace inequality
`SchanuelSubspaceAt piRealFourSubspace` (`finrank = 4 ≤ 4 = trdeg`) ARE SATISFIED! -/
theorem piRealFourTuple_and_subspace_satisfied_of_tet4_int_and_trdeg4 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (htr4 : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range (realTowerFourGenerators Real.pi))) =
      ((4 : ℕ) : Cardinal)) :
    LinearIndependent ℚ piRealFourTuple ∧
    Module.finrank ℚ piRealFourSubspace = 4 ∧
    RealSchanuelAt piRealFourTuple ∧
    SchanuelSubspaceAt piRealFourSubspace := by
  obtain ⟨hlinR, _, htrF, hRS⟩ :=
    realTowerFourTuple_zero_defect_of_tet4_int_and_trdeg4 PiTower.one_lt_pi hN htr4
  let zC : Fin 4 → ℂ := fun i => ((piRealFourTuple i : ℝ) : ℂ)
  have hlinC : LinearIndependent ℚ zC :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal hlinR
  have hrank : Module.finrank ℚ piRealFourSubspace = 4 := by
    rw [piRealFourSubspace, finrank_span_eq_card hlinC, Fintype.card_fin]
  let FR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ
    (Set.range piRealFourTuple ∪ Set.range (Real.exp ∘ piRealFourTuple))
  let FC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ
    ((piRealFourSubspace : Set ℂ) ∪ Complex.exp '' (piRealFourSubspace : Set ℂ))
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hsub : FR ≤ FC.comap ι := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change ((piRealFourTuple i : ℝ) : ℂ) ∈ FC
      exact IntermediateField.subset_adjoin ℚ _
        (Or.inl (Submodule.subset_span ⟨i, rfl⟩))
    · change ((Real.exp (piRealFourTuple i) : ℝ) : ℂ) ∈ FC
      refine IntermediateField.subset_adjoin ℚ _
        (Or.inr ⟨zC i, Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
      exact (Complex.ofReal_exp (piRealFourTuple i)).symm
  let ψ : ↥FR →ₐ[ℚ] ↥FC :=
    { toFun := fun x => ⟨ι x.1, hsub x.2⟩
      map_one' := Subtype.ext ι.map_one
      map_mul' := fun x y => Subtype.ext (ι.map_mul x.1 y.1)
      map_zero' := Subtype.ext ι.map_zero
      map_add' := fun x y => Subtype.ext (ι.map_add x.1 y.1)
      commutes' := fun q => Subtype.ext (ι.commutes q) }
  have hψ_inj : Function.Injective ψ := fun x y hxy =>
    Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val hxy))
  have hge4 : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ FC := by
    calc ((4 : ℕ) : Cardinal) = Algebra.trdeg ℚ FR := htrF.symm
      _ ≤ Algebra.trdeg ℚ FC := trdeg_le_of_injective ψ hψ_inj
  have hsubS : SchanuelSubspaceAt piRealFourSubspace := by
    unfold SchanuelSubspaceAt
    rwa [hrank]
  exact ⟨hlinR, hrank, hRS, hsubS⟩

/-- **Goal 1B (`RealSchanuelProp 4` Realizes Zero-Defect Height-4 Integer Towers on `(3, 4)`):**
Assuming full 4-variable Real Schanuel (`RealSchanuelProp 4`), for every integer `N` strictly
between `tetration 3 4` and `tetration 4 4`, there exists a unique transcendental real base
`b ∈ (3, 4)` (`b = superRoot4 N`) satisfying `tetration b 4 = N`, `trdeg_ℚ ℚ(log b, b, ^2 b, ^3 b) = 4`,
`LinearIndependent ℚ (realTowerFourTuple b)`, and `RealSchanuelAt (realTowerFourTuple b)` with
zero defect (`4 = 4`). -/
theorem realSchanuel4_consistent_with_superRoot4_in_three_four
    (hRS4 : RealSchanuelProp 4) (N : ℤ)
    (h3 : PiTower.tetration 3 4 < (N : ℝ))
    (h4 : (N : ℝ) < PiTower.tetration 4 4) :
    ∃! b : ℝ, 3 < b ∧ b < 4 ∧ PiTower.tetration b 4 = (N : ℝ) ∧
      Transcendental ℚ b ∧
      AlgebraicIndependent ℚ (realTowerFourGenerators b) ∧
      LinearIndependent ℚ (realTowerFourTuple b) ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (realTowerFourTuple b) ∪ Set.range (Real.exp ∘ realTowerFourTuple b))) =
        ((4 : ℕ) : Cardinal) ∧
      RealSchanuelAt (realTowerFourTuple b) := by
  have hRS3 : RealSchanuelProp 3 := realSchanuel_antitone (by decide : 3 ≤ 4) hRS4
  have hRS2 : RealSchanuelProp 2 := realSchanuel_antitone (by decide : 2 ≤ 4) hRS4
  have h3' : PiTower.FrozenRound4.tetration 3 4 < (N : ℝ) := by
    rwa [← PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]
  have h4' : (N : ℝ) < PiTower.FrozenRound4.tetration 4 4 := by
    rwa [← PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]
  obtain ⟨b, ⟨hb3, hb4, hbtet4⟩, huniq⟩ :=
    PiTower.RealSuperRootBarrier.existsUnique_superroot_in_three_four N h3' h4'
  have hb1 : 1 < b := by linarith
  have hb_nonint : ¬ ∃ m : ℤ, b = (m : ℝ) := by
    rintro ⟨m, rfl⟩
    have hm3 : (3 : ℤ) < m := by exact_mod_cast hb3
    have hm4 : m < 4 := by exact_mod_cast hb4
    omega
  have hN2 : 2 ≤ N := by
    have hN3 : (3 : ℝ) < (N : ℝ) :=
      lt_trans PiTower.RealSuperRootBarrier.three_lt_tetration_three_four h3'
    have hN3Z : (3 : ℤ) < N := by exact_mod_cast hN3
    omega
  obtain ⟨_, _, halg_r4, htrans⟩ :=
    PiTower.RealSuperRootBarrier.superroot_schanuel_transcendental hb1 hb_nonint hN2 hbtet4
      (hRS2 _) (hRS3 _) (hRS4 _) (hRS3 _) (hRS3 _)
  have hbtet4_def : PiTower.tetration b 4 = (N : ℝ) := by
    rwa [PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]
  have halg_gen : AlgebraicIndependent ℚ (realTowerFourGenerators b) := by
    convert halg_r4 using 1
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4 b 2
    · exact PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4 b 3
  have htr4 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (realTowerFourGenerators b))) =
      ((4 : ℕ) : Cardinal) :=
    (trdeg_realTowerFourGenerators_eq_four_iff b).mpr halg_gen
  obtain ⟨hlin, _, htrF, hRS_b⟩ :=
    realTowerFourTuple_zero_defect_of_tet4_int_and_trdeg4 hb1 hbtet4_def htr4
  refine ⟨b, ⟨hb3, hb4, hbtet4_def, htrans, halg_gen, hlin, htrF, hRS_b⟩, ?_⟩
  rintro s ⟨hs3, hs4, hstet4, _⟩
  apply huniq s
  refine ⟨hs3, hs4, ?_⟩
  rwa [← PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4]

/-- **Goal 1C (Unconditional Exponential-Field Witness Without `i * π`):**
Unconditionally (zero conjectures), for every `N ≥ 2` there exists an algebraically closed
characteristic-zero exponential field `(K, E)` with Euler's identity `E(i_K * π_K) = -1`,
`Transcendental ℚ π_K`, `^4 π_K = N`, and **zero-defect Schanuel on ALL `n`-tuples for `n ≤ 4`**.
In particular, the 4-tuple `lam₄ = ![ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]` WITHOUT `i_K * π_K` satisfies
`LinearIndependent ℚ lam₄` and `trdeg_ℚ ℚ(lam₄ ∪ E(lam₄)) = 4` (zero defect: `4 = 4`), whereas
adjoining `i_K * π_K` yields `lam₅` of rank `5` whose Schanuel field STILL has `trdeg_ℚ = 4`. -/
theorem unconditional_model_four_tuple_without_ipi_zero_defect (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      AlgebraicIndependent ℚ ![ℓ, π_K, w₂, w₃] ∧
      (∀ (n : ℕ), n ≤ 4 → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))) ∧
      (let lam₄ : Fin 4 → K := ![ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]
       LinearIndependent ℚ lam₄ ∧
       Algebra.trdeg ℚ
         (IntermediateField.adjoin ℚ
           (Set.range lam₄ ∪ Set.range (fun i => ((E (lam₄ i) : Kˣ) : K)))) =
         ((4 : ℕ) : Cardinal)) ∧
      (let lam₅ : Fin 5 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]
       LinearIndependent ℚ lam₅ ∧
       Algebra.trdeg ℚ
         (IntermediateField.adjoin ℚ
           (Set.range lam₅ ∪ Set.range (fun i => ((E (lam₅ i) : Kˣ) : K)))) =
         ((4 : ℕ) : Cardinal)) := by
  obtain ⟨K, i1, i2, i3, _, E, i_K, g, D₀, h0, hadd, _, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core 2 N (by omega)
  let ℓ : K := g 0
  let π_K : K := g 1
  let w₂ : K := g 2
  let w₃ : K := g 3
  have hg_eq : g = ![ℓ, π_K, w₂, w₃] := by
    ext j; fin_cases j <;> rfl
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
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  let lam₅ : Fin 5 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]
  have hy_eq : towerY i_K g = lam₅ := by
    ext j; fin_cases j <;> simp [lam₅, towerY, towerXn, ℓ, π_K, w₂, w₃]
  have hlam5_li : LinearIndependent ℚ lam₅ := hy_eq ▸ hy_ind
  have hrankD : Module.finrank ℚ D₀ = 5 := by
    rw [hD, hy_eq, finrank_span_eq_card hlam5_li, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hUp4 : PiTower.AsymmetricGelfondAndBarrierLw.SatisfiesSchanuelPredimUpTo K E 4 :=
    PiTower.AsymmetricGelfondAndBarrierLw.satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace
      E D₀ (by omega) hpred
  have hTuple4 := schanuelTuple_of_predimUpTo h0 hadd hUp4
  let lam₄ : Fin 4 → K := ![ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]
  have hlam4_comp : lam₄ = lam₅ ∘ Fin.succ := by
    ext j; fin_cases j <;> rfl
  have hlam4_li : LinearIndependent ℚ lam₄ := by
    rw [hlam4_comp]
    exact hlam5_li.comp Fin.succ (Fin.succ_injective 4)
  have htr4_ge : ((4 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam₄ ∪ Set.range (fun i => ((E (lam₄ i) : Kˣ) : K)))) :=
    hTuple4 4 le_rfl lam₄ hlam4_li
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hgG : ∀ r : Fin 4, g r ∈ G := fun r => IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩
  have hialg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi]; exact isAlgebraic_one.neg)
  have hialgG : IsAlgebraic ↥G i_K := hialg.tower_top ↥G
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have halg5 : ∀ x ∈ Set.range lam₅ ∪ Set.range (fun i => ((E (lam₅ i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact hialgG.mul (hmemAlg _ (hgG 1))
      · exact hmemAlg _ (hgG 0)
      · exact hmemAlg _ (G.mul_mem (hgG 1) (hgG 0))
      · exact hmemAlg _ (G.mul_mem (hgG 2) (hgG 0))
      · exact hmemAlg _ (G.mul_mem (hgG 3) (hgG 0))
    · fin_cases j
      · change IsAlgebraic ↥G ((E (i_K * π_K) : Kˣ) : K)
        rw [hE0]; exact hmemAlg _ (G.neg_mem G.one_mem)
      · change IsAlgebraic ↥G ((E ℓ : Kˣ) : K)
        rw [hE1]; exact hmemAlg _ (hgG 1)
      · change IsAlgebraic ↥G ((E (π_K * ℓ) : Kˣ) : K)
        rw [hE2]; exact hmemAlg _ (hgG 2)
      · change IsAlgebraic ↥G ((E (w₂ * ℓ) : Kˣ) : K)
        rw [hE3]; exact hmemAlg _ (hgG 3)
      · change IsAlgebraic ↥G ((E (w₃ * ℓ) : Kˣ) : K)
        rw [hE4]; exact hmemAlg _ (G.intCast_mem N)
  have htr5_le : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range lam₅ ∪ Set.range (fun i => ((E (lam₅ i) : Kˣ) : K)))) ≤
      ((4 : ℕ) : Cardinal) := by
    have h := trdeg_tupleSet_le_of_isAlgebraic E lam₅ g halg5
    rwa [trdeg_adjoin_algCl_eq] at h
  have hsub45 : Set.range lam₄ ∪ Set.range (fun i => ((E (lam₄ i) : Kˣ) : K)) ⊆
      Set.range lam₅ ∪ Set.range (fun i => ((E (lam₅ i) : Kˣ) : K)) := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl ⟨j.succ, by simp [hlam4_comp]⟩
    · exact Or.inr ⟨j.succ, by simp [hlam4_comp]⟩
  have hmono45 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range lam₄ ∪ Set.range (fun i => ((E (lam₄ i) : Kˣ) : K)))) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam₅ ∪ Set.range (fun i => ((E (lam₅ i) : Kˣ) : K)))) :=
    trdeg_adjoin_mono ℚ hsub45
  have htr4_eq : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range lam₄ ∪ Set.range (fun i => ((E (lam₄ i) : Kˣ) : K)))) =
      ((4 : ℕ) : Cardinal) :=
    le_antisymm (hmono45.trans htr5_le) htr4_ge
  have htr5_eq : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range lam₅ ∪ Set.range (fun i => ((E (lam₅ i) : Kˣ) : K)))) =
      ((4 : ℕ) : Cardinal) :=
    le_antisymm htr5_le (htr4_ge.trans hmono45)
  exact ⟨K, i1, i2, i3, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, hi, hπ,
    hE0, hE1, hE2, hE3, hE4, hg_eq ▸ hg_ind, hTuple4,
    ⟨hlam4_li, htr4_eq⟩, ⟨hlam5_li, htr5_eq⟩⟩

/-! ## Section 2: `PiTowerSubspaceSchanuel4` Is Equivalent to 5-Element Algebraic Independence -/

/-- Height-3 `ℚ`-subspace spanned by `(i * π, log π, π * log π, ^2 π * log π)`. -/
noncomputable def piTowerSubspace3 : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (PiTower.piTowerExponents 3))

/-- Height-4 `ℚ`-subspace spanned by `(i * π, log π, π * log π, ^2 π * log π, ^3 π * log π)`
(matching Wave 1 `w1_a1_subspace_schanuel.lean`). -/
noncomputable def piTowerSubspace4 : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (PiTower.piTowerExponents 4))

/-- Single-subspace predimension Schanuel hypothesis on `piTowerSubspace4` (Wave 1 `w1_a1`). -/
def PiTowerSubspaceSchanuel4 : Prop :=
  SchanuelSubspaceAt piTowerSubspace4

private theorem complexExpUnit_zero : complexExpUnit 0 = 1 :=
  Units.ext (by simp [complexExpUnit])

private theorem complexExpUnit_add (a b : ℂ) :
    complexExpUnit (a + b) = complexExpUnit a * complexExpUnit b :=
  Units.ext (by simp [complexExpUnit, Complex.exp_add])

private theorem expGraphSet_round4_complexExpUnit_eq (V : Submodule ℚ ℂ) :
    PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => complexExpUnit x.1) V le_top =
      (V : Set ℂ) ∪ Complex.exp '' (V : Set ℂ) := by
  ext z
  simp [PiTower.FrozenRound4.expGraphSet, complexExpUnit]

/-- Homomorphism transfer for any height `k`: `trdeg_ℚ ℚ(span(piTowerExponents k) ∪ exp '' ...) =
trdeg_ℚ ℚ(range (piTowerExponents k) ∪ range (exp ∘ piTowerExponents k))`. -/
theorem trdeg_piTowerSubspace_eq_tuple (k : ℕ) :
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

/-- Real `ℚ`-linear embedding `x ↦ (x : ℂ) * log π`. -/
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

/-- Unconditional imaginary/real dimension split for any `k`:
`finrank ℚ (span_ℚ (range (piTowerExponents k))) =
 finrank ℚ (span_ℚ (range (fun j : Fin k => tetration π j))) + 1`. -/
theorem finrank_piTowerSubspace_eq_succ (k : ℕ) :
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

private theorem hexp_one_log_pi :
    Complex.exp (1 * ((Real.log Real.pi : ℝ) : ℂ)) = (Real.pi : ℂ) := by
  rw [one_mul, ← Complex.ofReal_exp, Real.exp_log Real.pi_pos]

private theorem hexp_pi_log_pi :
    Complex.exp ((Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) =
      ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) := by
  simpa [PiTower.piSchanuelExponents] using PiTower.exp_piSchanuelExponents_succ 4 1 (by decide)

private theorem hexp_tet2_log_pi :
    Complex.exp (((PiTower.tetration Real.pi 2 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) =
      ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) := by
  simpa [PiTower.piSchanuelExponents] using PiTower.exp_piSchanuelExponents_succ 4 2 (by decide)

private theorem hexp_tet3_log_pi :
    Complex.exp (((PiTower.tetration Real.pi 3 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) =
      ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) := by
  simpa [PiTower.piSchanuelExponents] using PiTower.exp_piSchanuelExponents_succ 4 3 (by decide)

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

private theorem mem_span_pair_exists {a b x : ℝ}
    (hx : x ∈ Submodule.span ℚ (Set.range ![a, b])) :
    ∃ q₀ q₁ : ℚ, x = (q₀ : ℝ) * a + (q₁ : ℝ) * b := by
  induction hx using Submodule.span_induction with
  | mem s hs =>
    rcases hs with ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add u v _ _ hu hv =>
    rcases hu with ⟨u0, u1, rfl⟩
    rcases hv with ⟨v0, v1, rfl⟩
    exact ⟨u0 + v0, u1 + v1, by push_cast; ring⟩
  | smul q u _ hu =>
    rcases hu with ⟨u0, u1, rfl⟩
    exact ⟨q * u0, q * u1, by simp only [Rat.smul_def]; push_cast; ring⟩

private theorem mem_span_triple_exists {a b c x : ℝ}
    (hx : x ∈ Submodule.span ℚ (Set.range ![a, b, c])) :
    ∃ q₀ q₁ q₂ : ℚ, x = (q₀ : ℝ) * a + (q₁ : ℝ) * b + (q₂ : ℝ) * c := by
  induction hx using Submodule.span_induction with
  | mem s hs =>
    rcases hs with ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp⟩
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add u v _ _ hu hv =>
    rcases hu with ⟨u0, u1, u2, rfl⟩
    rcases hv with ⟨v0, v1, v2, rfl⟩
    exact ⟨u0 + v0, u1 + v1, u2 + v2, by push_cast; ring⟩
  | smul q u _ hu =>
    rcases hu with ⟨u0, u1, u2, rfl⟩
    exact ⟨q * u0, q * u1, q * u2, by simp only [Rat.smul_def]; push_cast; ring⟩

private theorem span_four_eq_span_three_of_mem_pair {M : Type} [AddCommGroup M] [Module ℚ M]
    {a b c d : M} (hc : c ∈ Submodule.span ℚ (Set.range ![a, b])) :
    Submodule.span ℚ (Set.range ![a, b, c, d]) = Submodule.span ℚ (Set.range ![a, b, d]) := by
  have hsub12 : Set.range ![a, b] ⊆ Set.range ![a, b, d] := by
    rintro _ ⟨j, rfl⟩; fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩; fin_cases i
    · apply Submodule.subset_span; exact ⟨0, rfl⟩
    · apply Submodule.subset_span; exact ⟨1, rfl⟩
    · exact Submodule.span_mono hsub12 hc
    · apply Submodule.subset_span; exact ⟨2, rfl⟩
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
    · apply Submodule.subset_span; exact ⟨0, rfl⟩
    · apply Submodule.subset_span; exact ⟨1, rfl⟩
    · apply Submodule.subset_span; exact ⟨2, rfl⟩
    · exact hd
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- `PiTowerSubspaceSchanuel4` forces `LinearIndependent ℚ ![1, π, ^2 π, ^3 π]`. -/
private theorem subspace_schanuel4_implies_linIndep_tet3
    (hsub : PiTowerSubspaceSchanuel4) :
    LinearIndependent ℚ
      ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3] := by
  by_contra hnot4
  let W₄ : Submodule ℚ ℝ := Submodule.span ℚ
    (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3])
  have hfin_split : Module.finrank ℚ piTowerSubspace4 = Module.finrank ℚ W₄ + 1 := by
    rw [piTowerSubspace4, finrank_piTowerSubspace_eq_succ 4, range_tet_four_eq]
  by_cases hw2 : PiTower.tetration Real.pi 2 ∈ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi])
  · -- Note `^2 π` and `^3 π` cannot BOTH lie in `span_ℚ {1, π}` (`CauchyRiemannAndDim3`).
    have hw3 : PiTower.tetration Real.pi 3 ∉ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi]) := by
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
      rw [← hexp_tet2_log_pi]
      refine isAlgebraic_exp_mul_log_of_mem_span G hw2 ?_
      rintro _ ⟨i, rfl⟩; fin_cases i
      · change Complex.exp (1 * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_one_log_pi]; exact hpiG
      · change Complex.exp ((Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_pi_log_pi]; exact hw2G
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
      rw [← hexp_tet3_log_pi]
      refine isAlgebraic_exp_mul_log_of_mem_span G hw3 ?_
      rintro _ ⟨i, rfl⟩; fin_cases i
      · change Complex.exp (1 * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_one_log_pi]; exact hpiG
      · change Complex.exp ((Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_pi_log_pi]; exact hw2G
      · change Complex.exp
            (((PiTower.tetration Real.pi 2 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
        rw [hexp_tet2_log_pi]; exact hw3G
    have hup := trdeg_piTowerSubspace4_le_of_tower_algebraic g hlogG hpiG hw2G
      (isAlgebraic_algebraMap (R := ↥G) (A := ℂ) ⟨_, hw3G⟩) hw4Alg
    have hle : (Module.finrank ℚ piTowerSubspace4 : Cardinal) ≤ (3 : ℕ) := hsub.trans hup
    rw [hfin_split, hrankW] at hle
    have hnat : (4 : ℕ) ≤ 3 := by exact_mod_cast hle
    omega

/-- **Exact Equivalence of `PiTowerSubspaceSchanuel4` with 5-Way Algebraic Independence:**
`PiTowerSubspaceSchanuel4` (and hence the Round 2 minimal hypothesis) is kernel-equivalent (`↔`)
to simultaneous algebraic independence of ALL FIVE real numbers `(log π, π, ^2 π, ^3 π, ^4 π)`
over `ℚ`. Consequently, `PiTowerSubspaceSchanuel4` forces BOTH `π^π ∉ ℚ` and `^3 π ∉ ℚ̄`. -/
theorem piTowerSubspaceSchanuel4_iff_algIndep_five :
    PiTowerSubspaceSchanuel4 ↔
      AlgebraicIndependent ℚ
        ![Real.log Real.pi, Real.pi, PiTower.tetration Real.pi 2,
          PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4] := by
  let v5 : Fin 5 → ℝ :=
    ![Real.log Real.pi, Real.pi, PiTower.tetration Real.pi 2,
      PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4]
  have hv5C : (fun i : Fin 5 => ((v5 i : ℝ) : ℂ)) = PiTower.piTowerFamily 4 := by
    ext i
    fin_cases i
    · rfl
    · simp [v5, PiTower.piTowerFamily]
    · rfl
    · rfl
    · rfl
  constructor
  · intro hsub
    have hlin := subspace_schanuel4_implies_linIndep_tet3 hsub
    have hS4 : PiTower.SchanuelAtPiTower 4 := by
      intro hexp
      have hrank : Module.finrank ℚ piTowerSubspace4 = 5 := by
        rw [piTowerSubspace4, finrank_span_eq_card hexp, Fintype.card_fin]
      have h := hsub
      unfold PiTowerSubspaceSchanuel4 SchanuelSubspaceAt at h
      rwa [hrank, piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4] at h
    have hindC := PiTower.linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four hlin hS4
    rw [← hv5C] at hindC
    exact PiTower.algIndep_real_of_ofReal hindC
  · intro hindR
    -- Lift `AlgebraicIndependent ℚ v5` to `ℂ` via `IsScalarTower.toAlgHom ℚ ℝ ℂ`.
    have hindC : AlgebraicIndependent ℚ (PiTower.piTowerFamily 4) := by
      rw [← hv5C]
      exact hindR.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective
    let K5 := IntermediateField.adjoin ℚ (Set.range (PiTower.piTowerFamily 4))
    let fK : Fin 5 → K5 := fun i =>
      ⟨PiTower.piTowerFamily 4 i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have hfK_ind : AlgebraicIndependent ℚ fK := by
      rw [algebraicIndependent_iff] at hindC ⊢
      intro P hP
      apply hindC P
      have hcomp : K5.val.comp (MvPolynomial.aeval fK) =
          MvPolynomial.aeval (PiTower.piTowerFamily 4) :=
        MvPolynomial.algHom_ext fun i => by simp [fK]
      have h1 := congrArg (fun φ => φ P) hcomp
      change K5.val (MvPolynomial.aeval fK P) =
        MvPolynomial.aeval (PiTower.piTowerFamily 4) P at h1
      rw [← h1, hP, map_zero]
    have h5_le_K5 : ((5 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ K5 := by
      simpa using hfK_ind.cardinalMk_le_trdeg
    have hsub_K5 : Set.range (PiTower.piTowerFamily 4) ⊆
        Set.range (PiTower.piTowerExponents 4) ∪
          Set.range (Complex.exp ∘ PiTower.piTowerExponents 4) := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine Or.inl ⟨1, ?_⟩
        simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents, PiTower.piTowerFamily]
      · exact Or.inr ⟨1, PiTower.exp_piSchanuelExponents_succ 4 0 (by decide)⟩
      · exact Or.inr ⟨2, PiTower.exp_piSchanuelExponents_succ 4 1 (by decide)⟩
      · exact Or.inr ⟨3, PiTower.exp_piSchanuelExponents_succ 4 2 (by decide)⟩
      · exact Or.inr ⟨4, PiTower.exp_piSchanuelExponents_succ 4 3 (by decide)⟩
    have h5_le_trdeg : ((5 : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) := by
      rw [piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4]
      exact h5_le_K5.trans (trdeg_adjoin_mono ℚ hsub_K5)
    have hfin_le5 : Module.finrank ℚ piTowerSubspace4 ≤ 5 := by
      classical
      calc Module.finrank ℚ piTowerSubspace4
          ≤ (Set.range (PiTower.piTowerExponents 4)).toFinset.card :=
            finrank_span_le_card (Set.range (PiTower.piTowerExponents 4))
        _ = Fintype.card (Set.range (PiTower.piTowerExponents 4)) := Set.toFinset_card _
        _ ≤ Fintype.card (Fin 5) := Fintype.card_range_le _
        _ = 5 := Fintype.card_fin 5
    unfold PiTowerSubspaceSchanuel4 SchanuelSubspaceAt
    exact (Nat.cast_le.mpr hfin_le5).trans h5_le_trdeg

/-! ## Section 3: Two Strictly Weaker Sufficient Conditions (`PiTowerRelativeSchanuel4` & `PiTowerTopFourRelation`) -/

/-- General single-subspace Schanuel predicate in an abstract exponential field `(K, E)`:
`finrank ℚ V ≤ trdeg_ℚ ℚ(V ∪ E(V))`. -/
def ExpFieldSubspaceSchanuelAt (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (V : Submodule ℚ K) : Prop :=
  (Module.finrank ℚ V : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V : Set K)))

/-- **Predimension-level strict weakening (`ExpFieldRelativeSchanuelStep K E V₃ V₄`):**
Requires ONLY:
1. Defect-1 Schanuel at `V₄` (`finrank ℚ V₄ ≤ trdeg_ℚ ℚ(V₄ ∪ E(V₄)) + 1`), and
2. Non-negative relative Zilber predimension at the single top step `V₃ → V₄`
   (`finrank ℚ V₄ + trdeg_ℚ ℚ(V₃ ∪ E(V₃)) ≤ finrank ℚ V₃ + trdeg_ℚ ℚ(V₄ ∪ E(V₄))`). -/
def ExpFieldRelativeSchanuelStep (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (V₃ V₄ : Submodule ℚ K) : Prop :=
  ((Module.finrank ℚ V₄ : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) + 1) ∧
  ((Module.finrank ℚ V₄ : Cardinal) +
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₃ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃ : Set K))) ≤
    (Module.finrank ℚ V₃ : Cardinal) +
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))))

/-- Concrete `H_mid` (predimension form) on `(ℂ, exp)` for `piTowerSubspace3 ≤ piTowerSubspace4`. -/
def PiTowerRelativeSchanuel4 : Prop :=
  ExpFieldRelativeSchanuelStep ℂ complexExpUnit piTowerSubspace3 piTowerSubspace4

/-- **Pure `(w₄, w₃, ℓ, π_K)` tower relation (`TopFourTowerRelation`, zero `w₂`):**
Whenever `w₃` is irrational (`∉ ℚ`), `w₄` is transcendental over `ℚ(π_K, ℓ, w₃)`. -/
def TopFourTowerRelation {K : Type} [Field K] [CharZero K] (π_K ℓ w₃ w₄ : K) : Prop :=
  (¬ ∃ q : ℚ, (q : K) = w₃) →
    ¬ IsAlgebraic ↥(IntermediateField.adjoin ℚ ({π_K, ℓ, w₃} : Set K)) w₄

/-- Concrete specialization of `TopFourTowerRelation` to `(π, log π, ^3 π, ^4 π)`. -/
def PiTowerTopFourRelation : Prop :=
  TopFourTowerRelation Real.pi (Real.log Real.pi)
    (PiTower.tetration Real.pi 3) (PiTower.tetration Real.pi 4)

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

/-- **Chain Step 1 (Predimension Form): `PiTowerSubspaceSchanuel4 → PiTowerRelativeSchanuel4`.** -/
theorem subspace_schanuel4_implies_relative_schanuel4
    (hsub : PiTowerSubspaceSchanuel4) :
    PiTowerRelativeSchanuel4 := by
  have hlin4 := subspace_schanuel4_implies_linIndep_tet3 hsub
  have hexp4 := PiTower.linearIndependent_piTowerExponents_four_of_linIndep_tet3 hlin4
  have hrank4 : Module.finrank ℚ piTowerSubspace4 = 5 := by
    rw [piTowerSubspace4, finrank_span_eq_card hexp4, Fintype.card_fin]
  have hlin3 : LinearIndependent ℚ ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2] := by
    have hcomp := hlin4.comp (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc_injective 3)
    convert hcomp using 1
    ext i; fin_cases i <;> rfl
  have hrank3 : Module.finrank ℚ piTowerSubspace3 = 4 := by
    rw [piTowerSubspace3, finrank_piTowerSubspace_eq_succ 3, range_tet_three_eq,
      finrank_span_eq_card hlin3, Fintype.card_fin]
  -- Upper bound `trdeg V₃ ≤ 4`: `V₃ ∪ exp(V₃)` is algebraic over `ℚ(log π, π, ^2 π, ^3 π)`.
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
  unfold PiTowerRelativeSchanuel4 ExpFieldRelativeSchanuelStep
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

/-- Polynomial algebraicity helper for the degenerate branch `^3 π ∈ span_ℚ {1, π, ^2 π}` under
`^4 π = N`: clearing rational exponents in `N^q = π^{p₁} * (^2 π)^{p₂} * (a + b π + c ^2 π)^{p₃}`
produces a nonzero univariate polynomial over `ℚ(π)` vanishing at `^2 π`. -/
private theorem isAlgebraic_tet2_over_pi_of_tet3_linear_and_tet4_int {N : ℤ} (hN2 : 2 ≤ N)
    (htet4 : PiTower.tetration Real.pi 4 = (N : ℝ))
    {a b c : ℚ}
    (ht3_eq : PiTower.tetration Real.pi 3 =
      (a : ℝ) + (b : ℝ) * Real.pi + (c : ℝ) * PiTower.tetration Real.pi 2) :
    IsAlgebraic ↥(IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ))
      ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) := by
  let t : ℝ := Real.pi
  have ht_pos : 0 < t := Real.pi_pos
  have ht_ne : t ≠ 0 := Real.pi_ne_zero
  have ht2_pos : 0 < PiTower.tetration t 2 := PiTower.tetration_pi_pos 2
  have ht3_pos : 0 < PiTower.tetration t 3 := PiTower.tetration_pi_pos 3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  let q : ℕ := a.den * b.den * c.den
  let p₁ : ℤ := a.num * ((b.den * c.den : ℕ) : ℤ)
  let p₂ : ℤ := b.num * ((a.den * c.den : ℕ) : ℤ)
  let p₃ : ℤ := c.num * ((a.den * b.den : ℕ) : ℤ)
  have hq_pos : 0 < q := Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos
  have hqa : (q : ℚ) * a = (p₁ : ℚ) := by
    dsimp only [q, p₁]; push_cast
    have ha := Rat.mul_den_eq_num a
    linear_combination ((b.den : ℚ) * (c.den : ℚ)) * ha
  have hqb : (q : ℚ) * b = (p₂ : ℚ) := by
    dsimp only [q, p₂]; push_cast
    have hb := Rat.mul_den_eq_num b
    linear_combination ((a.den : ℚ) * (c.den : ℚ)) * hb
  have hqc : (q : ℚ) * c = (p₃ : ℚ) := by
    dsimp only [q, p₃]; push_cast
    have hc := Rat.mul_den_eq_num c
    linear_combination ((a.den : ℚ) * (b.den : ℚ)) * hc
  have rpow_zpow : ∀ {x : ℝ} (_ : 0 < x) {u : ℚ} {p : ℤ},
      (q : ℚ) * u = (p : ℚ) → (x ^ (u : ℝ)) ^ q = x ^ p := by
    intro x hx u p hqu
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_comm]
    have hR : (q : ℝ) * (u : ℝ) = (p : ℝ) := by exact_mod_cast hqu
    rw [hR, Real.rpow_intCast]
  have hpow : (N : ℝ) ^ q =
      t ^ p₁ * (PiTower.tetration t 2) ^ p₂ *
        ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) ^ p₃ := by
    have h4 : (N : ℝ) = t ^ ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) := by
      rw [← htet4, PiTower.tetration_succ, ht3_eq]
    have hexp_sum : t ^ ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) =
        t ^ (a : ℝ) * (PiTower.tetration t 2) ^ (b : ℝ) *
          (PiTower.tetration t 3) ^ (c : ℝ) := by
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
  have h3_ne : ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) ≠ 0 := by
    rw [← ht3_eq]; exact ht3_pos.ne'
  rw [zpow_split ht_ne p₁, zpow_split ht2_pos.ne' p₂, zpow_split h3_ne p₃] at hpow
  have hd1 : t ^ negZ p₁ ≠ 0 := pow_ne_zero _ ht_ne
  have hd2 : (PiTower.tetration t 2) ^ negZ p₂ ≠ 0 := pow_ne_zero _ ht2_pos.ne'
  have hd3 : ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) ^ negZ p₃ ≠ 0 :=
    pow_ne_zero _ h3_ne
  have hidN : (N : ℝ) ^ q * t ^ negZ p₁ * (PiTower.tetration t 2) ^ negZ p₂ *
      ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) ^ negZ p₃ =
      t ^ posZ p₁ * (PiTower.tetration t 2) ^ posZ p₂ *
      ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) ^ posZ p₃ := by
    have hmul := congrArg (fun u =>
      u * (t ^ negZ p₁ * (PiTower.tetration t 2) ^ negZ p₂ *
        ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) ^ negZ p₃)) hpow
    field_simp [hd1, hd2, hd3] at hmul
    linarith
  let K := IntermediateField.adjoin ℚ ({(t : ℂ)} : Set ℂ)
  let tK : K := ⟨(t : ℂ), IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let αK : K := ⟨((a : ℝ) + (b : ℝ) * t : ℝ),
    by
      push_cast
      exact K.add_mem (K.algebraMap_mem a) (K.mul_mem (K.algebraMap_mem b) tK.2)⟩
  let NK : K := algebraMap ℚ K (N : ℚ)
  let cK : K := algebraMap ℚ K c
  have htK_ne : tK ≠ 0 := fun h =>
    (Complex.ofReal_ne_zero.mpr ht_ne) (congrArg Subtype.val h)
  have hNK_ne : NK ≠ 0 := fun h =>
    (Complex.ofReal_ne_zero.mpr hN_pos.ne') (by simpa [NK] using congrArg Subtype.val h)
  let Q : Polynomial K :=
    Polynomial.C (NK ^ q * tK ^ negZ p₁) * Polynomial.X ^ negZ p₂ *
      (Polynomial.C αK + Polynomial.C cK * Polynomial.X) ^ negZ p₃ -
    Polynomial.C (tK ^ posZ p₁) * Polynomial.X ^ posZ p₂ *
      (Polynomial.C αK + Polynomial.C cK * Polynomial.X) ^ posZ p₃
  have hQ_eval : Polynomial.aeval ((PiTower.tetration t 2 : ℝ) : ℂ) Q = 0 := by
    dsimp only [Q]
    simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X]
    have hidC : (((N : ℝ) ^ q * t ^ negZ p₁ * (PiTower.tetration t 2) ^ negZ p₂ *
        ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) ^ negZ p₃ -
      t ^ posZ p₁ * (PiTower.tetration t 2) ^ posZ p₂ *
        ((a : ℝ) + (b : ℝ) * t + (c : ℝ) * PiTower.tetration t 2) ^ posZ p₃ : ℝ) : ℂ) = 0 := by
      rw [sub_eq_zero.mpr hidN, Complex.ofReal_zero]
    convert hidC using 1
    simp [NK, tK, αK, cK]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hEq := sub_eq_zero.mp hQ0
    by_cases hc0 : c = 0
    · have hp3_zero : p₃ = 0 := by
        have : (p₃ : ℚ) = 0 := by rw [← hqc, hc0, mul_zero]
        exact_mod_cast this
      have hp3_pos0 : posZ p₃ = 0 := by simp [posZ, hp3_zero]
      have hp3_neg0 : negZ p₃ = 0 := by simp [negZ, hp3_zero]
      rw [hp3_pos0, hp3_neg0] at hEq
      simp only [pow_zero, mul_one] at hEq
      by_cases hp2_zero : p₂ = 0
      · -- `b = 0` and `c = 0` means `^3 π = a ∈ ℚ`, contradicting `tet4_int_implies_irrational_tet3`!
        have hb0 : b = 0 := by
          have : (q : ℚ) * b = 0 := by rw [hqb, hp2_zero]; simp
          exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hq_pos.ne')
        have hirr3 : Irrational (PiTower.tetration Real.pi 3) :=
          PiTower.tet4_int_implies_irrational_tet3 ⟨N, htet4⟩
        exact hirr3 ⟨a, by simpa [hb0, hc0] using ht3_eq.symm⟩
      · have hev0 := congrArg (Polynomial.eval (0 : K)) hEq
        rcases lt_or_gt_of_ne hp2_zero with hp2_lt | hp2_gt
        · have hpos2 : posZ p₂ = 0 := by dsimp only [posZ]; omega
          have hneg2 : 0 < negZ p₂ := by dsimp only [negZ]; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X, hpos2, pow_zero, mul_one, zero_pow hneg2.ne', mul_zero] at hev0
          exact pow_ne_zero _ htK_ne hev0.symm
        · have hpos2 : 0 < posZ p₂ := by dsimp only [posZ]; omega
          have hneg2 : negZ p₂ = 0 := by dsimp only [negZ]; omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X, hneg2, pow_zero, mul_one, zero_pow hpos2.ne', mul_zero] at hev0
          exact mul_ne_zero (pow_ne_zero _ hNK_ne) (pow_ne_zero _ htK_ne) hev0
    · have hcK_ne : cK ≠ 0 := fun h0 => hc0 (by simpa [cK] using congrArg Subtype.val h0)
      have hp3_ne : p₃ ≠ 0 := by
        intro h0
        have : (q : ℚ) * c = 0 := by rw [hqc, h0]; simp
        exact hc0 ((mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hq_pos.ne'))
      by_cases hα0 : αK = 0
      · have hab_R : (a : ℝ) + (b : ℝ) * t = 0 :=
          Complex.ofReal_eq_zero.mp (congrArg Subtype.val hα0)
        have hb0 : b = 0 := by
          by_contra hne
          apply PiTower.transcendental_pi.irrational
          refine ⟨-(a / b), ?_⟩
          have hneR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
          push_cast; field_simp [hneR]; linarith
        have ha0 : a = 0 := by
          rw [hb0, Rat.cast_zero, zero_mul, add_zero] at hab_R
          exact Rat.cast_eq_zero.mp hab_R
        have hp1_zero : p₁ = 0 := by
          have : (p₁ : ℚ) = 0 := by rw [← hqa, ha0, mul_zero]
          exact_mod_cast this
        have hp2_zero : p₂ = 0 := by
          have : (p₂ : ℚ) = 0 := by rw [← hqb, hb0, mul_zero]
          exact_mod_cast this
        have hev0 := congrArg (Polynomial.eval (0 : K)) hEq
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
          exact pow_ne_zero _ hNK_ne hev0
      · let r0 : K := -(αK / cK)
        have hr0_ne : r0 ≠ 0 := neg_ne_zero.mpr (div_ne_zero hα0 hcK_ne)
        have hlin_r0 : αK + cK * r0 = 0 := by dsimp only [r0]; field_simp [hcK_ne]; ring
        have hevr := congrArg (Polynomial.eval r0) hEq
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, hlin_r0] at hevr
        rcases lt_or_gt_of_ne hp3_ne with hp3_lt | hp3_gt
        · have hpos3 : posZ p₃ = 0 := by dsimp only [posZ]; omega
          have hneg3 : 0 < negZ p₃ := by dsimp only [negZ]; omega
          rw [hpos3, pow_zero, mul_one, zero_pow hneg3.ne', mul_zero] at hevr
          exact mul_ne_zero (pow_ne_zero _ htK_ne) (pow_ne_zero _ hr0_ne) hevr.symm
        · have hpos3 : 0 < posZ p₃ := by dsimp only [posZ]; omega
          have hneg3 : negZ p₃ = 0 := by dsimp only [negZ]; omega
          rw [hneg3, pow_zero, mul_one, zero_pow hpos3.ne', mul_zero] at hevr
          exact mul_ne_zero
            (mul_ne_zero (pow_ne_zero _ hNK_ne) (pow_ne_zero _ htK_ne))
            (pow_ne_zero _ hr0_ne) hevr
  exact ⟨Q, hQ_ne, hQ_eval⟩

/-- **Chain Step 2 (Predimension Form): `PiTowerRelativeSchanuel4 → ¬ ∃ N : ℤ, tetration Real.pi 4 = N`.** -/
theorem relative_schanuel4_implies_not_int_tet4
    (hrel : PiTowerRelativeSchanuel4) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  have hN_gt3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN2 : 2 ≤ N := by omega
  rcases hrel with ⟨hdef1, hstep⟩
  rw [trdeg_complexExpUnit_eq piTowerSubspace4] at hdef1
  rw [trdeg_complexExpUnit_eq piTowerSubspace3, trdeg_complexExpUnit_eq piTowerSubspace4] at hstep
  let W₃ : Submodule ℚ ℝ :=
    Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2])
  let W₄ : Submodule ℚ ℝ :=
    Submodule.span ℚ
      (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3])
  have hfin3 : Module.finrank ℚ piTowerSubspace3 = Module.finrank ℚ W₃ + 1 := by
    rw [piTowerSubspace3, finrank_piTowerSubspace_eq_succ 3, range_tet_three_eq]
  have hfin4 : Module.finrank ℚ piTowerSubspace4 = Module.finrank ℚ W₄ + 1 := by
    rw [piTowerSubspace4, finrank_piTowerSubspace_eq_succ 4, range_tet_four_eq]
  by_cases hw3 : PiTower.tetration Real.pi 3 ∈ W₃
  · -- Degenerate branch: `^3 π ∈ span_ℚ {1, π, ^2 π}` forces `trdeg V₄ ≤ 2` while `finrank V₄ ≥ 4`!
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
    rcases mem_span_triple_exists hw3 with ⟨f0, f1, f2, hf⟩
    have ht3_eq : PiTower.tetration Real.pi 3 =
        (f0 : ℝ) + (f1 : ℝ) * Real.pi + (f2 : ℝ) * PiTower.tetration Real.pi 2 := by
      rw [hf]; ring
    have hw2_alg_pi : IsAlgebraic ↥(IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ))
        ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) :=
      isAlgebraic_tet2_over_pi_of_tet3_linear_and_tet4_int hN2 hN ht3_eq
    let g2 : Fin 2 → ℂ := ![(Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ)]
    let G2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g2)
    have hsub_pi : IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ) ≤ G2 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x rfl
      exact IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hw2_alg : IsAlgebraic ↥G2 ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) := by
      let ι := (IntermediateField.inclusion hsub_pi).toRingHom
      rcases hw2_alg_pi with ⟨p, hp, hpeval⟩
      refine ⟨p.map ι, (Polynomial.map_ne_zero_iff (IntermediateField.inclusion_injective hsub_pi)).mpr hp, ?_⟩
      have heq : Polynomial.aeval ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) (p.map ι) =
          Polynomial.aeval ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) p := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      rw [heq, hpeval]
    have hmemAlg : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G2) (A := ℂ) ⟨z, hz⟩
    have hpiG : (Real.pi : ℂ) ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hlogG : ((Real.log Real.pi : ℝ) : ℂ) ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hw3_alg : IsAlgebraic ↥G2 ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) := by
      have hcast : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) =
          (f0 : ℂ) + (f1 : ℂ) * (Real.pi : ℂ) +
            (f2 : ℂ) * ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) := by
        exact_mod_cast ht3_eq
      rw [hcast]
      exact (hmemAlg _ (G2.add_mem (G2.algebraMap_mem f0)
        (G2.mul_mem (G2.algebraMap_mem f1) hpiG))).add
        ((hmemAlg _ (G2.algebraMap_mem f2)).mul hw2_alg)
    have hw4_alg : IsAlgebraic ↥G2 ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) := by
      rw [hN]
      exact hmemAlg _ (G2.intCast_mem N)
    have hI_alg : IsAlgebraic ↥G2 Complex.I := isAlgebraic_I.tower_top ↥G2
    have halg4 : ∀ x ∈ Set.range (PiTower.piTowerExponents 4) ∪
        Set.range (fun i => ((complexExpUnit (PiTower.piTowerExponents 4 i) : ℂˣ) : ℂ)),
        IsAlgebraic ↥G2 x := by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact hI_alg.mul (hmemAlg _ hpiG)
        · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using hmemAlg _ hlogG
        · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
            hmemAlg _ (G2.mul_mem hpiG hlogG)
        · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
            hw2_alg.mul (hmemAlg _ hlogG)
        · simpa [PiTower.piTowerExponents, PiTower.piSchanuelExponents] using
            hw3_alg.mul (hmemAlg _ hlogG)
      · change IsAlgebraic ↥G2 (Complex.exp (PiTower.piSchanuelExponents 4 i))
        fin_cases i
        · rw [PiTower.exp_piSchanuelExponents_zero]
          exact hmemAlg _ (G2.neg_mem G2.one_mem)
        · rw [PiTower.exp_piSchanuelExponents_succ 4 0 (by decide)]
          simpa using hmemAlg _ hpiG
        · rw [PiTower.exp_piSchanuelExponents_succ 4 1 (by decide)]
          exact hw2_alg
        · rw [PiTower.exp_piSchanuelExponents_succ 4 2 (by decide)]
          exact hw3_alg
        · rw [PiTower.exp_piSchanuelExponents_succ 4 3 (by decide)]
          exact hw4_alg
    have htr4_le2 : Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) ≤
        ((2 : ℕ) : Cardinal) := by
      have h := trdeg_tupleSet_le_of_isAlgebraic complexExpUnit (PiTower.piTowerExponents 4) g2 halg4
      rw [trdeg_adjoin_algCl_eq] at h
      rwa [piTowerSubspace4, trdeg_piTowerSubspace_eq_tuple 4]
    have h4_le3 : ((4 : ℕ) : Cardinal) ≤ ((2 : ℕ) : Cardinal) + 1 :=
      (Nat.cast_le.mpr hge4).trans (hdef1.trans (add_le_add_left htr4_le2 1))
    have hnat : (4 : ℕ) ≤ 3 := by exact_mod_cast h4_le3
    omega
  · -- Generic branch: `^3 π ∉ W₃`, so `finrank V₄ = finrank V₃ + 1` while `trdeg V₄ ≤ trdeg V₃`!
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
    have hfin_succ : Module.finrank ℚ piTowerSubspace4 = Module.finrank ℚ piTowerSubspace3 + 1 := by
      omega
    -- Show `ℚ(piTowerExponents 4 ∪ exp ∘ piTowerExponents 4) ≤ ℚ(piTowerExponents 3 ∪ exp ∘ piTowerExponents 3)`.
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
    -- `trdeg V₃ ≤ 8 < ℵ₀`, so cancel cardinals cleanly as naturals.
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

/-- **Complete Implication Chain for `PiTowerRelativeSchanuel4`:**
`PiTowerSubspaceSchanuel4 → PiTowerRelativeSchanuel4 → ¬ ∃ N : ℤ, tetration Real.pi 4 = N`. -/
theorem subspace_to_relative_to_not_int_tet4 :
    (PiTowerSubspaceSchanuel4 → PiTowerRelativeSchanuel4) ∧
    (PiTowerRelativeSchanuel4 → ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) :=
  ⟨subspace_schanuel4_implies_relative_schanuel4, relative_schanuel4_implies_not_int_tet4⟩

/-- Helper: in any `ℚ`-algebra `K` that is a field, if `![a, b, c, d]` is algebraically independent
over `ℚ`, then `d` is transcendental over `ℚ(a, b, c)`. -/
theorem not_isAlgebraic_over_three_of_algIndep_four {K : Type} [Field K] [CharZero K]
    {a b c d : K} (hind : AlgebraicIndependent ℚ ![a, b, c, d]) :
    ¬ IsAlgebraic ↥(IntermediateField.adjoin ℚ ({a, b, c} : Set K)) d := by
  intro halg
  let F3 := IntermediateField.adjoin ℚ ({a, b, c} : Set K)
  let F4 := IntermediateField.adjoin ℚ (Set.range ![a, b, c, d])
  let fK : Fin 4 → F4 := fun i =>
    ⟨![a, b, c, d] i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hfK_ind : AlgebraicIndependent ℚ fK := by
    rw [algebraicIndependent_iff] at hind ⊢
    intro P hP
    apply hind P
    have hcomp : F4.val.comp (MvPolynomial.aeval fK) = MvPolynomial.aeval ![a, b, c, d] :=
      MvPolynomial.algHom_ext fun i => by simp [fK]
    have h1 := congrArg (fun φ => φ P) hcomp
    change F4.val (MvPolynomial.aeval fK P) = MvPolynomial.aeval ![a, b, c, d] P at h1
    rw [← h1, hP, map_zero]
  have h4_le : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F4 := by
    simpa using hfK_ind.cardinalMk_le_trdeg
  have halg_F4 : ∀ x ∈ Set.range ![a, b, c, d], IsAlgebraic ↥F3 x := by
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact isAlgebraic_algebraMap (R := ↥F3) (A := K)
        ⟨a, IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)⟩
    · exact isAlgebraic_algebraMap (R := ↥F3) (A := K)
        ⟨b, IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl rfl))⟩
    · exact isAlgebraic_algebraMap (R := ↥F3) (A := K)
        ⟨c, IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr rfl))⟩
    · exact halg
  have hF4_le_F3 : Algebra.trdeg ℚ F4 ≤ Algebra.trdeg ℚ F3 :=
    trdeg_adjoin_le_of_forall_isAlgebraic F3 halg_F4
  have hF3_set : ({a, b, c} : Set K) = Set.range ![a, b, c] := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hF3_le3 : Algebra.trdeg ℚ F3 ≤ ((3 : ℕ) : Cardinal) := by
    dsimp only [F3]
    rw [trdeg_adjoin_eq_of_set_eq hF3_set]
    exact (trdeg_adjoin_le_card (Set.range ![a, b, c])).trans
      (by simpa using Cardinal.mk_range_le (f := ![a, b, c]))
  have h43 : (4 : ℕ) ≤ 3 := by exact_mod_cast (h4_le.trans (hF4_le_F3.trans hF3_le3))
  omega

/-- **Chain Step 1 (Pure `(^4 π, ^3 π, log π, π)` Form):
`PiTowerSubspaceSchanuel4 → PiTowerTopFourRelation`.** -/
theorem subspace_schanuel4_implies_topFourRelation
    (hsub : PiTowerSubspaceSchanuel4) :
    PiTowerTopFourRelation := by
  intro _
  have hind5 := piTowerSubspaceSchanuel4_iff_algIndep_five.mp hsub
  let idx : Fin 4 → Fin 5 := ![1, 0, 3, 4]
  have hidx : Function.Injective idx := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp [idx] at hij
  have hind4 := hind5.comp idx hidx
  have heq : (![Real.log Real.pi, Real.pi, PiTower.tetration Real.pi 2,
      PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4] ∘ idx) =
      ![Real.pi, Real.log Real.pi, PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4] := by
    ext i; fin_cases i <;> rfl
  rw [heq] at hind4
  exact not_isAlgebraic_over_three_of_algIndep_four hind4

/-- **Chain Step 2 (Pure `(^4 π, ^3 π, log π, π)` Form):
`PiTowerTopFourRelation → ¬ ∃ N : ℤ, tetration Real.pi 4 = N`.**
Uses `ConditionalReductions.tet4_int_implies_irrational_tet3` unconditionally to discharge
`(¬ ∃ q : ℚ, q = ^3 π)` under `^4 π = N`. -/
theorem topFourRelation_implies_not_int_tet4
    (htop : PiTowerTopFourRelation) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  have hirr3 : Irrational (PiTower.tetration Real.pi 3) :=
    PiTower.tet4_int_implies_irrational_tet3 ⟨N, hN⟩
  have hnot_rat : ¬ ∃ q : ℚ, (q : ℝ) = PiTower.tetration Real.pi 3 := hirr3
  apply htop hnot_rat
  rw [hN]
  let F := IntermediateField.adjoin ℚ
    ({Real.pi, Real.log Real.pi, PiTower.tetration Real.pi 3} : Set ℝ)
  exact isAlgebraic_algebraMap (R := ↥F) (A := ℝ) ⟨(N : ℝ), F.intCast_mem N⟩

/-- **Complete Implication Chain for `PiTowerTopFourRelation`:**
`PiTowerSubspaceSchanuel4 → PiTowerTopFourRelation → ¬ ∃ N : ℤ, tetration Real.pi 4 = N`. -/
theorem subspace_to_topFourRelation_to_not_int_tet4 :
    (PiTowerSubspaceSchanuel4 → PiTowerTopFourRelation) ∧
    (PiTowerTopFourRelation → ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) :=
  ⟨subspace_schanuel4_implies_topFourRelation, topFourRelation_implies_not_int_tet4⟩

/-! ## Section 4: Complete Lock-1 Model Separations (`h = 2`, `h = 3`, and `h = 4` = `T4.2`) -/

private theorem isAlgebraic_i_of_sq_eq_neg_one {K : Type} [Field K] [CharZero K]
    {i_K : K} (hi : i_K ^ (2 : ℕ) = -1) : IsAlgebraic ℚ i_K :=
  IsAlgebraic.of_pow (n := 2) two_pos (by
    rw [hi]
    exact (isAlgebraic_one (R := ℚ) (A := K)).neg)

/-- Homomorphism transfer for `ExpFieldRelativeSchanuelStep` / `ExpFieldSubspaceSchanuelAt` in any
characteristic-zero field `(K, E)`: `trdeg_ℚ ℚ(V ∪ E '' V) = trdeg_{ℚ̄} ℚ̄(expGraphSet E V)`. -/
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

/-- **Separation 1 (`h = 2` Lock-1 Model: Neither `ExpFieldRelativeSchanuelStep` Nor
`TopFourTowerRelation` Implies `π^π ∉ ℚ`!):**
Unconditionally, there exists an algebraically closed exponential field `(K, E)` with
`E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, `E ℓ = π_K`, and **`w₂ = E(π_K * ℓ) = 2 ∈ ℚ`**
(`π_K^{π_K} = 2 ∈ ℚ`!), together with `w₃ = E(w₂ * ℓ)` and `w₄ = E(w₃ * ℓ)`, in which:
- `ExpFieldSubspaceSchanuelAt K E V₄` (Round 2 / `PiTowerSubspaceSchanuel4`) **FAILS**,
- **BOTH** `ExpFieldRelativeSchanuelStep K E V₃ V₄` (`H_mid`) **AND**
  `TopFourTowerRelation π_K ℓ w₃ w₄` **HOLD**, and `¬ ∃ N : ℤ, w₄ = N`! -/
theorem h_mid_holds_in_tet2_rational_model :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ w₄ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = w₄ ∧
      w₂ = (2 : K) ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      ¬ ExpFieldSubspaceSchanuelAt K E V₄ ∧
      ExpFieldRelativeSchanuelStep K E V₃ V₄ ∧
      TopFourTowerRelation π_K ℓ w₃ w₄ ∧
      (¬ ∃ N : ℤ, w₄ = (N : K)) := by
  obtain ⟨K, i1, i2, i3, _, E, i_K, g, D₀, h0, hadd, _, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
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
    dsimp only [w₃]
    rw [h2l, hadd, Units.val_mul, hE1, sq]
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  have hD_eq : D₀ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ]) := by
    rw [hD]
    congr 1; ext x; simp only [Set.mem_range]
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
  -- Identify `V₃ = D₀` (since `w₂ * ℓ = 2 • ℓ ∈ D₀`).
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ])
  have hV3_eq_D : V₃ = D₀ := by
    rw [hD_eq]
    apply le_antisymm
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
  -- Compute `trdeg V₃ = 2`: `3 ≤ trdeg V₃ + 1` (by `hS1`) and `trdeg V₃ ≤ trdeg ℚ(g) ≤ 2`.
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
  have htrD_eq2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((D₀ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (D₀ : Set K))) =
      ((2 : ℕ) : Cardinal) := by
    have hge := hS1 D₀ inferInstance
    rw [hrankD, ← trdeg_subspace_image_eq_algCl E D₀] at hge
    have hnot : ¬ ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((D₀ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (D₀ : Set K))) := by
      intro h3
      have : (3 : ℕ) ≤ 2 := by exact_mod_cast (h3.trans htrD_le2)
      omega
    have hadd1 := cardinal_add_one_eq_of_le_of_not_le hge hnot
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt htrD_le2 (Cardinal.natCast_lt_aleph0))
    rw [hm] at hadd1 ⊢
    have hm_eq : m + 1 = 3 := by exact_mod_cast hadd1
    exact_mod_cast (show m = 2 by omega)
  -- Show `lam₄' = ![i_K * π_K, ℓ, π_K * ℓ, w₃ * ℓ]` is `ℚ`-linearly independent by squaring!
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
    -- Extract `c 0 = 0` from the `X₀^0 X₁^2` coefficient in `MvPolynomial (Fin 2) ℚ`!
    let P : MvPolynomial (Fin 2) ℚ :=
      (MvPolynomial.C (c 1) + MvPolynomial.C (c 2) * MvPolynomial.X 1 +
        MvPolynomial.C (c 3) * MvPolynomial.X 1 ^ (2 : ℕ)) ^ (2 : ℕ) *
        MvPolynomial.X 0 ^ (2 : ℕ) +
      MvPolynomial.C (c 0 ^ (2 : ℕ)) * MvPolynomial.X 1 ^ (2 : ℕ)
    have hP_eval : MvPolynomial.aeval g P = 0 := by
      simp only [P, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      exact hsq_eq
    have hP_zero : P = 0 := (algebraicIndependent_iff.mp hg_ind) P hP_eval
    -- Evaluate `P` at `X 0 ↦ 0, X 1 ↦ 1` in `ℚ`: `(0 + c 0 ^ 2 * 1) = 0`!
    have hev01 := congrArg (MvPolynomial.eval ![0, 1]) hP_zero
    simp only [P, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_zero] at hev01
    have hc0_sq : c 0 ^ (2 : ℕ) = 0 := by linarith
    have hc0 : c 0 = 0 := sq_eq_zero_iff.mp hc0_sq
    -- Now evaluate `(c 1 + c 2 * X 1 + c 3 * X 1 ^ 2) * X 0` via univariate polynomial in `π_K`!
    have hℓ_ne : ℓ ≠ 0 := by
      intro hℓ0
      have htr0 : Transcendental ℚ ℓ := hg_ind.transcendental 0
      exact htr0 (hℓ0 ▸ isAlgebraic_zero)
    rw [hc0, Rat.cast_zero, zero_mul, zero_add] at hsum
    have hpoly_pi : (c 1 : K) + (c 2 : K) * π_K + (c 3 : K) * π_K ^ (2 : ℕ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_right hℓ_ne
    let Qp : Polynomial ℚ :=
      Polynomial.C (c 1) + Polynomial.C (c 2) * Polynomial.X +
        Polynomial.C (c 3) * Polynomial.X ^ (2 : ℕ)
    have hQp_eval : Polynomial.aeval π_K Qp = 0 := by
      simpa [Qp] using hpoly_pi
    have hQp_zero : Qp = 0 := by
      by_contra hne
      exact hπ ⟨Qp, hne, hQp_eval⟩
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) hQp_zero
      simpa [Qp] using h
    have hc2 : c 2 = 0 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) hQp_zero
      simpa [Qp] using h
    have hc3 : c 3 = 0 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 2) hQp_zero
      simpa [Qp] using h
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
  -- Compute `trdeg V₄ = 3`: `4 ≤ trdeg V₄ + 1` (by `hS1`) and `trdeg V₄ ≤ trdeg ℚ(π_K, ℓ, w₄) ≤ 3`.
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
        · change IsAlgebraic ↥G3 ((E (w₃ * ℓ) : Kˣ) : K)
          exact hmemAlg _ hw4_3
    have h1 := trdeg_adjoin_le_of_forall_isAlgebraic G3 halg4'
    have h2 := trdeg_expGraphSet_span_eq E h0 hadd lam₄'
    rw [← hV4_eq, ← trdeg_subspace_image_eq_algCl E V₄, trdeg_adjoin_algCl_eq] at h2
    rwa [h2]
  have hG3_le3 : Algebra.trdeg ℚ G3 ≤ ((3 : ℕ) : Cardinal) :=
    (trdeg_adjoin_le_card (Set.range g3)).trans
      (by simpa using Cardinal.mk_range_le (f := g3))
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
  -- Deduce `AlgebraicIndependent ℚ ![π_K, ℓ, w₄]`, hence `TopFourTowerRelation π_K ℓ w₃ w₄`!
  have h3_le_G3 : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ G3 := htr4_ge3.trans htr4_le_G3
  have hg3_ind : AlgebraicIndependent ℚ g3 := by
    let fK : Fin 3 → G3 := fun i => ⟨g3 i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have htop : (IntermediateField.adjoin ℚ (Set.range fK) : IntermediateField ℚ G3) = ⊤ := by
      ext ⟨x, hx⟩; simp only [IntermediateField.mem_top, iff_true]
      have hsub : G3 ≤ (IntermediateField.adjoin ℚ (Set.range fK)).map G3.val := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y ⟨i, rfl⟩
        exact ⟨fK i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
      obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hsub hx
      have hxy : (⟨y, hy⟩ : G3) = ⟨x, hx⟩ := Subtype.ext hy_eq
      rwa [← hxy]
    have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) G3 := by
      constructor; intro x
      have hx_mem : x ∈ IntermediateField.adjoin ℚ (Set.range fK) := by rw [htop]; trivial
      rw [IntermediateField.mem_adjoin_iff_div] at hx_mem
      rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
      by_cases hb0 : b = 0
      · simp [hb0, isAlgebraic_zero]
      · have ha_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) a :=
          isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range fK)) (A := G3) ⟨a, ha⟩
        have hbinv : IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) b⁻¹ := by
          refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, by simp [hb0]⟩
          intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin ℚ (Set.range fK)) => p.coeff 0) h0
          simp at h1
        simpa [div_eq_mul_inv] using ha_alg.mul hbinv
    have hle' : #(Fin 3) ≤ Algebra.trdeg ℚ G3 := by simpa using h3_le_G3
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ fK hle').1.map'
      (f := G3.val) G3.val.injective
  have hTop : TopFourTowerRelation π_K ℓ w₃ w₄ := by
    intro _ halg_w4
    -- `ℚ(π_K, ℓ, w₃) = ℚ(π_K, ℓ)` since `w₃ = π_K ^ 2`, contradicting `AlgebraicIndependent ℚ ![π_K, ℓ, w₄]`!
    have hF_eq : IntermediateField.adjoin ℚ ({π_K, ℓ, w₃} : Set K) =
        IntermediateField.adjoin ℚ ({π_K, ℓ} : Set K) := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro x (rfl | rfl | rfl)
        · exact IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)
        · exact IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
        · rw [hw3_sq]
          exact pow_mem (IntermediateField.subset_adjoin ℚ ({π_K, ℓ} : Set K) (Or.inl rfl)) 2
      · exact IntermediateField.adjoin.mono ℚ _ _ fun x hx =>
          hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
    rw [hF_eq] at halg_w4
    let F2 := IntermediateField.adjoin ℚ ({π_K, ℓ} : Set K)
    have hG3_le_F2 : Algebra.trdeg ℚ G3 ≤ Algebra.trdeg ℚ F2 := by
      refine trdeg_adjoin_le_of_forall_isAlgebraic F2 ?_
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact isAlgebraic_algebraMap (R := ↥F2) (A := K)
          ⟨π_K, IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)⟩
      · exact isAlgebraic_algebraMap (R := ↥F2) (A := K)
          ⟨ℓ, IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)⟩
      · exact halg_w4
    have hF2_le2 : Algebra.trdeg ℚ F2 ≤ ((2 : ℕ) : Cardinal) := by
      have hset : ({π_K, ℓ} : Set K) = Set.range ![π_K, ℓ] := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i; exact Or.inl rfl; exact Or.inr rfl
      dsimp only [F2]
      rw [trdeg_adjoin_eq_of_set_eq hset]
      exact (trdeg_adjoin_le_card _).trans (by simpa using Cardinal.mk_range_le (f := ![π_K, ℓ]))
    have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast (h3_le_G3.trans (hG3_le_F2.trans hF2_le2))
    omega
  have hnot_sub4 : ¬ ExpFieldSubspaceSchanuelAt K E V₄ := by
    unfold ExpFieldSubspaceSchanuelAt
    rw [hrank4, htr4_eq3]
    intro h43
    have : (4 : ℕ) ≤ 3 := by exact_mod_cast h43
    omega
  have hrel_step : ExpFieldRelativeSchanuelStep K E V₃ V₄ := by
    unfold ExpFieldRelativeSchanuelStep
    rw [hrank4, htr4_eq3, hV3_eq_D, hrankD, htrD_eq2]
    exact ⟨by norm_num, by norm_num⟩
  have hnot_int4 : ¬ ∃ N : ℤ, w₄ = (N : K) := by
    rintro ⟨N, hNw4⟩
    have hw4_tr : Transcendental ℚ w₄ := hg3_ind.transcendental 2
    exact hw4_tr (by rw [hNw4]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))
  exact ⟨K, i1, i2, i3, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hi, hπ,
    hE0, hE1, hE2, rfl, rfl, rfl, rfl, rfl, hnot_sub4, hrel_step, hTop, hnot_int4⟩

/-- **Separation 2 (`h = 3` Lock-1 Model: Neither `ExpFieldRelativeSchanuelStep` Nor
`TopFourTowerRelation` Implies `^3 π ∉ ℚ̄`!):**
Unconditionally, there exists an algebraically closed exponential field `(K, E)` with
`E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, `E ℓ = π_K`, `E(π_K * ℓ) = w₂`, and
**`w₃ = E(w₂ * ℓ) = 2 ∈ ℤ ⊆ ℚ̄`** (`IsAlgebraic ℚ w₃`, so `^3 π ∉ ℚ̄` is FALSE!), together with
`w₄ = E(w₃ * ℓ) = π_K ^ 2`, in which:
- `ExpFieldSubspaceSchanuelAt K E V₄` (Round 2 / `PiTowerSubspaceSchanuel4`) **FAILS**,
- **BOTH** `ExpFieldRelativeSchanuelStep K E V₃ V₄` (`H_mid`) **AND**
  `TopFourTowerRelation π_K ℓ w₃ w₄` **HOLD**, and `¬ ∃ N : ℤ, w₄ = N`! -/
theorem h_mid_holds_in_tet3_algebraic_model :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ w₄ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = w₄ ∧
      IsAlgebraic ℚ w₃ ∧ w₃ = (2 : K) ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      ¬ ExpFieldSubspaceSchanuelAt K E V₄ ∧
      ExpFieldRelativeSchanuelStep K E V₃ V₄ ∧
      TopFourTowerRelation π_K ℓ w₃ w₄ ∧
      (¬ ∃ N : ℤ, w₄ = (N : K)) := by
  obtain ⟨K, i1, i2, i3, _, E, i_K, g, D₀, h0, hadd, _, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core 1 2 (by omega)
  let ℓ : K := g 0
  let π_K : K := g 1
  let w₂ : K := g 2
  let w₃ : K := (2 : K)
  let w₄ : K := ((E (w₃ * ℓ) : Kˣ) : K)
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    simpa [towerY, towerEv, towerXn, π_K] using hEv 0
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 1
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K, w₂] using hEv 2
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ := by
    simpa [towerY, towerEv, towerXn, ℓ, w₂, w₃] using hEv 3
  have hw4_sq : w₄ = π_K ^ (2 : ℕ) := by
    have h2l : w₃ * ℓ = ℓ + ℓ := by dsimp only [w₃]; ring
    dsimp only [w₄]
    rw [h2l, hadd, Units.val_mul, hE1, sq]
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ])
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ])
  have hV3_eq_D : V₃ = D₀ := by
    dsimp only [V₃]
    rw [hD]
    congr 1; ext x; simp only [Set.mem_range]
    constructor <;> rintro ⟨j, rfl⟩ <;> fin_cases j
    · exact ⟨0, by simp [towerY, towerXn, π_K]⟩
    · exact ⟨1, by simp [towerY, towerXn, ℓ]⟩
    · exact ⟨2, by simp [towerY, towerXn, ℓ, π_K]⟩
    · exact ⟨3, by simp [towerY, towerXn, ℓ, w₂]⟩
    · exact ⟨0, by simp [towerY, towerXn, π_K]⟩
    · exact ⟨1, by simp [towerY, towerXn, ℓ]⟩
    · exact ⟨2, by simp [towerY, towerXn, ℓ, π_K]⟩
    · exact ⟨3, by simp [towerY, towerXn, ℓ, w₂]⟩
  -- Since `w₃ = 2`, `w₃ * ℓ = 2 • ℓ ∈ V₃`, so `V₄ = V₃ = D₀`!
  have hV4_eq_V3 : V₄ = V₃ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
      · change (2 : K) * ℓ ∈ V₃
        have hsmul : (2 : ℚ) • ℓ = (2 : K) * ℓ := by simp [Rat.smul_def]
        rw [← hsmul]
        exact Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span ⟨1, rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hrankD : Module.finrank ℚ D₀ = 4 := by
    rw [hD, finrank_span_eq_card hy_ind, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hD_ne : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨towerY i_K g 0, hD ▸ Submodule.subset_span ⟨0, rfl⟩, hy_ind.ne_zero 0⟩
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD_ne hpred
  -- Upper bound `trdeg D₀ ≤ trdeg ℚ(g) ≤ 3`.
  have htrD_le3 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((D₀ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (D₀ : Set K))) ≤
      ((3 : ℕ) : Cardinal) := by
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
        · simpa [towerY, towerXn] using hmemAlg _ (G.mul_mem
            (IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩)
            (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩))
      · fin_cases j
        · change IsAlgebraic ↥G ((E (towerY i_K g 0) : Kˣ) : K)
          rw [hEv 0]; simpa [towerEv] using hmemAlg _ (G.neg_mem G.one_mem)
        · change IsAlgebraic ↥G ((E (towerY i_K g 1) : Kˣ) : K)
          rw [hEv 1]; simpa [towerEv, towerXn] using
            hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
        · change IsAlgebraic ↥G ((E (towerY i_K g 2) : Kˣ) : K)
          rw [hEv 2]; simpa [towerEv, towerXn] using
            hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩)
        · change IsAlgebraic ↥G ((E (towerY i_K g 3) : Kˣ) : K)
          rw [hEv 3]; simpa [towerEv] using hmemAlg _ (G.natCast_mem 2)
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E (towerY i_K g) g halg_y
    rw [← trdeg_expGraphSet_span_eq E h0 hadd (towerY i_K g), ← hD,
      ← trdeg_subspace_image_eq_algCl E D₀] at h1
    exact h1
  have hnot_sub4 : ¬ ExpFieldSubspaceSchanuelAt K E V₄ := by
    unfold ExpFieldSubspaceSchanuelAt
    rw [hV4_eq_V3, hV3_eq_D, hrankD]
    intro h4_le
    have : (4 : ℕ) ≤ 3 := by exact_mod_cast (h4_le.trans htrD_le3)
    omega
  have hrel_step : ExpFieldRelativeSchanuelStep K E V₃ V₄ := by
    unfold ExpFieldRelativeSchanuelStep
    rw [hV4_eq_V3, hV3_eq_D]
    refine ⟨?_, le_rfl⟩
    have hge := hS1 D₀ inferInstance
    simpa [← trdeg_subspace_image_eq_algCl E D₀] using hge
  have hTop : TopFourTowerRelation π_K ℓ w₃ w₄ := fun hnot_rat =>
    absurd ⟨(2 : ℚ), by dsimp only [w₃]; norm_num⟩ hnot_rat
  have hw3_alg : IsAlgebraic ℚ w₃ := by
    dsimp only [w₃]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (2 : ℚ))
  have hnot_int4 : ¬ ∃ N : ℤ, w₄ = (N : K) := by
    rintro ⟨N, hNw4⟩
    apply hπ.pow two_pos
    rw [← hw4_sq, hNw4]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))
  exact ⟨K, i1, i2, i3, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hi, hπ,
    hE0, hE1, hE2, hE3, rfl, hw3_alg, rfl, rfl, rfl, hnot_sub4, hrel_step, hTop, hnot_int4⟩

/-- **Separation 3 (Bearing Check in Lock-1 Model `T4.2`, `CLAUDE.md` §6.3):**
For EVERY integer `N ≥ 2`, in the `T4.2` height-4 Lock-1 barrier model (`^4 π_K = N`),
**BOTH** `ExpFieldRelativeSchanuelStep K E V₃ V₄` (`H_mid`) **AND** `TopFourTowerRelation π_K ℓ w₃ w₄`
**FAIL** (`5 + 4 = 9 ≰ 8 = 4 + 4` and `w₃` is transcendental while `w₄ = N ∈ ℚ`). -/
theorem lock1_t4_2_violates_both_h_mid (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧
      ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ ∧
      ¬ TopFourTowerRelation π_K ℓ w₃ (N : K) := by
  obtain ⟨K, i1, i2, i3, _, E, i_K, g, D₀, h0, hadd, _, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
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
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  let lam₅ : Fin 5 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]
  have hy_eq : towerY i_K g = lam₅ := by
    ext j; fin_cases j <;> simp [lam₅, towerY, towerXn, ℓ, π_K, w₂, w₃]
  have hlam5_li : LinearIndependent ℚ lam₅ := hy_eq ▸ hy_ind
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range lam₅)
  have hV4_eq_D : V₄ = D₀ := by rw [hD, hy_eq]
  have hrank4 : Module.finrank ℚ V₄ = 5 := by
    rw [finrank_span_eq_card hlam5_li, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by rw [← hV4_eq_D]; omega)
  have hD_ne : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨lam₅ 0, hV4_eq_D ▸ Submodule.subset_span ⟨0, rfl⟩, hlam5_li.ne_zero 0⟩
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD_ne hpred
  let lam₃ : Fin 4 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]
  have hlam3_comp : lam₃ = lam₅ ∘ Fin.castSucc := by
    ext j; fin_cases j <;> rfl
  have hlam3_li : LinearIndependent ℚ lam₃ := by
    rw [hlam3_comp]
    exact hlam5_li.comp Fin.castSucc (Fin.castSucc_injective 4)
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range lam₃)
  have hrank3 : Module.finrank ℚ V₃ = 4 := by
    rw [finrank_span_eq_card hlam3_li, Fintype.card_fin]
  have : FiniteDimensional ℚ V₃ := Module.finite_of_finrank_pos (by omega)
  -- `¬ D₀ ≤ V₃` since `finrank D₀ = 5 > 4 = finrank V₃`, so `V₃` has `trdeg ≥ 4`!
  have hnot_D_le_V3 : ¬ D₀ ≤ V₃ := by
    intro hle
    have hfin := Submodule.finrank_mono hle
    rw [← hV4_eq_D, hrank4, hrank3] at hfin
    omega
  have htr3_ge4 : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₃ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃ : Set K))) := by
    have hP := hpred V₃ inferInstance hnot_D_le_V3
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar at hP
    rw [← Module.finrank_eq_rank ℚ V₃, hrank3, ← trdeg_subspace_image_eq_algCl E V₃] at hP
    exact hP
  -- Upper bound `trdeg V₄ ≤ trdeg ℚ(g) ≤ 4`.
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have hialgG : IsAlgebraic ↥G i_K := (isAlgebraic_i_of_sq_eq_neg_one hi).tower_top ↥G
  have halg5 : ∀ x ∈ Set.range lam₅ ∪ Set.range (fun i => ((E (lam₅ i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact hialgG.mul (hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩))
      · exact hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
      · exact hmemAlg _ (G.mul_mem (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
          (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩))
      · exact hmemAlg _ (G.mul_mem (IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩)
          (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩))
      · exact hmemAlg _ (G.mul_mem (IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩)
          (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩))
    · fin_cases j
      · change IsAlgebraic ↥G ((E (i_K * π_K) : Kˣ) : K)
        rw [hE0]; exact hmemAlg _ (G.neg_mem G.one_mem)
      · change IsAlgebraic ↥G ((E ℓ : Kˣ) : K)
        rw [hE1]; exact hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
      · change IsAlgebraic ↥G ((E (π_K * ℓ) : Kˣ) : K)
        rw [hE2]; exact hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩)
      · change IsAlgebraic ↥G ((E (w₂ * ℓ) : Kˣ) : K)
        rw [hE3]; exact hmemAlg _ (IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩)
      · change IsAlgebraic ↥G ((E (w₃ * ℓ) : Kˣ) : K)
        rw [hE4]; exact hmemAlg _ (G.intCast_mem N)
  have htr4_le4 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) ≤
      ((4 : ℕ) : Cardinal) := by
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam₅ g halg5
    rwa [← trdeg_expGraphSet_span_eq E h0 hadd lam₅, ← trdeg_subspace_image_eq_algCl E V₄] at h1
  have hnot_rel : ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ := by
    rintro ⟨_, hstep⟩
    rw [hrank4, hrank3] at hstep
    have h98 : ((5 : ℕ) : Cardinal) + ((4 : ℕ) : Cardinal) ≤
        ((4 : ℕ) : Cardinal) + ((4 : ℕ) : Cardinal) :=
      (add_le_add_right htr3_ge4 _).trans (hstep.trans (add_le_add_right htr4_le4 _))
    have : (9 : ℕ) ≤ 8 := by exact_mod_cast h98
    omega
  have hnot_top : ¬ TopFourTowerRelation π_K ℓ w₃ (N : K) := by
    intro htop
    have hw3_tr : Transcendental ℚ w₃ := hg_ind.transcendental 3
    have hnot_rat : ¬ ∃ q : ℚ, (q : K) = w₃ := by
      rintro ⟨q, hq⟩
      exact hw3_tr (hq ▸ isAlgebraic_algebraMap (R := ℚ) (A := K) q)
    apply htop hnot_rat
    let F := IntermediateField.adjoin ℚ ({π_K, ℓ, w₃} : Set K)
    exact isAlgebraic_algebraMap (R := ↥F) (A := K) ⟨(N : K), F.intCast_mem N⟩
  exact ⟨K, i1, i2, i3, E, i_K, π_K, ℓ, w₂, w₃, V₃, V₄, h0, hadd, hi, hπ,
    hE0, hE1, hE2, hE3, hE4, rfl, rfl, hS1, hnot_rel, hnot_top⟩

end PiTower.Staging.W2A1IpiNecessity
