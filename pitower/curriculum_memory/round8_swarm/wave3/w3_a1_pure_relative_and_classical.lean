import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.HeightUniformBarrierAndNivenExp

/-!
# Round 8 Wave 3 (`w3_a1_pure_relative_and_classical`): Necessity of `δ(V₄) ≥ -1`, Degenerate-Branch Audit, Strict Weakening via 3-Tuple Schanuel, and Classical Conjecture Lock-1 Sweep

Track A (`tet4_pi`), Niche `N1_backward_reduction`.

Settles three interlocking structural questions in `PiTower.Staging.W3A1PureRelative`:

1. **Goal 1 — Exact Role of `δ(V₄) ≥ -1` in `PiTowerRelativeSchanuel4` & Strict Weakening (Sections 1–2):**
   - Defines `PureRelativePredimStep4` (`finrank V₄ + trdeg V₃ ≤ finrank V₃ + trdeg V₄` alone,
     dropping `δ(V₄) ≥ -1` from Wave 2's `PiTowerRelativeSchanuel4`).
   - `pureRelativePredimStep4_and_tet3_not_mem_span_implies_not_int_tet4`: proves cleanly that
     `PureRelativePredimStep4 ∧ (^3 π ∉ span_ℚ {1, π, ^2 π}) → ¬ ∃ N : ℤ, tetration Real.pi 4 = N`
     (while `tet3_mem_span_in_h3_model_with_relative_schanuel` shows `PiTowerRelativeSchanuel4`
     does NOT imply `^3 π ∉ span_ℚ {1, π, ^2 π}`, making that conjunction incomparable with
     `PiTowerRelativeSchanuel4`).
   - `unconditional_degenerate_tet4_model_pureRelative_holds_defect_minus_two`: constructs
     unconditionally for EVERY integer `N ≥ 2` a countable algebraically closed characteristic-zero
     exponential field `(K, E)` with surjective `E`, standard cyclic kernel `2 i_K π_K ℤ`,
     `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, `^4 π_K = N`, and
     `w₃ = π_K + w₂ ∈ span_ℚ {1, π_K, w₂}`, in which `V₄ = V₃`, `finrank ℚ V₄ = 4`,
     `trdeg_ℚ ℚ(V₄ ∪ E(V₄)) = 2` (`δ(V₄) = -2 < -1`), so **`PureRelativePredimStep` HOLDS**
     (`4 + 2 ≤ 4 + 2`) while `δ(V₄) ≥ -1` fails and `^4 π_K = N`! Thus `PureRelativePredimStep4`
     alone cannot refute `^4 π ∈ ℤ` in exponential fields.
   - **Strict Weakening (`PiTowerPureStepAndThreeTuple4`, Section 2):** replacing the 5-generator
     subspace condition `δ(V₄) ≥ -1` by the single 3-tuple Schanuel instance
     `SchanuelAt piTet4ThreeTuple` (`![i π, log π, (^3 π) log π]`, zero mention of `^2 π`) yields
     `PiTowerPureStepAndThreeTuple4 := PureRelativePredimStep4 ∧ SchanuelAt piTet4ThreeTuple`.
     We prove `PiTowerRelativeSchanuel4 → PiTowerPureStepAndThreeTuple4 → ^4 π ∉ ℤ` on `(ℂ, exp)`
     AND separate them unconditionally (`pureStep_and_threeTuple_strictly_weaker_than_relative_model`:
     a `w₂ = √2, w₃ = √3` exponential field with `4 ≤ finrank V₄ = 5` and `trdeg V₄ = 3`, where
     `PiTowerPureStepAndThreeTuple4` HOLDS while `PiTowerRelativeSchanuel4` FAILS).

2. **Goal 2 — Degenerate Branch `^3 π = q₀ + q₁ π + q₂ π^π ∧ ^4 π = N` vs. `FourExponentials` &
   `CoupledPiTowerTrdegTwo` (Section 3):**
   - `degenerate_branch_unconditional_consequences`: proves unconditionally that for EVERY
     `(q₀, q₁, q₂) ∈ ℚ³` (both `q₂ ≠ 0` and `q₂ = 0`), `^3 π = q₀ + q₁ π + q₂ (^2 π)` and
     `^4 π = N` force `3 < N`, `Irrational (^3 π)`, `q₁ ≠ 0 ∨ q₂ ≠ 0`, algebraicity of BOTH
     `^2 π` and `^3 π` over `ℚ(π)`, `trdeg_ℚ ℚ(π, ^2 π, ^3 π, ^4 π) = 1`,
     `trdeg_ℚ ℚ(π, log π, ^2 π, ^3 π, ^4 π) ≤ 2`, and (via `CoupledPiTowerTrdegTwo`) eliminate the
     `π^π` disjunct to force `AlgebraicIndependent ℚ ![π, log π] ∨
     AlgebraicIndependent ℚ ![π, π^(π²)] ∨ AlgebraicIndependent ℚ ![π, π^(π³)]`.
   - `schanuel3_kills_degenerate_branch`: proves `SchanuelAt piTet4ThreeTuple` (`n = 3`) kills the
     degenerate branch completely.
   - `lock1_fourExp_and_coupledTrdegTwo_consistent_with_degenerate_branch`: proves in our
     `w₃ = π_K + w₂` Lock-1 model that `(AIL)` holds, hence **Full Strong Four Exponentials,
     Ordinary Four Exponentials, Five/Six Exponentials, Baker, Gelfond–Schneider, AND
     `AlgebraicIndependent ℚ ![π_K, ℓ]` (`2 ≤ trdeg`)** ALL hold simultaneously with
     `w₃ ∈ span_ℚ {1, π_K, w₂}` and `^4 π_K = N` — so neither Four/Six Exponentials nor
     `CoupledPiTowerTrdegTwo` closes the degenerate branch!

3. **Goal 3 — Classical Conjecture Lock-1 Barrier Sweep (Section 4):**
   - `classical_conjectures_lock1_barrier_tet4_pi`: packages cleanly (reusing `PiTower.Verified`
     without duplicating ELA constructions) that for every `N ≥ 2`, a single countable
     algebraically closed exponential field `(K, E)` with `E(i_K * π_K) = -1`, cyclic kernel
     `2 i_K π_K ℤ`, `Transcendental ℚ π_K`, and `^4 π_K = N` simultaneously satisfies:
     (i) `ExpFieldSchanuelLe K E 4` (zero-defect Schanuel for all `n ≤ 4`),
     (ii) `SatisfiesFourExp K E` (plus `SatisfiesStrongFourExpFull K E`, `SatisfiesSixExp K E`, `AIL`, `LW`),
     (iii) `AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K]` (algebraic independence of `e` and `π`),
     (iv) `SatisfiesSchanuelDefectSubspace K E 1` (Defect-1 Schanuel on all subspaces).
-/

namespace PiTower.Staging.W3A1PureRelative

open scoped Cardinal Polynomial
open PiTower
open PiTower.FrozenRound4
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierModelsSatisfyAil
open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.HeightUniformBarrierAndNivenExp

/-! ## Section 1: `PureRelativePredimStep4`, Generic-Branch Reduction, and the Degenerate `δ(V₄) = -2` Lock-1 Model -/

/-- Height-3 `ℚ`-subspace spanned by `(i * π, log π, π * log π, ^2 π * log π)`. -/
noncomputable def piTowerSubspace3 : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (PiTower.piTowerExponents 3))

/-- Height-4 `ℚ`-subspace spanned by `(i * π, log π, π * log π, ^2 π * log π, ^3 π * log π)`. -/
noncomputable def piTowerSubspace4 : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (PiTower.piTowerExponents 4))

/-- Pure non-negative relative Zilber predimension at the step `V₃ → V₄` in an exponential field
`(K, E)`, WITHOUT any absolute defect bound on `V₄`:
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

/-- Wave 2 relative Schanuel step (`δ(V₄) ≥ -1` together with `ExpFieldPureRelativePredimStep`). -/
def ExpFieldRelativeSchanuelStep (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (V₃ V₄ : Submodule ℚ K) : Prop :=
  ((Module.finrank ℚ V₄ : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) + 1) ∧
  ExpFieldPureRelativePredimStep K E V₃ V₄

/-- **Goal 1 Definition (`PureRelativePredimStep4`):**
Non-negative relative predimension `finrank V₄ + trdeg V₃ ≤ finrank V₃ + trdeg V₄` alone on
`(ℂ, exp)` for `piTowerSubspace3 ≤ piTowerSubspace4`, WITHOUT `δ(V₄) ≥ -1`. -/
def PureRelativePredimStep4 : Prop :=
  ExpFieldPureRelativePredimStep ℂ complexExpUnit piTowerSubspace3 piTowerSubspace4

/-- Concrete Wave 2 `PiTowerRelativeSchanuel4` (`δ(V₄) ≥ -1 ∧ PureRelativePredimStep4`). -/
def PiTowerRelativeSchanuel4 : Prop :=
  ExpFieldRelativeSchanuelStep ℂ complexExpUnit piTowerSubspace3 piTowerSubspace4

/-- Pointwise `n`-tuple zero-defect Schanuel predicate in an abstract exponential field `(K, E)`. -/
def ExpFieldSchanuelAt {K : Type} [Field K] [CharZero K] (E : K → Kˣ)
    {n : ℕ} (lam : Fin n → K) : Prop :=
  LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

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

/-- Direct unfolding of `PureRelativePredimStep4` in terms of `Complex.exp`. -/
theorem pureRelativePredimStep4_iff :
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

/-- `PiTowerRelativeSchanuel4` projects directly to `PureRelativePredimStep4`. -/
theorem relative_schanuel4_implies_pureRelativePredimStep4
    (hrel : PiTowerRelativeSchanuel4) : PureRelativePredimStep4 :=
  hrel.2

/-- **Goal 1A (Generic-Branch Sufficiency of `PureRelativePredimStep4`):**
`PureRelativePredimStep4 ∧ (^3 π ∉ span_ℚ {1, π, ^2 π}) → ¬ ∃ N : ℤ, tetration Real.pi 4 = N`.
No `δ(V₄) ≥ -1` bound is used: `^3 π ∉ span_ℚ {1, π, ^2 π}` forces
`finrank V₄ = finrank V₃ + 1`, while `^4 π = N ∈ ℤ` collapses `trdeg V₄ ≤ trdeg V₃`. -/
theorem pureRelativePredimStep4_and_tet3_not_mem_span_implies_not_int_tet4 :
    PureRelativePredimStep4 ∧
      PiTower.tetration Real.pi 3 ∉
        Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2]) →
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨hstep, hw3⟩ ⟨N, hN⟩
  rw [pureRelativePredimStep4_iff] at hstep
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
  have hfin_succ : Module.finrank ℚ piTowerSubspace4 = Module.finrank ℚ piTowerSubspace3 + 1 := by
    omega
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

/-- **Incomparability Note (`h = 3` Lock-1 Model):**
`ExpFieldRelativeSchanuelStep` (`PiTowerRelativeSchanuel4`) does **NOT** imply
`w₃ ∉ span_ℚ {1, π_K, w₂}`: in the `h = 3` Lock-1 model (`w₃ = 2 = 2 • 1`),
`ExpFieldRelativeSchanuelStep K E V₃ V₄` holds while `w₃ ∈ span_ℚ {1, π_K, w₂}`. -/
theorem tet3_mem_span_in_h3_model_with_relative_schanuel :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ w₄ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = w₄ ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      ExpFieldRelativeSchanuelStep K E V₃ V₄ ∧
      w₃ ∈ Submodule.span ℚ (Set.range ![(1 : K), π_K, w₂]) := by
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
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ])
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ])
  have hV3_eq_D : V₃ = D₀ := by
    dsimp only [V₃]; rw [hD]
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
  have hrel : ExpFieldRelativeSchanuelStep K E V₃ V₄ := by
    unfold ExpFieldRelativeSchanuelStep ExpFieldPureRelativePredimStep
    rw [hV4_eq_V3, hV3_eq_D]
    refine ⟨?_, le_rfl⟩
    have hge := hS1 D₀ inferInstance
    rw [trdeg_adjoin_algCl_eq] at hge
    have hset : PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) D₀ le_top =
        (D₀ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (D₀ : Set K) := by
      ext z; simp [PiTower.FrozenRound4.expGraphSet]
    rwa [trdeg_adjoin_eq_of_set_eq hset] at hge
  have hw3_mem : w₃ ∈ Submodule.span ℚ (Set.range ![(1 : K), π_K, w₂]) := by
    change (2 : K) ∈ Submodule.span ℚ (Set.range ![(1 : K), π_K, w₂])
    have hsmul : (2 : ℚ) • (1 : K) = (2 : K) := by simp [Rat.smul_def]
    rw [← hsmul]
    exact Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span ⟨0, rfl⟩)
  exact ⟨K, i1, i2, i3, E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hi, hπ,
    hE0, hE1, hE2, hE3, rfl, rfl, rfl, hrel, hw3_mem⟩

/-! ### Construction of the Unconditional Degenerate `h = 4`, `δ(V₄) = -2` ELA Model (`w₃ = π_K + w₂`) -/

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

private theorem isAlgebraic_rat_map {K : Type} [Field K] [CharZero K]
    (f : K → ℂ) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfmul : ∀ a b, f (a * b) = f a * f b)
    {x : K} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (f x) := by
  let ψ : K →+* ℂ :=
    { toFun := f, map_one' := hf1, map_mul' := hfmul, map_zero' := hf0, map_add' := hfadd }
  let φ : K →ₐ[ℚ] ℂ :=
    { toFun := f, map_one' := hf1, map_mul' := hfmul,
      map_zero' := hf0, map_add' := hfadd, commutes' := fun q => map_ratCast ψ q }
  rcases hx with ⟨p, hp_ne, hp_eval⟩
  refine ⟨p, hp_ne, ?_⟩
  change Polynomial.aeval (φ x) p = 0
  rw [Polynomial.aeval_algHom_apply φ x p, hp_eval, map_zero]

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

/-- Multiplicative independence / algebraic-value characterization on the rational parameterization
`π_C = ((N : ℂ) - w₂ ^ 2) / w₂`, `w₃ = (N : ℂ) / w₂` (`N ≥ 2`), where `w₂` is transcendental over
`B₀ = algCl ⊥`: if `π_C ^ m₁ * w₂ ^ m₂ * w₃ ^ m₃ = α` with `α ∈ algCl ⊥` and `α ≠ 0`, then
`m₁ = 0 ∧ m₂ = m₃`, and if `α = 1` then `m₃ = 0`. -/
private theorem deg_seed_zpow_relation {N : ℤ} (hN : 2 ≤ N) {w₂ : ℂ}
    (hw₂_tr : Transcendental ↥(algCl (⊥ : IntermediateField ℚ ℂ)) w₂)
    {m₁ m₂ m₃ : ℤ} {α : ℂ}
    (hα_mem : α ∈ algCl (⊥ : IntermediateField ℚ ℂ)) (hα_ne : α ≠ 0)
    (hpow : (((N : ℂ) / w₂ - w₂) ^ m₁) * (w₂ ^ m₂) * (((N : ℂ) / w₂) ^ m₃) = α) :
    m₁ = 0 ∧ m₂ = m₃ ∧ (α = 1 → m₃ = 0) := by
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  have hw₂_ne : w₂ ≠ 0 := fun h0 => hw₂_tr (h0 ▸ isAlgebraic_zero)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hdiff_ne : (N : ℂ) - w₂ ^ (2 : ℕ) ≠ 0 := by
    intro h0
    have hw2_sq : w₂ ^ (2 : ℕ) = (N : ℂ) := (sub_eq_zero.mp h0).symm
    refine hw₂_tr ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C 0 * Polynomial.X -
      Polynomial.C (N : ↥B₀), quad_poly_ne_zero 0 (N : ↥B₀), ?_⟩
    simp [hw2_sq]
  have hπ_eq : (N : ℂ) / w₂ - w₂ = ((N : ℂ) - w₂ ^ (2 : ℕ)) * w₂⁻¹ := by
    field_simp [hw₂_ne]
  have hw3_eq : (N : ℂ) / w₂ = (N : ℂ) * w₂⁻¹ := div_eq_mul_inv _ _
  let k : ℤ := m₂ - m₁ - m₃
  have hcomb : ((N : ℂ) - w₂ ^ (2 : ℕ)) ^ m₁ * (N : ℂ) ^ m₃ * w₂ ^ k = α := by
    rw [hπ_eq, hw3_eq, mul_zpow, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg] at hpow
    have hw_exp : w₂ ^ (-m₁) * w₂ ^ m₂ * w₂ ^ (-m₃) = w₂ ^ k := by
      rw [← zpow_add₀ hw₂_ne, ← zpow_add₀ hw₂_ne]
      congr 1; dsimp only [k]; omega
    calc ((N : ℂ) - w₂ ^ (2 : ℕ)) ^ m₁ * (N : ℂ) ^ m₃ * w₂ ^ k
        = ((N : ℂ) - w₂ ^ (2 : ℕ)) ^ m₁ * (N : ℂ) ^ m₃ *
            (w₂ ^ (-m₁) * w₂ ^ m₂ * w₂ ^ (-m₃)) := by rw [hw_exp]
      _ = ((N : ℂ) - w₂ ^ (2 : ℕ)) ^ m₁ * w₂ ^ (-m₁) * w₂ ^ m₂ *
            ((N : ℂ) ^ m₃ * w₂ ^ (-m₃)) := by ring
      _ = α := hpow
  let posZ : ℤ → ℕ := fun z => z.toNat
  let negZ : ℤ → ℕ := fun z => (-z).toNat
  have zpow_split : ∀ {x : ℂ} (_ : x ≠ 0) (z : ℤ), x ^ z = x ^ posZ z / x ^ negZ z := by
    intro x hx z
    have hz : (posZ z : ℤ) - (negZ z : ℤ) = z := by dsimp only [posZ, negZ]; omega
    conv_lhs => rw [← hz]
    rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]
  rw [zpow_split hdiff_ne m₁, zpow_split hN_ne m₃, zpow_split hw₂_ne k] at hcomb
  have hd1 : ((N : ℂ) - w₂ ^ (2 : ℕ)) ^ negZ m₁ ≠ 0 := pow_ne_zero _ hdiff_ne
  have hd3 : (N : ℂ) ^ negZ m₃ ≠ 0 := pow_ne_zero _ hN_ne
  have hdk : w₂ ^ negZ k ≠ 0 := pow_ne_zero _ hw₂_ne
  have hclear : ((N : ℂ) - w₂ ^ (2 : ℕ)) ^ posZ m₁ * (N : ℂ) ^ posZ m₃ * w₂ ^ posZ k =
      α * (N : ℂ) ^ negZ m₃ * ((N : ℂ) - w₂ ^ (2 : ℕ)) ^ negZ m₁ * w₂ ^ negZ k := by
    have hmul := congrArg (fun u =>
      u * (((N : ℂ) - w₂ ^ (2 : ℕ)) ^ negZ m₁ * (N : ℂ) ^ negZ m₃ * w₂ ^ negZ k)) hcomb
    field_simp [hd1, hd3, hdk] at hmul
    linear_combination hmul
  let αB : ↥B₀ := ⟨α, hα_mem⟩
  let NB : ↥B₀ := (N : ↥B₀)
  let Q : Polynomial ↥B₀ :=
    (Polynomial.C NB - Polynomial.X ^ (2 : ℕ)) ^ posZ m₁ *
      Polynomial.C (NB ^ posZ m₃) * Polynomial.X ^ posZ k -
    Polynomial.C (αB * NB ^ negZ m₃) *
      (Polynomial.C NB - Polynomial.X ^ (2 : ℕ)) ^ negZ m₁ * Polynomial.X ^ negZ k
  have hQ_eval_w₂ : Polynomial.aeval w₂ Q = 0 := by
    dsimp only [Q]
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have hNB : (algebraMap ↥B₀ ℂ NB) = (N : ℂ) := by simp [NB]
    have hαB : (algebraMap ↥B₀ ℂ αB) = α := rfl
    simp only [hNB, hαB]
    exact sub_eq_zero.mpr hclear
  have hQ_zero : Q = 0 := by
    by_contra hne
    exact hw₂_tr ⟨Q, hne, hQ_eval_w₂⟩
  have hQ_all : ∀ z : ℂ,
      ((N : ℂ) - z ^ (2 : ℕ)) ^ posZ m₁ * (N : ℂ) ^ posZ m₃ * z ^ posZ k =
        α * (N : ℂ) ^ negZ m₃ * ((N : ℂ) - z ^ (2 : ℕ)) ^ negZ m₁ * z ^ negZ k := by
    intro z
    have hz0 : Polynomial.aeval z Q = 0 := by rw [hQ_zero, map_zero]
    dsimp only [Q] at hz0
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hz0
    have hNB : (algebraMap ↥B₀ ℂ NB) = (N : ℂ) := by simp [NB]
    have hαB : (algebraMap ↥B₀ ℂ αB) = α := rfl
    simp only [hNB, hαB] at hz0
    exact sub_eq_zero.mp hz0
  -- Step 1: Evaluate at `z = √N` to force `m₁ = 0`.
  have hm₁ : m₁ = 0 := by
    by_contra hm₁_ne
    let sC : ℂ := ((Real.sqrt (N : ℝ) : ℝ) : ℂ)
    have hs_ne : sC ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN_pos).ne'
    have hs_sq : (N : ℂ) - sC ^ (2 : ℕ) = 0 := by
      have hsqR : (Real.sqrt (N : ℝ)) ^ (2 : ℕ) = (N : ℝ) := Real.sq_sqrt hN_pos.le
      have hsqC : sC ^ (2 : ℕ) = (N : ℂ) := by dsimp only [sC]; exact_mod_cast hsqR
      rw [hsqC, sub_self]
    have hev := hQ_all sC
    rw [hs_sq] at hev
    rcases lt_or_gt_of_ne hm₁_ne with hlt | hgt
    · have hp1 : posZ m₁ = 0 := by dsimp only [posZ]; omega
      have hn1 : 0 < negZ m₁ := by dsimp only [negZ]; omega
      simp only [hp1, pow_zero, one_mul, zero_pow hn1.ne', mul_zero, zero_mul] at hev
      exact mul_ne_zero (pow_ne_zero _ hN_ne) (pow_ne_zero _ hs_ne) hev
    · have hp1 : 0 < posZ m₁ := by dsimp only [posZ]; omega
      have hn1 : negZ m₁ = 0 := by dsimp only [negZ]; omega
      simp only [hn1, pow_zero, mul_one, zero_pow hp1.ne', zero_mul] at hev
      exact mul_ne_zero (mul_ne_zero hα_ne (pow_ne_zero _ hN_ne)) (pow_ne_zero _ hs_ne) hev.symm
  -- Step 2: With `m₁ = 0`, evaluate at `z = 0` to force `k = 0`, hence `m₂ = m₃`.
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hev := hQ_all 0
    have hp1 : posZ m₁ = 0 := by simp [posZ, hm₁]
    have hn1 : negZ m₁ = 0 := by simp [negZ, hm₁]
    simp only [hp1, hn1, pow_zero, one_mul, mul_one] at hev
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hpk : posZ k = 0 := by dsimp only [posZ]; omega
      have hnk : 0 < negZ k := by dsimp only [negZ]; omega
      simp only [hpk, pow_zero, mul_one, zero_pow hnk.ne', mul_zero] at hev
      exact pow_ne_zero _ hN_ne hev
    · have hpk : 0 < posZ k := by dsimp only [posZ]; omega
      have hnk : negZ k = 0 := by dsimp only [negZ]; omega
      simp only [hnk, pow_zero, mul_one, zero_pow hpk.ne', mul_zero] at hev
      exact mul_ne_zero hα_ne (pow_ne_zero _ hN_ne) hev.symm
  have hm₂₃ : m₂ = m₃ := by dsimp only [k] at hk0; omega
  -- Step 3: When `α = 1`, evaluate at `z = 1` to force `m₃ = 0`.
  refine ⟨hm₁, hm₂₃, fun hα1 => ?_⟩
  by_contra hm₃_ne
  have hev := hQ_all 1
  have hp1 : posZ m₁ = 0 := by simp [posZ, hm₁]
  have hn1 : negZ m₁ = 0 := by simp [negZ, hm₁]
  have hpk : posZ k = 0 := by simp [posZ, hk0]
  have hnk : negZ k = 0 := by simp [negZ, hk0]
  rw [hα1, hp1, hn1, hpk, hnk] at hev
  simp only [pow_zero, one_pow, one_mul, mul_one] at hev
  have hevR : (N : ℝ) ^ posZ m₃ = (N : ℝ) ^ negZ m₃ := by exact_mod_cast hev
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  rcases lt_or_gt_of_ne hm₃_ne with hlt | hgt
  · have hp3 : posZ m₃ = 0 := by dsimp only [posZ]; omega
    have hn3 : 0 < negZ m₃ := by dsimp only [negZ]; omega
    rw [hp3, pow_zero] at hevR
    exact (one_lt_pow₀ hN_gt1 hn3.ne').ne hevR
  · have hp3 : 0 < posZ m₃ := by dsimp only [posZ]; omega
    have hn3 : negZ m₃ = 0 := by dsimp only [negZ]; omega
    rw [hn3, pow_zero] at hevR
    exact (one_lt_pow₀ hN_gt1 hp3.ne').ne' hevR

/-- Any subspace `W` inside the `ℚ`-span of an algebraically independent pair `![u₀, u₁]` in `ℂ`
satisfies `(Module.finrank ℚ W : Cardinal) ≤ Algebra.trdeg ℚ ℚ(W)`. -/
private theorem finrank_le_trdeg_of_le_span_algIndep_pair {u₀ u₁ : ℂ}
    (hu_ind : AlgebraicIndependent ℚ ![u₀, u₁])
    (W : Submodule ℚ ℂ) (hW : W ≤ Submodule.span ℚ (Set.range ![u₀, u₁])) :
    (Module.finrank ℚ W : Cardinal) ≤
      Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (W : Set ℂ)) := by
  let S2 : Submodule ℚ ℂ := Submodule.span ℚ (Set.range ![u₀, u₁])
  have : FiniteDimensional ℚ S2 := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have : FiniteDimensional ℚ W := Submodule.finiteDimensional_of_le hW
  have hS2_le2 : Module.finrank ℚ S2 ≤ 2 := by
    classical
    calc Module.finrank ℚ S2
        ≤ (Set.range ![u₀, u₁]).toFinset.card := finrank_span_le_card _
      _ = Fintype.card (Set.range ![u₀, u₁]) := Set.toFinset_card _
      _ ≤ Fintype.card (Fin 2) := Fintype.card_range_le _
      _ = 2 := Fintype.card_fin 2
  have hW_le2 : Module.finrank ℚ W ≤ 2 := (Submodule.finrank_mono hW).trans hS2_le2
  rcases (show Module.finrank ℚ W = 0 ∨ Module.finrank ℚ W = 1 ∨ Module.finrank ℚ W = 2 by omega) with
    h0 | h1 | h2
  · rw [h0, Nat.cast_zero]; simp
  · rw [h1, Nat.cast_one]
    have hW_ne : W ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at h1; omega
    obtain ⟨w, hwW, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have hw_span : w ∈ Submodule.span ℚ (Set.range ![u₀, u₁]) := hW hwW
    have hex_q : ∃ c₀ c₁ : ℚ, w = (c₀ : ℂ) * u₀ + (c₁ : ℂ) * u₁ := by
      clear hwW hw_ne
      induction hw_span using Submodule.span_induction with
      | mem s hs =>
        rcases hs with ⟨i, rfl⟩; fin_cases i
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      | zero => exact ⟨0, 0, by simp⟩
      | add a b _ _ ha hb =>
        rcases ha with ⟨a0, a1, rfl⟩; rcases hb with ⟨b0, b1, rfl⟩
        exact ⟨a0 + b0, a1 + b1, by push_cast; ring⟩
      | smul q a _ ha =>
        rcases ha with ⟨a0, a1, rfl⟩
        exact ⟨q * a0, q * a1, by simp only [Rat.smul_def]; push_cast; ring⟩
    rcases hex_q with ⟨c₀, c₁, hwc⟩
    have hw_tr : Transcendental ℚ w := by
      rintro ⟨p, hp_ne, hp_eval⟩
      let L : MvPolynomial (Fin 2) ℚ :=
        MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1
      let P2 : MvPolynomial (Fin 2) ℚ := p.aeval L
      have hP2_eval : MvPolynomial.aeval ![u₀, u₁] P2 = 0 := by
        dsimp only [P2]
        rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![u₀, u₁]) L p]
        have hL_val : MvPolynomial.aeval ![u₀, u₁] L = w := by simp [L, hwc]
        rw [hL_val, hp_eval]
      have hP2_zero : P2 = 0 := (algebraicIndependent_iff.mp hu_ind) P2 hP2_eval
      by_cases hc₀ : c₀ = 0
      · have hc₁ : c₁ ≠ 0 := by
          intro hc₁
          apply hw_ne; simp [hwc, hc₀, hc₁]
        have hsub_t : ∀ t : ℚ, Polynomial.eval t p = 0 := by
          intro t
          have hev := congrArg (MvPolynomial.aeval ![(0 : ℚ), t / c₁]) hP2_zero
          dsimp only [P2] at hev
          rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![(0 : ℚ), t / c₁]) L p,
            map_zero] at hev
          have hL_t : MvPolynomial.aeval ![(0 : ℚ), t / c₁] L = t := by
            simp [L, hc₀, mul_div_cancel₀ _ hc₁]
          rw [hL_t] at hev
          simpa using hev
        exact hp_ne (Polynomial.funext hsub_t)
      · have hsub_t : ∀ t : ℚ, Polynomial.eval t p = 0 := by
          intro t
          have hev := congrArg (MvPolynomial.aeval ![t / c₀, (0 : ℚ)]) hP2_zero
          dsimp only [P2] at hev
          rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![t / c₀, (0 : ℚ)]) L p,
            map_zero] at hev
          have hL_t : MvPolynomial.aeval ![t / c₀, (0 : ℚ)] L = t := by
            simp [L, mul_div_cancel₀ _ hc₀]
          rw [hL_t] at hev
          simpa using hev
        exact hp_ne (Polynomial.funext hsub_t)
    have h1_ind : AlgebraicIndependent ℚ ![w] := algIndep_singleton_of_transcendental hw_tr
    have h1_le := card_le_trdeg_adjoin_range_of_algIndep h1_ind
    have hsub : Set.range ![w] ⊆ (W : Set ℂ) := by
      rintro _ ⟨i, rfl⟩; fin_cases i; exact hwW
    simpa using h1_le.trans (trdeg_adjoin_mono ℚ hsub)
  · have hW_eq : W = S2 := Submodule.eq_of_le_of_finrank_le hW (by omega)
    rw [h2, hW_eq]
    have h2_le := card_le_trdeg_adjoin_range_of_algIndep hu_ind
    have hsub : Set.range ![u₀, u₁] ⊆ (S2 : Set ℂ) := Submodule.subset_span
    exact h2_le.trans (trdeg_adjoin_mono ℚ hsub)

/-- Abstract field helper (keeping `K : Type` opaque so `M_lam` has zero `ℂ`-subfield instance
diamonds): non-negative Zilber predimension on subspaces with `ℚ`-algebraic `E`-values implies
`SatisfiesAIL K E`. -/
private theorem satisfiesAIL_of_trdeg_on_alg_subspaces {K : Type} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (htr : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V →
      (∀ v ∈ V, IsAlgebraic ℚ ((E v : Kˣ) : K)) →
        (Module.finrank ℚ V : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top))) :
    SatisfiesAIL K E := by
  intro n lam hli halg
  set V : Submodule ℚ K := Submodule.span ℚ (Set.range lam) with hVdef
  have hV_alg : ∀ v ∈ V, IsAlgebraic ℚ ((E v : Kˣ) : K) := fun v hv =>
    isAlgebraic_E_of_mem_span h0 hadd (by rintro _ ⟨i, rfl⟩; exact halg i) hv
  have hfin : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range lam)
  have hrankV : Module.finrank ℚ V = n := by
    rw [hVdef, finrank_span_eq_card hli, Fintype.card_fin]
  have hP : (n : Cardinal) ≤ Algebra.trdeg ↥(algebraicClosure ℚ K)
      (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top)) := by
    rw [trdeg_adjoin_algCl_eq, ← hrankV]
    exact htr V hfin hV_alg
  set Qb := algebraicClosure ℚ K
  have hadj : IntermediateField.adjoin (E := K) ↥Qb
      (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top) =
      IntermediateField.adjoin (E := K) ↥Qb (Set.range lam) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | ⟨⟨v, hv⟩, rfl⟩)
      · have hzV : z ∈ V := hz; clear hz
        induction hzV using Submodule.span_induction with
        | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
        | zero => exact zero_mem _
        | add x y _ _ hx hy => exact add_mem hx hy
        | smul q x _ hx =>
          rw [Rat.smul_def]
          exact mul_mem (SubfieldClass.ratCast_mem _ q) hx
      · exact IntermediateField.algebraMap_mem _
          (⟨_, mem_algebraicClosure_iff.2 (hV_alg v hv)⟩ : ↥Qb)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin _ _
        (Or.inl (Submodule.subset_span ⟨i, rfl⟩))
  rw [hadj] at hP
  set S : Set K := Set.range lam
  set M := IntermediateField.adjoin (E := K) ↥Qb S
  let fL : S → M := fun s => ⟨s.1, IntermediateField.subset_adjoin _ _ s.2⟩
  let xM : Fin n → M := fun i => ⟨lam i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hrange : Set.range xM = Set.range fL := by
    ext m; constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨lam i, ⟨i, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, ⟨i, rfl⟩⟩, rfl⟩; exact ⟨i, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ↥Qb (Set.range xM)) M := by
    rw [hrange]
    exact PiTower.ExponentialFieldBarrier.isAlgebraic_algebraAdjoin_intermediateField S
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ↥Qb xM
    (by rw [Cardinal.mk_fin]; exact hP)
  have hai : AlgebraicIndependent ↥Qb lam := hb.1.map' (f := M.val) Subtype.val_injective
  exact hai.restrictScalars (algebraMap ℚ ↥Qb).injective

/-- General `(AIL)` criterion for `(elaField P₀, elaExp P₀)` with opaque `P₀`: if every seed
element `d ∈ P₀.D` with `P₀.E d` algebraic over `ℚ` lies in `span_ℚ ![u₀, u₁]` for an
algebraically independent pair `![u₀, u₁]` in `ℂ`, then `(elaField P₀, elaExp P₀)` satisfies
`SatisfiesAIL`. -/
private theorem satisfiesAIL_elaField_of_alg_locus (P₀ : PartialExpSubfield) {u₀ u₁ : ℂ}
    (hu_ind : AlgebraicIndependent ℚ ![u₀, u₁])
    (hlocus : ∀ d : P₀.D, IsAlgebraic ℚ ((P₀.E d : ℂˣ) : ℂ) →
      (d : ℂ) ∈ Submodule.span ℚ (Set.range ![u₀, u₁])) :
    SatisfiesAIL ↥(elaField P₀) (elaExp P₀) := by
  classical
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  let E : K → Kˣ := elaExp P₀
  have htr : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V →
      (∀ v ∈ V, IsAlgebraic ℚ ((E v : Kˣ) : K)) →
        (Module.finrank ℚ V : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top)) := by
    intro V hV_fin hV_alg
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
    let bV := Module.finBasis ℚ V_C
    have hex_stage : ∀ i : Fin (Module.finrank ℚ V_C),
        ∃ m : ℕ, (bV i : ℂ) ∈ (elaChain P₀ m).D := by
      intro i
      rcases (bV i).2 with ⟨u, _, hu_eq⟩
      obtain ⟨s, hs⟩ := (mem_elaField_iff P₀ u.1).mp u.2
      obtain ⟨m, hm⟩ := elaChain_mem_D_eventually P₀ s hs
      exact ⟨m, hu_eq ▸ hm⟩
    choose m_of hm_of using hex_stage
    let M : ℕ := Finset.univ.sup m_of
    have hVM : V_C ≤ (elaChain P₀ M).D := by
      intro w hw
      have hw_sum : (⟨w, hw⟩ : V_C) = ∑ i, bV.repr ⟨w, hw⟩ i • bV i := (bV.sum_repr _).symm
      have hwC : w = ∑ i, bV.repr ⟨w, hw⟩ i • (bV i : ℂ) := by
        have h1 := congrArg (fun u : V_C => (u : ℂ)) hw_sum
        rw [Submodule.coe_sum] at h1; exact h1
      rw [hwC]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact (elaChain_extends P₀ (Finset.le_sup (f := m_of) (Finset.mem_univ i))).hD (hm_of i)
    have hS3 := S3_relative_predim_chain (elaChain P₀) (elaChain_isFreeStep P₀) M V_C hV_C_fd hVM
    let W_C : Submodule ℚ ℂ := V_C ⊓ P₀.D
    have hWC_sub : W_C ≤ Submodule.span ℚ (Set.range ![u₀, u₁]) := by
      rintro w ⟨⟨v, hvV, rfl⟩, hwD₀⟩
      let d : P₀.D := ⟨v.1, hwD₀⟩
      have hv_alg_C : IsAlgebraic ℚ ((P₀.E d : ℂˣ) : ℂ) := by
        have hEq : ((P₀.E d : ℂˣ) : ℂ) = ((E v : Kˣ) : K).1 := by
          symm
          change ((elaExpC P₀ v : ℂˣ) : ℂ) = _
          exact congrArg (fun u : ℂˣ => (u : ℂ)) (elaExpC_eq_stage P₀ v 0 hwD₀)
        rw [hEq]
        exact isAlgebraic_rat_map Subtype.val rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
          (hV_alg v hvV)
      exact hlocus d hv_alg_C
    let L₀_C : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ (expGraphSetC P₀ W_C inf_le_right)
    have hWC_trdeg : (Module.finrank ℚ W_C : Cardinal) ≤ Algebra.trdeg ℚ ↥L₀_C := by
      have h1 := finrank_le_trdeg_of_le_span_algIndep_pair hu_ind W_C hWC_sub
      have hsubW : (W_C : Set ℂ) ⊆ expGraphSetC P₀ W_C inf_le_right := fun z hz => Or.inl hz
      exact h1.trans (trdeg_adjoin_mono ℚ hsubW)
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
    let L_V_C : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S_V_C
    let L_V_K : IntermediateField ℚ K :=
      IntermediateField.adjoin ℚ
        (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top)
    have htr_LV : Algebra.trdeg ℚ ↥L_V_C ≤ Algebra.trdeg ℚ ↥L_V_K := by
      have hsub : L_V_C ≤ L_V_K.map K_sub.val := by
        rw [IntermediateField.adjoin_le_iff]
        rintro w (⟨v, hvV, rfl⟩ | ⟨⟨w', ⟨v, hvV, hvw⟩⟩, rfl⟩)
        · exact ⟨v, IntermediateField.subset_adjoin ℚ _ (Or.inl hvV), rfl⟩
        · refine ⟨((E v : Kˣ) : K),
            IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨v, hvV⟩, rfl⟩), ?_⟩
          change ((elaExpC P₀ v : ℂˣ) : ℂ) = _
          have hvM : v.1 ∈ (elaChain P₀ M).D := hVM ⟨v, hvV, rfl⟩
          rw [elaExpC_eq_stage P₀ v M hvM]
          congr 2; exact Subtype.ext hvw
      let ψ : ↥L_V_C →ₐ[ℚ] ↥L_V_K :=
        (L_V_K.equivMap K_sub.val).symm.toAlgHom.comp (IntermediateField.inclusion hsub)
      exact trdeg_le_of_injective ψ
        ((L_V_K.equivMap K_sub.val).symm.injective.comp (IntermediateField.inclusion_injective hsub))
    calc (Module.finrank ℚ V : Cardinal)
        = (Module.finrank ℚ V_C : Cardinal) := by rw [hV_fin_eq]
      _ ≤ Algebra.trdeg ↥(elaChain P₀ 0).F (IntermediateField.adjoin ↥(elaChain P₀ 0).F S_V_C) +
            (Module.finrank ℚ W_C : Cardinal) := hS3
      _ ≤ Algebra.trdeg ↥(elaChain P₀ 0).F (IntermediateField.adjoin ↥(elaChain P₀ 0).F S_V_C) +
            Algebra.trdeg ℚ ↥L₀_C := by gcongr
      _ = Algebra.trdeg ℚ ↥L₀_C +
            Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F S_V_C) := add_comm _ _
      _ ≤ Algebra.trdeg ℚ ↥L_V_C := hadd_base
      _ ≤ Algebra.trdeg ℚ ↥L_V_K := htr_LV
  intro n lam hli halg
  exact satisfiesAIL_of_trdeg_on_alg_subspaces E (elaExp_zero P₀) (elaExp_add P₀) htr lam hli halg

/-- Seed existence lemma isolating the `ℂ`-level rational parameterization `π_C = N / w₂_C - w₂_C`,
`w₃_C = N / w₂_C` (`N ≥ 2`), so downstream `(elaField P₀, elaExp P₀)` reasoning treats `P₀` as an
opaque existential witness without unfolding `algCl` or basis products during `whnf`. -/
private theorem exists_degSeed (N : ℤ) (hN : 2 ≤ N) :
    ∃ (P₀ : PartialExpSubfield) (π_C ℓ_C w₂_C w₃_C : ℂ),
      Complex.I ∈ P₀.F ∧ π_C ∈ P₀.F ∧ ℓ_C ∈ P₀.F ∧ w₂_C ∈ P₀.F ∧ w₃_C ∈ P₀.F ∧
      w₂_C ≠ 0 ∧ π_C + w₂_C = w₃_C ∧ w₂_C * w₃_C = (N : ℂ) ∧
      AlgebraicIndependent ℚ ![π_C, ℓ_C] ∧
      AlgebraicIndependent ℚ ![Complex.I * π_C, w₃_C * ℓ_C] ∧
      LinearIndependent ℚ ![Complex.I * π_C, ℓ_C, π_C * ℓ_C, w₂_C * ℓ_C] ∧
      (∃ hx : Complex.I * π_C ∈ P₀.D, ((P₀.E ⟨Complex.I * π_C, hx⟩ : ℂˣ) : ℂ) = -1) ∧
      (∃ hx : ℓ_C ∈ P₀.D, ((P₀.E ⟨ℓ_C, hx⟩ : ℂˣ) : ℂ) = π_C) ∧
      (∃ hx : π_C * ℓ_C ∈ P₀.D, ((P₀.E ⟨π_C * ℓ_C, hx⟩ : ℂˣ) : ℂ) = w₂_C) ∧
      (∃ hx : w₂_C * ℓ_C ∈ P₀.D, ((P₀.E ⟨w₂_C * ℓ_C, hx⟩ : ℂˣ) : ℂ) = w₃_C) ∧
      (∀ z : ℂ, (∃ hz : z ∈ P₀.D, P₀.E ⟨z, hz⟩ = 1) ↔
        ∃ k : ℤ, z = (k : ℂ) * (2 * Complex.I * π_C)) ∧
      (∀ d : P₀.D, IsAlgebraic ℚ ((P₀.E d : ℂˣ) : ℂ) →
        (d : ℂ) ∈ Submodule.span ℚ (Set.range ![Complex.I * π_C, w₃_C * ℓ_C])) := by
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
  have hπ_add_w₂ : π_C + w₂_C = w₃_C := sub_add_cancel _ _
  have hw₂_mul_w₃ : w₂_C * w₃_C = (N : ℂ) := mul_div_cancel₀ _ hw₂_ne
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
  have hπℓ_ind : AlgebraicIndependent ℚ ![π_C, ℓ_C] := by
    let F_πℓ := IntermediateField.adjoin ℚ (Set.range ![π_C, ℓ_C])
    have hπ_mem : π_C ∈ F_πℓ := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hℓ_mem : ℓ_C ∈ F_πℓ := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hw₂_alg : IsAlgebraic ↥F_πℓ w₂_C := by
      let πF : ↥F_πℓ := ⟨π_C, hπ_mem⟩
      let NF : ↥F_πℓ := (N : ↥F_πℓ)
      refine ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C πF * Polynomial.X - Polynomial.C NF,
        quad_poly_ne_zero πF NF, ?_⟩
      simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change w₂_C ^ (2 : ℕ) + π_C * w₂_C - (N : ℂ) = 0
      dsimp only [π_C]
      field_simp [hw₂_ne]
      ring
    have hgen_alg : ∀ x ∈ Set.range gen, IsAlgebraic ↥F_πℓ x := by
      rintro _ ⟨r, rfl⟩; fin_cases r
      · exact isAlgebraic_algebraMap (R := ↥F_πℓ) (A := ℂ) ⟨ℓ_C, hℓ_mem⟩
      · exact hw₂_alg
    have h2_le_gen : ((2 : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range gen)) :=
      card_le_trdeg_adjoin_range_of_algIndep hgenQ
    have h2_le_πℓ : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F_πℓ :=
      h2_le_gen.trans (trdeg_adjoin_le_of_forall_isAlgebraic F_πℓ hgen_alg)
    exact PiTower.algIndep_of_card_le_trdeg_adjoin ![π_C, ℓ_C] h2_le_πℓ
  have hu_ind : AlgebraicIndependent ℚ ![Complex.I * π_C, w₃_C * ℓ_C] := by
    let u₀ : ℂ := Complex.I * π_C
    let u₁ : ℂ := w₃_C * ℓ_C
    let FU := IntermediateField.adjoin ℚ (Set.range ![u₀, u₁])
    let FUI := IntermediateField.adjoin ℚ (insert Complex.I (Set.range ![u₀, u₁]))
    have hI_FUI : Complex.I ∈ FUI := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hu₀_FUI : u₀ ∈ FUI :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    have hu₁_FUI : u₁ ∈ FUI :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
    have hπ_FUI : π_C ∈ FUI := by
      have hid : π_C = -(Complex.I * u₀) := by
        dsimp only [u₀]
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
      rw [hid]; exact FUI.neg_mem (FUI.mul_mem hI_FUI hu₀_FUI)
    have hw₂_alg_FUI : IsAlgebraic ↥FUI w₂_C := by
      let πF : ↥FUI := ⟨π_C, hπ_FUI⟩
      let NF : ↥FUI := (N : ↥FUI)
      refine ⟨Polynomial.X ^ (2 : ℕ) + Polynomial.C πF * Polynomial.X - Polynomial.C NF,
        quad_poly_ne_zero πF NF, ?_⟩
      simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change w₂_C ^ (2 : ℕ) + π_C * w₂_C - (N : ℂ) = 0
      dsimp only [π_C]; field_simp [hw₂_ne]; ring
    have hℓ_alg_FUI : IsAlgebraic ↥FUI ℓ_C := by
      have hℓ_eq : ℓ_C = w₂_C * (u₁ / (N : ℂ)) := by
        dsimp only [u₁, w₃_C]; field_simp [hw₂_ne, hN_ne]
      rw [hℓ_eq]
      exact hw₂_alg_FUI.mul (isAlgebraic_algebraMap (R := ↥FUI) (A := ℂ)
        ⟨u₁ / (N : ℂ), FUI.div_mem hu₁_FUI (FUI.intCast_mem N)⟩)
    have hgen_alg_FUI : ∀ x ∈ Set.range gen, IsAlgebraic ↥FUI x := by
      rintro _ ⟨r, rfl⟩; fin_cases r
      · exact hℓ_alg_FUI
      · exact hw₂_alg_FUI
    have h2_le_FUI : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ FUI :=
      (card_le_trdeg_adjoin_range_of_algIndep hgenQ).trans
        (trdeg_adjoin_le_of_forall_isAlgebraic FUI hgen_alg_FUI)
    have h2_le_FU : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ FU :=
      h2_le_FUI.trans (PiTower.trdeg_adjoin_insert_I_le _)
    exact PiTower.algIndep_of_card_le_trdeg_adjoin ![u₀, u₁] h2_le_FU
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
      dsimp only [π_C] at hm
      field_simp [hw₂_ne] at hm
      linear_combination hm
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
      have hevC := congrArg (Subtype.val : ↥B₀ → ℂ) hevB
      simpa [P] using hevC
    have hc0 : c 0 = 0 := by
      have h00 := hevalC 0 0
      simp only [Rat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        mul_zero, add_zero] at h00
      have hI_N : Complex.I * (N : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hN_ne
      have hc0C : (c 0 : ℂ) = 0 := (mul_eq_zero.mp (by linear_combination h00)).resolve_right hI_N
      exact_mod_cast hc0C
    have hc2 : c 2 = 0 := by
      have h10 := hevalC 1 0
      simp only [hc0, Rat.cast_zero, Rat.cast_one, zero_mul, zero_add, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one] at h10
      have hc2N : (c 2 : ℂ) * (N : ℂ) = 0 := by linear_combination h10
      have hc2C : (c 2 : ℂ) = 0 := (mul_eq_zero.mp hc2N).resolve_right hN_ne
      exact_mod_cast hc2C
    have h11 : c 1 + c 3 = 0 := by
      have h := hevalC 1 1
      simp only [hc0, hc2, Rat.cast_zero, Rat.cast_one, zero_mul, zero_add, add_zero, one_pow,
        mul_one] at h
      exact_mod_cast h
    have h1m1 : -c 1 + c 3 = 0 := by
      have h := hevalC 1 (-1)
      simp only [hc0, hc2, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, zero_mul, zero_add,
        add_zero, even_two, Even.neg_pow, one_pow, mul_one, mul_neg] at h
      exact_mod_cast h
    have hc1 : c 1 = 0 := by linarith
    have hc3 : c 3 = 0 := by linarith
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
  have hℓ_Ω : ℓ_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
  have hw₂_Ω : w₂_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
  have hw₃_Ω : w₃_C ∈ Ω_sub := Ω_sub.div_mem (Ω_sub.intCast_mem N) hw₂_Ω
  have hπ_Ω : π_C ∈ Ω_sub := Ω_sub.sub_mem hw₃_Ω hw₂_Ω
  have hI_Ω : Complex.I ∈ Ω_sub := by
    apply hΩ_algCl
    refine ⟨Polynomial.X ^ (2 : ℕ) + 1, ?_, by simp⟩
    intro h0; have := congrArg (fun p : Polynomial ↥Ω_sub => p.eval 0) h0; simp at this
  have hlam_Ω : ∀ j : Fin 4, lam_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.mul_mem hI_Ω hπ_Ω
    · exact hℓ_Ω
    · exact Ω_sub.mul_mem hπ_Ω hℓ_Ω
    · exact Ω_sub.mul_mem hw₂_Ω hℓ_Ω
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range lam_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hlam_Ω j
    · exact Ω_sub.zero_mem
    · intro a b _ _ ha hb; exact Ω_sub.add_mem ha hb
    · intro q a _ ha; rw [Rat.smul_def]; exact Ω_sub.mul_mem (Ω_sub.algebraMap_mem q) ha
  let bD₀ : Module.Basis (Fin 4) ℚ D₀ := Module.Basis.span hlam_li
  have hbD₀_val : ∀ j : Fin 4, (bD₀ j : ℂ) = lam_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hlam_li j)
  let ev_C : Fin 4 → ℂ := ![-1, π_C, w₂_C, w₃_C]
  have hev_ne : ∀ j : Fin 4, ev_C j ≠ 0 := by
    intro j; fin_cases j
    · norm_num [ev_C]
    · exact hπ_ne
    · exact hw₂_ne
    · exact hw₃_ne
  have hev_Ω : ∀ j : Fin 4, ev_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.neg_mem Ω_sub.one_mem
    · exact hπ_Ω
    · exact hw₂_Ω
    · exact hw₃_Ω
  let U : Fin 4 → ℚ → ℂˣ := fun j t =>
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
      subst hj0; simp [qRootUnit, qRoot_one, ev_C]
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
  have hE₀_single : ∀ (j : Fin 4) (t : ℚ), E₀ (t • bD₀ j) = U j t := by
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
  have hE₀_basis : ∀ j : Fin 4, ((E₀ (bD₀ j) : ℂˣ) : ℂ) = ev_C j := by
    intro j
    have h1 : bD₀ j = (1 : ℚ) • bD₀ j := (one_smul ℚ _).symm
    rw [h1, hE₀_single, hU_one]
  have hE₀_alg_iff : ∀ d : D₀,
      ((E₀ d : ℂˣ) : ℂ) ∈ B₀ →
        bD₀.repr d 1 = 0 ∧ bD₀.repr d 2 = bD₀.repr d 3 ∧
        (E₀ d = 1 → bD₀.repr d 3 = 0) := by
    intro d hd_mem
    let q₀ : ℚ := bD₀.repr d 0
    let q₁ : ℚ := bD₀.repr d 1
    let q₂ : ℚ := bD₀.repr d 2
    let q₃ : ℚ := bD₀.repr d 3
    let M : ℕ := 2 * q₀.den * q₁.den * q₂.den * q₃.den
    have hM_pos : 0 < M :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos q₀.pos) q₁.pos) q₂.pos) q₃.pos
    have hroot_M : qRoot q₀ ^ M = 1 := by
      have hsplit : M = q₀.den * (2 * (q₁.den * q₂.den * q₃.den)) := by dsimp only [M]; ring
      rw [hsplit, pow_mul, qRoot_pow_den, pow_mul]
      have hsq : ((-1 : ℂ) ^ q₀.num) ^ (2 : ℕ) = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      rw [hsq, one_pow]
    let m₁ : ℤ := ((2 * q₀.den * q₂.den * q₃.den : ℕ) : ℤ) * q₁.num
    let m₂ : ℤ := ((2 * q₀.den * q₁.den * q₃.den : ℕ) : ℤ) * q₂.num
    let m₃ : ℤ := ((2 * q₀.den * q₁.den * q₂.den : ℕ) : ℤ) * q₃.num
    have hpow1 : qPow π_C q₁ ^ M = π_C ^ m₁ := by
      have hsplit : M = q₁.den * (2 * q₀.den * q₂.den * q₃.den) := by dsimp only [M]; ring
      rw [hsplit, pow_mul, qPow_pow_den hπ_ne, ← zpow_natCast, ← zpow_mul]
      congr 1; dsimp only [m₁]; ring
    have hpow2 : qPow w₂_C q₂ ^ M = w₂_C ^ m₂ := by
      have hsplit : M = q₂.den * (2 * q₀.den * q₁.den * q₃.den) := by dsimp only [M]; ring
      rw [hsplit, pow_mul, qPow_pow_den hw₂_ne, ← zpow_natCast, ← zpow_mul]
      congr 1; dsimp only [m₂]; ring
    have hpow3 : qPow w₃_C q₃ ^ M = w₃_C ^ m₃ := by
      have hsplit : M = q₃.den * (2 * q₀.den * q₁.den * q₂.den) := by dsimp only [M]; ring
      rw [hsplit, pow_mul, qPow_pow_den hw₃_ne, ← zpow_natCast, ← zpow_mul]
      congr 1; dsimp only [m₃]; ring
    have hEd_val : ((E₀ d : ℂˣ) : ℂ) =
        qRoot q₀ * qPow π_C q₁ * qPow w₂_C q₂ * qPow w₃_C q₃ := by
      dsimp only [E₀]
      rw [Units.coe_prod, Fin.prod_univ_four]
      simp [U, qRootUnit, qPowUnit, ev_C, q₀, q₁, q₂, q₃, mul_assoc]
    let α : ℂ := ((E₀ d : ℂˣ) : ℂ) ^ M
    have hα_mem : α ∈ B₀ := pow_mem hd_mem M
    have hα_ne : α ≠ 0 := pow_ne_zero M (E₀ d).ne_zero
    have hα_eq : π_C ^ m₁ * w₂_C ^ m₂ * w₃_C ^ m₃ = α := by
      dsimp only [α]
      rw [hEd_val, mul_pow, mul_pow, mul_pow, hroot_M, one_mul, hpow1, hpow2, hpow3]
    obtain ⟨hm₁, hm₂₃, hm₃_one⟩ :=
      deg_seed_zpow_relation hN (hgen.transcendental 1) hα_mem hα_ne hα_eq
    have hMq1 : (M : ℚ) * q₁ = (m₁ : ℚ) := by
      dsimp only [M, m₁]; push_cast
      have hq := Rat.mul_den_eq_num q₁
      linear_combination (2 * (q₀.den : ℚ) * (q₂.den : ℚ) * (q₃.den : ℚ)) * hq
    have hMq2 : (M : ℚ) * q₂ = (m₂ : ℚ) := by
      dsimp only [M, m₂]; push_cast
      have hq := Rat.mul_den_eq_num q₂
      linear_combination (2 * (q₀.den : ℚ) * (q₁.den : ℚ) * (q₃.den : ℚ)) * hq
    have hMq3 : (M : ℚ) * q₃ = (m₃ : ℚ) := by
      dsimp only [M, m₃]; push_cast
      have hq := Rat.mul_den_eq_num q₃
      linear_combination (2 * (q₀.den : ℚ) * (q₁.den : ℚ) * (q₂.den : ℚ)) * hq
    have hM_neQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hq₁_zero : q₁ = 0 := by
      rw [hm₁, Int.cast_zero] at hMq1
      exact (mul_eq_zero.mp hMq1).resolve_left hM_neQ
    have hq₂₃ : q₂ = q₃ := by
      apply mul_left_cancel₀ hM_neQ
      rw [hMq2, hMq3, hm₂₃]
    refine ⟨hq₁_zero, hq₂₃, fun hd1 => ?_⟩
    have hα1 : α = 1 := by
      dsimp only [α]
      rw [hd1, Units.val_one, one_pow]
    have hm₃0 := hm₃_one hα1
    rw [hm₃0, Int.cast_zero] at hMq3
    exact (mul_eq_zero.mp hMq3).resolve_left hM_neQ
  have hker_seed : ∀ z : ℂ, (∃ hz : z ∈ D₀, E₀ ⟨z, hz⟩ = 1) ↔
      ∃ k : ℤ, z = (k : ℂ) * (2 * Complex.I * π_C) := by
    intro z
    constructor
    · rintro ⟨hz, hEz1⟩
      let d : D₀ := ⟨z, hz⟩
      have hd_mem : ((E₀ d : ℂˣ) : ℂ) ∈ B₀ := by
        change ((E₀ ⟨z, hz⟩ : ℂˣ) : ℂ) ∈ B₀
        rw [hEz1, Units.val_one]
        exact B₀.one_mem
      obtain ⟨hq1, hq23, hq3_fn⟩ := hE₀_alg_iff d hd_mem
      have hq3 : bD₀.repr d 3 = 0 := hq3_fn hEz1
      have hq2 : bD₀.repr d 2 = 0 := hq23.trans hq3
      let q0 : ℚ := bD₀.repr d 0
      have hd_eq : d = q0 • bD₀ 0 := by
        have hrepr := (bD₀.sum_repr d).symm
        rw [Fin.sum_univ_four, hq1, hq2, hq3, zero_smul, zero_smul, zero_smul,
          add_zero, add_zero, add_zero] at hrepr
        exact hrepr
      have hroot1 : qRoot q0 = 1 := by
        have h1 : E₀ d = U 0 q0 := by rw [hd_eq, hE₀_single]
        have h2 : ((U 0 q0 : ℂˣ) : ℂ) = 1 := by
          rw [← h1]; exact congrArg (fun u : ℂˣ => (u : ℂ)) hEz1
        simpa [U, qRootUnit] using h2
      obtain ⟨k, hk⟩ := (qRoot_eq_one_iff _).mp hroot1
      refine ⟨k, ?_⟩
      have hval := congrArg (Subtype.val : D₀ → ℂ) hd_eq
      change z = q0 • (bD₀ 0 : ℂ) at hval
      rw [hbD₀_val 0, hk, Rat.smul_def] at hval
      dsimp only [lam_C, Matrix.cons_val_zero] at hval
      push_cast at hval
      linear_combination hval
    · rintro ⟨k, rfl⟩
      have hz0 : (k : ℂ) * (2 * Complex.I * π_C) ∈ D₀ := by
        have hsmul : ((2 * k : ℤ) : ℚ) • lam_C 0 = (k : ℂ) * (2 * Complex.I * π_C) := by
          dsimp only [lam_C, Matrix.cons_val_zero]
          rw [Rat.smul_def]; push_cast; ring
        rw [← hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      refine ⟨hz0, ?_⟩
      have hd_eq : (⟨(k : ℂ) * (2 * Complex.I * π_C), hz0⟩ : D₀) = ((2 * (k : ℚ)) : ℚ) • bD₀ 0 := by
        apply Subtype.ext
        change (k : ℂ) * (2 * Complex.I * π_C) = (2 * (k : ℚ) : ℚ) • (bD₀ 0 : ℂ)
        rw [hbD₀_val 0, Rat.smul_def]
        dsimp only [lam_C, Matrix.cons_val_zero]
        push_cast; ring
      rw [hd_eq, hE₀_single]
      apply Units.ext
      change ((U 0 (2 * (k : ℚ)) : ℂˣ) : ℂ) = 1
      simp only [U, qRootUnit]
      exact (qRoot_eq_one_iff _).mpr ⟨k, rfl⟩
  have hlocus : ∀ d : D₀, IsAlgebraic ℚ ((E₀ d : ℂˣ) : ℂ) →
      (d : ℂ) ∈ Submodule.span ℚ (Set.range ![Complex.I * π_C, w₃_C * ℓ_C]) := by
    intro d hd_alg
    have hd_B₀ : ((E₀ d : ℂˣ) : ℂ) ∈ B₀ :=
      (mem_algCl_iff ⊥ _).mpr (by
        rcases hd_alg with ⟨p, hp_ne, hp_eval⟩
        let ι : ℚ →+* ↥(⊥ : IntermediateField ℚ ℂ) := algebraMap ℚ _
        refine ⟨p.map ι, Polynomial.map_ne_zero hp_ne, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hp_eval)
    obtain ⟨hq1, hq23, _⟩ := hE₀_alg_iff d hd_B₀
    have hd_repr := (bD₀.sum_repr d).symm
    rw [Fin.sum_univ_four, hq1, ← hq23, zero_smul, add_zero] at hd_repr
    have hd_val := congrArg (Subtype.val : D₀ → ℂ) hd_repr
    simp only [Submodule.coe_add, Submodule.coe_smul, hbD₀_val] at hd_val
    change (d : ℂ) = (bD₀.repr d 0) • (Complex.I * π_C) +
      (bD₀.repr d 2) • (π_C * ℓ_C) + (bD₀.repr d 2) • (w₂_C * ℓ_C) at hd_val
    have hd_comb : (d : ℂ) = (bD₀.repr d 0) • (Complex.I * π_C) +
        (bD₀.repr d 2) • (w₃_C * ℓ_C) := by
      rw [hd_val, ← hπ_add_w₂]; simp only [Rat.smul_def]; ring
    rw [hd_comb]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hmem0 : Complex.I * π_C ∈ D₀ := Submodule.subset_span ⟨0, rfl⟩
  have hmem1 : ℓ_C ∈ D₀ := Submodule.subset_span ⟨1, rfl⟩
  have hmem2 : π_C * ℓ_C ∈ D₀ := Submodule.subset_span ⟨2, rfl⟩
  have hmem3 : w₂_C * ℓ_C ∈ D₀ := Submodule.subset_span ⟨3, rfl⟩
  refine ⟨P₀, π_C, ℓ_C, w₂_C, w₃_C, hI_Ω, hπ_Ω, hℓ_Ω, hw₂_Ω, hw₃_Ω,
    hw₂_ne, hπ_add_w₂, hw₂_mul_w₃, hπℓ_ind, hu_ind, hlam_li,
    ⟨hmem0, ?_⟩, ⟨hmem1, ?_⟩, ⟨hmem2, ?_⟩, ⟨hmem3, ?_⟩, hker_seed, hlocus⟩
  · change ((E₀ ⟨Complex.I * π_C, hmem0⟩ : ℂˣ) : ℂ) = -1
    rw [show (⟨Complex.I * π_C, hmem0⟩ : D₀) = bD₀ 0 from Subtype.ext (hbD₀_val 0).symm, hE₀_basis 0]
    rfl
  · change ((E₀ ⟨ℓ_C, hmem1⟩ : ℂˣ) : ℂ) = π_C
    rw [show (⟨ℓ_C, hmem1⟩ : D₀) = bD₀ 1 from Subtype.ext (hbD₀_val 1).symm, hE₀_basis 1]
    rfl
  · change ((E₀ ⟨π_C * ℓ_C, hmem2⟩ : ℂˣ) : ℂ) = w₂_C
    rw [show (⟨π_C * ℓ_C, hmem2⟩ : D₀) = bD₀ 2 from Subtype.ext (hbD₀_val 2).symm, hE₀_basis 2]
    rfl
  · change ((E₀ ⟨w₂_C * ℓ_C, hmem3⟩ : ℂˣ) : ℂ) = w₃_C
    rw [show (⟨w₂_C * ℓ_C, hmem3⟩ : D₀) = bD₀ 3 from Subtype.ext (hbD₀_val 3).symm, hE₀_basis 3]
    rfl

/-- **Core Master Degenerate `h = 4` ELA Model (`w₃ = π_K + w₂`, `^4 π_K = N`, `δ(V₄) = -2`):**
Unconditionally for every integer `N ≥ 2`, there exists a countable algebraically closed
characteristic-zero exponential field `(K, E)` with surjective `E`, standard cyclic kernel
`2 i_K π_K ℤ`, `i_K ^ 2 = -1`, `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, `^4 π_K = N`, and
`w₃ = π_K + w₂ ∈ span_ℚ {1, π_K, w₂}`, such that:
- `V₄ = V₃`, `finrank ℚ V₃ = 4`, `finrank ℚ V₄ = 4`,
- `trdeg_ℚ ℚ(V₃ ∪ E(V₃)) = 2` and `trdeg_ℚ ℚ(V₄ ∪ E(V₄)) = 2` (`δ(V₄) = 2 - 4 = -2 < -1`!),
- `ExpFieldPureRelativePredimStep K E V₃ V₄` **HOLDS** (`4 + 2 ≤ 4 + 2`),
- `ExpFieldRelativeSchanuelStep K E V₃ V₄` and `SatisfiesSchanuelDefectSubspace K E 1` **FAIL**,
- `AlgebraicIndependent ℚ ![π_K, ℓ]` holds (so `2 ≤ trdeg_ℚ ℚ(π_K, ℓ, ...)` holds), AND
- `SatisfiesAIL K E`, `SatisfiesStrongFourExpFull K E`, `SatisfiesStrongFourExp K E`,
  `SatisfiesFourExp K E`, `SatisfiesFiveExp K E`, `SatisfiesSixExp K E`, `SatisfiesBaker K E`,
  `SatisfiesGelfondSchneider K E`, and `SatisfiesHermiteLindemann K E` **ALL HOLD**! -/
theorem unconditional_degenerate_tet4_model_pureRelative_holds_defect_minus_two
    (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (V₃ V₄ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      w₃ = π_K + w₂ ∧
      w₃ ∈ Submodule.span ℚ (Set.range ![(1 : K), π_K, w₂]) ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      V₄ = V₃ ∧
      Module.finrank ℚ V₃ = 4 ∧ Module.finrank ℚ V₄ = 4 ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) =
        ((2 : ℕ) : Cardinal) ∧
      ExpFieldPureRelativePredimStep K E V₃ V₄ ∧
      ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ ∧
      ¬ SatisfiesSchanuelDefectSubspace K E 1 ∧
      AlgebraicIndependent ℚ ![π_K, ℓ] ∧
      SatisfiesAIL K E ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesBaker K E ∧ SatisfiesGelfondSchneider K E ∧ SatisfiesHermiteLindemann K E := by
  classical
  obtain ⟨P₀, π_C, ℓ_C, w₂_C, w₃_C, hI_F, hπ_F, hℓ_F, hw₂_F, hw₃_F,
    hw₂_ne, hπ_add_w₂, hw₂_mul_w₃, hπℓ_ind, hu_ind, hlam_li,
    ⟨hx0, hv0⟩, ⟨hx1, hv1⟩, ⟨hx2, hv2⟩, ⟨hx3, hv3⟩, hker_seed, hlocus⟩ := exists_degSeed N hN
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  let E : K → Kˣ := elaExp P₀
  have h0 : E 0 = 1 := elaExp_zero P₀
  have hadd : ∀ a b : K, E (a + b) = E a * E b := elaExp_add P₀
  have hsurj : Function.Surjective E := elaExp_surjective P₀
  have hF_le : P₀.F ≤ K_sub := elaChain_F_le_elaField P₀ 0
  let i_K : K := ⟨Complex.I, hF_le hI_F⟩
  let π_K : K := ⟨π_C, hF_le hπ_F⟩
  let ℓ : K := ⟨ℓ_C, hF_le hℓ_F⟩
  let w₂ : K := ⟨w₂_C, hF_le hw₂_F⟩
  let w₃ : K := ⟨w₃_C, hF_le hw₃_F⟩
  have hi_sq : i_K ^ (2 : ℕ) = -1 := Subtype.ext Complex.I_sq
  have hw₃_sum : w₃ = π_K + w₂ := Subtype.ext hπ_add_w₂.symm
  have hπℓ_K_ind : AlgebraicIndependent ℚ ![π_K, ℓ] := by
    have hcomp : (K_sub.val ∘ ![π_K, ℓ]) = ![π_C, ℓ_C] := by ext i; fin_cases i <;> rfl
    exact AlgebraicIndependent.of_comp K_sub.val (hcomp ▸ hπℓ_ind)
  have hπ_K_tr : Transcendental ℚ π_K := hπℓ_K_ind.transcendental 0
  have hE_stage0 : ∀ (x : K) (hx : x.1 ∈ P₀.D),
      ((E x : Kˣ) : K).1 = ((P₀.E ⟨x.1, hx⟩ : ℂˣ) : ℂ) := by
    intro x hx
    change ((elaExpC P₀ x : ℂˣ) : ℂ) = _
    exact congrArg (fun u : ℂˣ => (u : ℂ)) (elaExpC_eq_stage P₀ x 0 hx)
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 :=
    Subtype.ext ((hE_stage0 (i_K * π_K) hx0).trans hv0)
  have hE1 : ((E ℓ : Kˣ) : K) = π_K :=
    Subtype.ext ((hE_stage0 ℓ hx1).trans hv1)
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ :=
    Subtype.ext ((hE_stage0 (π_K * ℓ) hx2).trans hv2)
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ :=
    Subtype.ext ((hE_stage0 (w₂ * ℓ) hx3).trans hv3)
  have hE4 : ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) := by
    have hlin : w₃ * ℓ = π_K * ℓ + w₂ * ℓ := by rw [hw₃_sum, add_mul]
    rw [hlin, hadd, Units.val_mul, hE2, hE3]
    exact Subtype.ext hw₂_mul_w₃
  have hker : ∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K) := by
    intro x
    rw [elaExp_ker P₀, hker_seed x.1]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, Subtype.ext hk⟩, fun ⟨k, hk⟩ => ⟨k, congrArg Subtype.val hk⟩⟩
  let lam_K : Fin 4 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]
  have hlamK_comp : (Submodule.subtype K_sub.toSubmodule ∘ lam_K) =
      ![Complex.I * π_C, ℓ_C, π_C * ℓ_C, w₂_C * ℓ_C] := by
    ext j; fin_cases j <;> rfl
  have hlamK_li : LinearIndependent ℚ lam_K :=
    LinearIndependent.of_comp (Submodule.subtype K_sub.toSubmodule) (hlamK_comp ▸ hlam_li)
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range lam_K)
  let V₄ : Submodule ℚ K :=
    Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ])
  have hw₃_span : w₃ ∈ Submodule.span ℚ (Set.range ![(1 : K), π_K, w₂]) := by
    rw [hw₃_sum]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩)
  have hV4_eq_V3 : V₄ = V₃ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
      · change w₃ * ℓ ∈ V₃
        rw [hw₃_sum, add_mul]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨2, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hrank3 : Module.finrank ℚ V₃ = 4 := by
    rw [finrank_span_eq_card hlamK_li, Fintype.card_fin]
  have hrank4 : Module.finrank ℚ V₄ = 4 := by rw [hV4_eq_V3, hrank3]
  have : FiniteDimensional ℚ V₄ := Module.finite_of_finrank_pos (by omega)
  let g2 : Fin 2 → K := ![ℓ, w₂]
  let G2 := IntermediateField.adjoin ℚ (Set.range g2)
  have hℓ_G2 : ℓ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hw₂_G2 : w₂ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hw₃_G2 : w₃ ∈ G2 := by
    have hw₂K_ne : w₂ ≠ 0 := fun h => hw₂_ne (congrArg Subtype.val h)
    have h : w₃ = (N : K) / w₂ := by
      rw [eq_div_iff hw₂K_ne, mul_comm]
      exact Subtype.ext hw₂_mul_w₃
    rw [h]; exact G2.div_mem (G2.intCast_mem N) hw₂_G2
  have hπ_G2 : π_K ∈ G2 := by
    have h : π_K = w₃ - w₂ := eq_sub_of_add_eq hw₃_sum.symm
    rw [h]; exact G2.sub_mem hw₃_G2 hw₂_G2
  have hmemAlg2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
  have hi_alg2 : IsAlgebraic ↥G2 i_K :=
    (IsAlgebraic.of_pow (n := 2) two_pos
      (by rw [hi_sq]; exact (isAlgebraic_one (R := ℚ) (A := K)).neg)).tower_top ↥G2
  have halg_lamK : ∀ x ∈ Set.range lam_K ∪ Set.range (fun i => ((E (lam_K i) : Kˣ) : K)),
      IsAlgebraic ↥G2 x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact hi_alg2.mul (hmemAlg2 _ hπ_G2)
      · exact hmemAlg2 _ hℓ_G2
      · exact hmemAlg2 _ (G2.mul_mem hπ_G2 hℓ_G2)
      · exact hmemAlg2 _ (G2.mul_mem hw₂_G2 hℓ_G2)
    · fin_cases j
      · change IsAlgebraic ↥G2 ((E (i_K * π_K) : Kˣ) : K)
        rw [hE0]; exact hmemAlg2 _ (G2.neg_mem G2.one_mem)
      · change IsAlgebraic ↥G2 ((E ℓ : Kˣ) : K)
        rw [hE1]; exact hmemAlg2 _ hπ_G2
      · change IsAlgebraic ↥G2 ((E (π_K * ℓ) : Kˣ) : K)
        rw [hE2]; exact hmemAlg2 _ hw₂_G2
      · change IsAlgebraic ↥G2 ((E (w₂ * ℓ) : Kˣ) : K)
        rw [hE3]; exact hmemAlg2 _ hw₃_G2
  have htrV4_le2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) ≤
      ((2 : ℕ) : Cardinal) := by
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam_K g2 halg_lamK
    have hV3_def : Submodule.span ℚ (Set.range lam_K) = V₃ := rfl
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam_K, hV3_def, ← hV4_eq_V3,
      ← trdeg_subspace_image_eq_algCl E V₄] at h1
    exact h1
  have htrV4_ge2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) := by
    have h2_le := card_le_trdeg_adjoin_range_of_algIndep hπℓ_K_ind
    have hsub : Set.range ![π_K, ℓ] ⊆
        (V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K) := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Or.inr ⟨ℓ, hV4_eq_V3 ▸ Submodule.subset_span ⟨1, rfl⟩, hE1⟩
      · exact Or.inl (hV4_eq_V3 ▸ Submodule.subset_span ⟨1, rfl⟩)
    exact h2_le.trans (trdeg_adjoin_mono ℚ hsub)
  have htrV4_eq2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₄ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₄ : Set K))) =
      ((2 : ℕ) : Cardinal) := le_antisymm htrV4_le2 htrV4_ge2
  have hpure : ExpFieldPureRelativePredimStep K E V₃ V₄ := by
    unfold ExpFieldPureRelativePredimStep
    rw [hV4_eq_V3]
  have hnot_rel : ¬ ExpFieldRelativeSchanuelStep K E V₃ V₄ := by
    rintro ⟨hdef1, _⟩
    rw [hrank4, htrV4_eq2] at hdef1
    have : (4 : ℕ) ≤ 3 := by exact_mod_cast hdef1
    omega
  have hnot_def1 : ¬ SatisfiesSchanuelDefectSubspace K E 1 := by
    intro hS1
    have hge := hS1 V₄ inferInstance
    rw [hrank4, ← trdeg_subspace_image_eq_algCl E V₄, htrV4_eq2] at hge
    have : (4 : ℕ) ≤ 3 := by exact_mod_cast hge
    omega
  have hAIL : SatisfiesAIL K E := satisfiesAIL_elaField_of_alg_locus P₀ hu_ind hlocus
  have hAlgCl : IsAlgClosed K := isAlgClosed_elaField P₀
  obtain ⟨_, hHL, hGS, hB, h4, h5, h6⟩ := @fullSuite_of_satisfiesAIL K _ _ hAlgCl E hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  exact ⟨K, inferInstance, inferInstance, hAlgCl, countable_elaField P₀,
    E, i_K, π_K, ℓ, w₂, w₃, V₃, V₄, h0, hadd, hsurj, hi_sq, hπ_K_tr,
    hE0, hE1, hE2, hE3, hE4, hker, hw₃_sum, hw₃_span, rfl, rfl, hV4_eq_V3,
    hrank3, hrank4, htrV4_eq2, hpure, hnot_rel, hnot_def1, hπℓ_K_ind,
    hAIL, hS4F, satisfiesStrongFourExp_of_full hS4F, h4, h5, h6, hB, hGS, hHL⟩

/-! ## Section 2: Strict Weakening of `PiTowerRelativeSchanuel4` via 3-Tuple Schanuel (`PiTowerPureStepAndThreeTuple4`) -/

/-- **Strict Weakening Candidate (`PiTowerPureStepAndThreeTuple4`):**
Replaces the 5-generator subspace condition `δ(V₄) ≥ -1` in `PiTowerRelativeSchanuel4` by the
single 3-tuple Schanuel instance `SchanuelAt piTet4ThreeTuple` (`![i π, log π, (^3 π) log π]`,
zero mention of `^2 π`) alongside `PureRelativePredimStep4`. -/
def PiTowerPureStepAndThreeTuple4 : Prop :=
  PureRelativePredimStep4 ∧ PiTower.SchanuelAt PiTower.piTet4ThreeTuple

/-- Abstract exponential-field counterpart of `PiTowerPureStepAndThreeTuple4`. -/
def ExpFieldPureStepAndThreeTuple (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (i_K π_K ℓ : K) (V₃ V₄ : Submodule ℚ K) (w₃ : K) : Prop :=
  ExpFieldPureRelativePredimStep K E V₃ V₄ ∧
  ExpFieldSchanuelAt E ![i_K * π_K, ℓ, w₃ * ℓ]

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

/-- **Implication 1 (`PiTowerRelativeSchanuel4 → PiTowerPureStepAndThreeTuple4`):**
On `(ℂ, exp)`, `PiTowerRelativeSchanuel4` implies `SchanuelAt piTet4ThreeTuple` (using
`4 ≤ finrank ℚ piTowerSubspace4` and showing `ℚ(V₄ ∪ exp(V₄))` adjoins at most `^2 π` over
`ℚ(piTet4ThreeTuple ∪ exp ∘ piTet4ThreeTuple)`, with `^2 π` algebraic over that field whenever
`finrank V₄ = 4`). -/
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
  -- `piTowerExponents 4 ∪ exp ∘ piTowerExponents 4` lies in `ℚ(insert w₂C S₃)`.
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
    have hsubF : IntermediateField.adjoin ℚ
        (Set.range (PiTower.piTowerExponents 4) ∪
          Set.range (Complex.exp ∘ PiTower.piTowerExponents 4)) ≤
        IntermediateField.adjoin ℚ (insert w₂C S₃) :=
      IntermediateField.adjoin_le_iff.mpr hsub_ins
    exact (trdeg_le_of_injective (IntermediateField.inclusion hsubF)
      (IntermediateField.inclusion_injective hsubF)).trans
      (trdeg_adjoin_insert_le_add_one w₂C S₃)
  have htr3_fin : Algebra.trdeg ℚ F₃_top < Cardinal.aleph0 := by
    have hcard : Algebra.trdeg ℚ F₃_top ≤ #S₃ := trdeg_adjoin_le_card S₃
    have hfin : S₃.Finite := (Set.finite_range _).union (Set.finite_range _)
    exact lt_of_le_of_lt hcard (Cardinal.lt_aleph0_iff_set_finite.mpr hfin)
  have hge4 : 4 ≤ Module.finrank ℚ piTowerSubspace4 := by
    have heq : Set.range (PiTower.piTowerExponents 4) =
        Set.range (PiTower.CoupledComplexTowerRank4.coupledTowerLogs Real.pi) := by
      ext z; simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
            PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
        · exact ⟨2, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
            PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
        · exact ⟨3, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
            PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
        · exact ⟨4, by simp [PiTower.piTowerExponents, PiTower.piSchanuelExponents,
            PiTower.CoupledComplexTowerRank4.coupledTowerLogs]⟩
      · rintro ⟨i, rfl⟩; fin_cases i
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
  · -- Subcase A: `finrank V₄ ≥ 5` gives `5 ≤ trdeg F₃_top + 1 + 1`, hence `3 ≤ trdeg F₃_top`.
    have h5_le : ((5 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F₃_top + 1 + 1 :=
      (Nat.cast_le.mpr h5).trans (hdef1.trans (add_le_add_left htr4_le_add1 1))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp htr3_fin
    rw [hm] at h5_le ⊢
    have hm_ge : 5 ≤ m + 1 + 1 := by exact_mod_cast h5_le
    exact_mod_cast (show 3 ≤ m by omega)
  · -- Subcase B: `finrank V₄ = 4` forces a `ℚ`-linear dependence among `1, π, ^2 π, ^3 π`,
    -- making `w₂C` algebraic over `F₃_top`, so `4 ≤ trdeg V₄ + 1 ≤ trdeg F₃_top + 1`!
    have hnot_li4 : ¬ LinearIndependent ℚ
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
            rw [ht3_rat]
            simp only [Rat.smul_def]
            push_cast; ring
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
            dsimp only [w₂C]
            exact_mod_cast hpowR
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
      have hsubF : IntermediateField.adjoin ℚ
          (Set.range (PiTower.piTowerExponents 4) ∪
            Set.range (Complex.exp ∘ PiTower.piTowerExponents 4)) ≤
          IntermediateField.adjoin ℚ (insert w₂C S₃) :=
        IntermediateField.adjoin_le_iff.mpr hsub_ins
      exact (trdeg_le_of_injective (IntermediateField.inclusion hsubF)
        (IntermediateField.inclusion_injective hsubF)).trans
        (trdeg_adjoin_le_of_forall_isAlgebraic F₃_top halg_ins)
    have h4_le : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F₃_top + 1 :=
      (Nat.cast_le.mpr hge4).trans (hdef1.trans (add_le_add_left htr4_le_F3 1))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp htr3_fin
    rw [hm] at h4_le ⊢
    have hm_ge : 4 ≤ m + 1 := by exact_mod_cast h4_le
    exact_mod_cast (show 3 ≤ m by omega)

/-! ## Section 3: Unconditional Degenerate-Branch Consequences & Lock-1 Audit of `FourExponentials` / `CoupledPiTowerTrdegTwo` (`Goal 2`) -/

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

/-- Polynomial algebraicity over `ℚ(π)` for the degenerate branch `^3 π = q₀ + q₁ π + q₂ (^2 π)`
under `^4 π = N` (valid for ALL `(q₀, q₁, q₂) ∈ ℚ³`, both `q₂ ≠ 0` and `q₂ = 0`). -/
theorem isAlgebraic_tet2_over_pi_of_tet3_linear_and_tet4_int {N : ℤ}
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

private theorem not_algIndep_pair_of_isAlgebraic_over_first {x y : ℝ}
    (halg : IsAlgebraic ↥(IntermediateField.adjoin ℚ ({x} : Set ℝ)) y) :
    ¬ AlgebraicIndependent ℚ ![x, y] := by
  intro hind
  let F1 := IntermediateField.adjoin ℚ ({x} : Set ℝ)
  have h2_le := card_le_trdeg_adjoin_range_of_algIndep hind
  have halg_F2 : ∀ u ∈ Set.range ![x, y], IsAlgebraic ↥F1 u := by
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact isAlgebraic_algebraMap (R := ↥F1) (A := ℝ)
        ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x)⟩
    · exact halg
  have hF1_le1 : Algebra.trdeg ℚ F1 ≤ ((1 : ℕ) : Cardinal) := by
    have hcard : #({x} : Set ℝ) = 1 := Cardinal.mk_singleton x
    exact (trdeg_adjoin_le_card ({x} : Set ℝ)).trans_eq hcard
  have h21 : (2 : ℕ) ≤ 1 := by
    exact_mod_cast h2_le.trans ((trdeg_adjoin_le_of_forall_isAlgebraic F1 halg_F2).trans hF1_le1)
  omega

/-- **Goal 2A (Complete Unconditional Consequences of the Degenerate Branch):**
Suppose `^3 π = q₀ + q₁ π + q₂ (^2 π)` (`q₀, q₁, q₂ ∈ ℚ`) and `^4 π = N` (`N : ℤ`). Then
**unconditionally** (for ALL `(q₀, q₁, q₂) ∈ ℚ³`, whether `q₂ ≠ 0` or `q₂ = 0`):
1. `3 < N`, `Irrational (^3 π)`, and `q₁ ≠ 0 ∨ q₂ ≠ 0`;
2. BOTH `^2 π = π^π` AND `^3 π` are algebraic over `ℚ(π)` (`¬ AlgebraicIndependent ℚ ![π, ^2 π]`
   and `¬ AlgebraicIndependent ℚ ![π, ^3 π]`);
3. `trdeg_ℚ ℚ(π, ^2 π, ^3 π, ^4 π) = 1` and `trdeg_ℚ ℚ(π, log π, ^2 π, ^3 π, ^4 π) ≤ 2`;
4. Combining with `CoupledPiTowerTrdegTwo` (`coupled_pi_tower_algebraicIndependent_disjunction`)
   eliminates `AlgebraicIndependent ℚ ![π, π^π]` and narrows the 4-way disjunction unconditionally
   to the 3-way disjunction:
   `AlgebraicIndependent ℚ ![π, log π] ∨ AlgebraicIndependent ℚ ![π, π^(π²)] ∨
    AlgebraicIndependent ℚ ![π, π^(π³)]`. -/
theorem degenerate_branch_unconditional_consequences {N : ℤ} {q₀ q₁ q₂ : ℚ}
    (ht3_eq : PiTower.tetration Real.pi 3 =
      (q₀ : ℝ) + (q₁ : ℝ) * Real.pi + (q₂ : ℝ) * PiTower.tetration Real.pi 2)
    (htet4 : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    let F_pi := IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ)
    (3 : ℤ) < N ∧
    Irrational (PiTower.tetration Real.pi 3) ∧
    (q₁ ≠ 0 ∨ q₂ ≠ 0) ∧
    IsAlgebraic ↥F_pi (PiTower.tetration Real.pi 2) ∧
    IsAlgebraic ↥F_pi (PiTower.tetration Real.pi 3) ∧
    ¬ AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 2] ∧
    ¬ AlgebraicIndependent ℚ ![Real.pi, PiTower.tetration Real.pi 3] ∧
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ({Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3,
          PiTower.tetration Real.pi 4} : Set ℝ)) = ((1 : ℕ) : Cardinal) ∧
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ({Real.pi, Real.log Real.pi, PiTower.tetration Real.pi 2,
          PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4} : Set ℝ)) ≤
      ((2 : ℕ) : Cardinal) ∧
    (AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi] ∨
      AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 2)] ∨
      AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 3)]) := by
  intro F_pi
  have hN_gt3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N htet4
  have hirr3 : Irrational (PiTower.tetration Real.pi 3) :=
    PiTower.tet4_int_implies_irrational_tet3 ⟨N, htet4⟩
  have hq_nontriv : q₁ ≠ 0 ∨ q₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hirr3 ⟨q₀, by simpa [hboth.1, hboth.2] using ht3_eq.symm⟩
  have hw2_alg : IsAlgebraic ↥F_pi (PiTower.tetration Real.pi 2) :=
    isAlgebraic_tet2_over_pi_of_tet3_linear_and_tet4_int htet4 ht3_eq
  have hpi_mem : Real.pi ∈ F_pi := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hmemAlg : ∀ z ∈ F_pi, IsAlgebraic ↥F_pi z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥F_pi) (A := ℝ) ⟨z, hz⟩
  have hw3_alg : IsAlgebraic ↥F_pi (PiTower.tetration Real.pi 3) := by
    rw [ht3_eq]
    exact (hmemAlg _ (F_pi.add_mem (F_pi.algebraMap_mem q₀)
      (F_pi.mul_mem (F_pi.algebraMap_mem q₁) hpi_mem))).add
      ((hmemAlg _ (F_pi.algebraMap_mem q₂)).mul hw2_alg)
  have hnot_ind2 := not_algIndep_pair_of_isAlgebraic_over_first hw2_alg
  have hnot_ind3 := not_algIndep_pair_of_isAlgebraic_over_first hw3_alg
  -- `trdeg_ℚ ℚ(π, ^2 π, ^3 π, ^4 π) = 1`.
  let S_pure : Set ℝ :=
    {Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4}
  have halg_pure : ∀ x ∈ S_pure, IsAlgebraic ↥F_pi x := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact hmemAlg _ hpi_mem
    · exact hw2_alg
    · exact hw3_alg
    · rw [htet4]; exact hmemAlg _ (F_pi.intCast_mem N)
  have hFpi_le1 : Algebra.trdeg ℚ F_pi ≤ ((1 : ℕ) : Cardinal) := by
    have hcard : #({Real.pi} : Set ℝ) = 1 := Cardinal.mk_singleton Real.pi
    exact (trdeg_adjoin_le_card ({Real.pi} : Set ℝ)).trans_eq hcard
  have htr_pure_le1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_pure) ≤ ((1 : ℕ) : Cardinal) :=
    (trdeg_adjoin_le_of_forall_isAlgebraic F_pi halg_pure).trans hFpi_le1
  have htr_pure_ge1 : ((1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_pure) := by
    have hpi_ind : AlgebraicIndependent ℚ ![Real.pi] :=
      algIndep_singleton_of_transcendental PiTower.transcendental_pi
    have h1_le := card_le_trdeg_adjoin_range_of_algIndep hpi_ind
    have hsub : Set.range ![Real.pi] ⊆ S_pure := by
      rintro _ ⟨i, rfl⟩; fin_cases i; exact Or.inl rfl
    exact h1_le.trans (trdeg_adjoin_mono ℚ hsub)
  have htr_pure_eq1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_pure) = ((1 : ℕ) : Cardinal) :=
    le_antisymm htr_pure_le1 htr_pure_ge1
  -- `trdeg_ℚ ℚ(π, log π, ^2 π, ^3 π, ^4 π) ≤ 2`.
  let S_log : Set ℝ :=
    {Real.pi, Real.log Real.pi, PiTower.tetration Real.pi 2,
      PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 4}
  have hsub_log : S_log ⊆ insert (Real.log Real.pi) S_pure := by
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have htr_log_le2 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_log) ≤ ((2 : ℕ) : Cardinal) := by
    calc Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_log)
        ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert (Real.log Real.pi) S_pure)) :=
          trdeg_adjoin_mono ℚ hsub_log
      _ ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_pure) + 1 :=
          trdeg_adjoin_insert_le_add_one (Real.log Real.pi) S_pure
      _ = ((1 : ℕ) : Cardinal) + 1 := by rw [htr_pure_eq1]
      _ = ((2 : ℕ) : Cardinal) := by norm_num
  -- Narrow `CoupledPiTowerTrdegTwo.coupled_pi_tower_algebraicIndependent_disjunction`!
  have hdisj : AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi] ∨
      AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 2)] ∨
      AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 3)] := by
    rcases PiTower.CoupledPiTowerTrdegTwo.coupled_pi_tower_algebraicIndependent_disjunction with
      h1 | h2 | h3 | h4
    · exact Or.inl h1
    · rw [← PiTower.tetration_two] at h2
      exact absurd h2 hnot_ind2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)
  exact ⟨hN_gt3, hirr3, hq_nontriv, hw2_alg, hw3_alg, hnot_ind2, hnot_ind3,
    htr_pure_eq1, htr_log_le2, hdisj⟩

/-- **Goal 2B (`SchanuelAt piTet4ThreeTuple` Kills the Degenerate Branch):**
Pointwise 3-tuple Schanuel on `piTet4ThreeTuple = ![i π, log π, (^3 π) log π]` (`MinimalHypotheses`)
completely rules out `^3 π ∈ span_ℚ {1, π, ^2 π} ∧ ^4 π ∈ ℤ`. -/
theorem schanuel3_kills_degenerate_branch
    (hS3 : PiTower.SchanuelAt PiTower.piTet4ThreeTuple) :
    ¬ (PiTower.tetration Real.pi 3 ∈
        Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2]) ∧
      ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) := by
  rintro ⟨hw3_mem, ⟨N, hN⟩⟩
  rcases mem_span_triple_exists hw3_mem with ⟨q₀, q₁, q₂, hq⟩
  have ht3_eq : PiTower.tetration Real.pi 3 =
      (q₀ : ℝ) + (q₁ : ℝ) * Real.pi + (q₂ : ℝ) * PiTower.tetration Real.pi 2 := by
    rw [hq]; ring
  obtain ⟨_, _, _, _, _, _, hnot_ind3, _⟩ :=
    degenerate_branch_unconditional_consequences ht3_eq hN
  have hind3 := PiTower.schanuel3_and_tet4_int_implies_algIndep_pi_log_pi_tet3 hN hS3
  let idx : Fin 2 → Fin 3 := ![0, 2]
  have hidx : Function.Injective idx := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | simp [idx] at hij
  have hind_pair := hind3.comp idx hidx
  have heq : (![Real.pi, Real.log Real.pi, PiTower.tetration Real.pi 3] ∘ idx) =
      ![Real.pi, PiTower.tetration Real.pi 3] := by
    ext i; fin_cases i <;> rfl
  rw [heq] at hind_pair
  exact hnot_ind3 hind_pair

/-- **Implication 2 (`PiTowerPureStepAndThreeTuple4 → ^4 π ∉ ℤ`):**
Combining `schanuel3_kills_degenerate_branch` with
`pureRelativePredimStep4_and_tet3_not_mem_span_implies_not_int_tet4` closes BOTH branches without
`δ(V₄) ≥ -1`! -/
theorem pureStep_and_threeTuple_implies_not_int_tet4
    (h : PiTowerPureStepAndThreeTuple4) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  have hw3_not_mem : PiTower.tetration Real.pi 3 ∉
      Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2]) :=
    fun hw3 => schanuel3_kills_degenerate_branch h.2 ⟨hw3, ⟨N, hN⟩⟩
  exact pureRelativePredimStep4_and_tet3_not_mem_span_implies_not_int_tet4
    ⟨h.1, hw3_not_mem⟩ ⟨N, hN⟩

/-- **Complete Weakening Chain (`PiTowerSubspaceSchanuel4 → PiTowerRelativeSchanuel4 →
PiTowerPureStepAndThreeTuple4 → ^4 π ∉ ℤ`)** — Step 2 & 3 on `(ℂ, exp)`. -/
theorem relative_to_pureStep_and_threeTuple_to_not_int_tet4 :
    (PiTowerRelativeSchanuel4 → PiTowerPureStepAndThreeTuple4) ∧
    (PiTowerPureStepAndThreeTuple4 → ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) :=
  ⟨relative_schanuel4_implies_pureStep_and_threeTuple,
    pureStep_and_threeTuple_implies_not_int_tet4⟩

private theorem linIndep_one_sqrt2_sqrt3 :
    LinearIndependent ℚ ![(1 : ℝ), Real.sqrt 2, Real.sqrt 3] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 + (c 2 : ℝ) * Real.sqrt 3 = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hc
  have hiso : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 = -(c 2 : ℝ) * Real.sqrt 3 := by linarith
  have hsq := congrArg (fun x : ℝ => x ^ (2 : ℕ)) hiso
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
  have hirr_sqrt3 : Irrational (Real.sqrt 3) := by
    refine Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)
  rcases mul_eq_zero.mp hc01 with hc0 | hc1
  · -- `c 0 = 0`: `2 * c 1 ^ 2 = 3 * c 2 ^ 2` in `ℚ`, impossible for `(c 1, c 2) ≠ (0, 0)` mod 3.
    have hmod3 : ∀ u : ℕ, 3 ∣ 2 * (u * u) → 3 ∣ u := by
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
        have hsq' : 2 * c 1 ^ (2 : ℕ) - 3 * c 2 ^ (2 : ℕ) = 0 := by
          simpa [hc0] using hrat_sq
        dsimp only [r]
        field_simp [hc2_ne]
        linear_combination hsq'
      have hnum_denQ : 2 * (r.num : ℚ) ^ (2 : ℕ) = 3 * (r.den : ℚ) ^ (2 : ℕ) := by
        have hd : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
        calc 2 * (r.num : ℚ) ^ (2 : ℕ)
            = 2 * (r * (r.den : ℚ)) ^ (2 : ℕ) := by rw [hd]
          _ = (2 * r ^ (2 : ℕ)) * (r.den : ℚ) ^ (2 : ℕ) := by ring
          _ = 3 * (r.den : ℚ) ^ (2 : ℕ) := by rw [hr_sq]
      have hnum_denZ : 2 * r.num ^ (2 : ℕ) = 3 * (r.den : ℤ) ^ (2 : ℕ) := by
        exact_mod_cast hnum_denQ
      have habs_sq : ((r.num.natAbs : ℤ)) ^ (2 : ℕ) = r.num ^ (2 : ℕ) := Int.natAbs_sq r.num
      rw [← habs_sq] at hnum_denZ
      have hnat : 2 * (r.num.natAbs * r.num.natAbs) = 3 * (r.den * r.den) := by
        have hpowN : 2 * r.num.natAbs ^ (2 : ℕ) = 3 * r.den ^ (2 : ℕ) := by
          exact_mod_cast hnum_denZ
        simpa [sq] using hpowN
      obtain ⟨k, hk⟩ := hmod3 r.num.natAbs ⟨r.den * r.den, hnat⟩
      have hn_dvd : 3 ∣ r.den := by
        have h3 : 3 * (r.den * r.den) = 3 * (6 * (k * k)) := by rw [← hnat, hk]; ring
        have hden6 : r.den * r.den = 6 * (k * k) := by omega
        refine hmod3 r.den ⟨4 * (k * k), by rw [hden6]; ring⟩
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
  · -- `c 1 = 0`: `c 0 + c 2 * √3 = 0`, discharged by `irrational_sqrt` at `3`.
    have hc2_0 : c 2 = 0 := by
      by_contra hc2_ne
      apply hirr_sqrt3
      refine ⟨-(c 0 / c 2), ?_⟩
      have hc2R : (c 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc2_ne
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
      push_cast; field_simp [hc2R]; linarith
    have hc0_0 : c 0 = 0 := by
      rw [hc1, hc2_0] at hsum; simpa using hsum
    intro i; fin_cases i
    · exact hc0_0
    · exact hc1
    · exact hc2_0

/-- **Strict Weakening Separation (`w₂ = √2, w₃ = √3` ELA Model, `δ(V₄) = -2`):**
Unconditionally, there exists a countable algebraically closed characteristic-zero exponential field
`(K, E)` with surjective `E`, `i_K ^ 2 = -1`, `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`,
`w₂ ^ 2 = 2`, `w₃ ^ 2 = 3`, `4 ≤ Module.finrank ℚ V₄` (`finrank V₃ = 4`, `finrank V₄ = 5`),
`trdeg V₃ = 2`, and `trdeg V₄ = 3` (`δ(V₄) = 3 - 5 = -2 < -1`), in which:
- **`ExpFieldPureStepAndThreeTuple K E i_K π_K ℓ V₃ V₄ w₃` HOLDS** (`5 + 2 ≤ 4 + 3` and
  `3 ≤ trdeg ℚ(![i_K * π_K, ℓ, w₃ * ℓ] ∪ E(...))`), and `¬ ∃ N : ℤ, w₄ = N`,
- **`ExpFieldRelativeSchanuelStep K E V₃ V₄` (`PiTowerRelativeSchanuel4`) FAILS** (`5 ≰ 3 + 1`)! -/
theorem pureStep_and_threeTuple_strictly_weaker_than_relative_model :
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
  have hℓ_ne : ℓ_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 0 (by rw [show gen 0 = 0 from h0]; exact isAlgebraic_zero)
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
  -- `lam5_C = ![I * π_C, ℓ_C, π_C * ℓ_C, w₂_C * ℓ_C, w₃_C * ℓ_C]` is `ℚ`-linearly independent.
  let lam5_C : Fin 5 → ℂ := ![Complex.I * π_C, ℓ_C, π_C * ℓ_C, w₂_C * ℓ_C, w₃_C * ℓ_C]
  have hlam5_li : LinearIndependent ℚ lam5_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℂ) * (Complex.I * π_C) +
        ((c 1 : ℂ) + (c 2 : ℂ) * π_C + (c 3 : ℂ) * w₂_C + (c 4 : ℂ) * w₃_C) * ℓ_C = 0 := by
      have h1 : ∑ i : Fin 5, (c i : ℂ) * lam5_C i = 0 := by simpa [Rat.smul_def] using hc
      have h0 : lam5_C 0 = Complex.I * π_C := rfl
      have h1' : lam5_C 1 = ℓ_C := rfl
      have h2 : lam5_C 2 = π_C * ℓ_C := rfl
      have h3 : lam5_C 3 = w₂_C * ℓ_C := rfl
      have h4 : lam5_C 4 = w₃_C * ℓ_C := rfl
      rw [Fin.sum_univ_five, h0, h1', h2, h3, h4] at h1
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
      have hevC := congrArg (Subtype.val : ↥B₀ → ℂ) hevB
      simpa [P] using hevC
    have hc0 : c 0 = 0 := by
      have h01 := hevalC 0 1
      simp only [Rat.cast_zero, Rat.cast_one, mul_one, mul_zero, add_zero] at h01
      have hc0C : (c 0 : ℂ) = 0 := (mul_eq_zero.mp h01).resolve_right Complex.I_ne_zero
      exact_mod_cast hc0C
    have hc2 : c 2 = 0 := by
      have h10 := hevalC 1 0
      have h11 := hevalC 1 1
      simp only [hc0, Rat.cast_zero, Rat.cast_one, zero_mul, zero_add, mul_zero, add_zero,
        mul_one] at h10 h11
      have hc2C : (c 2 : ℂ) = 0 := by linear_combination h11 - h10
      exact_mod_cast hc2C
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
  -- Build `P₀ : PartialExpSubfield` inside `Ω_sub = algCl ℚ(gen)`.
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hB₀_le_Ω : B₀ ≤ Ω_sub := by
    intro z hz
    rw [mem_algCl_iff] at hz ⊢
    let ι := (IntermediateField.inclusion
      (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ IntermediateField.adjoin ℚ (Set.range gen))).toRingHom
    rcases hz with ⟨p, hp_ne, hp_eval⟩
    refine ⟨p.map ι, Polynomial.map_ne_zero hp_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp_eval
  have hℓ_Ω : ℓ_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
  have hπ_Ω : π_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
  have hw₄_Ω : w₄_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩)
  have hw₂_Ω : w₂_C ∈ Ω_sub := hB₀_le_Ω hw₂_B₀
  have hw₃_Ω : w₃_C ∈ Ω_sub := hB₀_le_Ω hw₃_B₀
  have hI_Ω : Complex.I ∈ Ω_sub := hB₀_le_Ω I_mem_algCl_bot
  have hlam5_Ω : ∀ j : Fin 5, lam5_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.mul_mem hI_Ω hπ_Ω
    · exact hℓ_Ω
    · exact Ω_sub.mul_mem hπ_Ω hℓ_Ω
    · exact Ω_sub.mul_mem hw₂_Ω hℓ_Ω
    · exact Ω_sub.mul_mem hw₃_Ω hℓ_Ω
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range lam5_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hlam5_Ω j
    · exact Ω_sub.zero_mem
    · intro a b _ _ ha hb; exact Ω_sub.add_mem ha hb
    · intro q a _ ha; rw [Rat.smul_def]; exact Ω_sub.mul_mem (Ω_sub.algebraMap_mem q) ha
  let bD₀ : Module.Basis (Fin 5) ℚ D₀ := Module.Basis.span hlam5_li
  let ev_C : Fin 5 → ℂ := ![-1, π_C, w₂_C, w₃_C, w₄_C]
  have hev_ne : ∀ j : Fin 5, ev_C j ≠ 0 := by
    intro j; fin_cases j
    · norm_num [ev_C]
    · exact hπ_ne
    · exact hw₂_ne
    · exact hw₃_ne
    · exact hw₄_ne
  have hev_Ω : ∀ j : Fin 5, ev_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.neg_mem Ω_sub.one_mem
    · exact hπ_Ω
    · exact hw₂_Ω
    · exact hw₃_Ω
    · exact hw₄_Ω
  let U : Fin 5 → ℚ → ℂˣ := fun j t =>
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
      subst hj0; simp [qRootUnit, qRoot_one, ev_C]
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
  have hE₀_single : ∀ (j : Fin 5) (t : ℚ), E₀ (t • bD₀ j) = U j t := by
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
  have hE₀_basis : ∀ j : Fin 5, ((E₀ (bD₀ j) : ℂˣ) : ℂ) = ev_C j := by
    intro j
    have h1 : bD₀ j = (1 : ℚ) • bD₀ j := (one_smul ℚ _).symm
    rw [h1, hE₀_single, hU_one]
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  let E : K → Kˣ := elaExp P₀
  have h0 : E 0 = 1 := elaExp_zero P₀
  have hadd : ∀ a b : K, E (a + b) = E a * E b := elaExp_add P₀
  have hsurj : Function.Surjective E := elaExp_surjective P₀
  have hF_le : P₀.F ≤ K_sub := elaChain_F_le_elaField P₀ 0
  let i_K : K := ⟨Complex.I, hF_le hI_Ω⟩
  let ℓ : K := ⟨ℓ_C, hF_le hℓ_Ω⟩
  let π_K : K := ⟨π_C, hF_le hπ_Ω⟩
  let w₂ : K := ⟨w₂_C, hF_le hw₂_Ω⟩
  let w₃ : K := ⟨w₃_C, hF_le hw₃_Ω⟩
  let w₄ : K := ⟨w₄_C, hF_le hw₄_Ω⟩
  have hi_sq : i_K ^ (2 : ℕ) = -1 := Subtype.ext Complex.I_sq
  have hw₂_sq : w₂ ^ (2 : ℕ) = 2 := Subtype.ext (by
    change w₂_C ^ (2 : ℕ) = 2; dsimp only [w₂_C]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hw₃_sq : w₃ ^ (2 : ℕ) = 3 := Subtype.ext (by
    change w₃_C ^ (2 : ℕ) = 3; dsimp only [w₃_C]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hgenK_ind : AlgebraicIndependent ℚ ![ℓ, π_K, w₄] := by
    have hcomp : (K_sub.val ∘ ![ℓ, π_K, w₄]) = gen := by ext r; fin_cases r <;> rfl
    exact AlgebraicIndependent.of_comp K_sub.val (hcomp ▸ hgenQ)
  have hπ_tr : Transcendental ℚ π_K := hgenK_ind.transcendental 1
  have hE_stage0 : ∀ (x : K) (hx : x.1 ∈ D₀), ((E x : Kˣ) : K).1 = ((E₀ ⟨x.1, hx⟩ : ℂˣ) : ℂ) := by
    intro x hx
    change ((elaExpC P₀ x : ℂˣ) : ℂ) = _
    exact congrArg (fun u : ℂˣ => (u : ℂ)) (elaExpC_eq_stage P₀ x 0 hx)
  have hbD₀_val : ∀ j : Fin 5, (bD₀ j : ℂ) = lam5_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hlam5_li j)
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    apply Subtype.ext; have hx : (i_K * π_K).1 ∈ D₀ := Submodule.subset_span ⟨0, rfl⟩
    rw [hE_stage0 _ hx, show (⟨(i_K * π_K).1, hx⟩ : D₀) = bD₀ 0 from Subtype.ext (hbD₀_val 0).symm,
      hE₀_basis 0]; rfl
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by
    apply Subtype.ext; have hx : ℓ.1 ∈ D₀ := Submodule.subset_span ⟨1, rfl⟩
    rw [hE_stage0 _ hx, show (⟨ℓ.1, hx⟩ : D₀) = bD₀ 1 from Subtype.ext (hbD₀_val 1).symm,
      hE₀_basis 1]; rfl
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ := by
    apply Subtype.ext; have hx : (π_K * ℓ).1 ∈ D₀ := Submodule.subset_span ⟨2, rfl⟩
    rw [hE_stage0 _ hx, show (⟨(π_K * ℓ).1, hx⟩ : D₀) = bD₀ 2 from Subtype.ext (hbD₀_val 2).symm,
      hE₀_basis 2]; rfl
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ := by
    apply Subtype.ext; have hx : (w₂ * ℓ).1 ∈ D₀ := Submodule.subset_span ⟨3, rfl⟩
    rw [hE_stage0 _ hx, show (⟨(w₂ * ℓ).1, hx⟩ : D₀) = bD₀ 3 from Subtype.ext (hbD₀_val 3).symm,
      hE₀_basis 3]; rfl
  have hE4 : ((E (w₃ * ℓ) : Kˣ) : K) = w₄ := by
    apply Subtype.ext; have hx : (w₃ * ℓ).1 ∈ D₀ := Submodule.subset_span ⟨4, rfl⟩
    rw [hE_stage0 _ hx, show (⟨(w₃ * ℓ).1, hx⟩ : D₀) = bD₀ 4 from Subtype.ext (hbD₀_val 4).symm,
      hE₀_basis 4]; rfl
  let lam5_K : Fin 5 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]
  have hlam5K_comp : (Submodule.subtype K_sub.toSubmodule ∘ lam5_K) = lam5_C := by
    ext j; fin_cases j <;> rfl
  have hlam5K_li : LinearIndependent ℚ lam5_K :=
    LinearIndependent.of_comp (Submodule.subtype K_sub.toSubmodule) (hlam5K_comp ▸ hlam5_li)
  let lam4_K : Fin 4 → K := ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]
  have hlam4K_comp : lam4_K = lam5_K ∘ Fin.castSucc := by ext j; fin_cases j <;> rfl
  have hlam4K_li : LinearIndependent ℚ lam4_K := by
    rw [hlam4K_comp]; exact hlam5K_li.comp Fin.castSucc (Fin.castSucc_injective 4)
  let V₃ : Submodule ℚ K := Submodule.span ℚ (Set.range lam4_K)
  let V₄ : Submodule ℚ K := Submodule.span ℚ (Set.range lam5_K)
  have hrank3 : Module.finrank ℚ V₃ = 4 := by
    rw [finrank_span_eq_card hlam4K_li, Fintype.card_fin]
  have hrank4 : Module.finrank ℚ V₄ = 5 := by
    rw [finrank_span_eq_card hlam5K_li, Fintype.card_fin]
  -- Compute `trdeg V₃ = 2` (`ℚ(ℓ, π_K)`) and `trdeg V₄ = 3` (`ℚ(ℓ, π_K, w₄)`), and `trdeg z₃ = 3`.
  have hi_alg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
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
        · change IsAlgebraic ↥G2 ((E (i_K * π_K) : Kˣ) : K)
          rw [hE0]; exact hmem2 _ (G2.neg_mem G2.one_mem)
        · change IsAlgebraic ↥G2 ((E ℓ : Kˣ) : K)
          rw [hE1]; exact hmem2 _ hπ2
        · change IsAlgebraic ↥G2 ((E (π_K * ℓ) : Kˣ) : K)
          rw [hE2]; exact hw₂_alg.tower_top ↥G2
        · change IsAlgebraic ↥G2 ((E (w₂ * ℓ) : Kˣ) : K)
          rw [hE3]; exact hw₃_alg.tower_top ↥G2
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
    have hV4_def : Submodule.span ℚ (Set.range lam5_K) = V₄ := rfl
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam5_K, hV4_def,
      ← trdeg_subspace_image_eq_algCl E V₄] at h1
    exact h1
  let z₃ : Fin 3 → K := ![i_K * π_K, ℓ, w₃ * ℓ]
  have hz3_trdeg_ge3 : ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range z₃ ∪ Set.range (fun i => ((E (z₃ i) : Kˣ) : K)))) := by
    have h3_le_G3 : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ G3 :=
      card_le_trdeg_adjoin_range_of_algIndep hgenK_ind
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
    have : (5 : ℕ) ≤ 4 := by exact_mod_cast hdef1
    omega
  have hnot_int4 : ¬ ∃ N : ℤ, w₄ = (N : K) := by
    rintro ⟨N, hNw4⟩
    exact (hgenK_ind.transcendental 2)
      (by rw [show ![ℓ, π_K, w₄] 2 = (N : K) from hNw4]
          simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))
  exact ⟨K, inferInstance, inferInstance, isAlgClosed_elaField P₀, countable_elaField P₀,
    E, i_K, π_K, ℓ, w₂, w₃, w₄, V₃, V₄, h0, hadd, hsurj, hi_sq, hπ_tr,
    hE0, hE1, hE2, hE3, hE4, hw₂_sq, hw₃_sq, rfl, rfl, hrank3, hrank4,
    hpure_and_3, hnot_rel, hnot_int4⟩

/-- **Goal 2C (Lock-1 Separation of `FourExponentials`, `SixExponentials`, and `CoupledPiTowerTrdegTwo`
from the Degenerate Branch):**
For every integer `N ≥ 2`, there exists an algebraically closed exponential field `(K, E)` with
`E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, `w₃ ∈ span_ℚ {1, π_K, w₂}`, and `^4 π_K = N`
that satisfies **Full Strong Four Exponentials, Ordinary Four Exponentials, Six Exponentials,
`(AIL)`, AND `AlgebraicIndependent ℚ ![π_K, ℓ]` (`2 ≤ trdeg_ℚ ℚ(π_K, ℓ, E(π_K ℓ), E(π_K² ℓ), E(π_K³ ℓ))`)**.
Thus neither Four/Six Exponentials nor `CoupledPiTowerTrdegTwo` closes the degenerate branch! -/
theorem lock1_fourExp_and_coupledTrdegTwo_consistent_with_degenerate_branch
    (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      w₃ ∈ Submodule.span ℚ (Set.range ![(1 : K), π_K, w₂]) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesFourExp K E ∧ SatisfiesSixExp K E ∧
      AlgebraicIndependent ℚ ![π_K, ℓ] ∧
      ((2 : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            ({π_K, ℓ, ((E (π_K * ℓ) : Kˣ) : K),
              ((E (π_K ^ (2 : ℕ) * ℓ) : Kˣ) : K),
              ((E (π_K ^ (3 : ℕ) * ℓ) : Kˣ) : K)} : Set K)) := by
  obtain ⟨K, i1, i2, i3, _, E, i_K, π_K, ℓ, w₂, w₃, _, _, h0, hadd, _, hi_sq, hπ_tr,
    hE0, hE1, hE2, hE3, hE4, _, _, hw₃_span, _, _, _, _, _, _, _, _, _, hπℓ_ind,
    _, hS4F, _, h4, _, h6, _⟩ :=
    unconditional_degenerate_tet4_model_pureRelative_holds_defect_minus_two N hN
  have h2_le_F2 := card_le_trdeg_adjoin_range_of_algIndep hπℓ_ind
  have hsub5 : Set.range ![π_K, ℓ] ⊆
      ({π_K, ℓ, ((E (π_K * ℓ) : Kˣ) : K),
        ((E (π_K ^ (2 : ℕ) * ℓ) : Kˣ) : K),
        ((E (π_K ^ (3 : ℕ) * ℓ) : Kˣ) : K)} : Set K) := by
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  exact ⟨K, i1, i2, i3, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, hi_sq, hπ_tr,
    hE0, hE1, hE2, hE3, hE4, hw₃_span, hS4F, h4, h6, hπℓ_ind,
    h2_le_F2.trans (trdeg_adjoin_mono ℚ hsub5)⟩

/-! ## Section 4: Classical Conjecture Lock-1 Barrier Sweep (`Goal 3`) -/

/-- **Zero-defect Schanuel up to tuple size `k` (`ExpFieldSchanuelLe K E k`):**
For every `n ≤ k` and every `ℚ`-linearly independent `n`-tuple `lam : Fin n → K`,
`n ≤ trdeg_ℚ ℚ(lam ∪ E(lam))`. -/
def ExpFieldSchanuelLe (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) : Prop :=
  ∀ (n : ℕ), n ≤ k → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- Monotonicity of `ExpFieldSchanuelLe K E k` in the rank bound `k`. -/
theorem expFieldSchanuelLe_antitone {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    {m k : ℕ} (hmk : m ≤ k) (h : ExpFieldSchanuelLe K E k) : ExpFieldSchanuelLe K E m :=
  fun n hnm => h n (hnm.trans hmk)

/-- **Abstract Schanuel-2 Derivation of Algebraic Independence of `e` and `π`:**
In ANY characteristic-zero exponential field `(K, E)` with `i_K ^ 2 = -1`,
`E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, and 2-tuple Schanuel (`ExpFieldSchanuelLe K E 2`),
the pair `(e_K, π_K) = (((E 1 : Kˣ) : K), π_K)` is algebraically independent over `ℚ`
(applying Schanuel at `n = 2` to `![1, i_K * π_K]`). -/
theorem algIndep_e_and_pi_of_expFieldSchanuelLe_two
    {K : Type} [Field K] [CharZero K] {E : K → Kˣ} {i_K π_K : K}
    (hi_sq : i_K ^ (2 : ℕ) = -1)
    (hEuler : ((E (i_K * π_K) : Kˣ) : K) = -1)
    (hπ_tr : Transcendental ℚ π_K)
    (hS2 : ExpFieldSchanuelLe K E 2) :
    AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K] := by
  have hi_ne : i_K ≠ 0 := by rintro rfl; norm_num at hi_sq
  have hi_alg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  let lam₂ : Fin 2 → K := ![(1 : K), i_K * π_K]
  have hli₂ : LinearIndependent ℚ lam₂ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : K) + (c 1 : K) * (i_K * π_K) = 0 := by
      simpa [lam₂, Fin.sum_univ_two, Rat.smul_def] using hc
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hπ_tr
      have hc1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
      have hπ_eq : π_K = ((c 0 / c 1 : ℚ) : K) * i_K := by
        have h1 : (c 1 : K) * (i_K * π_K) = -(c 0 : K) := by linear_combination hsum
        have h2 := congrArg (fun z : K => z * i_K) h1
        have hrhs : (c 1 : K) * (i_K * π_K) * i_K = -(c 1 : K) * π_K := by
          calc (c 1 : K) * (i_K * π_K) * i_K
              = (c 1 : K) * π_K * i_K ^ (2 : ℕ) := by ring
            _ = -(c 1 : K) * π_K := by rw [hi_sq]; ring
        rw [hrhs] at h2
        push_cast; field_simp [hc1K]; linear_combination -h2
      rw [hπ_eq]
      exact (isAlgebraic_algebraMap (R := ℚ) (A := K) (c 0 / c 1)).mul hi_alg
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro j; fin_cases j
    · exact hc0
    · exact hc1
  have h2_le_S := hS2 2 le_rfl lam₂ hli₂
  let pair : Fin 2 → K := ![((E 1 : Kˣ) : K), π_K]
  let G := IntermediateField.adjoin ℚ (Set.range pair)
  have he_G : ((E 1 : Kˣ) : K) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hπ_G : π_K ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmemG : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have halg_lam₂ : ∀ x ∈ Set.range lam₂ ∪ Set.range (fun j => ((E (lam₂ j) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact hmemG _ G.one_mem
      · exact (hi_alg.tower_top ↥G).mul (hmemG _ hπ_G)
    · fin_cases j
      · exact hmemG _ he_G
      · change IsAlgebraic ↥G ((E (i_K * π_K) : Kˣ) : K)
        rw [hEuler]; exact hmemG _ (G.neg_mem G.one_mem)
  have h2_le_G : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ G :=
    h2_le_S.trans (trdeg_adjoin_le_of_forall_isAlgebraic G halg_lam₂)
  -- Extract `AlgebraicIndependent ℚ pair` from `2 ≤ trdeg ℚ G` (`#range pair ≤ 2`).
  let fG : Fin 2 → G := fun j => ⟨pair j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have htop : (IntermediateField.adjoin ℚ (Set.range fG) : IntermediateField ℚ G) = ⊤ := by
    ext ⟨x, hx⟩; simp only [IntermediateField.mem_top, iff_true]
    have hsub : G ≤ (IntermediateField.adjoin ℚ (Set.range fG)).map G.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨j, rfl⟩
      exact ⟨fG j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩, rfl⟩
    obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hsub hx
    have hxy : (⟨y, hy⟩ : G) = ⟨x, hx⟩ := Subtype.ext hy_eq
    rwa [← hxy]
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range fG)) G := by
    constructor; intro x
    have hx_mem : x ∈ IntermediateField.adjoin ℚ (Set.range fG) := by rw [htop]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hx_mem
    rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
    by_cases hb0 : b = 0
    · simp [hb0, isAlgebraic_zero]
    · have ha_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fG)) a :=
        isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range fG)) (A := G) ⟨a, ha⟩
      have hbinv : IsAlgebraic (Algebra.adjoin ℚ (Set.range fG)) b⁻¹ := by
        refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, by simp [hb0]⟩
        intro h0
        have h1 := congrArg (fun p : Polynomial (Algebra.adjoin ℚ (Set.range fG)) => p.coeff 0) h0
        simp at h1
      simpa [div_eq_mul_inv] using ha_alg.mul hbinv
  have hle' : #(Fin 2) ≤ Algebra.trdeg ℚ G := by simpa using h2_le_G
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ fG hle').1.map'
    (f := G.val) G.val.injective

/-- **Goal 3 (Unified Classical Conjecture Lock-1 Barrier Sweep for `^4 π`):**
For EVERY integer `N ≥ 2`, there exists a countable algebraically closed characteristic-zero
exponential field `(K, E)` with surjective `E`, standard cyclic kernel `2 i_K π_K ℤ`,
`i_K ^ 2 = -1`, `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, and **`^4 π_K = N`**
(`E ℓ = π_K`, `E(π_K * ℓ) = w₂`, `E(w₂ * ℓ) = w₃`, `E(w₃ * ℓ) = N`) that **simultaneously**
satisfies ALL FOUR classical/structural conjecture families:
1. **Schanuel for `n ≤ 4`:** `ExpFieldSchanuelLe K E 4` (zero-defect Schanuel on all `n ≤ 4` tuples),
2. **Four Exponentials (ordinary & strong) + Six Exponentials + AIL + LW:**
   `SatisfiesFourExp K E ∧ SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
    SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧ SatisfiesAIL K E ∧
    SatisfiesLWOverQBar K E ∧ SatisfiesLW K E`,
3. **Algebraic independence of `e` and `π`:**
   `AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K]`,
4. **Defect-1 Schanuel on ALL subspaces (and tuples):**
   `SatisfiesSchanuelDefectSubspace K E 1 ∧ SatisfiesSchanuelDefect K E 1`,
while violating zero-defect Schanuel (`¬ SatisfiesSchanuelDefectSubspace K E 0`). -/
theorem classical_conjectures_lock1_barrier_tet4_pi (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      ExpFieldSchanuelLe K E 4 ∧
      SatisfiesFourExp K E ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesAIL K E ∧ SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K] ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧ SatisfiesSchanuelDefect K E 1 ∧
      ¬ SatisfiesSchanuelDefectSubspace K E 0 := by
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, hsurj, hi_sq, hπ_tr,
    hE0, hE1, hE2, hE3, hE4, hker, hS4F, hS4, h4, h5, h6, hLWQ, hLW, hAIL, hT1, hT0, hUp4⟩ :=
    lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel N hN
  have hSle4 : ExpFieldSchanuelLe K E 4 := hUp4
  have hSle2 : ExpFieldSchanuelLe K E 2 :=
    expFieldSchanuelLe_antitone (by decide : 2 ≤ 4) hSle4
  have he_pi_ind : AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K] :=
    algIndep_e_and_pi_of_expFieldSchanuelLe_two hi_sq hE0 hπ_tr hSle2
  have hSub1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_of_satisfiesSchanuelDefect hT1
  have hnot_Sub0 : ¬ SatisfiesSchanuelDefectSubspace K E 0 := fun hSub0 =>
    hT0 (satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hSub0)
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃,
    h0, hadd, hsurj, hi_sq, hπ_tr, hE0, hE1, hE2, hE3, hE4, hker,
    hSle4, h4, hS4F, hS4, h5, h6, hAIL, hLWQ, hLW,
    he_pi_ind, hSub1, hT1, hnot_Sub0⟩

end PiTower.Staging.W3A1PureRelative
