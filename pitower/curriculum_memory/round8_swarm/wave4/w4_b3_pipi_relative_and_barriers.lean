import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.CoupledComplexTowerRank4
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.HeightUniformBarrierAndNivenExp

/-!
# Round 8 Wave 4 (`w4_b3_pipi_relative_and_barriers`): Pure Relative Predimension `δ(V₃ / V₂) ≥ 0` for `π^π`, Exponential-Field Strict Separation, and Unified Classical Conjecture Lock-1 Barrier

Track B (`pi_pow_pi_irrational`), Niche `N1_backward_reduction`.

Establishes four interlocking structural results in `PiTower.Staging.W4B3PiPiRelative`:

1. **Goal 1 — Pure Relative Predimension Step `PureRelativePredim_PiPowPi` (`δ(V₃ / V₂) ≥ 0` WITHOUT `δ(V₃) ≥ -1`, Section 1):**
   - Defines `V₂ := span_ℚ {Complex.I * Real.pi, (Real.log Real.pi : ℂ)}` and
     `V₃ := span_ℚ {Complex.I * Real.pi, (Real.log Real.pi : ℂ), ((Real.pi * Real.log Real.pi : ℝ) : ℂ)}`.
   - Proves unconditionally (zero premises) `finrank_V2_eq_two : Module.finrank ℚ V₂ = 2` and
     `finrank_V3_eq_three : Module.finrank ℚ V₃ = 3`.
   - Defines `PureRelativePredim_PiPowPi : Prop := (Module.finrank ℚ V₃ : Cardinal) + trdeg_V2 ≤ (Module.finrank ℚ V₂ : Cardinal) + trdeg_V3`.
   - Proves `subspace_schanuel3_implies_pureRelativePredim_piPowPi` (and `schanuelAt3_implies_pureRelativePredim_piPowPi`).
   - Proves **`pureRelativePredim_piPowPi_implies_transcendental`** (`PureRelativePredim_PiPowPi → Transcendental ℚ (Real.pi ^ Real.pi)`)
     and **`pureRelativePredim_piPowPi_implies_irrational`** (`PureRelativePredim_PiPowPi → Irrational (Real.pi ^ Real.pi)`).
     In sharp contrast with height 4 (`W3-A1`), at height 2 (`π^π`) NO degenerate branch exists because
     `π ∉ ℚ` is already proved, so `δ(V₃ / V₂) ≥ 0` ALONE suffices without `δ(V₃) ≥ -1`.
   - Proves the exact equivalence / honesty theorem **`pureRelativePredim_piPowPi_iff_not_isAlgebraic_over_pi_log_pi`**:
     on `(ℂ, exp)`,
     `PureRelativePredim_PiPowPi ↔ ¬ IsAlgebraic (IntermediateField.adjoin ℚ {(Real.pi : ℂ), (Real.log Real.pi : ℂ)}) ((Real.pi ^ Real.pi : ℝ) : ℂ)`.

2. **Goal 2 — Unconditional Exponential-Field Strict Separation (`log π_K ∈ ℚ(π_K)^{alg}` Model, Section 2):**
   - `unconditional_expField_pureRelativePredim_strictly_weaker_than_schanuel3`: constructs
     unconditionally a countable algebraically closed characteristic-zero exponential field `(K, E)`
     with surjective `E`, standard cyclic kernel `2 i_K π_K ℤ`, `i_K ^ 2 = -1`, `E(i_K * π_K) = -1`,
     `Transcendental ℚ π_K`, `E ℓ_K = π_K`, `E(π_K * ℓ_K) = w₂_K`, and
     `IsAlgebraic ↥(IntermediateField.adjoin ℚ ({π_K} : Set K)) ℓ_K` (`ℓ_K = π_K ∈ ℚ(π_K)^{alg}`),
     in which `finrank ℚ V₂_K = 2`, `finrank ℚ V₃_K = 3`, `trdeg V₂_K = 1` (`δ(V₂_K) = -1`), and
     `trdeg V₃_K = 2` (`δ(V₃_K) = -1`), so **`ExpFieldPureRelativePredim E V₂_K V₃_K` HOLDS**
     (`3 + 1 ≤ 2 + 2`) while 3-tuple / subspace Schanuel `3 ≤ trdeg V₃_K` **FAILS** (`3 ≰ 2`).

3. **Goal 3 — Unified Classical Conjecture Lock-1 Barrier for `π^π` (Section 3):**
   - `classical_conjectures_lock1_barrier_piPowPi` (for every `N ≥ 2`) and
     `classical_conjectures_lock1_barrier_piPowPi_36` (`N = 36`): proves that there exists a
     countable algebraically closed characteristic-zero exponential field `(K, E)` with surjective `E`,
     cyclic kernel `2 i_K π_K ℤ`, `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, and `π_K ^ π_K = N`
     (`E ℓ = π_K`, `E(π_K * ℓ) = N`) simultaneously satisfying `ExpFieldSchanuelLe K E 2`,
     `SatisfiesStrongFourExpFull K E` (plus `4E`, `5E`, `6E`, `AIL`, `LW`),
     `AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K]`, and `SatisfiesSchanuelDefectSubspace K E 1`
     (while `ExpFieldPureRelativePredim E V₂_K V₃_K` fails there).

4. **Goal 4 — O3 Base-2 Decoy Control (Section 4):**
   - `o3_decoy_base_two_pureRelativePredim_collapse`: at `b = 2`, `V₃(2) = V₂(2)` and
     `finrank ℚ (V₃(2)) = 2 = finrank ℚ (V₂(2))`, so `ExpFieldPureRelativePredim` holds trivially
     with equality (`2 + trdeg V₂(2) ≤ 2 + trdeg V₃(2)`) while `(2 : ℝ) ^ (2 : ℝ) = ((4 : ℤ) : ℝ)`.
-/

namespace PiTower.Staging.W4B3PiPiRelative

open scoped Cardinal Polynomial
open PiTower
open PiTower.FrozenRound4
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierModelsSatisfyAil
open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.HeightUniformBarrierAndNivenExp

/-! ## Section 1: Pure Relative Predimension Step `PureRelativePredim_PiPowPi` (`Goal 1`) -/

/-- The 2-generator complex `ℚ`-subspace `V₂ := span_ℚ {I * π, log π}`. -/
noncomputable def V₂ : Submodule ℚ ℂ :=
  Submodule.span ℚ {Complex.I * (Real.pi : ℂ), (Real.log Real.pi : ℂ)}

/-- The 3-generator complex `ℚ`-subspace `V₃ := span_ℚ {I * π, log π, π * log π}` for `π^π`. -/
noncomputable def V₃ : Submodule ℚ ℂ :=
  Submodule.span ℚ
    {Complex.I * (Real.pi : ℂ), (Real.log Real.pi : ℂ), ((Real.pi * Real.log Real.pi : ℝ) : ℂ)}

/-- The 2-tuple `![I * π, log π]` spanning `V₂`. -/
noncomputable def piPowPiBaseExponents : Fin 2 → ℂ :=
  ![Complex.I * (Real.pi : ℂ), (Real.log Real.pi : ℂ)]

/-- `V₂` is the `ℚ`-span of `range piPowPiBaseExponents`. -/
theorem V2_eq_span_range :
    V₂ = Submodule.span ℚ (Set.range piPowPiBaseExponents) := by
  unfold V₂
  congr 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- `V₃` is the `ℚ`-span of `range piPowPiExponents`. -/
theorem V3_eq_span_range :
    V₃ = Submodule.span ℚ (Set.range piPowPiExponents) := by
  unfold V₃
  congr 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- `V₂ ≤ V₃` as `ℚ`-subspaces of `ℂ`. -/
theorem V2_le_V3 : V₂ ≤ V₃ := by
  unfold V₂ V₃
  apply Submodule.span_mono
  rintro z (rfl | rfl)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- Unconditional `ℚ`-linear independence of `piPowPiBaseExponents = ![I * π, log π]`. -/
theorem linIndep_piPowPiBaseExponents : LinearIndependent ℚ piPowPiBaseExponents := by
  have hcomp : piPowPiBaseExponents = piPowPiExponents ∘ Fin.castSucc := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]
  exact linIndep_piPowPiExponents.comp Fin.castSucc (Fin.castSucc_injective 2)

instance finiteDimensional_V2 : FiniteDimensional ℚ V₂ := by
  rw [V2_eq_span_range]
  exact FiniteDimensional.span_of_finite ℚ (Set.finite_range piPowPiBaseExponents)

instance finiteDimensional_V3 : FiniteDimensional ℚ V₃ := by
  rw [V3_eq_span_range]
  exact FiniteDimensional.span_of_finite ℚ (Set.finite_range piPowPiExponents)

/-- **Unconditional `finrank` of `V₂` (zero premises):** `Module.finrank ℚ V₂ = 2`. -/
theorem finrank_V2_eq_two : Module.finrank ℚ V₂ = 2 := by
  rw [V2_eq_span_range, finrank_span_eq_card linIndep_piPowPiBaseExponents, Fintype.card_fin]

/-- **Unconditional `finrank` of `V₃` (zero premises):** `Module.finrank ℚ V₃ = 3`. -/
theorem finrank_V3_eq_three : Module.finrank ℚ V₃ = 3 := by
  rw [V3_eq_span_range, finrank_span_eq_card linIndep_piPowPiExponents, Fintype.card_fin]

/-- Transcendence degree over `ℚ` of the exponential-graph subfield `ℚ(V₂ ∪ exp(V₂))`. -/
noncomputable def trdeg_V2 : Cardinal :=
  Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ((V₂ : Set ℂ) ∪ Complex.exp '' (V₂ : Set ℂ)))

/-- Transcendence degree over `ℚ` of the exponential-graph subfield `ℚ(V₃ ∪ exp(V₃))`. -/
noncomputable def trdeg_V3 : Cardinal :=
  Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ((V₃ : Set ℂ) ∪ Complex.exp '' (V₃ : Set ℂ)))

/-- **Pure Relative Predimension Step for `π^π` (`PureRelativePredim_PiPowPi`):**
`δ(V₃ / V₂) ≥ 0`, i.e., `finrank_ℚ V₃ + trdeg_V2 ≤ finrank_ℚ V₂ + trdeg_V3`, WITHOUT any
absolute defect bound `δ(V₃) ≥ -1`. -/
def PureRelativePredim_PiPowPi : Prop :=
  (Module.finrank ℚ V₃ : Cardinal) + trdeg_V2 ≤ (Module.finrank ℚ V₂ : Cardinal) + trdeg_V3

/-- Abstract pure relative predimension `δ(W₃ / W₂) ≥ 0` in an exponential field `(K, E)`:
`finrank_ℚ W₃ + trdeg_ℚ ℚ(W₂ ∪ E(W₂)) ≤ finrank_ℚ W₂ + trdeg_ℚ ℚ(W₃ ∪ E(W₃))`. -/
def ExpFieldPureRelativePredim {K : Type} [Field K] [CharZero K] (E : K → Kˣ)
    (W₂ W₃ : Submodule ℚ K) : Prop :=
  (Module.finrank ℚ W₃ : Cardinal) +
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((W₂ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (W₂ : Set K))) ≤
    (Module.finrank ℚ W₂ : Cardinal) +
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((W₃ : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (W₃ : Set K)))

/-- General single-subspace Schanuel predicate in `(K, E)`:
`finrank_ℚ W ≤ trdeg_ℚ ℚ(W ∪ E(W))`. -/
def ExpFieldSubspaceSchanuelAt (K : Type) [Field K] [CharZero K] (E : K → Kˣ)
    (W : Submodule ℚ K) : Prop :=
  (Module.finrank ℚ W : Cardinal) ≤
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((W : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (W : Set K)))

/-- Pointwise `n`-tuple zero-defect Schanuel predicate in `(K, E)`. -/
def ExpFieldSchanuelAt {K : Type} [Field K] [CharZero K] (E : K → Kˣ)
    {n : ℕ} (lam : Fin n → K) : Prop :=
  LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- Concrete single-subspace Schanuel inequality on `V₃` over `(ℂ, exp)`:
`(Module.finrank ℚ V₃ : Cardinal) ≤ trdeg_V3`. -/
def SubspaceSchanuel3_PiPowPi : Prop :=
  (Module.finrank ℚ V₃ : Cardinal) ≤ trdeg_V3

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

private theorem trdeg_complexExpUnit_eq (W : Submodule ℚ ℂ) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((W : Set ℂ) ∪ (fun x : ℂ => ((complexExpUnit x : ℂˣ) : ℂ)) '' (W : Set ℂ))) =
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ ((W : Set ℂ) ∪ Complex.exp '' (W : Set ℂ))) :=
  trdeg_adjoin_eq_of_set_eq (by ext z; simp [complexExpUnit])

private theorem expGraphSet_round4_complexExpUnit_eq (W : Submodule ℚ ℂ) :
    PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => complexExpUnit x.1) W le_top =
      (W : Set ℂ) ∪ Complex.exp '' (W : Set ℂ) := by
  ext z
  simp [PiTower.FrozenRound4.expGraphSet, complexExpUnit]

/-- `PureRelativePredim_PiPowPi` is definitionally equivalent to `ExpFieldPureRelativePredim complexExpUnit V₂ V₃`. -/
theorem pureRelativePredim_piPowPi_iff_expField :
    PureRelativePredim_PiPowPi ↔ ExpFieldPureRelativePredim complexExpUnit V₂ V₃ := by
  unfold PureRelativePredim_PiPowPi ExpFieldPureRelativePredim trdeg_V2 trdeg_V3
  rw [trdeg_complexExpUnit_eq V₂, trdeg_complexExpUnit_eq V₃]

/-- Unconditional identity `trdeg_V2 = trdeg_ℚ ℚ(range piPowPiBaseExponents ∪ range (exp ∘ piPowPiBaseExponents))`. -/
theorem trdeg_V2_eq_tuple :
    trdeg_V2 =
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range piPowPiBaseExponents ∪
            Set.range (Complex.exp ∘ piPowPiBaseExponents))) := by
  unfold trdeg_V2
  have htr := trdeg_expGraphSet_span_eq complexExpUnit complexExpUnit_zero complexExpUnit_add
    piPowPiBaseExponents
  rw [trdeg_adjoin_algCl_eq, trdeg_adjoin_algCl_eq,
    expGraphSet_round4_complexExpUnit_eq, ← V2_eq_span_range] at htr
  exact htr

/-- Unconditional identity `trdeg_V3 = trdeg_ℚ ℚ(range piPowPiExponents ∪ range (exp ∘ piPowPiExponents))`. -/
theorem trdeg_V3_eq_tuple :
    trdeg_V3 =
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range piPowPiExponents ∪
            Set.range (Complex.exp ∘ piPowPiExponents))) := by
  unfold trdeg_V3
  have htr := trdeg_expGraphSet_span_eq complexExpUnit complexExpUnit_zero complexExpUnit_add
    piPowPiExponents
  rw [trdeg_adjoin_algCl_eq, trdeg_adjoin_algCl_eq,
    expGraphSet_round4_complexExpUnit_eq, ← V3_eq_span_range] at htr
  exact htr

/-- Exact equivalence between `SubspaceSchanuel3_PiPowPi` and `PiTower.SchanuelAt piPowPiExponents`. -/
theorem subspaceSchanuel3_iff_schanuelAt3 :
    SubspaceSchanuel3_PiPowPi ↔ PiTower.SchanuelAt piPowPiExponents := by
  unfold SubspaceSchanuel3_PiPowPi PiTower.SchanuelAt
  rw [finrank_V3_eq_three, trdeg_V3_eq_tuple]
  exact ⟨fun h _ => h, fun h => h linIndep_piPowPiExponents⟩

private theorem exp_piPowPiBaseExponents_zero :
    Complex.exp (piPowPiBaseExponents 0) = -1 := by
  change Complex.exp (Complex.I * (Real.pi : ℂ)) = -1
  rw [mul_comm, Complex.exp_pi_mul_I]

private theorem exp_piPowPiBaseExponents_one :
    Complex.exp (piPowPiBaseExponents 1) = (Real.pi : ℂ) := by
  change Complex.exp ((Real.log Real.pi : ℝ) : ℂ) = (Real.pi : ℂ)
  rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]

private theorem exp_piPowPiExponents_zero :
    Complex.exp (piPowPiExponents 0) = -1 :=
  exp_piPowPiBaseExponents_zero

private theorem exp_piPowPiExponents_one :
    Complex.exp (piPowPiExponents 1) = (Real.pi : ℂ) :=
  exp_piPowPiBaseExponents_one

private theorem exp_piPowPiExponents_two :
    Complex.exp (piPowPiExponents 2) = ((Real.pi ^ Real.pi : ℝ) : ℂ) := by
  change Complex.exp (((Real.pi * Real.log Real.pi : ℝ) : ℂ)) = ((Real.pi ^ Real.pi : ℝ) : ℂ)
  rw [← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos Real.pi_pos]

/-- **Unconditional characterization of `trdeg_V2`:**
`trdeg_V2 = Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {(Real.pi : ℂ), (Real.log Real.pi : ℂ)})`. -/
theorem trdeg_V2_eq_trdeg_pi_log_pi :
    trdeg_V2 =
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ ({(Real.pi : ℂ), (Real.log Real.pi : ℂ)} : Set ℂ)) := by
  rw [trdeg_V2_eq_tuple]
  let S₂ : Set ℂ := {(Real.pi : ℂ), (Real.log Real.pi : ℂ)}
  let F₂ := IntermediateField.adjoin ℚ S₂
  have hpi : (Real.pi : ℂ) ∈ F₂ := IntermediateField.subset_adjoin ℚ S₂ (Or.inl rfl)
  have hlog : (Real.log Real.pi : ℂ) ∈ F₂ := IntermediateField.subset_adjoin ℚ S₂ (Or.inr rfl)
  have hmemAlg : ∀ z ∈ F₂, IsAlgebraic ↥F₂ z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥F₂) (A := ℂ) ⟨z, hz⟩
  have hI_alg : IsAlgebraic ↥F₂ Complex.I := isAlgebraic_I.tower_top ↥F₂
  have halg : ∀ x ∈ Set.range piPowPiBaseExponents ∪
      Set.range (Complex.exp ∘ piPowPiBaseExponents), IsAlgebraic ↥F₂ x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hI_alg.mul (hmemAlg _ hpi)
      · exact hmemAlg _ hlog
    · fin_cases i
      · change IsAlgebraic ↥F₂ (Complex.exp (piPowPiBaseExponents 0))
        rw [exp_piPowPiBaseExponents_zero]
        exact hmemAlg _ (F₂.neg_mem F₂.one_mem)
      · change IsAlgebraic ↥F₂ (Complex.exp (piPowPiBaseExponents 1))
        rw [exp_piPowPiBaseExponents_one]
        exact hmemAlg _ hpi
  have hle : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range piPowPiBaseExponents ∪
          Set.range (Complex.exp ∘ piPowPiBaseExponents))) ≤
      Algebra.trdeg ℚ F₂ :=
    trdeg_adjoin_le_of_forall_isAlgebraic F₂ halg
  have hsub : S₂ ⊆ Set.range piPowPiBaseExponents ∪
      Set.range (Complex.exp ∘ piPowPiBaseExponents) := by
    rintro x (rfl | rfl)
    · exact Or.inr ⟨1, exp_piPowPiBaseExponents_one⟩
    · exact Or.inl ⟨1, rfl⟩
  exact le_antisymm hle (trdeg_adjoin_mono ℚ hsub)

/-- **Unconditional characterization of `trdeg_V3`:**
`trdeg_V3 = Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert ((Real.pi ^ Real.pi : ℝ) : ℂ) {(Real.pi : ℂ), (Real.log Real.pi : ℂ)}))`. -/
theorem trdeg_V3_eq_trdeg_insert_piPowPi :
    trdeg_V3 =
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (insert ((Real.pi ^ Real.pi : ℝ) : ℂ)
            ({(Real.pi : ℂ), (Real.log Real.pi : ℂ)} : Set ℂ))) := by
  rw [trdeg_V3_eq_tuple]
  let S₃ : Set ℂ :=
    insert ((Real.pi ^ Real.pi : ℝ) : ℂ) ({(Real.pi : ℂ), (Real.log Real.pi : ℂ)} : Set ℂ)
  let F₃ := IntermediateField.adjoin ℚ S₃
  have hpipi : ((Real.pi ^ Real.pi : ℝ) : ℂ) ∈ F₃ :=
    IntermediateField.subset_adjoin ℚ S₃ (Or.inl rfl)
  have hpi : (Real.pi : ℂ) ∈ F₃ :=
    IntermediateField.subset_adjoin ℚ S₃ (Or.inr (Or.inl rfl))
  have hlog : (Real.log Real.pi : ℂ) ∈ F₃ :=
    IntermediateField.subset_adjoin ℚ S₃ (Or.inr (Or.inr rfl))
  have hmemAlg : ∀ z ∈ F₃, IsAlgebraic ↥F₃ z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥F₃) (A := ℂ) ⟨z, hz⟩
  have hI_alg : IsAlgebraic ↥F₃ Complex.I := isAlgebraic_I.tower_top ↥F₃
  have halg : ∀ x ∈ Set.range piPowPiExponents ∪
      Set.range (Complex.exp ∘ piPowPiExponents), IsAlgebraic ↥F₃ x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hI_alg.mul (hmemAlg _ hpi)
      · exact hmemAlg _ hlog
      · change IsAlgebraic ↥F₃ ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
        rw [Complex.ofReal_mul]
        exact hmemAlg _ (F₃.mul_mem hpi hlog)
    · fin_cases i
      · change IsAlgebraic ↥F₃ (Complex.exp (piPowPiExponents 0))
        rw [exp_piPowPiExponents_zero]
        exact hmemAlg _ (F₃.neg_mem F₃.one_mem)
      · change IsAlgebraic ↥F₃ (Complex.exp (piPowPiExponents 1))
        rw [exp_piPowPiExponents_one]
        exact hmemAlg _ hpi
      · change IsAlgebraic ↥F₃ (Complex.exp (piPowPiExponents 2))
        rw [exp_piPowPiExponents_two]
        exact hmemAlg _ hpipi
  have hle : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range piPowPiExponents ∪
          Set.range (Complex.exp ∘ piPowPiExponents))) ≤
      Algebra.trdeg ℚ F₃ :=
    trdeg_adjoin_le_of_forall_isAlgebraic F₃ halg
  have hsub : S₃ ⊆ Set.range piPowPiExponents ∪
      Set.range (Complex.exp ∘ piPowPiExponents) := by
    rintro x (rfl | rfl | rfl)
    · exact Or.inr ⟨2, exp_piPowPiExponents_two⟩
    · exact Or.inr ⟨1, exp_piPowPiExponents_one⟩
    · exact Or.inl ⟨1, rfl⟩
  exact le_antisymm hle (trdeg_adjoin_mono ℚ hsub)

/-- Unconditional upper bound `trdeg_V2 ≤ 2`. -/
theorem trdeg_V2_le_two : trdeg_V2 ≤ ((2 : ℕ) : Cardinal) := by
  rw [trdeg_V2_eq_trdeg_pi_log_pi]
  let g₂ : Fin 2 → ℂ := ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)]
  have hset : ({(Real.pi : ℂ), (Real.log Real.pi : ℂ)} : Set ℂ) = Set.range g₂ := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [hset]
  exact (trdeg_adjoin_le_card (Set.range g₂)).trans (by simpa using Cardinal.mk_range_le (f := g₂))

/-- Unconditional bounds `1 ≤ trdeg_V2` and `trdeg_V2 ≤ trdeg_V3 ≤ trdeg_V2 + 1`. -/
theorem trdeg_V2_le_trdeg_V3_and_le_add_one :
    trdeg_V2 ≤ trdeg_V3 ∧ trdeg_V3 ≤ trdeg_V2 + 1 := by
  rw [trdeg_V2_eq_trdeg_pi_log_pi, trdeg_V3_eq_trdeg_insert_piPowPi]
  exact ⟨trdeg_adjoin_mono ℚ (Set.subset_insert _ _),
    trdeg_adjoin_insert_le_add_one _ _⟩

/-- **Goal 1A (`subspace_schanuel3_implies_pureRelativePredim_piPowPi`):**
Single-subspace Schanuel on `V₃` (`(Module.finrank ℚ V₃ : Cardinal) ≤ trdeg_V3`) implies
`PureRelativePredim_PiPowPi`. -/
theorem subspace_schanuel3_implies_pureRelativePredim_piPowPi
    (hS3 : SubspaceSchanuel3_PiPowPi) :
    PureRelativePredim_PiPowPi := by
  unfold PureRelativePredim_PiPowPi
  unfold SubspaceSchanuel3_PiPowPi at hS3
  rw [finrank_V3_eq_three] at hS3 ⊢
  rw [finrank_V2_eq_two]
  calc ((3 : ℕ) : Cardinal) + trdeg_V2
      ≤ ((3 : ℕ) : Cardinal) + ((2 : ℕ) : Cardinal) := add_le_add_right trdeg_V2_le_two _
    _ = ((2 : ℕ) : Cardinal) + ((3 : ℕ) : Cardinal) := add_comm _ _
    _ ≤ ((2 : ℕ) : Cardinal) + trdeg_V3 := add_le_add_right hS3 _

/-- **3-Tuple Schanuel Form (`schanuelAt3_implies_pureRelativePredim_piPowPi`):**
`PiTower.SchanuelAt piPowPiExponents → PureRelativePredim_PiPowPi`. -/
theorem schanuelAt3_implies_pureRelativePredim_piPowPi
    (hS3 : PiTower.SchanuelAt piPowPiExponents) :
    PureRelativePredim_PiPowPi :=
  subspace_schanuel3_implies_pureRelativePredim_piPowPi
    (subspaceSchanuel3_iff_schanuelAt3.mpr hS3)

private theorem algIndep_singleton_of_transcendental_over {K L : Type*} [Field K] [Field L]
    [Algebra K L] {x : L} (hx : Transcendental K x) :
    AlgebraicIndependent K ![x] := by
  rw [algebraicIndependent_iff]
  intro P hP
  let φ : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K := MvPolynomial.aeval ![Polynomial.X]
  let ψ : Polynomial K →ₐ[K] MvPolynomial (Fin 1) K := Polynomial.aeval (MvPolynomial.X 0)
  have hψφ : ψ.comp φ = AlgHom.id K _ :=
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

/-- Adjoining a single element `a : ℂ` that is NOT algebraic over `IntermediateField.adjoin ℚ s`
increases `Algebra.trdeg ℚ` by `1`. -/
theorem trdeg_adjoin_add_one_le_insert_of_not_isAlgebraic (s : Set ℂ) {a : ℂ}
    (ha : ¬ IsAlgebraic ↥(IntermediateField.adjoin ℚ s) a) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) + 1 ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert a s)) := by
  let B := IntermediateField.adjoin ℚ s
  let L := IntermediateField.adjoin ℚ (insert a s)
  have hBL : B ≤ L := IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert a s)
  let ι : B →ₐ[ℚ] L := IntermediateField.inclusion hBL
  let _ : Algebra B L := ι.toAlgebra
  have _ : IsScalarTower ℚ B L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FaithfulSMul B L :=
    (faithfulSMul_iff_algebraMap_injective B L).mpr (IntermediateField.inclusion_injective hBL)
  have hadd := trdeg_add_eq (A := L) ℚ B
  have haL : a ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert a s)
  let aL : L := ⟨a, haL⟩
  have haL_tr : Transcendental B aL := by
    rintro ⟨p, hp_ne, hp_eval⟩
    apply ha
    refine ⟨p, hp_ne, ?_⟩
    let φ : L →ₐ[B] ℂ :=
      { toRingHom := L.val.toRingHom
        commutes' := fun _ => rfl }
    have hmap : L.val (Polynomial.aeval aL p) = Polynomial.aeval a p :=
      (Polynomial.aeval_algHom_apply φ aL p).symm
    rw [← hmap, hp_eval, map_zero]
  have hind : AlgebraicIndependent B ![aL] :=
    algIndep_singleton_of_transcendental_over haL_tr
  have h1_le : (1 : Cardinal) ≤ Algebra.trdeg B L := by
    simpa using hind.cardinalMk_le_trdeg
  rw [← hadd]
  exact add_le_add_right h1_le (Algebra.trdeg ℚ B)

/-- **Goal 1C — Exact Equivalence / Honesty Theorem (`pureRelativePredim_piPowPi_iff_not_isAlgebraic_over_pi_log_pi`):**
On `(ℂ, exp)`, `PureRelativePredim_PiPowPi` holds if and only if `(Real.pi ^ Real.pi : ℂ)` is
transcendental (not algebraic) over `ℚ(π, log π) = IntermediateField.adjoin ℚ {(Real.pi : ℂ), (Real.log Real.pi : ℂ)}`. -/
theorem pureRelativePredim_piPowPi_iff_not_isAlgebraic_over_pi_log_pi :
    PureRelativePredim_PiPowPi ↔
      ¬ IsAlgebraic
        ↥(IntermediateField.adjoin ℚ ({(Real.pi : ℂ), (Real.log Real.pi : ℂ)} : Set ℂ))
        ((Real.pi ^ Real.pi : ℝ) : ℂ) := by
  let S₂ : Set ℂ := {(Real.pi : ℂ), (Real.log Real.pi : ℂ)}
  let α : ℂ := ((Real.pi ^ Real.pi : ℝ) : ℂ)
  constructor
  · intro hpure halg
    unfold PureRelativePredim_PiPowPi at hpure
    rw [finrank_V3_eq_three, finrank_V2_eq_two] at hpure
    have htr3_le : trdeg_V3 ≤ trdeg_V2 := by
      rw [trdeg_V3_eq_trdeg_insert_piPowPi, trdeg_V2_eq_trdeg_pi_log_pi]
      exact PiTower.CoupledComplexTowerRank4.trdeg_adjoin_insert_algebraic_le S₂ halg
    have htr2_fin : trdeg_V2 < Cardinal.aleph0 :=
      lt_of_le_of_lt trdeg_V2_le_two (by simp)
    obtain ⟨m₂, hm₂⟩ := Cardinal.lt_aleph0.mp htr2_fin
    obtain ⟨m₃, hm₃⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt htr3_le htr2_fin)
    rw [hm₂, hm₃] at htr3_le hpure
    have hm_le : m₃ ≤ m₂ := by exact_mod_cast htr3_le
    have hpure_nat : 3 + m₂ ≤ 2 + m₃ := by exact_mod_cast hpure
    omega
  · intro hnot_alg
    unfold PureRelativePredim_PiPowPi
    rw [finrank_V3_eq_three, finrank_V2_eq_two]
    have hadd1 : trdeg_V2 + 1 ≤ trdeg_V3 := by
      rw [trdeg_V2_eq_trdeg_pi_log_pi, trdeg_V3_eq_trdeg_insert_piPowPi]
      exact trdeg_adjoin_add_one_le_insert_of_not_isAlgebraic S₂ hnot_alg
    calc ((3 : ℕ) : Cardinal) + trdeg_V2
        = ((2 : ℕ) : Cardinal) + (trdeg_V2 + 1) := by
          rw [← add_assoc, add_comm ((2 : ℕ) : Cardinal) (trdeg_V2), add_assoc]
          norm_num
          exact add_comm _ _
      _ ≤ ((2 : ℕ) : Cardinal) + trdeg_V3 := add_le_add_right hadd1 _

/-- **Goal 1B (`pureRelativePredim_piPowPi_implies_transcendental`):**
`PureRelativePredim_PiPowPi` alone (with NO `δ(V₃) ≥ -1` bound!) implies
`Transcendental ℚ (Real.pi ^ Real.pi)`. -/
theorem pureRelativePredim_piPowPi_implies_transcendental
    (hpure : PureRelativePredim_PiPowPi) :
    Transcendental ℚ (Real.pi ^ Real.pi) := by
  have hnot_alg := pureRelativePredim_piPowPi_iff_not_isAlgebraic_over_pi_log_pi.mp hpure
  apply PiTower.transcendental_real_of_ofReal
  intro halgQ
  exact hnot_alg (halgQ.tower_top _)

/-- **Irrationality Corollary (`pureRelativePredim_piPowPi_implies_irrational`):**
`PureRelativePredim_PiPowPi → Irrational (Real.pi ^ Real.pi)`. -/
theorem pureRelativePredim_piPowPi_implies_irrational
    (hpure : PureRelativePredim_PiPowPi) :
    Irrational (Real.pi ^ Real.pi) :=
  (pureRelativePredim_piPowPi_implies_transcendental hpure).irrational

/-! ## Section 2: Unconditional Exponential-Field Strict Separation (`log π_K ∈ ℚ(π_K)^{alg}` Model, `Goal 2`) -/

/-- **Goal 2 (`unconditional_expField_pureRelativePredim_strictly_weaker_than_schanuel3`):**
Unconditionally, there exists a countable algebraically closed characteristic-zero exponential field
`(K, E)` with surjective `E`, standard cyclic kernel `2 i_K π_K ℤ`, `i_K ^ 2 = -1`,
`E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, `E ℓ_K = π_K`, and `E(π_K * ℓ_K) = w₂_K`,
in which `ℓ_K ∈ ℚ(π_K)^{alg}` (`ℓ_K = π_K`, so `IsAlgebraic ↥(IntermediateField.adjoin ℚ ({π_K} : Set K)) ℓ_K`),
and for `V₂_K = span_ℚ {i_K * π_K, ℓ_K}` and `V₃_K = span_ℚ {i_K * π_K, ℓ_K, π_K * ℓ_K}`:
1. `Module.finrank ℚ V₂_K = 2` and `Module.finrank ℚ V₃_K = 3`;
2. `trdeg_ℚ ℚ(V₂_K ∪ E(V₂_K)) = 1` (`δ(V₂_K) = 1 - 2 = -1`) and
   `trdeg_ℚ ℚ(V₃_K ∪ E(V₃_K)) = 2` (`δ(V₃_K) = 2 - 3 = -1`);
3. **`ExpFieldPureRelativePredim E V₂_K V₃_K` HOLDS** (`3 + 1 ≤ 2 + 2`);
4. **3-tuple / subspace Schanuel FAILS** (`¬ ExpFieldSubspaceSchanuelAt K E V₃_K` and
   `¬ ExpFieldSchanuelAt E ![i_K * π_K, ℓ_K, π_K * ℓ_K]`, since `3 ≰ 2`), and 2-tuple Schanuel on
   `V₂_K` also fails (`¬ ExpFieldSubspaceSchanuelAt K E V₂_K`, since `2 ≰ 1`);
5. `w₂_K` (`π_K ^ π_K`) is transcendental over `ℚ(π_K, ℓ_K)` and over `ℚ`. -/
theorem unconditional_expField_pureRelativePredim_strictly_weaker_than_schanuel3 :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ_K w₂_K : K) (V₂_K V₃_K : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ_K : Kˣ) : K) = π_K ∧
      ((E (π_K * ℓ_K) : Kˣ) : K) = w₂_K ∧
      IsAlgebraic ↥(IntermediateField.adjoin ℚ ({π_K} : Set K)) ℓ_K ∧
      V₂_K = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ_K]) ∧
      V₃_K = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ_K, π_K * ℓ_K]) ∧
      Module.finrank ℚ V₂_K = 2 ∧ Module.finrank ℚ V₃_K = 3 ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((V₂_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₂_K : Set K))) =
        ((1 : ℕ) : Cardinal) ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K))) =
        ((2 : ℕ) : Cardinal) ∧
      ExpFieldPureRelativePredim E V₂_K V₃_K ∧
      ¬ ExpFieldSubspaceSchanuelAt K E V₃_K ∧
      ¬ ExpFieldSchanuelAt E ![i_K * π_K, ℓ_K, π_K * ℓ_K] ∧
      ¬ ExpFieldSubspaceSchanuelAt K E V₂_K ∧
      Transcendental ℚ w₂_K ∧
      ¬ IsAlgebraic ↥(IntermediateField.adjoin ℚ ({π_K, ℓ_K} : Set K)) w₂_K := by
  classical
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot 2
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  have hgenQ : AlgebraicIndependent ℚ gen :=
    hgen.restrictScalars (algebraMap ℚ ↥B₀).injective
  let π_C : ℂ := gen 0
  let w₂_C : ℂ := gen 1
  let ℓ_C : ℂ := π_C
  have hπ_ne : π_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 0 (by rw [show gen 0 = 0 from h0]; exact isAlgebraic_zero)
  have hw₂_ne : w₂_C ≠ 0 := fun h0 =>
    hgenQ.transcendental 1 (by rw [show gen 1 = 0 from h0]; exact isAlgebraic_zero)
  -- `lam3_C = ![I * π_C, ℓ_C, π_C * ℓ_C] = ![I * π_C, π_C, π_C^2]` is `ℚ`-linearly independent.
  let lam3_C : Fin 3 → ℂ := ![Complex.I * π_C, ℓ_C, π_C * ℓ_C]
  have hlam3_li : LinearIndependent ℚ lam3_C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 : ℂ) * (Complex.I * π_C) + (c 1 : ℂ) * π_C +
        (c 2 : ℂ) * (π_C * π_C) = 0 := by
      simpa [lam3_C, ℓ_C, Fin.sum_univ_three, Rat.smul_def, add_assoc] using hc
    let i_B : ↥B₀ := ⟨Complex.I, I_mem_algCl_bot⟩
    let P : MvPolynomial (Fin 2) ↥B₀ :=
      MvPolynomial.C ((c 0 : ↥B₀) * i_B + (c 1 : ↥B₀)) * MvPolynomial.X 0 +
      MvPolynomial.C (c 2 : ↥B₀) * MvPolynomial.X 0 ^ (2 : ℕ)
    have hP_eval : MvPolynomial.aeval gen P = 0 := by
      dsimp only [P]
      simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change ((c 0 : ℂ) * Complex.I + (c 1 : ℂ)) * π_C + (c 2 : ℂ) * π_C ^ (2 : ℕ) = 0
      linear_combination hsum
    have hP_zero : P = 0 := (algebraicIndependent_iff.mp hgen) P hP_eval
    have hevalC : ∀ x₀ : ℚ,
        ((c 0 : ℂ) * Complex.I + (c 1 : ℂ)) * (x₀ : ℂ) +
        (c 2 : ℂ) * (x₀ : ℂ) ^ (2 : ℕ) = 0 := by
      intro x₀
      have hevB := congrArg (MvPolynomial.eval ![(x₀ : ↥B₀), 0]) hP_zero
      have hevC := congrArg (Subtype.val : ↥B₀ → ℂ) hevB
      simpa [P] using hevC
    have h1 : (c 0 : ℂ) * Complex.I + (c 1 : ℂ) + (c 2 : ℂ) = 0 := by
      have h := hevalC 1
      simp only [Rat.cast_one, one_pow, mul_one] at h
      exact h
    have hm1 : -((c 0 : ℂ) * Complex.I + (c 1 : ℂ)) + (c 2 : ℂ) = 0 := by
      have h := hevalC (-1)
      simp only [Rat.cast_neg, Rat.cast_one, even_two, Even.neg_pow, one_pow, mul_one,
        mul_neg] at h
      exact h
    have hc2 : c 2 = 0 := by
      have hc2C : (c 2 : ℂ) = 0 := by linear_combination (h1 + hm1) / 2
      exact_mod_cast hc2C
    have hc01 : (c 0 : ℂ) * Complex.I + (c 1 : ℂ) = 0 := by
      rw [hc2, Rat.cast_zero, add_zero] at h1
      exact h1
    have hc0 : c 0 = 0 := by
      have him := congrArg Complex.im hc01
      simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.zero_im] at him
      exact_mod_cast him
    have hc1 : c 1 = 0 := by
      rw [hc0, Rat.cast_zero, zero_mul, zero_add] at hc01
      exact_mod_cast hc01
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  -- Build `P₀ : PartialExpSubfield` inside `Ω_sub = algCl ℚ(gen)`.
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hπ_Ω : π_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
  have hw₂_Ω : w₂_C ∈ Ω_sub := le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
  have hℓ_Ω : ℓ_C ∈ Ω_sub := hπ_Ω
  have hI_Ω : Complex.I ∈ Ω_sub := by
    apply hΩ_algCl
    refine ⟨Polynomial.X ^ (2 : ℕ) + 1, ?_, by simp⟩
    intro h0; have := congrArg (fun p : Polynomial ↥Ω_sub => p.eval 0) h0; simp at this
  have hlam3_Ω : ∀ j : Fin 3, lam3_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.mul_mem hI_Ω hπ_Ω
    · exact hℓ_Ω
    · exact Ω_sub.mul_mem hπ_Ω hℓ_Ω
  let D₀ : Submodule ℚ ℂ := Submodule.span ℚ (Set.range lam3_C)
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hlam3_Ω j
    · exact Ω_sub.zero_mem
    · intro a b _ _ ha hb; exact Ω_sub.add_mem ha hb
    · intro q a _ ha; rw [Rat.smul_def]; exact Ω_sub.mul_mem (Ω_sub.algebraMap_mem q) ha
  let bD₀ : Module.Basis (Fin 3) ℚ D₀ := Module.Basis.span hlam3_li
  let ev_C : Fin 3 → ℂ := ![-1, π_C, w₂_C]
  have hev_ne : ∀ j : Fin 3, ev_C j ≠ 0 := by
    intro j; fin_cases j
    · norm_num [ev_C]
    · exact hπ_ne
    · exact hw₂_ne
  have hev_Ω : ∀ j : Fin 3, ev_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.neg_mem Ω_sub.one_mem
    · exact hπ_Ω
    · exact hw₂_Ω
  let U : Fin 3 → ℚ → ℂˣ := fun j t =>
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
  have hE₀_basis : ∀ j : Fin 3, ((E₀ (bD₀ j) : ℂˣ) : ℂ) = ev_C j := by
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
  let π_K : K := ⟨π_C, hF_le hπ_Ω⟩
  let ℓ_K : K := ⟨ℓ_C, hF_le hℓ_Ω⟩
  let w₂_K : K := ⟨w₂_C, hF_le hw₂_Ω⟩
  have hi_sq : i_K ^ (2 : ℕ) = -1 := Subtype.ext Complex.I_sq
  have hℓ_eq_π : ℓ_K = π_K := rfl
  have hgenK_ind : AlgebraicIndependent ℚ ![π_K, w₂_K] := by
    have hcomp : (K_sub.val ∘ ![π_K, w₂_K]) = gen := by ext r; fin_cases r <;> rfl
    exact AlgebraicIndependent.of_comp K_sub.val (hcomp ▸ hgenQ)
  have hπ_tr : Transcendental ℚ π_K := hgenK_ind.transcendental 0
  have hw₂_tr : Transcendental ℚ w₂_K := hgenK_ind.transcendental 1
  have hE_stage0 : ∀ (x : K) (hx : x.1 ∈ D₀), ((E x : Kˣ) : K).1 = ((E₀ ⟨x.1, hx⟩ : ℂˣ) : ℂ) := by
    intro x hx
    change ((elaExpC P₀ x : ℂˣ) : ℂ) = _
    exact congrArg (fun u : ℂˣ => (u : ℂ)) (elaExpC_eq_stage P₀ x 0 hx)
  have hbD₀_val : ∀ j : Fin 3, (bD₀ j : ℂ) = lam3_C j := fun j =>
    congrArg Subtype.val (Module.Basis.span_apply hlam3_li j)
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    apply Subtype.ext; have hx : (i_K * π_K).1 ∈ D₀ := Submodule.subset_span ⟨0, rfl⟩
    rw [hE_stage0 _ hx, show (⟨(i_K * π_K).1, hx⟩ : D₀) = bD₀ 0 from Subtype.ext (hbD₀_val 0).symm,
      hE₀_basis 0]; rfl
  have hE1 : ((E ℓ_K : Kˣ) : K) = π_K := by
    apply Subtype.ext; have hx : ℓ_K.1 ∈ D₀ := Submodule.subset_span ⟨1, rfl⟩
    rw [hE_stage0 _ hx, show (⟨ℓ_K.1, hx⟩ : D₀) = bD₀ 1 from Subtype.ext (hbD₀_val 1).symm,
      hE₀_basis 1]; rfl
  have hE2 : ((E (π_K * ℓ_K) : Kˣ) : K) = w₂_K := by
    apply Subtype.ext; have hx : (π_K * ℓ_K).1 ∈ D₀ := Submodule.subset_span ⟨2, rfl⟩
    rw [hE_stage0 _ hx, show (⟨(π_K * ℓ_K).1, hx⟩ : D₀) = bD₀ 2 from Subtype.ext (hbD₀_val 2).symm,
      hE₀_basis 2]; rfl
  have hℓ_alg : IsAlgebraic ↥(IntermediateField.adjoin ℚ ({π_K} : Set K)) ℓ_K := by
    rw [hℓ_eq_π]
    exact isAlgebraic_algebraMap
      (R := ↥(IntermediateField.adjoin ℚ ({π_K} : Set K))) (A := K)
      ⟨π_K, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton π_K)⟩
  let lam3_K : Fin 3 → K := ![i_K * π_K, ℓ_K, π_K * ℓ_K]
  have hlam3K_comp : (Submodule.subtype K_sub.toSubmodule ∘ lam3_K) = lam3_C := by
    ext j; fin_cases j <;> rfl
  have hlam3K_li : LinearIndependent ℚ lam3_K :=
    LinearIndependent.of_comp (Submodule.subtype K_sub.toSubmodule) (hlam3K_comp ▸ hlam3_li)
  let lam2_K : Fin 2 → K := ![i_K * π_K, ℓ_K]
  have hlam2K_comp : lam2_K = lam3_K ∘ Fin.castSucc := by ext j; fin_cases j <;> rfl
  have hlam2K_li : LinearIndependent ℚ lam2_K := by
    rw [hlam2K_comp]; exact hlam3K_li.comp Fin.castSucc (Fin.castSucc_injective 2)
  let V₂_K : Submodule ℚ K := Submodule.span ℚ (Set.range lam2_K)
  let V₃_K : Submodule ℚ K := Submodule.span ℚ (Set.range lam3_K)
  have hrank2 : Module.finrank ℚ V₂_K = 2 := by
    rw [finrank_span_eq_card hlam2K_li, Fintype.card_fin]
  have hrank3 : Module.finrank ℚ V₃_K = 3 := by
    rw [finrank_span_eq_card hlam3K_li, Fintype.card_fin]
  have hi_alg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  -- Compute `trdeg V₂_K = 1` (`ℚ(π_K)`).
  let g1 : Fin 1 → K := ![π_K]
  let G1 := IntermediateField.adjoin ℚ (Set.range g1)
  have htrV2_le1 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₂_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₂_K : Set K))) ≤
      ((1 : ℕ) : Cardinal) := by
    have hmem1 : ∀ z ∈ G1, IsAlgebraic ↥G1 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G1) (A := K) ⟨z, hz⟩
    have hπ1 : π_K ∈ G1 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have halg2 : ∀ x ∈ Set.range lam2_K ∪ Set.range (fun i => ((E (lam2_K i) : Kˣ) : K)),
        IsAlgebraic ↥G1 x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · exact (hi_alg.tower_top ↥G1).mul (hmem1 _ hπ1)
        · exact hmem1 _ hπ1
      · fin_cases j
        · change IsAlgebraic ↥G1 ((E (i_K * π_K) : Kˣ) : K)
          rw [hE0]; exact hmem1 _ (G1.neg_mem G1.one_mem)
        · change IsAlgebraic ↥G1 ((E ℓ_K : Kˣ) : K)
          rw [hE1]; exact hmem1 _ hπ1
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam2_K g1 halg2
    have hV2_def : Submodule.span ℚ (Set.range lam2_K) = V₂_K := rfl
    have hset : PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V₂_K le_top =
        (V₂_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₂_K : Set K) := by
      ext z; simp [PiTower.FrozenRound4.expGraphSet]
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam2_K, hV2_def,
      trdeg_adjoin_algCl_eq, trdeg_adjoin_eq_of_set_eq hset] at h1
    exact h1
  have htrV2_ge1 : ((1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₂_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₂_K : Set K))) := by
    have hπ_ind : AlgebraicIndependent ℚ g1 :=
      algIndep_singleton_of_transcendental_over hπ_tr
    let fG1 : Fin 1 → G1 := fun i => ⟨g1 i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have hfG1 : AlgebraicIndependent ℚ fG1 := by
      rw [algebraicIndependent_iff] at hπ_ind ⊢
      intro P hP; apply hπ_ind P
      have hcomp : G1.val.comp (MvPolynomial.aeval fG1) = MvPolynomial.aeval g1 :=
        MvPolynomial.algHom_ext fun i => by simp [fG1]
      have hEq := congrArg (fun φ => φ P) hcomp
      change G1.val (MvPolynomial.aeval fG1 P) = MvPolynomial.aeval g1 P at hEq
      rw [← hEq, hP, map_zero]
    have h1_le_G1 : ((1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ G1 := by
      simpa using hfG1.cardinalMk_le_trdeg
    have hsub : Set.range g1 ⊆
        (V₂_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₂_K : Set K) := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      exact Or.inl (Submodule.subset_span ⟨1, rfl⟩)
    exact h1_le_G1.trans (trdeg_adjoin_mono ℚ hsub)
  have htrV2_eq1 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₂_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₂_K : Set K))) =
      ((1 : ℕ) : Cardinal) := le_antisymm htrV2_le1 htrV2_ge1
  -- Compute `trdeg V₃_K = 2` (`ℚ(π_K, w₂_K)`).
  let g2 : Fin 2 → K := ![π_K, w₂_K]
  let G2 := IntermediateField.adjoin ℚ (Set.range g2)
  have htrV3_le2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K))) ≤
      ((2 : ℕ) : Cardinal) := by
    have hmem2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
    have hπ2 : π_K ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hw2 : w₂_K ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have halg3 : ∀ x ∈ Set.range lam3_K ∪ Set.range (fun i => ((E (lam3_K i) : Kˣ) : K)),
        IsAlgebraic ↥G2 x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · exact (hi_alg.tower_top ↥G2).mul (hmem2 _ hπ2)
        · exact hmem2 _ hπ2
        · exact hmem2 _ (G2.mul_mem hπ2 hπ2)
      · fin_cases j
        · change IsAlgebraic ↥G2 ((E (i_K * π_K) : Kˣ) : K)
          rw [hE0]; exact hmem2 _ (G2.neg_mem G2.one_mem)
        · change IsAlgebraic ↥G2 ((E ℓ_K : Kˣ) : K)
          rw [hE1]; exact hmem2 _ hπ2
        · change IsAlgebraic ↥G2 ((E (π_K * ℓ_K) : Kˣ) : K)
          rw [hE2]; exact hmem2 _ hw2
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam3_K g2 halg3
    have hV3_def : Submodule.span ℚ (Set.range lam3_K) = V₃_K := rfl
    have hset : PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V₃_K le_top =
        (V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K) := by
      ext z; simp [PiTower.FrozenRound4.expGraphSet]
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam3_K, hV3_def,
      trdeg_adjoin_algCl_eq, trdeg_adjoin_eq_of_set_eq hset] at h1
    exact h1
  have h2_le_G2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ G2 := by
    let fG2 : Fin 2 → G2 := fun i => ⟨g2 i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have hfG2 : AlgebraicIndependent ℚ fG2 := by
      rw [algebraicIndependent_iff] at hgenK_ind ⊢
      intro P hP; apply hgenK_ind P
      have hcomp : G2.val.comp (MvPolynomial.aeval fG2) = MvPolynomial.aeval g2 :=
        MvPolynomial.algHom_ext fun i => by simp [fG2]
      have hEq := congrArg (fun φ => φ P) hcomp
      change G2.val (MvPolynomial.aeval fG2 P) = MvPolynomial.aeval g2 P at hEq
      rw [← hEq, hP, map_zero]
    simpa using hfG2.cardinalMk_le_trdeg
  have htrV3_ge2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K))) := by
    have hsub : Set.range g2 ⊆
        (V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K) := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Or.inl (Submodule.subset_span ⟨1, rfl⟩)
      · exact Or.inr ⟨π_K * ℓ_K, Submodule.subset_span ⟨2, rfl⟩, hE2⟩
    exact h2_le_G2.trans (trdeg_adjoin_mono ℚ hsub)
  have htrV3_eq2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K))) =
      ((2 : ℕ) : Cardinal) := le_antisymm htrV3_le2 htrV3_ge2
  have hpure : ExpFieldPureRelativePredim E V₂_K V₃_K := by
    unfold ExpFieldPureRelativePredim
    rw [hrank3, hrank2, htrV2_eq1, htrV3_eq2]
    norm_num
  have hnot_sub3 : ¬ ExpFieldSubspaceSchanuelAt K E V₃_K := by
    intro hsub3
    unfold ExpFieldSubspaceSchanuelAt at hsub3
    rw [hrank3, htrV3_eq2] at hsub3
    have : (3 : ℕ) ≤ 2 := by exact_mod_cast hsub3
    omega
  have hnot_tup3 : ¬ ExpFieldSchanuelAt E lam3_K := by
    intro htup3
    have h3 := htup3 hlam3K_li
    have hset : PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V₃_K le_top =
        (V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K) := by
      ext z; simp [PiTower.FrozenRound4.expGraphSet]
    have htr_eq := trdeg_expGraphSet_span_eq E h0 hadd lam3_K
    rw [trdeg_adjoin_algCl_eq, trdeg_adjoin_algCl_eq,
      show Submodule.span ℚ (Set.range lam3_K) = V₃_K from rfl,
      trdeg_adjoin_eq_of_set_eq hset, htrV3_eq2] at htr_eq
    rw [← htr_eq] at h3
    have : (3 : ℕ) ≤ 2 := by exact_mod_cast h3
    omega
  have hnot_sub2 : ¬ ExpFieldSubspaceSchanuelAt K E V₂_K := by
    intro hsub2
    unfold ExpFieldSubspaceSchanuelAt at hsub2
    rw [hrank2, htrV2_eq1] at hsub2
    have : (2 : ℕ) ≤ 1 := by exact_mod_cast hsub2
    omega
  have hnot_alg_w2 : ¬ IsAlgebraic ↥(IntermediateField.adjoin ℚ ({π_K, ℓ_K} : Set K)) w₂_K := by
    intro halg_w2
    have hset_eq : ({π_K, ℓ_K} : Set K) = Set.range g1 := by
      ext x; simp [g1, hℓ_eq_π]
    rw [hset_eq] at halg_w2
    have halg_G2 : ∀ u ∈ Set.range g2, IsAlgebraic ↥G1 u := by
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact isAlgebraic_algebraMap (R := ↥G1) (A := K)
          ⟨π_K, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩
      · exact halg_w2
    have hG1_le1 : Algebra.trdeg ℚ G1 ≤ ((1 : ℕ) : Cardinal) :=
      (trdeg_adjoin_le_card (Set.range g1)).trans (by simpa using Cardinal.mk_range_le (f := g1))
    have h21 : (2 : ℕ) ≤ 1 := by
      exact_mod_cast h2_le_G2.trans ((trdeg_adjoin_le_of_forall_isAlgebraic G1 halg_G2).trans hG1_le1)
    omega
  exact ⟨K, inferInstance, inferInstance, isAlgClosed_elaField P₀, countable_elaField P₀,
    E, i_K, π_K, ℓ_K, w₂_K, V₂_K, V₃_K, h0, hadd, hsurj, hi_sq, hπ_tr,
    hE0, hE1, hE2, hℓ_alg, rfl, rfl, hrank2, hrank3, htrV2_eq1, htrV3_eq2,
    hpure, hnot_sub3, hnot_tup3, hnot_sub2, hw₂_tr, hnot_alg_w2⟩

/-! ## Section 3: Unified Classical Conjecture Lock-1 Barrier for `π^π` (`Goal 3`) -/

/-- **Zero-defect Schanuel up to tuple size `k` (`ExpFieldSchanuelLe K E k`):**
For every `n ≤ k` and every `ℚ`-linearly independent `n`-tuple `lam : Fin n → K`,
`n ≤ trdeg_ℚ ℚ(lam ∪ E(lam))`. -/
def ExpFieldSchanuelLe (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) : Prop :=
  ∀ (n : ℕ), n ≤ k → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))

/-- **Abstract Schanuel-2 Derivation of Algebraic Independence of `e` and `π`:**
In any characteristic-zero exponential field `(K, E)` with `i_K ^ 2 = -1`,
`E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, and `ExpFieldSchanuelLe K E 2`,
the pair `(e_K, π_K) = (((E 1 : Kˣ) : K), π_K)` is algebraically independent over `ℚ`. -/
theorem algIndep_e_and_pi_of_expFieldSchanuelLe_two
    {K : Type} [Field K] [CharZero K] {E : K → Kˣ} {i_K π_K : K}
    (hi_sq : i_K ^ (2 : ℕ) = -1)
    (hEuler : ((E (i_K * π_K) : Kˣ) : K) = -1)
    (hπ_tr : Transcendental ℚ π_K)
    (hS2 : ExpFieldSchanuelLe K E 2) :
    AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K] := by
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

/-- Helper: height-2 (`m = 0`) tower seed `P₀` with explicit cyclic kernel
`E₀ d = 1 ↔ ∃ k : ℤ, d = k * (2 * I * π_C)`, ready to feed into `tower_predim_proper 0 N` and
`ela_predim_avoiding P₀`. -/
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
  -- Prove cyclic kernel on `D₀`: `E₀ d = 1 ↔ ∃ k : ℤ, d = k * (2 * I * gen 1)`.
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
      -- Since `gen 1` is transcendental over `B₀` and `(N : ℂ) ^ m₂ ∈ B₀`, `m₁ = 0` and `m₂ = 0`.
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

/-- **Goal 3A — Unified Classical Conjecture Lock-1 Barrier for `π^π` (Uniform for all `N ≥ 2`):**
For EVERY integer `N ≥ 2`, there exists a countable algebraically closed characteristic-zero
exponential field `(K, E)` with surjective `E`, standard cyclic kernel `2 i_K π_K ℤ`,
`i_K ^ 2 = -1`, `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, and **`π_K ^ π_K = N`**
(`E ℓ = π_K`, `E(π_K * ℓ) = N`) that **simultaneously** satisfies:
1. **Schanuel for `n ≤ 2`:** `ExpFieldSchanuelLe K E 2` (zero-defect Schanuel on all `n ≤ 2` tuples),
2. **Full Strong Four Exponentials (plus 4E/5E/6E/AIL/LW):**
   `SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧ SatisfiesFourExp K E ∧
    SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧ SatisfiesAIL K E ∧
    SatisfiesLWOverQBar K E ∧ SatisfiesLW K E`,
3. **Algebraic independence of `e` and `π` and of `(π_K, ℓ)`:**
   `AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K]` and `AlgebraicIndependent ℚ ![π_K, ℓ]`,
4. **Defect-1 Schanuel on ALL subspaces (and tuples):**
   `SatisfiesSchanuelDefectSubspace K E 1 ∧ SatisfiesSchanuelDefect K E 1`,
while violating both zero-defect Schanuel (`¬ SatisfiesSchanuelDefectSubspace K E 0`) and
`ExpFieldPureRelativePredim E V₂_K V₃_K`! -/
theorem classical_conjectures_lock1_barrier_piPowPi (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K) (V₂_K V₃_K : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      V₂_K = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ]) ∧
      V₃_K = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ]) ∧
      ExpFieldSchanuelLe K E 2 ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesAIL K E ∧ SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K] ∧
      AlgebraicIndependent ℚ ![π_K, ℓ] ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧ SatisfiesSchanuelDefect K E 1 ∧
      ¬ SatisfiesSchanuelDefectSubspace K E 0 ∧
      ¬ ExpFieldPureRelativePredim E V₂_K V₃_K := by
  classical
  have hN_ne : N ≠ 0 := by omega
  obtain ⟨gen, P₀, hy, hgen, hF, hy_ind, hD, hE, hker_seed⟩ :=
    exists_tower_seed_height2_with_ker N hN
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  let E : K → Kˣ := elaExp P₀
  have h0 : E 0 = 1 := elaExp_zero P₀
  have hadd : ∀ a b : K, E (a + b) = E a * E b := elaExp_add P₀
  have hsurj : Function.Surjective E := elaExp_surjective P₀
  have hF_le : P₀.F ≤ K_sub := elaChain_F_le_elaField P₀ 0
  have hgenF : ∀ r, gen r ∈ P₀.F := by
    rw [hF]; exact fun r => le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩)
  have hIF : Complex.I ∈ P₀.F := by
    apply P₀.hF_algCl
    refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
    intro h0; have := congrArg (fun p : Polynomial ↥P₀.F => p.eval 0) h0; simp at this
  let i_K : K := ⟨Complex.I, hF_le hIF⟩
  let g : Fin 2 → K := fun r => ⟨gen r, hF_le (hgenF r)⟩
  let ℓ : K := g 0
  let π_K : K := g 1
  have hi_sq : i_K ^ (2 : ℕ) = -1 := Subtype.ext Complex.I_sq
  have hg_ind : AlgebraicIndependent ℚ g :=
    AlgebraicIndependent.of_comp K_sub.val
      (hgen.restrictScalars (algebraMap ℚ ↥(algCl (⊥ : IntermediateField ℚ ℂ))).injective)
  have hπ_tr : Transcendental ℚ π_K := hg_ind.transcendental 1
  let f : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubalgebra.toSubmodule
  have hf_inj : Function.Injective f := Subtype.val_injective
  have hval : ∀ j, ((towerY i_K g j : K) : ℂ) = towerY Complex.I gen j := fun j =>
    towerY_map K_sub.val i_K g j
  have hfy : f ∘ towerY i_K g = towerY Complex.I gen := funext hval
  have hDspan : P₀.D = (Submodule.span ℚ (Set.range (towerY i_K g))).map f := by
    rw [hD, Submodule.map_span, ← Set.range_comp, hfy]
  let D₀ : Submodule ℚ K := P₀.D.comap (Submodule.subtype (elaField P₀).toSubmodule)
  have hD₀_eq : D₀ = Submodule.span ℚ (Set.range (towerY i_K g)) := by
    change P₀.D.comap f = _
    rw [hDspan]
    exact Submodule.comap_map_eq_of_injective hf_inj _
  have hyK_ind : LinearIndependent ℚ (towerY i_K g) :=
    LinearIndependent.of_comp f (hfy ▸ hy_ind)
  have hEv : ∀ j, ((E (towerY i_K g j) : Kˣ) : K) = towerEv (N : K) g j := by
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
      PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top :=
    fun V hV hnot =>
      ela_predim_avoiding P₀ (tower_predim_proper 0 N hN_ne gen P₀ hy hgen hy_ind hD hE) V hV hnot
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    simpa [towerY, towerEv, towerXn, π_K] using hEv 0
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 1
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = (N : K) := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 2
  have hker : ∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K) := by
    intro x
    rw [elaExp_ker P₀, hker_seed x.1]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, Subtype.ext hk⟩, fun ⟨k, hk⟩ => ⟨k, congrArg Subtype.val hk⟩⟩
  let lam₃ : Fin 3 → K := ![i_K * π_K, ℓ, π_K * ℓ]
  have hy_eq : towerY i_K g = lam₃ := by
    ext j; fin_cases j <;> simp [lam₃, towerY, towerXn, ℓ, π_K]
  have hlam3_li : LinearIndependent ℚ lam₃ := hy_eq ▸ hyK_ind
  let lam₂ : Fin 2 → K := ![i_K * π_K, ℓ]
  have hlam2_comp : lam₂ = lam₃ ∘ Fin.castSucc := by ext j; fin_cases j <;> rfl
  have hlam2_li : LinearIndependent ℚ lam₂ := by
    rw [hlam2_comp]; exact hlam3_li.comp Fin.castSucc (Fin.castSucc_injective 2)
  let V₂_K : Submodule ℚ K := Submodule.span ℚ (Set.range lam₂)
  let V₃_K : Submodule ℚ K := Submodule.span ℚ (Set.range lam₃)
  have hV3_eq_D₀ : D₀ = V₃_K := by rw [hD₀_eq, hy_eq]
  have hrankD : Module.finrank ℚ D₀ = 3 := by
    rw [hV3_eq_D₀, finrank_span_eq_card hlam3_li, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hD_ne : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨towerY i_K g 0, hD₀_eq ▸ Submodule.subset_span ⟨0, rfl⟩, hyK_ind.ne_zero 0⟩
  have hUp2 : SatisfiesSchanuelPredimUpTo K E 2 :=
    satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace E D₀ (by omega) hpred
  have hSle2 : ExpFieldSchanuelLe K E 2 := schanuelTuple_of_predimUpTo h0 hadd hUp2
  have hS1_sub : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD_ne hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1_sub
  have : IsAlgClosed K := isAlgClosed_elaField P₀
  have hi0 : i_K ≠ 0 := by intro h0; rw [h0] at hi_sq; norm_num at hi_sq
  have hialg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi_sq]; exact isAlgebraic_one.neg)
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd D₀
      ⟨lam₃ 0, hV3_eq_D₀ ▸ Submodule.subset_span ⟨0, rfl⟩,
        by simpa [lam₃] using transcendental_mul_of_isAlgebraic hialg hi0 hπ_tr⟩ hpred
  have hLW : SatisfiesLW K E := satisfiesLW_of_satisfiesLWOverQBar hLWQ
  have hAIL : SatisfiesAIL K E :=
    satisfiesAIL_of_predim_avoiding_subspace E h0 hadd D₀
      ⟨lam₃ 1, hV3_eq_D₀ ▸ Submodule.subset_span ⟨1, rfl⟩, by simpa [lam₃, hE1] using hπ_tr⟩ hpred
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  have hS4 : SatisfiesStrongFourExp K E := satisfiesStrongFourExp_of_full hS4F
  have he_pi_ind : AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K] :=
    algIndep_e_and_pi_of_expFieldSchanuelLe_two hi_sq hE0 hπ_tr hSle2
  let swap : Fin 2 → Fin 2 := ![1, 0]
  have hswap : Function.Injective swap := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | simp [swap] at hab
  have hpi_ell_ind : AlgebraicIndependent ℚ ![π_K, ℓ] := by
    have hc := hg_ind.comp swap hswap
    convert hc using 1
    ext j; fin_cases j <;> rfl
  -- Compute `trdeg V₂_K = 2` and `trdeg V₃_K = 2`, showing both `¬ SatisfiesSchanuelDefectSubspace K E 0`
  -- and `¬ ExpFieldPureRelativePredim E V₂_K V₃_K`.
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hgG : ∀ r : Fin 2, g r ∈ G := fun r => IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩
  have hialgG : IsAlgebraic ↥G i_K := hialg.tower_top ↥G
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have halg3 : ∀ x ∈ Set.range lam₃ ∪ Set.range (fun i => ((E (lam₃ i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact hialgG.mul (hmemAlg _ (hgG 1))
      · exact hmemAlg _ (hgG 0)
      · exact hmemAlg _ (G.mul_mem (hgG 1) (hgG 0))
    · fin_cases j
      · change IsAlgebraic ↥G ((E (i_K * π_K) : Kˣ) : K)
        rw [hE0]; exact hmemAlg _ (G.neg_mem G.one_mem)
      · change IsAlgebraic ↥G ((E ℓ : Kˣ) : K)
        rw [hE1]; exact hmemAlg _ (hgG 1)
      · change IsAlgebraic ↥G ((E (π_K * ℓ) : Kˣ) : K)
        rw [hE2]; exact hmemAlg _ (G.intCast_mem N)
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 :=
    not_satisfiesSchanuelDefect_of_isAlgebraic E 0 lam₃ hlam3_li g halg3 (by omega)
  have hnot_Sub0 : ¬ SatisfiesSchanuelDefectSubspace K E 0 := fun hSub0 =>
    hT0 (satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hSub0)
  have htrV3_le2 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K))) ≤
      ((2 : ℕ) : Cardinal) := by
    have h1 := trdeg_tupleSet_le_of_isAlgebraic E lam₃ g halg3
    have hset : PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V₃_K le_top =
        (V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K) := by
      ext z; simp [PiTower.FrozenRound4.expGraphSet]
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lam₃,
      show Submodule.span ℚ (Set.range lam₃) = V₃_K from rfl,
      trdeg_adjoin_algCl_eq, trdeg_adjoin_eq_of_set_eq hset] at h1
    exact h1
  have htrV2_ge2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ((V₂_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₂_K : Set K))) := by
    have h2 := hSle2 2 le_rfl lam₂ hlam2_li
    have hset : PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V₂_K le_top =
        (V₂_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₂_K : Set K) := by
      ext z; simp [PiTower.FrozenRound4.expGraphSet]
    have htr_eq := trdeg_expGraphSet_span_eq E h0 hadd lam₂
    rw [trdeg_adjoin_algCl_eq, trdeg_adjoin_algCl_eq,
      show Submodule.span ℚ (Set.range lam₂) = V₂_K from rfl,
      trdeg_adjoin_eq_of_set_eq hset] at htr_eq
    rwa [← htr_eq] at h2
  have hnot_pure : ¬ ExpFieldPureRelativePredim E V₂_K V₃_K := by
    intro hpure
    unfold ExpFieldPureRelativePredim at hpure
    have hrank2 : Module.finrank ℚ V₂_K = 2 := by
      rw [finrank_span_eq_card hlam2_li, Fintype.card_fin]
    have hrank3 : Module.finrank ℚ V₃_K = 3 := by
      rw [finrank_span_eq_card hlam3_li, Fintype.card_fin]
    rw [hrank2, hrank3] at hpure
    have h54 : ((3 : ℕ) : Cardinal) + ((2 : ℕ) : Cardinal) ≤
        ((2 : ℕ) : Cardinal) + ((2 : ℕ) : Cardinal) := by
      calc ((3 : ℕ) : Cardinal) + ((2 : ℕ) : Cardinal)
          ≤ ((3 : ℕ) : Cardinal) + Algebra.trdeg ℚ
              (IntermediateField.adjoin ℚ
                ((V₂_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₂_K : Set K))) :=
            add_le_add_right htrV2_ge2 _
        _ ≤ ((2 : ℕ) : Cardinal) + Algebra.trdeg ℚ
              (IntermediateField.adjoin ℚ
                ((V₃_K : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V₃_K : Set K))) := hpure
        _ ≤ ((2 : ℕ) : Cardinal) + ((2 : ℕ) : Cardinal) :=
            add_le_add_right htrV3_le2 _
    have : (5 : ℕ) ≤ 4 := by exact_mod_cast h54
    omega
  exact ⟨K, inferInstance, inferInstance, isAlgClosed_elaField P₀, countable_elaField P₀,
    E, i_K, π_K, ℓ, V₂_K, V₃_K, h0, hadd, hsurj, hi_sq, hπ_tr, hE0, hE1, hE2, hker,
    rfl, rfl, hSle2, hS4F, hS4, h4, h5, h6, hAIL, hLWQ, hLW, he_pi_ind, hpi_ell_ind,
    hS1_sub, hT1, hnot_Sub0, hnot_pure⟩

/-- **Goal 3B — Concrete `N = 36` Lock-1 Barrier (`classical_conjectures_lock1_barrier_piPowPi_36`):**
Specialization of `classical_conjectures_lock1_barrier_piPowPi` to `N = 36` (`36 < π^π < 37`). -/
theorem classical_conjectures_lock1_barrier_piPowPi_36 :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K) (V₂_K V₃_K : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = (36 : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      V₂_K = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ]) ∧
      V₃_K = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ]) ∧
      ExpFieldSchanuelLe K E 2 ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesStrongFourExp K E ∧
      SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧ SatisfiesSixExp K E ∧
      SatisfiesAIL K E ∧ SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      AlgebraicIndependent ℚ ![((E 1 : Kˣ) : K), π_K] ∧
      AlgebraicIndependent ℚ ![π_K, ℓ] ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧ SatisfiesSchanuelDefect K E 1 ∧
      ¬ SatisfiesSchanuelDefectSubspace K E 0 ∧
      ¬ ExpFieldPureRelativePredim E V₂_K V₃_K := by
  simpa using classical_conjectures_lock1_barrier_piPowPi 36 (by decide)

/-! ## Section 4: `O3` Base-2 Decoy Control (`Goal 4`) -/

/-- The 2-generator subspace `V₂(2) := span_ℚ {I * π, log 2}` at the integer decoy `b = 2`. -/
noncomputable def V₂_base2 : Submodule ℚ ℂ :=
  Submodule.span ℚ ({Complex.I * (Real.pi : ℂ), (Real.log 2 : ℂ)} : Set ℂ)

/-- The 3-generator subspace `V₃(2) := span_ℚ {I * π, log 2, 2 * log 2}` at the integer decoy `b = 2`. -/
noncomputable def V₃_base2 : Submodule ℚ ℂ :=
  Submodule.span ℚ
    ({Complex.I * (Real.pi : ℂ), (Real.log 2 : ℂ), (((2 : ℝ) * Real.log 2 : ℝ) : ℂ)} : Set ℂ)

/-- **Goal 4 (`o3_decoy_base_two_pureRelativePredim_collapse`):**
At the rational decoy `b = 2`:
1. `V₃_base2 = V₂_base2` (since `2 * log 2 = (2 : ℚ) • log 2`),
2. `Module.finrank ℚ V₃_base2 = 2 ∧ Module.finrank ℚ V₂_base2 = 2` (`finrank V₃ = 2 = finrank V₂`),
3. `ExpFieldPureRelativePredim complexExpUnit V₂_base2 V₃_base2` holds trivially with equality,
4. while `(2 : ℝ) ^ (2 : ℝ) = ((4 : ℤ) : ℝ)`. -/
theorem o3_decoy_base_two_pureRelativePredim_collapse :
    V₃_base2 = V₂_base2 ∧
    Module.finrank ℚ V₂_base2 = 2 ∧
    Module.finrank ℚ V₃_base2 = 2 ∧
    ExpFieldPureRelativePredim complexExpUnit V₂_base2 V₃_base2 ∧
    (2 : ℝ) ^ (2 : ℝ) = ((4 : ℤ) : ℝ) := by
  have hV_eq : V₃_base2 = V₂_base2 := by
    unfold V₃_base2 V₂_base2
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z (rfl | rfl | rfl)
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr rfl)
      · have h2 : (((2 : ℝ) * Real.log 2 : ℝ) : ℂ) = (2 : ℚ) • ((Real.log 2 : ℝ) : ℂ) := by
          rw [Rat.smul_def, Complex.ofReal_mul]; norm_num
        rw [h2]
        exact Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span (Or.inr rfl))
    · apply Submodule.span_mono
      rintro z (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  let pair : Fin 2 → ℂ := ![Complex.I * (Real.pi : ℂ), (Real.log 2 : ℂ)]
  have hspan_pair : V₂_base2 = Submodule.span ℚ (Set.range pair) := by
    unfold V₂_base2
    congr 1; ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hli : LinearIndependent ℚ pair := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) + (g 1 : ℂ) * (Real.log 2 : ℂ) = 0 := by
      simpa [pair, Fin.sum_univ_two, Rat.smul_def] using hg
    have him := congrArg Complex.im hsum
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul,
      Complex.zero_im, Complex.zero_re] at him hre
    have hg0 : g 0 = 0 :=
      Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hg1 : g 1 = 0 :=
      Rat.cast_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right hlog2_ne)
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hrank2 : Module.finrank ℚ V₂_base2 = 2 := by
    rw [hspan_pair, finrank_span_eq_card hli, Fintype.card_fin]
  have hrank3 : Module.finrank ℚ V₃_base2 = 2 := by
    rw [hV_eq, hrank2]
  have hpure : ExpFieldPureRelativePredim complexExpUnit V₂_base2 V₃_base2 := by
    unfold ExpFieldPureRelativePredim
    rw [hV_eq]
  have hpow : (2 : ℝ) ^ (2 : ℝ) = ((4 : ℤ) : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  exact ⟨hV_eq, hrank2, hrank3, hpure, hpow⟩

end PiTower.Staging.W4B3PiPiRelative
