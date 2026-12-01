import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs

/-!
# Round 8 Wave 1 (`w1_a1_subspace_schanuel`): Single-Subspace Predimension Schanuel for `⁴π ∉ ℤ`

Formalizes the Round 7 Lens L12 §5 observation and settles its exact logical relationship to the
Round 2 minimal conditional reduction (`PiTower.Verified.MinimalHypotheses`):

1. **Single-subspace predimension Schanuel (`PiTowerSubspaceSchanuel4`):**
   Let `V = piTowerSubspace4` be the `ℚ`-span in `ℂ` of the 5-tuple
   `![i * π, log π, π * log π, ²π * log π, ³π * log π]`, stated *without* assuming
   `LinearIndependent ℚ ![1, π, ²π, ³π]`. `PiTowerSubspaceSchanuel4` asserts the single
   subspace inequality `finrank ℚ V ≤ trdeg ℚ ℚ(V ∪ exp(V))` (provably equivalent to Zilber's
   predimension inequality `ZilberPredimNonnegOverQBar` over `ℚ̄`).
2. **Direct L12 §5 reduction (`subspace_schanuel4_implies_not_int_tet4`):**
   Let `W_ℝ = span_ℚ {1, π, ²π, ³π}` have `finrank ℚ W_ℝ = r`. Splitting `i * π` from the real
   span `W_ℝ * log π` gives `finrank ℚ V = r + 1` unconditionally. Choosing a `ℚ`-complement `U`
   of `ℚ ∙ 1` inside `W_ℝ` (`finrank ℚ U = r - 1`) shows that whenever `⁴π` is algebraic over `ℚ`
   (in particular if `⁴π = N ∈ ℤ`), `ℚ(V ∪ exp(V))` is algebraic over `r` generators (`log π`
   together with a basis of `U`), so `trdeg ≤ r < r + 1 = finrank ℚ V`. Hence
   `PiTowerSubspaceSchanuel4` implies `Transcendental ℚ (⁴π)` and `¬ ∃ N : ℤ, ⁴π = N`.
3. **Exact logical equivalence with Round 2 (`piTowerSubspaceSchanuel4_iff_round2`):**
   While `PiTowerSubspaceSchanuel4` syntactically drops `LinearIndependent ℚ ![1, π, ²π, ³π]`,
   it does *not* strictly weaken the Round 2 conjunction
   `LinearIndependent ℚ ![1, π, ²π, ³π] ∧ SchanuelAtPiTower 4`: because the generators form an
   exponential tower and `exp` is a homomorphism, any `ℚ`-linear dependence among `1, π, ²π, ³π`
   forces `³π` or `⁴π` to be algebraic over earlier tower values, collapsing `trdeg ≤ r < r + 1`.
   Consequently `PiTowerSubspaceSchanuel4` implies `LinearIndependent ℚ ![1, π, ²π, ³π]` and is
   kernel-equivalent (`↔`) to the Round 2 hypothesis.
-/

namespace PiTower.Staging.W1A1SubspaceSchanuel

open scoped Cardinal
open PiTower
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierSchanuelDefectAndEulerGs

/-! ## Section 1: Concrete 5-Tuple, Subspace `V`, and Single-Subspace Schanuel Predicate -/

/-- The explicit 5-tuple `(i * π, log π, π * log π, ²π * log π, ³π * log π)` in `ℂ`. -/
noncomputable def piTowerFiveTuple : Fin 5 → ℂ :=
  ![Complex.I * (Real.pi : ℂ),
    ((Real.log Real.pi : ℝ) : ℂ),
    (Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ),
    ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ),
    ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)]

/-- `piTowerFiveTuple` agrees entrywise with `PiTower.piTowerExponents 4`. -/
theorem piTowerFiveTuple_eq_piTowerExponents :
    piTowerFiveTuple = PiTower.piTowerExponents 4 := by
  funext i
  fin_cases i <;> simp [piTowerFiveTuple, PiTower.piTowerExponents, PiTower.piSchanuelExponents]

/-- The `ℚ`-subspace `V ≤ ℂ` spanned by `(i * π, log π, π * log π, ²π * log π, ³π * log π)`. -/
noncomputable def piTowerSubspace4 : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range piTowerFiveTuple)

/-- The real `ℚ`-subspace `W_ℝ ≤ ℝ` spanned by `(1, π, ²π, ³π)`. -/
noncomputable def piTowerRealTowerSpan : Submodule ℚ ℝ :=
  Submodule.span ℚ
    (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3])

/-- Single-subspace Schanuel predimension inequality over `ℚ` for a `ℚ`-subspace `V ≤ ℂ`:
`finrank ℚ V ≤ trdeg ℚ ℚ(V ∪ exp(V))`, stated with no linear-independence premise. -/
def SchanuelSubspaceAt (V : Submodule ℚ ℂ) : Prop :=
  (Module.finrank ℚ V : Cardinal) ≤
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ((V : Set ℂ) ∪ Complex.exp '' (V : Set ℂ)))

/-- Single-subspace predimension Schanuel hypothesis specialized to `V = piTowerSubspace4`. -/
def PiTowerSubspaceSchanuel4 : Prop :=
  SchanuelSubspaceAt piTowerSubspace4

instance finiteDimensional_piTowerSubspace4 : FiniteDimensional ℚ piTowerSubspace4 :=
  FiniteDimensional.span_of_finite ℚ (Set.finite_range piTowerFiveTuple)

instance finiteDimensional_piTowerRealTowerSpan : FiniteDimensional ℚ piTowerRealTowerSpan :=
  FiniteDimensional.span_of_finite ℚ (Set.finite_range _)

/-! ## Section 2: Homomorphism Transfer & Equivalence with Zilber Predimension over `ℚ̄` -/

private theorem complexExpUnit_zero : complexExpUnit 0 = 1 :=
  Units.ext (by simp [complexExpUnit])

private theorem complexExpUnit_add (a b : ℂ) :
    complexExpUnit (a + b) = complexExpUnit a * complexExpUnit b :=
  Units.ext (by simp [complexExpUnit, Complex.exp_add])

private theorem expGraphSet_complexExpUnit_eq (V : Submodule ℚ ℂ) :
    PiTower.ExponentialFieldBarrier.expGraphSet (D := ⊤) (fun x => complexExpUnit x.1) V le_top =
      (V : Set ℂ) ∪ Complex.exp '' (V : Set ℂ) := by
  ext z
  simp [PiTower.ExponentialFieldBarrier.expGraphSet, complexExpUnit]

private theorem expGraphSet_round4_complexExpUnit_eq (V : Submodule ℚ ℂ) :
    PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => complexExpUnit x.1) V le_top =
      (V : Set ℂ) ∪ Complex.exp '' (V : Set ℂ) := by
  ext z
  simp [PiTower.FrozenRound4.expGraphSet, complexExpUnit]

/-- Equivalence between `PiTowerSubspaceSchanuel4` (stated over `ℚ` with `finrank`) and Zilber's
subspace predimension non-negativity `ZilberPredimNonnegOverQBar` over `ℚ̄ = algebraicClosure ℚ ℂ`. -/
theorem piTowerSubspaceSchanuel4_iff_zilberPredimOverQBar :
    PiTowerSubspaceSchanuel4 ↔
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => complexExpUnit x.1)
        piTowerSubspace4 le_top := by
  unfold PiTowerSubspaceSchanuel4 SchanuelSubspaceAt ZilberPredimNonnegOverQBar
  rw [← Module.finrank_eq_rank, trdeg_adjoin_algCl_eq, expGraphSet_complexExpUnit_eq]

/-- Although `exp '' V` contains all rational powers such as `√π` outside the field generated by
the 5-tuple and its exponentials, every element of `V ∪ exp '' V` is algebraic over
`ℚ(range (piTowerExponents 4) ∪ range (exp ∘ piTowerExponents 4))`, so the two fields have equal
transcendence degree over `ℚ`. -/
theorem trdeg_piTowerSubspace4_eq_tuple :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) =
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (PiTower.piTowerExponents 4) ∪
            Set.range (Complex.exp ∘ PiTower.piTowerExponents 4))) := by
  have hspan : piTowerSubspace4 = Submodule.span ℚ (Set.range (PiTower.piTowerExponents 4)) := by
    rw [piTowerSubspace4, piTowerFiveTuple_eq_piTowerExponents]
  have htr := trdeg_expGraphSet_span_eq complexExpUnit complexExpUnit_zero complexExpUnit_add
    (PiTower.piTowerExponents 4)
  rw [trdeg_adjoin_algCl_eq, trdeg_adjoin_algCl_eq, ← hspan,
    expGraphSet_round4_complexExpUnit_eq] at htr
  exact htr

/-- Universal `SchanuelConjecture` implies `PiTowerSubspaceSchanuel4` directly by choosing a
`ℚ`-basis of `piTowerSubspace4` (with no induction over lower tower heights). -/
theorem schanuelConjecture_implies_piTowerSubspaceSchanuel4
    (hS : PiTower.SchanuelConjecture) :
    PiTowerSubspaceSchanuel4 := by
  have hD0 : SatisfiesSchanuelDefect ℂ complexExpUnit 0 :=
    schanuelConjecture_iff_satisfiesSchanuelDefect_zero.mp hS
  have hsub0 : SatisfiesSchanuelDefectSubspace ℂ complexExpUnit 0 :=
    satisfiesSchanuelDefectSubspace_of_satisfiesSchanuelDefect hD0
  have hV := hsub0 piTowerSubspace4 inferInstance
  rw [Nat.cast_zero, add_zero, trdeg_adjoin_algCl_eq,
    expGraphSet_round4_complexExpUnit_eq] at hV
  exact hV

/-- Defect-0 subspace Schanuel on `(ℂ, exp)` specializes immediately to `PiTowerSubspaceSchanuel4`. -/
theorem defectSubspaceZero_implies_piTowerSubspaceSchanuel4
    (hsub0 : SatisfiesSchanuelDefectSubspace ℂ complexExpUnit 0) :
    PiTowerSubspaceSchanuel4 := by
  have hV := hsub0 piTowerSubspace4 inferInstance
  rw [Nat.cast_zero, add_zero, trdeg_adjoin_algCl_eq,
    expGraphSet_round4_complexExpUnit_eq] at hV
  exact hV

/-! ## Section 3: Unconditional Rank Decomposition `finrank ℚ V = finrank ℚ W_ℝ + 1` -/

/-- `ℚ`-linear embedding `x ↦ (x : ℂ) * log π` mapping `ℝ` into `ℂ`. -/
private noncomputable def mulLogPiLinear : ℝ →ₗ[ℚ] ℂ where
  toFun x := (x : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)
  map_add' x y := by push_cast; ring
  map_smul' q x := by
    simp only [Rat.smul_def, RingHom.id_apply]
    push_cast
    ring

private theorem mulLogPiLinear_injective : Function.Injective mulLogPiLinear := by
  intro x y hxy
  have hlog : ((Real.log Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr PiTower.log_pi_ne_zero
  have hC : (x : ℂ) = (y : ℂ) := mul_right_cancel₀ hlog hxy
  exact Complex.ofReal_injective hC

/-- Unconditional dimension identity from L12 §5:
`finrank ℚ piTowerSubspace4 = finrank ℚ piTowerRealTowerSpan + 1`, proved without any
linear-independence hypothesis on `(1, π, ²π, ³π)`. -/
theorem finrank_piTowerSubspace4_eq_succ :
    Module.finrank ℚ piTowerSubspace4 = Module.finrank ℚ piTowerRealTowerSpan + 1 := by
  let v₀ : ℂ := Complex.I * (Real.pi : ℂ)
  let V₀ : Submodule ℚ ℂ := ℚ ∙ v₀
  let V₁ : Submodule ℚ ℂ := piTowerRealTowerSpan.map mulLogPiLinear
  have hv₀_ne : v₀ ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsup : piTowerSubspace4 = V₀ ⊔ V₁ := by
    have hV₁ : V₁ = Submodule.span ℚ
        (mulLogPiLinear '' Set.range
          ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3]) :=
      Submodule.map_span mulLogPiLinear _
    dsimp only [V₀]
    rw [piTowerSubspace4, hV₁, ← Submodule.span_union]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr ⟨1, ⟨0, rfl⟩, by simp [piTowerFiveTuple, mulLogPiLinear]⟩
      · exact Or.inr ⟨Real.pi, ⟨1, rfl⟩, by simp [piTowerFiveTuple, mulLogPiLinear]⟩
      · exact Or.inr ⟨PiTower.tetration Real.pi 2, ⟨2, rfl⟩,
          by simp [piTowerFiveTuple, mulLogPiLinear]⟩
      · exact Or.inr ⟨PiTower.tetration Real.pi 3, ⟨3, rfl⟩,
          by simp [piTowerFiveTuple, mulLogPiLinear]⟩
    · rintro (rfl | ⟨x, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨0, rfl⟩
      · fin_cases j
        · exact ⟨1, by simp [piTowerFiveTuple, mulLogPiLinear]⟩
        · exact ⟨2, by simp [piTowerFiveTuple, mulLogPiLinear]⟩
        · exact ⟨3, by simp [piTowerFiveTuple, mulLogPiLinear]⟩
        · exact ⟨4, by simp [piTowerFiveTuple, mulLogPiLinear]⟩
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
  have hV₁_rank : Module.finrank ℚ V₁ = Module.finrank ℚ piTowerRealTowerSpan :=
    (Submodule.equivMapOfInjective mulLogPiLinear mulLogPiLinear_injective
      piTowerRealTowerSpan).finrank_eq.symm
  rw [hV₀_rank, hV₁_rank, add_comm] at hfin_eq
  exact hfin_eq

/-! ## Section 4: Master Transcendence-Degree Bound & Direct L12 §5 Proof -/

/-- Master upper-bound engine: if `G = ℚ(range g)` (`g : Fin k → ℂ`) contains `log π`, `π`, `²π`
and makes `³π` and `⁴π` algebraic over `G`, then `trdeg ℚ ℚ(V ∪ exp(V)) ≤ k`. -/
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
  rwa [trdeg_piTowerSubspace4_eq_tuple]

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

/-- L12 §5 upper bound: if `tetration Real.pi 4` is algebraic over `ℚ`, then choosing a complement
`U` of `ℚ ∙ 1` inside `W_ℝ = span_ℚ {1, π, ²π, ³π}` bounds `trdeg ℚ ℚ(V ∪ exp(V))` by
`finrank ℚ W_ℝ` (without any assumption on `finrank ℚ W_ℝ`). -/
theorem trdeg_piTowerSubspace4_le_of_isAlgebraic_tet4
    (halg4 : IsAlgebraic ℚ (PiTower.tetration Real.pi 4)) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ((piTowerSubspace4 : Set ℂ) ∪ Complex.exp '' (piTowerSubspace4 : Set ℂ))) ≤
      (Module.finrank ℚ piTowerRealTowerSpan : Cardinal) := by
  let u₀ : piTowerRealTowerSpan := ⟨1, Submodule.subset_span ⟨0, rfl⟩⟩
  have hu₀_ne : u₀ ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (ℚ ∙ u₀)
  have hfin_U : 1 + Module.finrank ℚ U = Module.finrank ℚ piTowerRealTowerSpan := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hU
    rwa [finrank_span_singleton hu₀_ne] at h1
  let m := Module.finrank ℚ U
  let b : Module.Basis (Fin m) ℚ U := Module.finBasis ℚ U
  let g : Fin (m + 1) → ℂ :=
    Fin.cases ((Real.log Real.pi : ℝ) : ℂ) (fun k => (((b k : U) : piTowerRealTowerSpan) : ℝ))
  let G : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g)
  have hlogG : ((Real.log Real.pi : ℝ) : ℂ) ∈ G :=
    IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hU_mem : ∀ u : U, ((((u : piTowerRealTowerSpan) : ℝ) : ℂ)) ∈ G := by
    intro u
    have hu_span : u ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction hu_span using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨k, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨k.succ, rfl⟩
    | zero => simp [G.zero_mem]
    | add x y _ _ hx hy =>
      change ((((x : piTowerRealTowerSpan) : ℝ) + ((y : piTowerRealTowerSpan) : ℝ) : ℝ) : ℂ) ∈ G
      rw [Complex.ofReal_add]
      exact G.add_mem hx hy
    | smul q x _ hx =>
      change ((q • ((x : piTowerRealTowerSpan) : ℝ) : ℝ) : ℂ) ∈ G
      rw [Rat.smul_def, Complex.ofReal_mul, Complex.ofReal_ratCast]
      exact G.mul_mem (SubfieldClass.ratCast_mem G q) hx
  have hW_mem : ∀ w : piTowerRealTowerSpan, ((w : ℝ) : ℂ) ∈ G := by
    intro w
    have hw_top : w ∈ (ℚ ∙ u₀) ⊔ U := by rw [hU.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hw_top
    rcases hw_top with ⟨x, hx0, y, hyU, rfl⟩
    rw [Submodule.mem_span_singleton] at hx0
    rcases hx0 with ⟨q, rfl⟩
    have hqG : (((q • u₀ : piTowerRealTowerSpan) : ℝ) : ℂ) ∈ G := by
      change ((q • (1 : ℝ) : ℝ) : ℂ) ∈ G
      simp [Rat.smul_def, SubfieldClass.ratCast_mem G q]
    change ((((q • u₀ : piTowerRealTowerSpan) : ℝ) + (y : ℝ) : ℝ) : ℂ) ∈ G
    rw [Complex.ofReal_add]
    exact G.add_mem hqG (hU_mem ⟨y, hyU⟩)
  have hpiG : (Real.pi : ℂ) ∈ G :=
    hW_mem ⟨Real.pi, Submodule.subset_span ⟨1, rfl⟩⟩
  have hw2G : ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) ∈ G :=
    hW_mem ⟨PiTower.tetration Real.pi 2, Submodule.subset_span ⟨2, rfl⟩⟩
  have hw3G : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) ∈ G :=
    hW_mem ⟨PiTower.tetration Real.pi 3, Submodule.subset_span ⟨3, rfl⟩⟩
  have hw3Alg : IsAlgebraic ↥G ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) :=
    isAlgebraic_algebraMap (R := ↥G) (A := ℂ) ⟨_, hw3G⟩
  have hw4Alg : IsAlgebraic ↥G ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) :=
    (PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg4).tower_top ↥G
  have hbound := trdeg_piTowerSubspace4_le_of_tower_algebraic g hlogG hpiG hw2G hw3Alg hw4Alg
  have hcard : ((m + 1 : ℕ) : Cardinal) = (Module.finrank ℚ piTowerRealTowerSpan : Cardinal) := by
    rw [← hfin_U, add_comm]
  exact hbound.trans_eq hcard

/-- Direct L12 §5 theorem (1): the single-subspace predimension Schanuel inequality
`PiTowerSubspaceSchanuel4` (with NO linear-independence assumption) implies
`Transcendental ℚ (PiTower.tetration Real.pi 4)`. -/
theorem subspace_schanuel4_implies_transcendental_tet4
    (hsub : PiTowerSubspaceSchanuel4) :
    Transcendental ℚ (PiTower.tetration Real.pi 4) := by
  intro halg4
  have hup := trdeg_piTowerSubspace4_le_of_isAlgebraic_tet4 halg4
  have hle : (Module.finrank ℚ piTowerSubspace4 : Cardinal) ≤
      (Module.finrank ℚ piTowerRealTowerSpan : Cardinal) := hsub.trans hup
  rw [finrank_piTowerSubspace4_eq_succ] at hle
  have hnat : Module.finrank ℚ piTowerRealTowerSpan + 1 ≤
      Module.finrank ℚ piTowerRealTowerSpan := by exact_mod_cast hle
  omega

/-- Direct L12 §5 corollary: `PiTowerSubspaceSchanuel4` excludes `tetration Real.pi 4` from `ℚ`. -/
theorem subspace_schanuel4_implies_not_rat_tet4
    (hsub : PiTowerSubspaceSchanuel4) :
    ¬ ∃ q : ℚ, PiTower.tetration Real.pi 4 = (q : ℝ) := by
  rintro ⟨q, hq⟩
  apply subspace_schanuel4_implies_transcendental_tet4 hsub
  rw [hq]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)

/-- **Primary L12 §5 Target Theorem:** the single-subspace predimension Schanuel inequality
`PiTowerSubspaceSchanuel4` (with NO `LinearIndependent ℚ ![1, π, ²π, ³π]` premise) implies
`¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = N`. -/
theorem subspace_schanuel4_implies_not_int_tet4
    (hsub : PiTowerSubspaceSchanuel4) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  exact subspace_schanuel4_implies_not_rat_tet4 hsub ⟨(N : ℚ), by simpa using hN⟩

/-! ## Section 5: Exact Logical Relationship to Round 2 (`MinimalHypotheses.lean`) & Lock 1 -/

/-- The Round 2 minimal hypothesis (`LinearIndependent ℚ ![1, π, ²π, ³π]` together with
`SchanuelAtPiTower 4`) implies `PiTowerSubspaceSchanuel4`. -/
theorem round2_hypotheses_imply_subspace_schanuel4
    (hlin : LinearIndependent ℚ
      ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3])
    (hS4 : PiTower.SchanuelAtPiTower 4) :
    PiTowerSubspaceSchanuel4 := by
  have hexp : LinearIndependent ℚ (PiTower.piTowerExponents 4) :=
    PiTower.linearIndependent_piTowerExponents_four_of_linIndep_tet3 hlin
  have htr := hS4 hexp
  unfold PiTowerSubspaceSchanuel4 SchanuelSubspaceAt
  rw [trdeg_piTowerSubspace4_eq_tuple]
  have hspan : piTowerSubspace4 = Submodule.span ℚ (Set.range (PiTower.piTowerExponents 4)) := by
    rw [piTowerSubspace4, piTowerFiveTuple_eq_piTowerExponents]
  have hrank : Module.finrank ℚ piTowerSubspace4 = 5 := by
    rw [hspan, finrank_span_eq_card hexp, Fintype.card_fin]
  rwa [hrank]

/-- `PiTowerSubspaceSchanuel4` implies the pointwise 5-tuple implication `SchanuelAtPiTower 4`. -/
theorem subspace_schanuel4_implies_schanuelAtPiTower_four
    (hsub : PiTowerSubspaceSchanuel4) :
    PiTower.SchanuelAtPiTower 4 := by
  intro hexp
  have hspan : piTowerSubspace4 = Submodule.span ℚ (Set.range (PiTower.piTowerExponents 4)) := by
    rw [piTowerSubspace4, piTowerFiveTuple_eq_piTowerExponents]
  have hrank : Module.finrank ℚ piTowerSubspace4 = 5 := by
    rw [hspan, finrank_span_eq_card hexp, Fintype.card_fin]
  have h := hsub
  unfold PiTowerSubspaceSchanuel4 SchanuelSubspaceAt at h
  rwa [hrank, trdeg_piTowerSubspace4_eq_tuple] at h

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
    push_cast
    field_simp [hneR]
    linarith
  have hg0 : g 0 = 0 := by
    have hR : (g 0 : ℝ) = 0 := by simpa [hg1] using hsum
    exact_mod_cast hR
  intro i
  fin_cases i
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
      push_cast
      field_simp [hneR]
      linarith
    rw [hc_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hsum2 : ∑ i : Fin 2, (fun j : Fin 2 => g ⟨j.1, by omega⟩) i • (![a, b] i) = 0 := by
    rw [Fin.sum_univ_two]
    simpa [hg2] using hsum
  have hg01 := Fintype.linearIndependent_iff.mp h2 _ hsum2
  intro i
  fin_cases i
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
      push_cast
      field_simp [hneR]
      linarith
    rw [hd_eq]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hsum3 : ∑ i : Fin 3, (fun j : Fin 3 => g ⟨j.1, by omega⟩) i • (![a, b, c] i) = 0 := by
    rw [Fin.sum_univ_three]
    simpa [hg3, add_assoc] using hsum
  have hg012 := Fintype.linearIndependent_iff.mp h3 _ hsum3
  intro i
  fin_cases i
  · exact hg012 0
  · exact hg012 1
  · exact hg012 2
  · exact hg3

/-- Homomorphism algebraicity along the `log π`-scaled real tower: if `x ∈ span_ℚ S` in `ℝ` and
`exp(s * log π) ∈ G` for all `s ∈ S`, then `exp(x * log π)` is algebraic over `G`. -/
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

private theorem refutation_branch_1a
    (hsub : PiTowerSubspaceSchanuel4)
    (hw2 : PiTower.tetration Real.pi 2 ∈ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi]))
    (hw3 : PiTower.tetration Real.pi 3 ∈ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi])) :
    False := by
  have hW_eq : piTowerRealTowerSpan = Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi]) := by
    apply le_antisymm
    · rw [piTowerRealTowerSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact hw2
      · exact hw3
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hrankW : Module.finrank ℚ piTowerRealTowerSpan = 2 := by
    rw [hW_eq, finrank_span_eq_card linIndep_one_pi, Fintype.card_fin]
  let g : Fin 2 → ℂ := ![(Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ)]
  let G : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g)
  have hpiG : (Real.pi : ℂ) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hlogG : ((Real.log Real.pi : ℝ) : ℂ) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have h1piG : ∀ s ∈ Set.range ![(1 : ℝ), Real.pi], ((s : ℝ) : ℂ) ∈ G := by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> dsimp
    · simp [G.one_mem]
    · exact hpiG
  have hw2G : ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) ∈ G := ofReal_mem_of_mem_span h1piG hw2
  have hw3G : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) ∈ G := ofReal_mem_of_mem_span h1piG hw3
  have hw4Alg : IsAlgebraic ↥G ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) := by
    rw [← hexp_tet3_log_pi]
    refine isAlgebraic_exp_mul_log_of_mem_span G hw3 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> dsimp
    · rw [hexp_one_log_pi]; exact hpiG
    · rw [hexp_pi_log_pi]; exact hw2G
  have hup := trdeg_piTowerSubspace4_le_of_tower_algebraic g hlogG hpiG hw2G
    (isAlgebraic_algebraMap (R := ↥G) (A := ℂ) ⟨_, hw3G⟩) hw4Alg
  have hle : (Module.finrank ℚ piTowerSubspace4 : Cardinal) ≤ (2 : ℕ) := hsub.trans hup
  rw [finrank_piTowerSubspace4_eq_succ, hrankW] at hle
  have hnat : (3 : ℕ) ≤ 2 := by exact_mod_cast hle
  omega

private theorem refutation_branch_1b
    (hsub : PiTowerSubspaceSchanuel4)
    (hw2 : PiTower.tetration Real.pi 2 ∈ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi]))
    (hw3 : PiTower.tetration Real.pi 3 ∉ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi])) :
    False := by
  have hli3 : LinearIndependent ℚ ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 3] :=
    linIndep_three_of_not_mem linIndep_one_pi hw3
  have hsub12 : Set.range ![(1 : ℝ), Real.pi] ⊆
      Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 3] := by
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> dsimp
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hW_eq : piTowerRealTowerSpan =
      Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 3]) := by
    apply le_antisymm
    · rw [piTowerRealTowerSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.span_mono hsub12 hw2
      · exact Submodule.subset_span ⟨2, rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
  have hrankW : Module.finrank ℚ piTowerRealTowerSpan = 3 := by
    rw [hW_eq, finrank_span_eq_card hli3, Fintype.card_fin]
  let g : Fin 3 → ℂ :=
    ![(Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ), ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)]
  let G : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g)
  have hpiG : (Real.pi : ℂ) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hlogG : ((Real.log Real.pi : ℝ) : ℂ) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hw4G : ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) ∈ G :=
    IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
  have h1piG : ∀ s ∈ Set.range ![(1 : ℝ), Real.pi], ((s : ℝ) : ℂ) ∈ G := by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> dsimp
    · simp [G.one_mem]
    · exact hpiG
  have hw2G : ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) ∈ G := ofReal_mem_of_mem_span h1piG hw2
  have hw3Alg : IsAlgebraic ↥G ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) := by
    rw [← hexp_tet2_log_pi]
    refine isAlgebraic_exp_mul_log_of_mem_span G hw2 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> dsimp
    · rw [hexp_one_log_pi]; exact hpiG
    · rw [hexp_pi_log_pi]; exact hw2G
  have hup := trdeg_piTowerSubspace4_le_of_tower_algebraic g hlogG hpiG hw2G hw3Alg
    (isAlgebraic_algebraMap (R := ↥G) (A := ℂ) ⟨_, hw4G⟩)
  have hle : (Module.finrank ℚ piTowerSubspace4 : Cardinal) ≤ (3 : ℕ) := hsub.trans hup
  rw [finrank_piTowerSubspace4_eq_succ, hrankW] at hle
  have hnat : (4 : ℕ) ≤ 3 := by exact_mod_cast hle
  omega

private theorem refutation_branch_2
    (hsub : PiTowerSubspaceSchanuel4)
    (hw2 : PiTower.tetration Real.pi 2 ∉ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi]))
    (hnot4 : ¬ LinearIndependent ℚ
      ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3]) :
    False := by
  have hli3 : LinearIndependent ℚ ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2] :=
    linIndep_three_of_not_mem linIndep_one_pi hw2
  have hw3 : PiTower.tetration Real.pi 3 ∈
      Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2]) :=
    mem_span_three_of_not_linIndep_four hli3 hnot4
  have hW_eq : piTowerRealTowerSpan =
      Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2]) := by
    apply le_antisymm
    · rw [piTowerRealTowerSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact hw3
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hrankW : Module.finrank ℚ piTowerRealTowerSpan = 3 := by
    rw [hW_eq, finrank_span_eq_card hli3, Fintype.card_fin]
  let g : Fin 3 → ℂ :=
    ![(Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ), ((PiTower.tetration Real.pi 2 : ℝ) : ℂ)]
  let G : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g)
  have hpiG : (Real.pi : ℂ) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hlogG : ((Real.log Real.pi : ℝ) : ℂ) ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hw2G : ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) ∈ G :=
    IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
  have h1piw2G : ∀ s ∈ Set.range ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2],
      ((s : ℝ) : ℂ) ∈ G := by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> dsimp
    · simp [G.one_mem]
    · exact hpiG
    · exact hw2G
  have hw3G : ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) ∈ G := ofReal_mem_of_mem_span h1piw2G hw3
  have hw4Alg : IsAlgebraic ↥G ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) := by
    rw [← hexp_tet3_log_pi]
    refine isAlgebraic_exp_mul_log_of_mem_span G hw3 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change Complex.exp (1 * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
      rw [hexp_one_log_pi]; exact hpiG
    · change Complex.exp ((Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
      rw [hexp_pi_log_pi]; exact hw2G
    · change Complex.exp (((PiTower.tetration Real.pi 2 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) ∈ G
      rw [hexp_tet2_log_pi]; exact hw3G
  have hup := trdeg_piTowerSubspace4_le_of_tower_algebraic g hlogG hpiG hw2G
    (isAlgebraic_algebraMap (R := ↥G) (A := ℂ) ⟨_, hw3G⟩) hw4Alg
  have hle : (Module.finrank ℚ piTowerSubspace4 : Cardinal) ≤ (3 : ℕ) := hsub.trans hup
  rw [finrank_piTowerSubspace4_eq_succ, hrankW] at hle
  have hnat : (4 : ℕ) ≤ 3 := by exact_mod_cast hle
  omega

/-- **Converse Dependence-Collapse Theorem:** `PiTowerSubspaceSchanuel4` actually *forces*
`LinearIndependent ℚ ![1, π, ²π, ³π]`! Any hypothetical `ℚ`-linear relation among `(1, π, ²π, ³π)`
makes `³π = exp(²π log π)` or `⁴π = exp(³π log π)` algebraic over the earlier tower levels,
forcing `trdeg ℚ ℚ(V ∪ exp(V)) ≤ finrank ℚ W_ℝ < finrank ℚ W_ℝ + 1 = finrank ℚ V`. -/
theorem subspace_schanuel4_implies_linIndep_one_pi_tet2_tet3
    (hsub : PiTowerSubspaceSchanuel4) :
    LinearIndependent ℚ
      ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3] := by
  by_contra hnot4
  by_cases hw2 : PiTower.tetration Real.pi 2 ∈ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi])
  · by_cases hw3 : PiTower.tetration Real.pi 3 ∈ Submodule.span ℚ (Set.range ![(1 : ℝ), Real.pi])
    · exact refutation_branch_1a hsub hw2 hw3
    · exact refutation_branch_1b hsub hw2 hw3
  · exact refutation_branch_2 hsub hw2 hnot4

/-- **Complete Logical Equivalence with Round 2 (`MinimalHypotheses.lean`):**
`PiTowerSubspaceSchanuel4` is provably equivalent (`↔`) to the Round 2 minimal hypothesis
`LinearIndependent ℚ ![1, π, ²π, ³π] ∧ SchanuelAtPiTower 4`. -/
theorem piTowerSubspaceSchanuel4_iff_round2 :
    PiTowerSubspaceSchanuel4 ↔
      LinearIndependent ℚ
          ![(1 : ℝ), Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3] ∧
        PiTower.SchanuelAtPiTower 4 :=
  ⟨fun h => ⟨subspace_schanuel4_implies_linIndep_one_pi_tet2_tet3 h,
      subspace_schanuel4_implies_schanuelAtPiTower_four h⟩,
    fun ⟨hlin, hS4⟩ => round2_hypotheses_imply_subspace_schanuel4 hlin hS4⟩

/-- Corollary: `PiTowerSubspaceSchanuel4` alone implies full algebraic independence of the 5-element
family `(log π, π, ²π, ³π, ⁴π)` over `ℚ`. -/
theorem subspace_schanuel4_implies_algIndep_piTowerFamily_four
    (hsub : PiTowerSubspaceSchanuel4) :
    AlgebraicIndependent ℚ (PiTower.piTowerFamily 4) :=
  PiTower.linIndep_tet3_and_step5_implies_algIndep_piTowerFamily_four
    (subspace_schanuel4_implies_linIndep_one_pi_tet2_tet3 hsub)
    (subspace_schanuel4_implies_schanuelAtPiTower_four hsub)

/-- **Bearing / Lock-1 Barrier Separation (`CLAUDE.md` §6.3):** in the `T4.2` height-4 barrier
countermodel (`⁴π_K = N` for any `N ≥ 2`), the analogous 5-generator subspace `D₀` fails the
single-subspace predimension inequality (it satisfies defect 1 with `finrank ℚ D₀ = 5` and
`trdeg + 1 = 5`, so `¬ (finrank ℚ D₀ ≤ trdeg)`). -/
theorem lock1_barrier_violates_subspace_predim (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (D₀ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      D₀ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      SatisfiesSchanuelDefectSubspace K E 1 ∧
      ¬ ((Module.finrank ℚ D₀ : Cardinal) ≤
          Algebra.trdeg ↥(algebraicClosure ℚ K)
            (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
              (expGraphSet (D := ⊤) (fun x => E x.1) D₀ le_top))) := by
  obtain ⟨K, _, _, _, _, E, i_K, π_K, ℓ, w₂, w₃, D₀, h0, hadd, _, hi, hπ, hE0, hE1, hE2, hE3,
    hE4, _, hspan, hrank, _, hS1, _, _, hexact, _, _, _, _, _, _, _, _, _⟩ :=
    t4_2_barrier_schanuel_defect_one N hN
  refine ⟨K, inferInstance, inferInstance, inferInstance, E, i_K, π_K, ℓ, w₂, w₃, D₀,
    h0, hadd, hi, hπ, hE0, hE1, hE2, hE3, hE4, hspan, hS1, ?_⟩
  intro hle
  rw [hrank] at hle
  have h54 : ((5 : ℕ) : Cardinal) + 1 ≤ 5 := (add_le_add_left hle 1).trans_eq hexact
  have hnat : (6 : ℕ) ≤ 5 := by exact_mod_cast h54
  omega

end PiTower.Staging.W1A1SubspaceSchanuel
