import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.HeightUniformBarrierAndNivenExp
import PiTower.Verified.RationalTowerBarrier
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.CoupledComplexTowerRank4

/-!
# Round 8 Wave 7 (`w7_b6_zilber_kirby_predim_closure`): Zilber–Kirby Exponential Predimension Theory, Submodularity, Strong Hulls, Steinitz Exchange, & Round 8 Target Dichotomy

Track B micro-worker W7-B6.

Formalizes unconditionally in Lean 4 (zero `sorry`, standard axioms only):

1. **Part 1 — Abstract Exponential Predimension `δ(V)` & Submodularity Inequality (`Sections 1–2`):**
   - For any characteristic-0 field `K` with an exponential homomorphism `E : K → Kˣ`
     (`E 0 = 1`, `E (a + b) = E a * E b`, plus `expHomToUnit` for `(Additive K) →* Kˣ`), defines:
     * `expFieldGen E V : IntermediateField ℚ K := IntermediateField.adjoin ℚ ((V : Set K) ∪ E '' V)`.
     * Basis / spanning-set invariance (`expFieldGen_span_trdeg_eq`, `expFieldGen_basis_trdeg_eq`)
       and finiteness of transcendence degree (`trdeg_expFieldGen_le_two_mul_finrank`,
       `trdeg_expFieldGen_lt_aleph0`) for finite-dimensional `ℚ`-subspaces `V`.
     * Integer-valued Zilber predimension `predim E V : ℤ := trdegNat E V - finrank ℚ V`.
   - Proves the **Zilber–Hrushovski Submodularity Inequality (`predim_submodular`)**:
     `predim E (U ⊔ V) + predim E (U ⊓ V) ≤ predim E U + predim E V`
     for all finite-dimensional `ℚ`-subspaces `U, V : Submodule ℚ K`, via exact
     `expFieldGen E (U ⊔ V) = expFieldGen E U ⊔ expFieldGen E V`, modular equality
     `finrank (U ⊔ V) + finrank (U ⊓ V) = finrank U + finrank V`, and the general field-theoretic
     transcendence-degree submodularity inequality `trdeg_sup_add_le_of_le`.
   - Defines Zilber strong substructures `StrongSub E U V` and global `IsStrong E U`, proving:
     * Reflexivity, transitivity (`strongSub_trans` via submodularity), and closure under finite
       intersections (`strongSub_inf`, `strongSub_finset_inf`, `isStrong_inf`, `isStrong_finset_inf`).
     * Existence and uniqueness of the **minimal strong hull** both inside any finite-dimensional
       ambient `V` (`exists_minimal_strong_hull_in`, unconditional) and globally in `K` under any
       uniform lower bound on `predim` (`exists_minimal_strong_hull`, e.g., Schanuel `c = 0` or
       defect-1 `c = -1`).
     * Predimension dimension `predimDim E hbd U` (`d_δ(U)`), predimension closure
       `predimCl E hbd U` (`cl_δ(U)`, packaged as `predimClSubmodule`), idempotence, and
       **Steinitz Exchange (`predim_exchange`)**.

2. **Part 2 — Exact Application to All Four Round 8 Targets (`V_tet4`, `V_pipi`, `V_t2`, `V_twosqrt2`)
   (`Section 3`):**
   - Proves `isStrong_bot_iff_all_predim_nonneg`, `isStrong_bot_iff_satisfiesSchanuelDefectZero`,
     and `isStrong_bot_complex_iff_schanuel` (`predim E ⊥ = 0`).
   - Proves that all four Round 8 falsification subspaces (`V_tet4`, `V_pipi`, `V_t2`,
     `V_twosqrt2`) satisfy `predim complexExpUnit V_target ≤ -1` when their target value is
     algebraic (in particular rational/integer), with **zero** linear-independence assumption for
     `V_pipi`, `V_t2`, and `V_twosqrt2`, and hence `IsStrong complexExpUnit ⊥` refutes all four.
   - Proves the general **Lock-1 Collapse Engine** (`lock1_collapse_in_target` and
     `lock1_global_collapse_of_avoiding`): in ANY Lock-1 defect-1 model (`predim E V_target = -1`
     with `0 ≤ predim E W` for all proper `W < V_target`, or avoiding `V_target`), `⊥` fails to be
     strong (`¬ StrongSub E ⊥ V_target`), `V_target` itself is the unique minimal strong hull of
     `⊥`, `d_δ(⊥) = -1`, and `V_target ⊆ cl_δ(⊥)`. Instantiates this concretely for **all four**
     Round 8 targets (`^4 π_K = N`, `π_K ^ π_K = N`, `^4_λ r = N`, and `2^(2^√2) = 6`).

3. **Part 3 — O3 Controls (`Section 4`):**
   - Exhibits concrete subspaces with **equality** (`o3_submodular_eq_algIndep`,
     `o3_submodular_eq_complex_bot`) and concrete subspaces with **strict inequality**
     (`o3_submodular_strict_overlapping_image` with overlapping transcendental image, and
     `o3_submodular_strict_lock1_t42` inside the `T4.2` Lock-1 model).
-/

namespace PiTower.Staging.W7B6ZilberKirbyPredim

open scoped Cardinal
open PiTower
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierSchanuelDefectAndEulerGs

/-! ## Section 1: Abstract Exponential Predimension `δ(V)`, Basis Invariance, & Submodularity -/

section Predimension

variable {K : Type} [Field K] [CharZero K]

/-- Coerce a homomorphism `(Multiplicative K) →* Kˣ` (from `(K, +)` to `Kˣ`) to `K → Kˣ`. -/
def expHomToUnit (E : Multiplicative K →* Kˣ) : K → Kˣ :=
  fun x => E (Multiplicative.ofAdd x)

omit [CharZero K] in
theorem expHomToUnit_zero (E : Multiplicative K →* Kˣ) : expHomToUnit E 0 = 1 := by
  change E (Multiplicative.ofAdd (0 : K)) = 1
  rw [ofAdd_zero, map_one]

omit [CharZero K] in
theorem expHomToUnit_add (E : Multiplicative K →* Kˣ) (a b : K) :
    expHomToUnit E (a + b) = expHomToUnit E a * expHomToUnit E b := by
  change E (Multiplicative.ofAdd (a + b)) = E (Multiplicative.ofAdd a) * E (Multiplicative.ofAdd b)
  rw [ofAdd_add, map_mul]

/-- The graph subset `V ∪ E(V)` of `K` for a `ℚ`-subspace `V : Submodule ℚ K`. -/
def expGraph (E : K → Kˣ) (V : Submodule ℚ K) : Set K :=
  (V : Set K) ∪ (fun x => ((E x : Kˣ) : K)) '' (V : Set K)

/-- The `ℚ`-intermediate field `ℚ(V, E(V))` generated by `V` and its exponential image `E(V)`. -/
noncomputable def expFieldGen (E : K → Kˣ) (V : Submodule ℚ K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (expGraph E V)

theorem expGraph_eq_expGraphSet (E : K → Kˣ) (V : Submodule ℚ K) :
    expGraph E V = PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top := by
  ext z
  simp only [expGraph, PiTower.FrozenRound4.expGraphSet, Set.mem_union, Set.mem_image,
    Set.mem_range, SetLike.mem_coe, Subtype.exists]
  constructor
  · rintro (hz | ⟨x, hx, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (hz | ⟨x, hx, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨x, hx, rfl⟩

theorem expGraph_mono (E : K → Kˣ) {U V : Submodule ℚ K} (h : U ≤ V) :
    expGraph E U ⊆ expGraph E V := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact Or.inl (h hz)
  · exact Or.inr ⟨x, h hx, rfl⟩

theorem expFieldGen_mono (E : K → Kˣ) {U V : Submodule ℚ K} (h : U ≤ V) :
    expFieldGen E U ≤ expFieldGen E V :=
  IntermediateField.adjoin.mono ℚ _ _ (expGraph_mono E h)

/-- **Span / Basis Invariance of `trdeg ℚ (expFieldGen E V)`:**
For any exponential homomorphism `E` (`E 0 = 1`, `E (a + b) = E a * E b`) and any finite
spanning family `lam : Fin n → K`, the transcendence degree of `expFieldGen E (span ℚ (range lam))`
equals the transcendence degree of `ℚ(lam, E(lam))`. -/
theorem expFieldGen_span_trdeg_eq (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) {n : ℕ} (lam : Fin n → K) :
    Algebra.trdeg ℚ ↥(expFieldGen E (Submodule.span ℚ (Set.range lam))) =
      Algebra.trdeg ℚ
        ↥(IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)))) := by
  have h1 := trdeg_expGraphSet_span_eq E h0 hadd lam
  rw [← expGraph_eq_expGraphSet] at h1
  have hL : Algebra.trdeg ↥(algebraicClosure ℚ K)
      ↥(IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        (expGraph E (Submodule.span ℚ (Set.range lam)))) =
      Algebra.trdeg ℚ ↥(expFieldGen E (Submodule.span ℚ (Set.range lam))) :=
    trdeg_adjoin_algCl_eq _
  have hR : Algebra.trdeg ↥(algebraicClosure ℚ K)
      ↥(IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)))) =
      Algebra.trdeg ℚ
        ↥(IntermediateField.adjoin ℚ
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)))) :=
    trdeg_adjoin_algCl_eq _
  exact hL.symm.trans (h1.trans hR)

/-- **Basis Invariance:** For any finite-dimensional `ℚ`-subspace `V` and any `ℚ`-basis `b` of `V`,
`trdeg ℚ (expFieldGen E V) = trdeg ℚ (ℚ(b, E(b)))`. -/
theorem expFieldGen_basis_trdeg_eq (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) {V : Submodule ℚ K} {n : ℕ}
    (b : Module.Basis (Fin n) ℚ V) :
    Algebra.trdeg ℚ ↥(expFieldGen E V) =
      Algebra.trdeg ℚ
        ↥(IntermediateField.adjoin ℚ
          (Set.range (fun i : Fin n => (b i : K)) ∪
            Set.range (fun i : Fin n => ((E (b i : K) : Kˣ) : K)))) := by
  have hspan : Submodule.span ℚ (Set.range (fun i : Fin n => (b i : K))) = V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b i).2
    · intro x hx
      have hsum : (⟨x, hx⟩ : V) = ∑ i : Fin n, b.repr ⟨x, hx⟩ i • b i := (b.sum_repr _).symm
      have hx_eq : x = ∑ i : Fin n, b.repr ⟨x, hx⟩ i • (b i : K) := by
        have h1 := congrArg (fun v : V => (v : K)) hsum
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  conv_lhs => rw [← hspan]
  exact expFieldGen_span_trdeg_eq E h0 hadd (fun i : Fin n => (b i : K))

/-- For a homomorphism `E` and any finite-dimensional `V`, `trdeg ℚ (expFieldGen E V) ≤ 2 * dim_ℚ V`. -/
theorem trdeg_expFieldGen_le_two_mul_finrank (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (V : Submodule ℚ K) [FiniteDimensional ℚ V] :
    Algebra.trdeg ℚ ↥(expFieldGen E V) ≤ ((2 * Module.finrank ℚ V : ℕ) : Cardinal) := by
  let b := Module.finBasis ℚ V
  rw [expFieldGen_basis_trdeg_eq E h0 hadd b]
  have hcard1 : #(Set.range (fun i : Fin (Module.finrank ℚ V) => (b i : K))) ≤
      (Module.finrank ℚ V : Cardinal) :=
    (Cardinal.mk_range_le).trans (by simp)
  have hcard2 : #(Set.range (fun i : Fin (Module.finrank ℚ V) => ((E (b i : K) : Kˣ) : K))) ≤
      (Module.finrank ℚ V : Cardinal) :=
    (Cardinal.mk_range_le).trans (by simp)
  refine (trdeg_adjoin_le_card _).trans ((Cardinal.mk_union_le _ _).trans ?_)
  have h2 : ((2 * Module.finrank ℚ V : ℕ) : Cardinal) =
      (Module.finrank ℚ V : Cardinal) + (Module.finrank ℚ V : Cardinal) := by
    push_cast; ring
  rw [h2]
  exact add_le_add hcard1 hcard2

/-- Consequently, `trdeg ℚ (expFieldGen E V)` is strictly less than `ℵ₀` whenever `V` is
finite-dimensional and `E` is a homomorphism. -/
theorem trdeg_expFieldGen_lt_aleph0 (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (V : Submodule ℚ K) [FiniteDimensional ℚ V] :
    Algebra.trdeg ℚ ↥(expFieldGen E V) < ℵ₀ :=
  (trdeg_expFieldGen_le_two_mul_finrank E h0 hadd V).trans_lt Cardinal.natCast_lt_aleph0

/-- Natural-number transcendence degree `trdeg_ℚ ℚ(V, E(V))` (valid whenever finite). -/
noncomputable def trdegNat (E : K → Kˣ) (V : Submodule ℚ K) : ℕ :=
  Cardinal.toNat (Algebra.trdeg ℚ ↥(expFieldGen E V))

theorem trdegNat_cast_eq (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (V : Submodule ℚ K) [FiniteDimensional ℚ V] :
    ((trdegNat E V : ℕ) : Cardinal) = Algebra.trdeg ℚ ↥(expFieldGen E V) :=
  Cardinal.cast_toNat_of_lt_aleph0 (trdeg_expFieldGen_lt_aleph0 E h0 hadd V)

theorem trdegNat_mono (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) {U V : Submodule ℚ K}
    [FiniteDimensional ℚ U] [FiniteDimensional ℚ V] (h : U ≤ V) :
    trdegNat E U ≤ trdegNat E V := by
  have hcard : ((trdegNat E U : ℕ) : Cardinal) ≤ ((trdegNat E V : ℕ) : Cardinal) := by
    rw [trdegNat_cast_eq E h0 hadd U, trdegNat_cast_eq E h0 hadd V]
    exact trdeg_le_of_injective (IntermediateField.inclusion (expFieldGen_mono E h))
      (IntermediateField.inclusion_injective _)
  exact_mod_cast hcard

/-- **Zilber–Kirby Exponential Predimension `δ(V)`:**
`δ(V) = trdeg_ℚ ℚ(V, E(V)) - finrank_ℚ(V)` as an integer `ℤ`. -/
noncomputable def predim (E : K → Kˣ) (V : Submodule ℚ K) : ℤ :=
  (trdegNat E V : ℤ) - (Module.finrank ℚ V : ℤ)

theorem zero_le_predim_iff (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (V : Submodule ℚ K) [FiniteDimensional ℚ V] :
    0 ≤ predim E V ↔ (Module.finrank ℚ V : Cardinal) ≤ Algebra.trdeg ℚ ↥(expFieldGen E V) := by
  rw [← trdegNat_cast_eq E h0 hadd V]
  unfold predim
  constructor
  · intro h
    have hnat : Module.finrank ℚ V ≤ trdegNat E V := by omega
    exact_mod_cast hnat
  · intro h
    have hnat : Module.finrank ℚ V ≤ trdegNat E V := by exact_mod_cast h
    omega

theorem predim_le_neg_one_iff (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (V : Submodule ℚ K) [FiniteDimensional ℚ V] :
    predim E V ≤ -1 ↔ Algebra.trdeg ℚ ↥(expFieldGen E V) < (Module.finrank ℚ V : Cardinal) := by
  rw [← trdegNat_cast_eq E h0 hadd V]
  unfold predim
  constructor
  · intro h
    have hnat : trdegNat E V < Module.finrank ℚ V := by omega
    exact_mod_cast hnat
  · intro h
    have hnat : trdegNat E V < Module.finrank ℚ V := by exact_mod_cast h
    omega

theorem predim_eq_neg_one_iff (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (V : Submodule ℚ K) [FiniteDimensional ℚ V] :
    predim E V = -1 ↔
      Algebra.trdeg ℚ ↥(expFieldGen E V) + 1 = (Module.finrank ℚ V : Cardinal) := by
  rw [← trdegNat_cast_eq E h0 hadd V]
  unfold predim
  constructor
  · intro h
    have hnat : trdegNat E V + 1 = Module.finrank ℚ V := by omega
    exact_mod_cast hnat
  · intro h
    have hnat : trdegNat E V + 1 = Module.finrank ℚ V := by exact_mod_cast h
    omega

/-- `predim E ⊥ = 0` unconditionally whenever `E 0 = 1`. -/
theorem predim_bot (E : K → Kˣ) (h0 : E 0 = 1) : predim E ⊥ = 0 := by
  have htr : Algebra.trdeg ℚ ↥(expFieldGen E ⊥) = 0 := by
    have hle : Algebra.trdeg ℚ ↥(expFieldGen E ⊥) ≤ 0 := by
      refine (trdeg_adjoin_le_of_forall_isAlgebraic (⊥ : IntermediateField ℚ K) ?_).trans ?_
      · rintro z (hz | ⟨x, hx, rfl⟩)
        · have hz0 : z = 0 := hz
          rw [hz0]
          exact isAlgebraic_zero
        · have hx0 : x = 0 := hx
          change IsAlgebraic ↥(⊥ : IntermediateField ℚ K) ((E x : Kˣ) : K)
          rw [hx0, h0, Units.val_one]
          exact isAlgebraic_one
      · rw [trdeg_eq_zero]
    exact le_antisymm hle bot_le
  have hnat : trdegNat E ⊥ = 0 := by
    simp [trdegNat, htr]
  unfold predim
  rw [hnat, finrank_bot]
  norm_num

/-- Exact join identity for `expFieldGen` when `E` is a homomorphism:
`expFieldGen E (U ⊔ V) = expFieldGen E U ⊔ expFieldGen E V`. -/
theorem expFieldGen_sup (E : K → Kˣ) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (U V : Submodule ℚ K) :
    expFieldGen E (U ⊔ V) = expFieldGen E U ⊔ expFieldGen E V := by
  apply le_antisymm
  · rw [expFieldGen, IntermediateField.adjoin_le_iff]
    rintro z (hz | ⟨x, hx, rfl⟩)
    · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
      have huM : u ∈ expFieldGen E U ⊔ expFieldGen E V :=
        (le_sup_left : expFieldGen E U ≤ expFieldGen E U ⊔ expFieldGen E V)
          (IntermediateField.subset_adjoin ℚ _ (Or.inl hu))
      have hvM : v ∈ expFieldGen E U ⊔ expFieldGen E V :=
        (le_sup_right : expFieldGen E V ≤ expFieldGen E U ⊔ expFieldGen E V)
          (IntermediateField.subset_adjoin ℚ _ (Or.inl hv))
      exact add_mem huM hvM
    · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      change ((E (u + v) : Kˣ) : K) ∈ expFieldGen E U ⊔ expFieldGen E V
      rw [hadd, Units.val_mul]
      have hEu : ((E u : Kˣ) : K) ∈ expFieldGen E U ⊔ expFieldGen E V :=
        (le_sup_left : expFieldGen E U ≤ expFieldGen E U ⊔ expFieldGen E V)
          (IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨u, hu, rfl⟩))
      have hEv : ((E v : Kˣ) : K) ∈ expFieldGen E U ⊔ expFieldGen E V :=
        (le_sup_right : expFieldGen E V ≤ expFieldGen E U ⊔ expFieldGen E V)
          (IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨v, hv, rfl⟩))
      exact mul_mem hEu hEv
  · exact sup_le (expFieldGen_mono E le_sup_left) (expFieldGen_mono E le_sup_right)

/-- **Field-Theoretic Transcendence-Degree Submodularity:**
For any intermediate fields `F₁, F₂, L : IntermediateField ℚ K` with `L ≤ F₁` and `L ≤ F₂`,
`trdeg_ℚ (F₁ ⊔ F₂) + trdeg_ℚ L ≤ trdeg_ℚ F₁ + trdeg_ℚ F₂`. -/
theorem trdeg_sup_add_le_of_le (F₁ F₂ L : IntermediateField ℚ K) (hL1 : L ≤ F₁) (hL2 : L ≤ F₂) :
    Algebra.trdeg ℚ ↥(F₁ ⊔ F₂) + Algebra.trdeg ℚ ↥L ≤
      Algebra.trdeg ℚ ↥F₁ + Algebra.trdeg ℚ ↥F₂ := by
  have hL_adjoin : L ≤ IntermediateField.adjoin ℚ (F₂ : Set K) := by
    simpa [IntermediateField.adjoin_self] using hL2
  have hbase := PiTower.ExponentialFieldBarrier.trdeg_add_base_le hL1 (F₂ : Set K) hL_adjoin
  rw [IntermediateField.adjoin_self] at hbase
  let J : IntermediateField ↥F₁ K := IntermediateField.adjoin ↥F₁ (F₂ : Set K)
  have hJ_res : J.restrictScalars ℚ = F₁ ⊔ F₂ := by
    rw [IntermediateField.restrictScalars_adjoin]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (hx1 | hx2)
      · exact (le_sup_left : F₁ ≤ F₁ ⊔ F₂) hx1
      · exact (le_sup_right : F₂ ≤ F₁ ⊔ F₂) hx2
    · refine sup_le ?_ ?_
      · intro x hx
        exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
      · intro x hx
        exact IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
  have hJ_tr : Algebra.trdeg ℚ ↥J = Algebra.trdeg ℚ ↥(F₁ ⊔ F₂) := by
    let e : ↥J ≃ₐ[ℚ] ↥(F₁ ⊔ F₂) :=
      { toFun := fun x => ⟨x.1, by rw [← hJ_res]; exact x.2⟩
        invFun := fun x => ⟨x.1, by change x.1 ∈ J.restrictScalars ℚ; rw [hJ_res]; exact x.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    exact le_antisymm
      (trdeg_le_of_injective e.toAlgHom e.injective)
      (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
  have hadd := trdeg_add_eq (A := ↥J) ℚ ↥F₁
  rw [hJ_tr] at hadd
  calc Algebra.trdeg ℚ ↥(F₁ ⊔ F₂) + Algebra.trdeg ℚ ↥L
      = (Algebra.trdeg ℚ ↥F₁ + Algebra.trdeg ↥F₁ ↥J) + Algebra.trdeg ℚ ↥L := by rw [hadd]
    _ = Algebra.trdeg ℚ ↥F₁ + (Algebra.trdeg ℚ ↥L + Algebra.trdeg ↥F₁ ↥J) := by
        rw [add_assoc, add_comm (Algebra.trdeg ↥F₁ ↥J) (Algebra.trdeg ℚ ↥L)]
    _ ≤ Algebra.trdeg ℚ ↥F₁ + Algebra.trdeg ℚ ↥F₂ := add_le_add_right hbase _

/-- Natural-number submodularity of `trdegNat E` for finite-dimensional subspaces. -/
theorem trdegNat_sup_add_trdegNat_inf_le (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (U V : Submodule ℚ K)
    [FiniteDimensional ℚ U] [FiniteDimensional ℚ V] :
    trdegNat E (U ⊔ V) + trdegNat E (U ⊓ V) ≤ trdegNat E U + trdegNat E V := by
  haveI : FiniteDimensional ℚ ↥(U ⊔ V) := Submodule.finiteDimensional_sup U V
  haveI : FiniteDimensional ℚ ↥(U ⊓ V) := Submodule.finiteDimensional_of_le inf_le_left
  have hcard : ((trdegNat E (U ⊔ V) + trdegNat E (U ⊓ V) : ℕ) : Cardinal) ≤
      ((trdegNat E U + trdegNat E V : ℕ) : Cardinal) := by
    push_cast
    rw [trdegNat_cast_eq E h0 hadd (U ⊔ V), trdegNat_cast_eq E h0 hadd (U ⊓ V),
      trdegNat_cast_eq E h0 hadd U, trdegNat_cast_eq E h0 hadd V, expFieldGen_sup E hadd U V]
    exact trdeg_sup_add_le_of_le (expFieldGen E U) (expFieldGen E V) (expFieldGen E (U ⊓ V))
      (expFieldGen_mono E inf_le_left) (expFieldGen_mono E inf_le_right)
  exact_mod_cast hcard

/-- **Zilber–Hrushovski Submodularity Inequality (`predim_submodular`):**
Unconditionally in every characteristic-0 field `K` with exponential homomorphism `E`:
`predim E (U ⊔ V) + predim E (U ⊓ V) ≤ predim E U + predim E V`
for all finite-dimensional `ℚ`-subspaces `U, V : Submodule ℚ K`. -/
theorem predim_submodular (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (U V : Submodule ℚ K)
    [FiniteDimensional ℚ U] [FiniteDimensional ℚ V] :
    predim E (U ⊔ V) + predim E (U ⊓ V) ≤ predim E U + predim E V := by
  have htr := trdegNat_sup_add_trdegNat_inf_le E h0 hadd U V
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq U V
  unfold predim
  omega

/-- Adding one vector `a` increases `trdegNat E U` by at most `2` and `predim E U` by at most `1`. -/
theorem predim_sup_singleton_le_add_one (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (U : Submodule ℚ K) [FiniteDimensional ℚ U]
    (a : K) :
    predim E (U ⊔ Submodule.span ℚ {a}) ≤ predim E U + 1 := by
  haveI : FiniteDimensional ℚ ↥(Submodule.span ℚ ({a} : Set K)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton a)
  haveI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {a}) :=
    Submodule.finiteDimensional_sup U (Submodule.span ℚ {a})
  have htr_a : Algebra.trdeg ℚ ↥(expFieldGen E (Submodule.span ℚ {a})) ≤ 2 := by
    have hle := trdeg_expFieldGen_le_two_mul_finrank E h0 hadd (Submodule.span ℚ ({a} : Set K))
    have hfin_a : Module.finrank ℚ ↥(Submodule.span ℚ ({a} : Set K)) ≤ 1 :=
      finrank_span_le_card ({a} : Set K) |>.trans (by simp)
    exact hle.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hfin_a)
  have htr_a_nat : trdegNat E (Submodule.span ℚ {a}) ≤ 2 := by
    have hcard : ((trdegNat E (Submodule.span ℚ {a}) : ℕ) : Cardinal) ≤ ((2 : ℕ) : Cardinal) := by
      rw [trdegNat_cast_eq E h0 hadd]
      exact htr_a
    exact_mod_cast hcard
  by_cases haU : a ∈ U
  · have hsup : U ⊔ Submodule.span ℚ {a} = U :=
      sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haU))
    rw [hsup]
    omega
  · have hdisj : U ⊓ Submodule.span ℚ {a} = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxU, hxSpan⟩
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hxSpan
      by_cases hq0 : q = 0
      · simp [hq0]
      · exfalso
        apply haU
        have h1 : q⁻¹ • (q • a) ∈ U := U.smul_mem q⁻¹ hxU
        simpa [smul_smul, inv_mul_cancel₀ hq0] using h1
    have hfin_eq : Module.finrank ℚ ↥(U ⊔ Submodule.span ℚ {a}) = Module.finrank ℚ U + 1 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℚ {a})
      have ha0 : a ≠ 0 := fun h => haU (h ▸ U.zero_mem)
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton ha0] at hmod
      exact hmod
    have htr_sup : trdegNat E (U ⊔ Submodule.span ℚ {a}) ≤ trdegNat E U + 2 := by
      have hsub := trdegNat_sup_add_trdegNat_inf_le E h0 hadd U (Submodule.span ℚ {a})
      omega
    unfold predim
    omega

end Predimension

/-! ## Section 2: Strong Subspaces (`≤_δ`), Intersection Closure, Minimal Hulls, & Steinitz Exchange -/

section StrongAndClosure

variable {K : Type} [Field K] [CharZero K]

/-- **Zilber Strong Subspace Relation (`U ≤_δ V`):**
`U ≤ V` and every intermediate finite-dimensional subspace `W` (`U ≤ W ≤ V`) satisfies
`predim E U ≤ predim E W`. -/
def StrongSub (E : K → Kˣ) (U V : Submodule ℚ K) : Prop :=
  U ≤ V ∧ ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → U ≤ W → W ≤ V → predim E U ≤ predim E W

/-- **Global Strong Subspace (`U ≤_δ K`):**
Every finite-dimensional `W ≥ U` satisfies `predim E U ≤ predim E W`. -/
def IsStrong (E : K → Kˣ) (U : Submodule ℚ K) : Prop :=
  ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → U ≤ W → predim E U ≤ predim E W

theorem isStrong_iff_forall_strongSub (E : K → Kˣ) (U : Submodule ℚ K) :
    IsStrong E U ↔ ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → U ≤ V → StrongSub E U V := by
  constructor
  · intro h V _ hUV
    exact ⟨hUV, fun W hW hUW _ => h W hW hUW⟩
  · intro h W hW hUW
    exact (h W hW hUW).2 W hW hUW le_rfl

theorem strongSub_refl (E : K → Kˣ) (U : Submodule ℚ K) : StrongSub E U U :=
  ⟨le_rfl, fun W _ hUW hWU => by rw [le_antisymm hUW hWU]⟩

/-- **Transitivity of `StrongSub` (`U ≤_δ V → V ≤_δ Z → U ≤_δ Z`):**
Proved unconditionally from `predim_submodular`. -/
theorem strongSub_trans (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {U V Z : Submodule ℚ K} [FiniteDimensional ℚ V]
    (hUV : StrongSub E U V) (hVZ : StrongSub E V Z) :
    StrongSub E U Z := by
  refine ⟨hUV.1.trans hVZ.1, fun W hW hUW hWZ => ?_⟩
  have hinf_fin : FiniteDimensional ℚ ↥(W ⊓ V) := Submodule.finiteDimensional_of_le inf_le_left
  have h1 : predim E U ≤ predim E (W ⊓ V) :=
    hUV.2 (W ⊓ V) hinf_fin (le_inf hUW hUV.1) inf_le_right
  have hsup_fin : FiniteDimensional ℚ ↥(W ⊔ V) := Submodule.finiteDimensional_sup W V
  have h2 : predim E V ≤ predim E (W ⊔ V) :=
    hVZ.2 (W ⊔ V) hsup_fin le_sup_right (sup_le hWZ hVZ.1)
  have hsub := predim_submodular E h0 hadd W V
  omega

/-- **Intersection Closure (`StrongSub` inside `V`):**
If `U₁ ≤_δ V` and `U₂ ≤_δ V` (with `U₁, U₂` finite-dimensional), then `U₁ ⊓ U₂ ≤_δ V`. -/
theorem strongSub_inf (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {U₁ U₂ V : Submodule ℚ K} [FiniteDimensional ℚ U₁] [FiniteDimensional ℚ U₂]
    (h1 : StrongSub E U₁ V) (h2 : StrongSub E U₂ V) :
    StrongSub E (U₁ ⊓ U₂) V := by
  refine ⟨inf_le_left.trans h1.1, fun W hW hinfW hWV => ?_⟩
  have hsup1_fin : FiniteDimensional ℚ ↥(U₁ ⊔ W) := Submodule.finiteDimensional_sup U₁ W
  have hinf1_fin : FiniteDimensional ℚ ↥(U₁ ⊓ W) := Submodule.finiteDimensional_of_le inf_le_left
  have hA : predim E U₁ ≤ predim E (U₁ ⊔ W) :=
    h1.2 (U₁ ⊔ W) hsup1_fin le_sup_left (sup_le h1.1 hWV)
  have hsub1 := predim_submodular E h0 hadd U₁ W
  have hle1 : predim E (U₁ ⊓ W) ≤ predim E W := by omega
  have hsup2_fin : FiniteDimensional ℚ ↥(U₂ ⊔ (U₁ ⊓ W)) :=
    Submodule.finiteDimensional_sup U₂ (U₁ ⊓ W)
  have hB : predim E U₂ ≤ predim E (U₂ ⊔ (U₁ ⊓ W)) :=
    h2.2 (U₂ ⊔ (U₁ ⊓ W)) hsup2_fin le_sup_left (sup_le h2.1 (inf_le_right.trans hWV))
  have hsub2 := predim_submodular E h0 hadd U₂ (U₁ ⊓ W)
  have hinf_eq : U₂ ⊓ (U₁ ⊓ W) = U₁ ⊓ U₂ := by
    apply le_antisymm
    · exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
    · exact le_inf inf_le_right (le_inf inf_le_left hinfW)
  rw [hinf_eq] at hsub2
  omega

/-- **Finite Nonempty Intersection Closure (`StrongSub` inside `V`).** -/
theorem strongSub_finset_inf {ι : Type*} (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (s : Finset ι) (hs : s.Nonempty) (U : ι → Submodule ℚ K) (V : Submodule ℚ K)
    [FiniteDimensional ℚ V] (hU : ∀ i ∈ s, StrongSub E (U i) V) :
    StrongSub E (s.inf' hs U) V := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hU a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    rw [Finset.inf'_cons]
    have ha_le : U a ≤ V := (hU a (Finset.mem_cons_self a t)).1
    have ht_le : t.inf' ht U ≤ V := (ih fun i hi => hU i (Finset.mem_cons_of_mem hi)).1
    have : FiniteDimensional ℚ ↥(U a) := Submodule.finiteDimensional_of_le ha_le
    have : FiniteDimensional ℚ ↥(t.inf' ht U) := Submodule.finiteDimensional_of_le ht_le
    exact strongSub_inf E h0 hadd (hU a (Finset.mem_cons_self a t))
      (ih fun i hi => hU i (Finset.mem_cons_of_mem hi))

/-- **Global Intersection Closure (`IsStrong`):**
If `U₁` and `U₂` are finite-dimensional and globally strong, then `U₁ ⊓ U₂` is globally strong. -/
theorem isStrong_inf (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {U₁ U₂ : Submodule ℚ K} [FiniteDimensional ℚ U₁] [FiniteDimensional ℚ U₂]
    (h1 : IsStrong E U₁) (h2 : IsStrong E U₂) :
    IsStrong E (U₁ ⊓ U₂) := by
  rw [isStrong_iff_forall_strongSub] at h1 h2 ⊢
  intro V hV hinfV
  haveI := hV
  have hsub1 : predim E (U₁ ⊓ U₂) ≤ predim E (U₁ ⊓ V) := by
    haveI : FiniteDimensional ℚ ↥(U₁ ⊓ V) := Submodule.finiteDimensional_of_le inf_le_right
    have hsup2_fin : FiniteDimensional ℚ ↥(U₂ ⊔ (U₁ ⊓ V)) :=
      Submodule.finiteDimensional_sup U₂ (U₁ ⊓ V)
    have hB : predim E U₂ ≤ predim E (U₂ ⊔ (U₁ ⊓ V)) :=
      (h2 (U₂ ⊔ (U₁ ⊓ V)) hsup2_fin le_sup_left).2 _ hsup2_fin le_sup_left le_rfl
    have hsub2 := predim_submodular E h0 hadd U₂ (U₁ ⊓ V)
    have hinf_eq : U₂ ⊓ (U₁ ⊓ V) = U₁ ⊓ U₂ := by
      apply le_antisymm
      · exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
      · exact le_inf inf_le_right (le_inf inf_le_left hinfV)
    rw [hinf_eq] at hsub2
    omega
  refine ⟨hinfV, fun W hW hinfW hWV => ?_⟩
  have hsup1_fin : FiniteDimensional ℚ ↥(U₁ ⊔ W) := Submodule.finiteDimensional_sup U₁ W
  have hA : predim E U₁ ≤ predim E (U₁ ⊔ W) :=
    (h1 (U₁ ⊔ W) hsup1_fin le_sup_left).2 _ hsup1_fin le_sup_left le_rfl
  have hsub1' := predim_submodular E h0 hadd U₁ W
  have hle1 : predim E (U₁ ⊓ W) ≤ predim E W := by omega
  have hsup2_fin : FiniteDimensional ℚ ↥(U₂ ⊔ (U₁ ⊓ W)) :=
    Submodule.finiteDimensional_sup U₂ (U₁ ⊓ W)
  have hB : predim E U₂ ≤ predim E (U₂ ⊔ (U₁ ⊓ W)) :=
    (h2 (U₂ ⊔ (U₁ ⊓ W)) hsup2_fin le_sup_left).2 _ hsup2_fin le_sup_left le_rfl
  have hsub2' := predim_submodular E h0 hadd U₂ (U₁ ⊓ W)
  have hinf_eq : U₂ ⊓ (U₁ ⊓ W) = U₁ ⊓ U₂ := by
    apply le_antisymm
    · exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
    · exact le_inf inf_le_right (le_inf inf_le_left hinfW)
  rw [hinf_eq] at hsub2'
  omega

/-- **Finite Nonempty Global Intersection Closure (`IsStrong`).** -/
theorem isStrong_finset_inf {ι : Type*} (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (s : Finset ι) (hs : s.Nonempty) (U : ι → Submodule ℚ K)
    (hfd : ∀ i ∈ s, FiniteDimensional ℚ (U i)) (hU : ∀ i ∈ s, IsStrong E (U i)) :
    IsStrong E (s.inf' hs U) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hU a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    rw [Finset.inf'_cons]
    have : FiniteDimensional ℚ (U a) := hfd a (Finset.mem_cons_self a t)
    have ht_fd : FiniteDimensional ℚ ↥(t.inf' ht U) := by
      rcases ht with ⟨j, hj⟩
      have hle : t.inf' ⟨j, hj⟩ U ≤ U j := Finset.inf'_le U hj
      have : FiniteDimensional ℚ (U j) := hfd j (Finset.mem_cons_of_mem hj)
      exact Submodule.finiteDimensional_of_le hle
    exact isStrong_inf E h0 hadd (hU a (Finset.mem_cons_self a t))
      (ih (fun i hi => hfd i (Finset.mem_cons_of_mem hi))
        (fun i hi => hU i (Finset.mem_cons_of_mem hi)))

/-- **Existence and Uniqueness of the Minimal Strong Hull inside any Finite-Dimensional `V`:**
Unconditional (no Schanuel hypothesis needed) because `predim` is bounded below on `{W ≤ V}`. -/
theorem exists_minimal_strong_hull_in (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {U V : Submodule ℚ K} [FiniteDimensional ℚ V] (hUV : U ≤ V) :
    ∃! H : Submodule ℚ K,
      U ≤ H ∧ StrongSub E H V ∧
      (∀ W : Submodule ℚ K, U ≤ W → W ≤ V → predim E H ≤ predim E W) ∧
      ∀ S : Submodule ℚ K, U ≤ S → StrongSub E S V → H ≤ S := by
  classical
  let P : Submodule ℚ K → Prop := fun W => U ≤ W ∧ W ≤ V
  have hP_nonempty : ∃ W, P W := ⟨V, hUV, le_rfl⟩
  have hbd : ∀ W, P W → -(Module.finrank ℚ V : ℤ) ≤ predim E W := by
    intro W ⟨_, hWV⟩
    haveI : FiniteDimensional ℚ W := Submodule.finiteDimensional_of_le hWV
    have hfin : Module.finrank ℚ W ≤ Module.finrank ℚ V := Submodule.finrank_mono hWV
    unfold predim
    omega
  let c : ℤ := -(Module.finrank ℚ V : ℤ)
  have hnat_ex : ∃ n : ℕ, ∃ W, P W ∧ (predim E W - c).toNat = n := by
    obtain ⟨W₀, hW₀⟩ := hP_nonempty
    exact ⟨(predim E W₀ - c).toNat, W₀, hW₀, rfl⟩
  let nMin := Nat.find hnat_ex
  have hnMin := Nat.find_spec hnat_ex
  have hmin_pred : ∀ W, P W → nMin ≤ (predim E W - c).toNat :=
    fun W hW => Nat.find_min' hnat_ex ⟨W, hW, rfl⟩
  let Q : Submodule ℚ K → Prop := fun W => P W ∧ (predim E W - c).toNat = nMin
  have hQ_ex : ∃ k : ℕ, ∃ W, Q W ∧ Module.finrank ℚ W = k := by
    obtain ⟨W₀, hW₀, hEq⟩ := hnMin
    exact ⟨Module.finrank ℚ W₀, W₀, ⟨hW₀, hEq⟩, rfl⟩
  let kMin := Nat.find hQ_ex
  obtain ⟨H, ⟨⟨hUH, hHV⟩, hHn⟩, hH_rank⟩ := Nat.find_spec hQ_ex
  have hk_min : ∀ W, Q W → kMin ≤ Module.finrank ℚ W :=
    fun W hW => Nat.find_min' hQ_ex ⟨W, hW, rfl⟩
  have hH_min_pred : ∀ W, P W → predim E H ≤ predim E W := by
    intro W hW
    have h1 := hmin_pred W hW
    have hH_le : c ≤ predim E H := hbd H ⟨hUH, hHV⟩
    have hW_le : c ≤ predim E W := hbd W hW
    omega
  have hH_strong : StrongSub E H V :=
    ⟨hHV, fun W _ hHW hWV => hH_min_pred W ⟨hUH.trans hHW, hWV⟩⟩
  have hH_least : ∀ S : Submodule ℚ K, U ≤ S → StrongSub E S V → H ≤ S := by
    intro S hUS hSV
    haveI : FiniteDimensional ℚ H := Submodule.finiteDimensional_of_le hHV
    haveI : FiniteDimensional ℚ S := Submodule.finiteDimensional_of_le hSV.1
    have hsup_fin : FiniteDimensional ℚ ↥(H ⊔ S) := Submodule.finiteDimensional_sup H S
    have hS_sup : predim E S ≤ predim E (H ⊔ S) :=
      hSV.2 (H ⊔ S) hsup_fin le_sup_right (sup_le hHV hSV.1)
    have hsub := predim_submodular E h0 hadd H S
    have hinf_le : predim E (H ⊓ S) ≤ predim E H := by omega
    have hinfP : P (H ⊓ S) := ⟨le_inf hUH hUS, inf_le_left.trans hHV⟩
    have hH_le_inf := hH_min_pred (H ⊓ S) hinfP
    have hinf_eq : predim E (H ⊓ S) = predim E H := le_antisymm hinf_le hH_le_inf
    have hinfQ : Q (H ⊓ S) := ⟨hinfP, by rw [hinf_eq, hHn]⟩
    have hrank_le : Module.finrank ℚ H ≤ Module.finrank ℚ ↥(H ⊓ S) := by
      rw [hH_rank]
      exact hk_min (H ⊓ S) hinfQ
    have hH_eq_inf : H ⊓ S = H :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left
        (le_antisymm (Submodule.finrank_mono inf_le_left) hrank_le)
    rw [← hH_eq_inf]
    exact inf_le_right
  refine ⟨H, ⟨hUH, hH_strong, fun W hUW hWV => hH_min_pred W ⟨hUW, hWV⟩, hH_least⟩,
    fun H' ⟨hUH', hH'S, _, hH'L⟩ => ?_⟩
  exact le_antisymm (hH'L H hUH hH_strong) (hH_least H' hUH' hH'S)

/-- **Existence and Uniqueness of the Global Minimal Strong Hull (`exists_minimal_strong_hull`):**
Under any uniform lower bound `c ≤ predim E W` on finite-dimensional subspaces (e.g. Schanuel
`c = 0`, or defect-1 `c = -1`), every finite-dimensional `U` admits a unique minimal globally
strong extension `H ≥ U` minimizing `predim` above `U` (`H ≤ S` for every finite-dimensional
strong `S ≥ U`). -/
theorem exists_minimal_strong_hull (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] :
    ∃! H : Submodule ℚ K,
      FiniteDimensional ℚ H ∧ U ≤ H ∧ IsStrong E H ∧
      (∀ W : Submodule ℚ K, FiniteDimensional ℚ W → U ≤ W → predim E H ≤ predim E W) ∧
      ∀ S : Submodule ℚ K, FiniteDimensional ℚ S → U ≤ S → IsStrong E S → H ≤ S := by
  classical
  let P : Submodule ℚ K → Prop := fun W => FiniteDimensional ℚ W ∧ U ≤ W
  have hP_nonempty : ∃ W, P W := ⟨U, inferInstance, le_rfl⟩
  have hnat_ex : ∃ n : ℕ, ∃ W, P W ∧ (predim E W - c).toNat = n := by
    obtain ⟨W₀, hW₀⟩ := hP_nonempty
    exact ⟨(predim E W₀ - c).toNat, W₀, hW₀, rfl⟩
  let nMin := Nat.find hnat_ex
  have hnMin := Nat.find_spec hnat_ex
  have hmin_pred : ∀ W, P W → nMin ≤ (predim E W - c).toNat :=
    fun W hW => Nat.find_min' hnat_ex ⟨W, hW, rfl⟩
  let Q : Submodule ℚ K → Prop := fun W => P W ∧ (predim E W - c).toNat = nMin
  have hQ_ex : ∃ k : ℕ, ∃ W, Q W ∧ Module.finrank ℚ W = k := by
    obtain ⟨W₀, hW₀, hEq⟩ := hnMin
    exact ⟨Module.finrank ℚ W₀, W₀, ⟨hW₀, hEq⟩, rfl⟩
  let kMin := Nat.find hQ_ex
  obtain ⟨H, ⟨⟨hH_fd, hUH⟩, hHn⟩, hH_rank⟩ := Nat.find_spec hQ_ex
  have hk_min : ∀ W, Q W → kMin ≤ Module.finrank ℚ W :=
    fun W hW => Nat.find_min' hQ_ex ⟨W, hW, rfl⟩
  have hH_min_pred : ∀ W, P W → predim E H ≤ predim E W := by
    intro W hW
    have h1 := hmin_pred W hW
    have hH_le : c ≤ predim E H := hbd H hH_fd
    have hW_le : c ≤ predim E W := hbd W hW.1
    omega
  have hH_strong : IsStrong E H :=
    fun W hW hHW => hH_min_pred W ⟨hW, hUH.trans hHW⟩
  have hH_least : ∀ S : Submodule ℚ K, FiniteDimensional ℚ S → U ≤ S → IsStrong E S → H ≤ S := by
    intro S hS_fd hUS hS_strong
    haveI := hH_fd
    haveI := hS_fd
    have hsup_fin : FiniteDimensional ℚ ↥(H ⊔ S) := Submodule.finiteDimensional_sup H S
    have hS_sup : predim E S ≤ predim E (H ⊔ S) :=
      hS_strong (H ⊔ S) hsup_fin le_sup_right
    have hsub := predim_submodular E h0 hadd H S
    have hinf_le : predim E (H ⊓ S) ≤ predim E H := by omega
    have hinf_fd : FiniteDimensional ℚ ↥(H ⊓ S) := Submodule.finiteDimensional_of_le inf_le_left
    have hinfP : P (H ⊓ S) := ⟨hinf_fd, le_inf hUH hUS⟩
    have hH_le_inf := hH_min_pred (H ⊓ S) hinfP
    have hinf_eq : predim E (H ⊓ S) = predim E H := le_antisymm hinf_le hH_le_inf
    have hinfQ : Q (H ⊓ S) := ⟨hinfP, by rw [hinf_eq, hHn]⟩
    have hrank_le : Module.finrank ℚ H ≤ Module.finrank ℚ ↥(H ⊓ S) := by
      rw [hH_rank]
      exact hk_min (H ⊓ S) hinfQ
    have hH_eq_inf : H ⊓ S = H :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left
        (le_antisymm (Submodule.finrank_mono inf_le_left) hrank_le)
    rw [← hH_eq_inf]
    exact inf_le_right
  refine ⟨H, ⟨hH_fd, hUH, hH_strong, fun W hW hUW => hH_min_pred W ⟨hW, hUW⟩, hH_least⟩,
    fun H' ⟨hH'_fd, hUH', hH'S, _, hH'L⟩ => ?_⟩
  exact le_antisymm (hH'L H hH_fd hUH hH_strong) (hH_least H' hH'_fd hUH' hH'S)

/-- **Minimal Strong Hull `hull(U)`:**
The unique minimal globally strong finite-dimensional subspace containing `U`. -/
noncomputable def minimalStrongHull (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] : Submodule ℚ K :=
  Classical.choose (exists_minimal_strong_hull E h0 hadd hbd U).exists

theorem minimalStrongHull_spec (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] :
    FiniteDimensional ℚ (minimalStrongHull E h0 hadd hbd U) ∧
      U ≤ minimalStrongHull E h0 hadd hbd U ∧
      IsStrong E (minimalStrongHull E h0 hadd hbd U) ∧
      (∀ W : Submodule ℚ K, FiniteDimensional ℚ W → U ≤ W →
        predim E (minimalStrongHull E h0 hadd hbd U) ≤ predim E W) ∧
      ∀ S : Submodule ℚ K, FiniteDimensional ℚ S → U ≤ S → IsStrong E S →
        minimalStrongHull E h0 hadd hbd U ≤ S :=
  Classical.choose_spec (exists_minimal_strong_hull E h0 hadd hbd U).exists

/-- **Predimension Dimension `d_δ(U) := min_{W ≥ U} predim E W`:** -/
noncomputable def predimDim (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] : ℤ :=
  predim E (minimalStrongHull E h0 hadd hbd U)

theorem predimDim_le_predim (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    {U W : Submodule ℚ K} [FiniteDimensional ℚ U] [FiniteDimensional ℚ W] (hUW : U ≤ W) :
    predimDim E h0 hadd hbd U ≤ predim E W :=
  (minimalStrongHull_spec E h0 hadd hbd U).2.2.2.1 W inferInstance hUW

theorem predimDim_mono (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    {U V : Submodule ℚ K} [FiniteDimensional ℚ U] [FiniteDimensional ℚ V] (hUV : U ≤ V) :
    predimDim E h0 hadd hbd U ≤ predimDim E h0 hadd hbd V := by
  obtain ⟨hHV_fd, hVHV, _, _⟩ := minimalStrongHull_spec E h0 hadd hbd V
  exact predimDim_le_predim E h0 hadd hbd (hUV.trans hVHV) (W := minimalStrongHull E h0 hadd hbd V)

theorem predimDim_sup_singleton_bounds (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] (a : K) :
    letI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {a}) :=
      Submodule.finiteDimensional_sup U (Submodule.span ℚ {a})
    predimDim E h0 hadd hbd U ≤ predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) ∧
      predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) ≤ predimDim E h0 hadd hbd U + 1 := by
  haveI : FiniteDimensional ℚ ↥(Submodule.span ℚ ({a} : Set K)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton a)
  haveI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {a}) :=
    Submodule.finiteDimensional_sup U (Submodule.span ℚ {a})
  refine ⟨predimDim_mono E h0 hadd hbd le_sup_left, ?_⟩
  obtain ⟨hHU_fd, hUHU, _, _⟩ := minimalStrongHull_spec E h0 hadd hbd U
  haveI := hHU_fd
  haveI : FiniteDimensional ℚ ↥(minimalStrongHull E h0 hadd hbd U ⊔ Submodule.span ℚ {a}) :=
    Submodule.finiteDimensional_sup _ _
  have hle_ext : U ⊔ Submodule.span ℚ {a} ≤ minimalStrongHull E h0 hadd hbd U ⊔ Submodule.span ℚ {a} :=
    sup_le_sup_right hUHU _
  have h1 := predimDim_le_predim E h0 hadd hbd hle_ext
  have h2 := predim_sup_singleton_le_add_one E h0 hadd (minimalStrongHull E h0 hadd hbd U) a
  exact h1.trans h2

/-- **Predimension Closure `cl_δ(U)`:**
`a ∈ cl_δ(U)` iff `d_δ(U ⊔ ℚa) = d_δ(U)`. -/
def predimCl (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] : Set K :=
  { a : K |
    letI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {a}) :=
      Submodule.finiteDimensional_sup U (Submodule.span ℚ {a})
    predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) = predimDim E h0 hadd hbd U }

theorem mem_predimCl_iff_exists_minimizer (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] (a : K) :
    a ∈ predimCl E h0 hadd hbd U ↔
      ∃ W : Submodule ℚ K, FiniteDimensional ℚ W ∧ U ≤ W ∧ a ∈ W ∧
        predim E W = predimDim E h0 hadd hbd U := by
  haveI : FiniteDimensional ℚ ↥(Submodule.span ℚ ({a} : Set K)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton a)
  haveI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {a}) :=
    Submodule.finiteDimensional_sup U (Submodule.span ℚ {a})
  constructor
  · intro ha
    let W := minimalStrongHull E h0 hadd hbd (U ⊔ Submodule.span ℚ {a})
    obtain ⟨hW_fd, hUW, _, _⟩ := minimalStrongHull_spec E h0 hadd hbd (U ⊔ Submodule.span ℚ {a})
    refine ⟨W, hW_fd, le_sup_left.trans hUW, ?_, ha⟩
    exact (le_sup_right.trans hUW) (Submodule.mem_span_singleton_self a)
  · rintro ⟨W, hW_fd, hUW, haW, hpredW⟩
    haveI := hW_fd
    have hsupW : U ⊔ Submodule.span ℚ {a} ≤ W :=
      sup_le hUW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haW))
    have h1 : predimDim E h0 hadd hbd U ≤ predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) :=
      predimDim_mono E h0 hadd hbd le_sup_left
    have h2 : predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) ≤ predim E W :=
      predimDim_le_predim E h0 hadd hbd hsupW
    exact le_antisymm (h2.trans_eq hpredW) h1

/-- `cl_δ(U)` is a `ℚ`-subspace of `K` containing `minimalStrongHull(U)` (and hence `U`). -/
noncomputable def predimClSubmodule (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] : Submodule ℚ K where
  carrier := predimCl E h0 hadd hbd U
  zero_mem' := by
    rw [mem_predimCl_iff_exists_minimizer]
    obtain ⟨hH_fd, hUH, _, _⟩ := minimalStrongHull_spec E h0 hadd hbd U
    exact ⟨minimalStrongHull E h0 hadd hbd U, hH_fd, hUH,
      (minimalStrongHull E h0 hadd hbd U).zero_mem, rfl⟩
  add_mem' := by
    intro a b ha hb
    rw [mem_predimCl_iff_exists_minimizer] at ha hb ⊢
    rcases ha with ⟨W₁, hW₁_fd, hUW₁, haW₁, hpred₁⟩
    rcases hb with ⟨W₂, hW₂_fd, hUW₂, hbW₂, hpred₂⟩
    haveI := hW₁_fd
    haveI := hW₂_fd
    have hsup_fd : FiniteDimensional ℚ ↥(W₁ ⊔ W₂) := Submodule.finiteDimensional_sup W₁ W₂
    have hinf_fd : FiniteDimensional ℚ ↥(W₁ ⊓ W₂) := Submodule.finiteDimensional_of_le inf_le_left
    have hsub := predim_submodular E h0 hadd W₁ W₂
    have h1 : predimDim E h0 hadd hbd U ≤ predim E (W₁ ⊓ W₂) :=
      predimDim_le_predim E h0 hadd hbd (le_inf hUW₁ hUW₂)
    have h2 : predimDim E h0 hadd hbd U ≤ predim E (W₁ ⊔ W₂) :=
      predimDim_le_predim E h0 hadd hbd (hUW₁.trans le_sup_left)
    refine ⟨W₁ ⊔ W₂, hsup_fd, hUW₁.trans le_sup_left,
      Submodule.add_mem _ (Submodule.mem_sup_left haW₁) (Submodule.mem_sup_right hbW₂), ?_⟩
    omega
  smul_mem' := by
    intro q a ha
    rw [mem_predimCl_iff_exists_minimizer] at ha ⊢
    rcases ha with ⟨W, hW_fd, hUW, haW, hpred⟩
    exact ⟨W, hW_fd, hUW, W.smul_mem q haW, hpred⟩

theorem minimalStrongHull_le_predimClSubmodule (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] :
    minimalStrongHull E h0 hadd hbd U ≤ predimClSubmodule E h0 hadd hbd U := by
  intro a ha
  change a ∈ predimCl E h0 hadd hbd U
  rw [mem_predimCl_iff_exists_minimizer]
  obtain ⟨hH_fd, hUH, _, _⟩ := minimalStrongHull_spec E h0 hadd hbd U
  exact ⟨minimalStrongHull E h0 hadd hbd U, hH_fd, hUH, ha, rfl⟩

theorem subset_predimCl (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] :
    (U : Set K) ⊆ predimCl E h0 hadd hbd U :=
  (minimalStrongHull_spec E h0 hadd hbd U).2.1.trans
    (minimalStrongHull_le_predimClSubmodule E h0 hadd hbd U)

/-- Finite-step idempotence of `cl_δ`: if `b ∈ cl_δ(U)` and `a ∈ cl_δ(U ⊔ ℚb)`, then `a ∈ cl_δ(U)`. -/
theorem predimCl_idempotent_fin (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] {a b : K}
    (hb : b ∈ predimCl E h0 hadd hbd U)
    (ha : letI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {b}) :=
      Submodule.finiteDimensional_sup U (Submodule.span ℚ {b})
      a ∈ predimCl E h0 hadd hbd (U ⊔ Submodule.span ℚ {b})) :
    a ∈ predimCl E h0 hadd hbd U := by
  haveI : FiniteDimensional ℚ ↥(Submodule.span ℚ ({a} : Set K)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton a)
  haveI : FiniteDimensional ℚ ↥(Submodule.span ℚ ({b} : Set K)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton b)
  haveI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {a}) :=
    Submodule.finiteDimensional_sup _ _
  haveI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {b}) :=
    Submodule.finiteDimensional_sup _ _
  haveI : FiniteDimensional ℚ ↥((U ⊔ Submodule.span ℚ {b}) ⊔ Submodule.span ℚ {a}) :=
    Submodule.finiteDimensional_sup _ _
  have h1 : predimDim E h0 hadd hbd U ≤ predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) :=
    predimDim_mono E h0 hadd hbd le_sup_left
  have h2 : predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) ≤
      predimDim E h0 hadd hbd ((U ⊔ Submodule.span ℚ {b}) ⊔ Submodule.span ℚ {a}) :=
    predimDim_mono E h0 hadd hbd (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  have h3 : predimDim E h0 hadd hbd ((U ⊔ Submodule.span ℚ {b}) ⊔ Submodule.span ℚ {a}) =
      predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {b}) := ha
  have h4 : predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {b}) = predimDim E h0 hadd hbd U := hb
  exact le_antisymm (h2.trans_eq (h3.trans h4)) h1

/-- **Steinitz Exchange Property (`predim_exchange`):**
If `a ∈ cl_δ(U ⊔ ℚb)` and `a ∉ cl_δ(U)`, then `b ∈ cl_δ(U ⊔ ℚa)`. -/
theorem predim_exchange (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {c : ℤ} (hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → c ≤ predim E W)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] {a b : K}
    (ha_in : letI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {b}) :=
      Submodule.finiteDimensional_sup U (Submodule.span ℚ {b})
      a ∈ predimCl E h0 hadd hbd (U ⊔ Submodule.span ℚ {b}))
    (ha_not : a ∉ predimCl E h0 hadd hbd U) :
    letI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {a}) :=
      Submodule.finiteDimensional_sup U (Submodule.span ℚ {a})
    b ∈ predimCl E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) := by
  haveI : FiniteDimensional ℚ ↥(Submodule.span ℚ ({a} : Set K)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton a)
  haveI : FiniteDimensional ℚ ↥(Submodule.span ℚ ({b} : Set K)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton b)
  haveI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {a}) :=
    Submodule.finiteDimensional_sup _ _
  haveI : FiniteDimensional ℚ ↥(U ⊔ Submodule.span ℚ {b}) :=
    Submodule.finiteDimensional_sup _ _
  haveI : FiniteDimensional ℚ ↥((U ⊔ Submodule.span ℚ {a}) ⊔ Submodule.span ℚ {b}) :=
    Submodule.finiteDimensional_sup _ _
  haveI : FiniteDimensional ℚ ↥((U ⊔ Submodule.span ℚ {b}) ⊔ Submodule.span ℚ {a}) :=
    Submodule.finiteDimensional_sup _ _
  have ha_bounds := predimDim_sup_singleton_bounds E h0 hadd hbd U a
  have hb_bounds := predimDim_sup_singleton_bounds E h0 hadd hbd U b
  have ha_ne : predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) ≠ predimDim E h0 hadd hbd U :=
    ha_not
  have ha_eq : predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) = predimDim E h0 hadd hbd U + 1 := by
    omega
  have hcomm : (U ⊔ Submodule.span ℚ {a}) ⊔ Submodule.span ℚ {b} =
      (U ⊔ Submodule.span ℚ {b}) ⊔ Submodule.span ℚ {a} := by
    rw [sup_assoc, sup_comm (Submodule.span ℚ {a}) (Submodule.span ℚ {b}), ← sup_assoc]
  have hmono : predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a}) ≤
      predimDim E h0 hadd hbd ((U ⊔ Submodule.span ℚ {a}) ⊔ Submodule.span ℚ {b}) :=
    predimDim_mono E h0 hadd hbd le_sup_left
  have hswap : predimDim E h0 hadd hbd ((U ⊔ Submodule.span ℚ {a}) ⊔ Submodule.span ℚ {b}) =
      predimDim E h0 hadd hbd ((U ⊔ Submodule.span ℚ {b}) ⊔ Submodule.span ℚ {a}) := by
    congr 1
  change predimDim E h0 hadd hbd ((U ⊔ Submodule.span ℚ {a}) ⊔ Submodule.span ℚ {b}) =
    predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {a})
  have ha_in' : predimDim E h0 hadd hbd ((U ⊔ Submodule.span ℚ {b}) ⊔ Submodule.span ℚ {a}) =
      predimDim E h0 hadd hbd (U ⊔ Submodule.span ℚ {b}) := ha_in
  omega

end StrongAndClosure

/-! ## Section 3: Application to All Four Round 8 Targets (`V_tet4`, `V_pipi`, `V_t2`, `V_twosqrt2`)
& the Schanuel vs. Lock-1 Dichotomy -/

section Round8Targets

open PiTower.FrozenRound4 PiTower.HeightUniformBarrierAndNivenExp
open PiTower.MoonshotFourExpAndTowerReductions PiTower.RationalTowerBarrier

theorem complexExpUnit_zero : complexExpUnit 0 = 1 := by
  apply Units.ext
  simp [complexExpUnit]

theorem complexExpUnit_add (a b : ℂ) :
    complexExpUnit (a + b) = complexExpUnit a * complexExpUnit b := by
  apply Units.ext
  simp [complexExpUnit, Complex.exp_add]

private theorem trdeg_adjoin_ofReal_le {S : Set ℝ} :
    Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ ((fun r : ℝ => (r : ℂ)) '' S)) ≤
      Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ S) := by
  let φ : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  let LC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((fun r : ℝ => (r : ℂ)) '' S)
  have hle : LC ≤ LR.map φ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, IntermediateField.subset_adjoin ℚ S hr, rfl⟩
  let ψ : ↥LC →ₐ[ℚ] ↥LR := (LR.equivMap φ).symm.toAlgHom.comp (IntermediateField.inclusion hle)
  have hψ_inj : Function.Injective ψ :=
    (LR.equivMap φ).symm.injective.comp (IntermediateField.inclusion_injective hle)
  exact trdeg_le_of_injective ψ hψ_inj

/-! ### Subsection 3.1: `IsStrong E ⊥` Equivalence with Schanuel (`δ(W) ≥ 0`) -/

/-- Under `E 0 = 1`, `⊥` is globally strong (`IsStrong E ⊥`) iff every finite-dimensional
`ℚ`-subspace `W ≤ K` satisfies `0 ≤ predim E W`. -/
theorem isStrong_bot_iff_all_predim_nonneg {K : Type} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1) :
    IsStrong E ⊥ ↔ ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → 0 ≤ predim E W := by
  constructor
  · intro h W hW
    have h1 := h W hW bot_le
    rwa [predim_bot E h0] at h1
  · intro h W hW _
    rw [predim_bot E h0]
    exact h W hW

/-- For an exponential homomorphism `E`, `IsStrong E ⊥` is equivalent to zero-defect Schanuel
(`SatisfiesSchanuelDefect K E 0`). -/
theorem isStrong_bot_iff_satisfiesSchanuelDefectZero {K : Type} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b) :
    IsStrong E ⊥ ↔ SatisfiesSchanuelDefect K E 0 := by
  rw [isStrong_bot_iff_all_predim_nonneg E h0, satisfiesSchanuelDefect_iff_subspace h0 hadd]
  constructor
  · intro h V hV
    have h0le := (zero_le_predim_iff E h0 hadd V).mp (h V hV)
    rw [trdeg_adjoin_algCl_eq, Nat.cast_zero, add_zero, ← expGraph_eq_expGraphSet]
    exact h0le
  · intro h V hV
    have hcard := h V hV
    rw [trdeg_adjoin_algCl_eq, Nat.cast_zero, add_zero, ← expGraph_eq_expGraphSet] at hcard
    exact (zero_le_predim_iff E h0 hadd V).mpr hcard

/-- On `(ℂ, exp)`, `IsStrong complexExpUnit ⊥` is equivalent to `PiTower.SchanuelConjecture`. -/
theorem isStrong_bot_complex_iff_schanuel :
    IsStrong complexExpUnit ⊥ ↔ PiTower.SchanuelConjecture := by
  rw [isStrong_bot_iff_satisfiesSchanuelDefectZero complexExpUnit complexExpUnit_zero
    complexExpUnit_add, ← schanuelConjecture_iff_satisfiesSchanuelDefect_zero]

/-! ### Subsection 3.2: The Four Round 8 Falsification Subspaces Have `predim ≤ -1` -/

/-- **Target 1 Falsification Subspace (`^4 π = N`):** 5-dimensional `ℚ`-subspace spanned by
`(iπ, log π, π log π, π^π log π, ^3 π log π)`. -/
noncomputable def V_tet4 : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (PiTower.piSchanuelExponents 4))

/-- **Target 2 Falsification Subspace (`π^π = p/q`):** 3-dimensional `ℚ`-subspace spanned by
`(iπ, log π, π log π)`. -/
noncomputable def V_pipi : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range piPowPiExponents)

/-- **Target 3 Falsification Subspace (`^4 r = 2`):** 3-dimensional `ℚ`-subspace spanned by
`(log r, (^2 r) log r, (^3 r) log r)` for non-integer rational `r > 1`. -/
noncomputable def V_t2 (r : ℚ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (fun i : Fin 3 => ((ratTowerExponents r i : ℝ) : ℂ)))

/-- **Target 4 Falsification Subspace (`2^(2^√2) = p/q`):** 3-dimensional `ℚ`-subspace spanned by
`(log 2, √2 log 2, 2^{√2} log 2)`. -/
noncomputable def V_twosqrt2 : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (fun i : Fin 3 => ((twoTowerSqrt2Exponents i : ℝ) : ℂ)))

/-- Helper: `Algebra.trdeg ℚ ↥(expFieldGen complexExpUnit V_tet4) ≤ 4` whenever `^4 π` is
algebraic over `ℚ`. -/
theorem trdeg_V_tet4_le_four_of_alg (halg : IsAlgebraic ℚ (PiTower.tetration Real.pi 4)) :
    Algebra.trdeg ℚ ↥(expFieldGen complexExpUnit V_tet4) ≤ ((4 : ℕ) : Cardinal) := by
  unfold V_tet4
  rw [expFieldGen_span_trdeg_eq complexExpUnit complexExpUnit_zero complexExpUnit_add]
  let v : Fin 3 → ℂ :=
    ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ), ((PiTower.tetration Real.pi 2 : ℝ) : ℂ)]
  let tet3C : ℂ := ((PiTower.tetration Real.pi 3 : ℝ) : ℂ)
  let tet4C : ℂ := ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)
  let L : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ (insert Complex.I (insert tet4C (insert tet3C (Set.range v))))
  have hI : Complex.I ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have htet4 : tet4C ∈ L :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have htet3 : tet3C ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hlog : ((Real.log Real.pi : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)))
  have hpi : (Real.pi : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)))
  have htet2 : ((PiTower.tetration Real.pi 2 : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩)))
  have hsub : IntermediateField.adjoin ℚ
      (Set.range (PiTower.piSchanuelExponents 4) ∪
        Set.range (fun i => ((complexExpUnit (PiTower.piSchanuelExponents 4 i) : ℂˣ) : ℂ))) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · change PiTower.piSchanuelExponents 4 0 ∈ L
        rw [PiTower.piSchanuelExponents_zero]; exact L.mul_mem hI hpi
      · change PiTower.piSchanuelExponents 4 (Fin.succ 0) ∈ L
        rw [PiTower.piSchanuelExponents_succ]
        simp only [Fin.val_zero, PiTower.tetration_zero, one_mul, Complex.ofReal_one]; exact hlog
      · change PiTower.piSchanuelExponents 4 (Fin.succ 1) ∈ L
        rw [PiTower.piSchanuelExponents_succ]
        simp only [Fin.val_one, PiTower.tetration_one]; exact L.mul_mem hpi hlog
      · change PiTower.piSchanuelExponents 4 (Fin.succ 2) ∈ L
        rw [PiTower.piSchanuelExponents_succ]
        simp only [Fin.val_two]; exact L.mul_mem htet2 hlog
      · change PiTower.piSchanuelExponents 4 (Fin.succ 3) ∈ L
        rw [PiTower.piSchanuelExponents_succ]
        have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
        rw [h3val]; exact L.mul_mem htet3 hlog
    · fin_cases i
      · change Complex.exp (PiTower.piSchanuelExponents 4 ⟨0, Nat.succ_pos 4⟩) ∈ L
        rw [PiTower.exp_piSchanuelExponents_zero]; exact L.neg_mem L.one_mem
      · change Complex.exp (PiTower.piSchanuelExponents 4 ⟨0 + 1, by decide⟩) ∈ L
        rw [PiTower.exp_piSchanuelExponents_succ 4 0 (by decide), PiTower.tetration_one]; exact hpi
      · change Complex.exp (PiTower.piSchanuelExponents 4 ⟨1 + 1, by decide⟩) ∈ L
        rw [PiTower.exp_piSchanuelExponents_succ 4 1 (by decide)]; exact htet2
      · change Complex.exp (PiTower.piSchanuelExponents 4 ⟨2 + 1, by decide⟩) ∈ L
        rw [PiTower.exp_piSchanuelExponents_succ 4 2 (by decide)]; exact htet3
      · change Complex.exp (PiTower.piSchanuelExponents 4 ⟨3 + 1, by decide⟩) ∈ L
        rw [PiTower.exp_piSchanuelExponents_succ 4 3 (by decide)]; exact htet4
  have hmono : Algebra.trdeg ℚ
      ↥(IntermediateField.adjoin ℚ
        (Set.range (PiTower.piSchanuelExponents 4) ∪
          Set.range (fun i => ((complexExpUnit (PiTower.piSchanuelExponents 4 i) : ℂˣ) : ℂ)))) ≤
      Algebra.trdeg ℚ ↥L :=
    trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub)
  have htet4_alg : IsAlgebraic ℚ tet4C := PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg
  have h1 := PiTower.trdeg_adjoin_insert_I_le (insert tet4C (insert tet3C (Set.range v)))
  have h2 := PiTower.CoupledComplexTowerRank4.trdeg_adjoin_insert_isAlgebraic_rat_le
    (insert tet3C (Set.range v)) htet4_alg
  have h3 : Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (insert tet3C (Set.range v))) ≤
      ((4 : ℕ) : Cardinal) := by
    refine (trdeg_adjoin_le_card _).trans ?_
    have hcard1 : #(insert tet3C (Set.range v) : Set ℂ) ≤ #(Set.range v : Set ℂ) + 1 :=
      Cardinal.mk_insert_le
    have hcard2 : #(Set.range v : Set ℂ) ≤ ((3 : ℕ) : Cardinal) :=
      (Cardinal.mk_range_le).trans (by simp)
    calc #(insert tet3C (Set.range v) : Set ℂ)
        ≤ #(Set.range v : Set ℂ) + 1 := hcard1
      _ ≤ ((3 : ℕ) : Cardinal) + 1 := add_le_add hcard2 le_rfl
      _ = ((4 : ℕ) : Cardinal) := by norm_num
  exact hmono.trans (h1.trans (h2.trans h3))

/-- **Target 1 (`V_tet4`):** Under `LinearIndependent ℚ ![1, π, ^2 π, ^3 π]` and `IsAlgebraic ℚ (^4 π)`
(in particular `^4 π = N`), `finrank ℚ V_tet4 = 5` and `predim complexExpUnit V_tet4 ≤ -1`. -/
theorem predim_V_tet4_le_neg_one
    (hlin : LinearIndependent ℚ ![1, Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3])
    (halg : IsAlgebraic ℚ (PiTower.tetration Real.pi 4)) :
    Module.finrank ℚ V_tet4 = 5 ∧ predim complexExpUnit V_tet4 ≤ -1 := by
  haveI : FiniteDimensional ℚ V_tet4 := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hli5 : LinearIndependent ℚ (PiTower.piSchanuelExponents 4) := by
    convert PiTower.linearIndependent_piTowerExponents_four_of_linIndep_tet3 hlin using 1
  have hrank : Module.finrank ℚ V_tet4 = 5 := by
    unfold V_tet4
    rw [finrank_span_eq_card hli5, Fintype.card_fin]
  refine ⟨hrank, ?_⟩
  rw [predim_le_neg_one_iff complexExpUnit complexExpUnit_zero complexExpUnit_add, hrank]
  exact (trdeg_V_tet4_le_four_of_alg halg).trans_lt (by norm_num)

/-- **Target 2 (`V_pipi`):** Unconditionally (`linIndep_piPowPiExponents` requires no hypothesis!),
if `IsAlgebraic ℚ (π^π)` (in particular `π^π ∈ ℚ`), then `finrank ℚ V_pipi = 3` and
`predim complexExpUnit V_pipi ≤ -1`. -/
theorem predim_V_pipi_le_neg_one (halg : IsAlgebraic ℚ (Real.pi ^ Real.pi)) :
    Module.finrank ℚ V_pipi = 3 ∧ predim complexExpUnit V_pipi ≤ -1 := by
  haveI : FiniteDimensional ℚ V_pipi := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hrank : Module.finrank ℚ V_pipi = 3 := by
    unfold V_pipi
    rw [finrank_span_eq_card linIndep_piPowPiExponents, Fintype.card_fin]
  refine ⟨hrank, ?_⟩
  rw [predim_le_neg_one_iff complexExpUnit complexExpUnit_zero complexExpUnit_add, hrank]
  unfold V_pipi
  rw [expFieldGen_span_trdeg_eq complexExpUnit complexExpUnit_zero complexExpUnit_add]
  have hset : Set.range (fun i => ((complexExpUnit (piPowPiExponents i) : ℂˣ) : ℂ)) =
      Set.range (Complex.exp ∘ piPowPiExponents) := by
    ext z; simp [complexExpUnit]
  have htr : Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ
      (Set.range piPowPiExponents ∪
        Set.range (fun i => ((complexExpUnit (piPowPiExponents i) : ℂˣ) : ℂ)))) ≤
      ((2 : ℕ) : Cardinal) := by
    rw [hset]
    exact trdeg_piPowPi_le_two_of_alg halg
  exact htr.trans_lt (by norm_num)

/-- **Target 3 (`V_t2`):** Unconditionally for every non-integer rational `r > 1`, if
`IsAlgebraic ℚ (^4 r)` (in particular `^4 r = 2`), then `finrank ℚ (V_t2 r) = 3` and
`predim complexExpUnit (V_t2 r) ≤ -1`. -/
theorem predim_V_t2_le_neg_one {r : ℚ} (hr : 1 < r) (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ))
    (halg : IsAlgebraic ℚ (PiTower.tetration (r : ℝ) 4)) :
    Module.finrank ℚ (V_t2 r) = 3 ∧ predim complexExpUnit (V_t2 r) ≤ -1 := by
  haveI : FiniteDimensional ℚ (V_t2 r) := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  let lamC : Fin 3 → ℂ := fun i => ((ratTowerExponents r i : ℝ) : ℂ)
  have hli : LinearIndependent ℚ lamC :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal
      (linIndep_ratTowerExponents r hr hnonint)
  have hrank : Module.finrank ℚ (V_t2 r) = 3 := by
    unfold V_t2
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hrank, ?_⟩
  rw [predim_le_neg_one_iff complexExpUnit complexExpUnit_zero complexExpUnit_add, hrank]
  unfold V_t2
  rw [expFieldGen_span_trdeg_eq complexExpUnit complexExpUnit_zero complexExpUnit_add]
  have hset : Set.range lamC ∪ Set.range (fun i => ((complexExpUnit (lamC i) : ℂˣ) : ℂ)) =
      (fun x : ℝ => (x : ℂ)) ''
        (Set.range (ratTowerExponents r) ∪ Set.range (Real.exp ∘ ratTowerExponents r)) := by
    ext z
    simp only [Set.mem_union, Set.mem_range, Set.mem_image, lamC, complexExpUnit,
      Units.val_mk0, Function.comp_apply]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨ratTowerExponents r i, Or.inl ⟨i, rfl⟩, rfl⟩
      · exact ⟨Real.exp (ratTowerExponents r i), Or.inr ⟨i, rfl⟩, Complex.ofReal_exp _⟩
    · rintro ⟨x, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, (Complex.ofReal_exp _).symm⟩
  rw [hset]
  exact (trdeg_adjoin_ofReal_le.trans (trdeg_ratTower_le_two_of_alg r hr halg)).trans_lt
    (by norm_num)

/-- **Target 4 (`V_twosqrt2`):** Unconditionally (`linIndep_twoTowerSqrt2Exponents` requires no
hypothesis!), if `IsAlgebraic ℚ (2^(2^√2))` (in particular `2^(2^√2) ∈ ℚ`), then
`finrank ℚ V_twosqrt2 = 3` and `predim complexExpUnit V_twosqrt2 ≤ -1`. -/
theorem predim_V_twosqrt2_le_neg_one
    (halg : IsAlgebraic ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))) :
    Module.finrank ℚ V_twosqrt2 = 3 ∧ predim complexExpUnit V_twosqrt2 ≤ -1 := by
  haveI : FiniteDimensional ℚ V_twosqrt2 :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  let lamC : Fin 3 → ℂ := fun i => ((twoTowerSqrt2Exponents i : ℝ) : ℂ)
  have hli : LinearIndependent ℚ lamC :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal linIndep_twoTowerSqrt2Exponents
  have hrank : Module.finrank ℚ V_twosqrt2 = 3 := by
    unfold V_twosqrt2
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hrank, ?_⟩
  rw [predim_le_neg_one_iff complexExpUnit complexExpUnit_zero complexExpUnit_add, hrank]
  unfold V_twosqrt2
  rw [expFieldGen_span_trdeg_eq complexExpUnit complexExpUnit_zero complexExpUnit_add]
  have hset : Set.range lamC ∪ Set.range (fun i => ((complexExpUnit (lamC i) : ℂˣ) : ℂ)) =
      (fun x : ℝ => (x : ℂ)) ''
        (Set.range twoTowerSqrt2Exponents ∪ Set.range (Real.exp ∘ twoTowerSqrt2Exponents)) := by
    ext z
    simp only [Set.mem_union, Set.mem_range, Set.mem_image, lamC, complexExpUnit,
      Units.val_mk0, Function.comp_apply]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨twoTowerSqrt2Exponents i, Or.inl ⟨i, rfl⟩, rfl⟩
      · exact ⟨Real.exp (twoTowerSqrt2Exponents i), Or.inr ⟨i, rfl⟩, Complex.ofReal_exp _⟩
    · rintro ⟨x, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, (Complex.ofReal_exp _).symm⟩
  rw [hset]
  exact (trdeg_adjoin_ofReal_le.trans (trdeg_twoTowerSqrt2_le_two_of_alg halg)).trans_lt
    (by norm_num)

/-- **Schanuel (`IsStrong complexExpUnit ⊥`) Refutes All Four Round 8 Targets:**
Because `IsStrong complexExpUnit ⊥` forces `0 ≤ predim complexExpUnit W` on every
finite-dimensional `ℚ`-subspace `W`, none of the four Round 8 falsification subspaces can occur
(with `LinearIndependent` completely automatic for `V_pipi`, `V_t2`, `V_twosqrt2`, and derived
inductively for `^4 π` via `schanuel_implies_not_int_tet4`). -/
theorem isStrong_bot_refutes_all_four_targets
    (hS : IsStrong complexExpUnit ⊥) :
    (¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) ∧
    Irrational (Real.pi ^ Real.pi) ∧
    (∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → PiTower.tetration (r : ℝ) 4 ≠ 2) ∧
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) := by
  have hnonneg : ∀ W : Submodule ℚ ℂ, FiniteDimensional ℚ W → 0 ≤ predim complexExpUnit W :=
    (isStrong_bot_iff_all_predim_nonneg complexExpUnit complexExpUnit_zero).mp hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact PiTower.schanuel_implies_not_int_tet4 (isStrong_bot_complex_iff_schanuel.mp hS)
  · rintro ⟨q, hq⟩
    have halg : IsAlgebraic ℚ (Real.pi ^ Real.pi) := by
      rw [← hq]; simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)
    haveI : FiniteDimensional ℚ V_pipi := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have h1 := hnonneg V_pipi inferInstance
    have h2 := (predim_V_pipi_le_neg_one halg).2
    omega
  · intro r hr hnonint htet4
    have halg : IsAlgebraic ℚ (PiTower.tetration (r : ℝ) 4) := by
      rw [htet4]; simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
    haveI : FiniteDimensional ℚ (V_t2 r) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have h1 := hnonneg (V_t2 r) inferInstance
    have h2 := (predim_V_t2_le_neg_one hr hnonint halg).2
    omega
  · rintro ⟨q, hq⟩
    have halg : IsAlgebraic ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) := by
      rw [← hq]; simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)
    haveI : FiniteDimensional ℚ V_twosqrt2 :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    have h1 := hnonneg V_twosqrt2 inferInstance
    have h2 := (predim_V_twosqrt2_le_neg_one halg).2
    omega

/-! ### Subsection 3.3: General Lock-1 Collapse Engine (`⊥ ≰_δ V_target` & `hull(⊥) = V_target`) -/

/-- **Local Lock-1 Collapse Engine inside `V_target`:**
Whenever `predim E V_target = -1` and every proper subspace `W < V_target` has `0 ≤ predim E W`,
`⊥` fails to be strong inside `V_target`, and `V_target` itself is the unique strong subspace
inside `V_target` — hence the unique minimal strong hull of `⊥` (and of every `U ≤ V_target`)
inside `V_target`. -/
theorem lock1_collapse_in_target {K : Type} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1)
    {V_target : Submodule ℚ K} [FiniteDimensional ℚ V_target]
    (hneg : predim E V_target = -1)
    (hprop : ∀ W : Submodule ℚ K, W < V_target → 0 ≤ predim E W) :
    ¬ StrongSub E ⊥ V_target ∧
      StrongSub E V_target V_target ∧
      (∀ U : Submodule ℚ K, U ≤ V_target → StrongSub E U V_target → U = V_target) ∧
      (∀ U : Submodule ℚ K, U ≤ V_target →
        ∃! H : Submodule ℚ K,
          U ≤ H ∧ StrongSub E H V_target ∧
          (∀ S : Submodule ℚ K, U ≤ S → StrongSub E S V_target → H ≤ S) ∧
          H = V_target) := by
  have hnot_bot : ¬ StrongSub E ⊥ V_target := by
    intro h
    have h1 := h.2 V_target inferInstance bot_le le_rfl
    rw [predim_bot E h0, hneg] at h1
    omega
  have huniq : ∀ U : Submodule ℚ K, U ≤ V_target → StrongSub E U V_target → U = V_target := by
    intro U hUV hSU
    by_contra hne
    have hlt : U < V_target := lt_of_le_of_ne hUV hne
    have hU_nonneg := hprop U hlt
    have hUV_le := hSU.2 V_target inferInstance hUV le_rfl
    rw [hneg] at hUV_le
    omega
  refine ⟨hnot_bot, strongSub_refl E V_target, huniq, fun U hUV => ?_⟩
  refine ⟨V_target, ⟨hUV, strongSub_refl E V_target, fun S _ hS => ?_, rfl⟩,
    fun H' ⟨_, hH'S, _, _⟩ => huniq H' hH'S.1 hH'S⟩
  rw [huniq S hS.1 hS]

/-- **Global Lock-1 Collapse Engine under Hyperplane Avoidance:**
If `V_target ≠ ⊥`, `predim E V_target = -1`, and every finite-dimensional `W` avoiding `V_target`
has `0 ≤ predim E W`, then:
1. `-1 ≤ predim E W` for ALL finite-dimensional `W ≤ K` (global lower bound `c = -1`).
2. `∀ W < V_target, 0 ≤ predim E W` (`⊥` fails to be strong both in `V_target` and globally).
3. `IsStrong E V_target` globally in `K`.
4. `V_target` is contained in EVERY globally strong subspace `S`, hence `minimalStrongHull(⊥) = V_target`,
   `predimDim(⊥) = -1`, and `V_target ⊆ predimCl(⊥)`. -/
theorem lock1_global_collapse_of_avoiding {K : Type} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {V_target : Submodule ℚ K} [FiniteDimensional ℚ V_target] (hne : V_target ≠ ⊥)
    (hneg : predim E V_target = -1)
    (havoid : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → ¬ V_target ≤ W → 0 ≤ predim E W) :
    ∃ hbd : (∀ W : Submodule ℚ K, FiniteDimensional ℚ W → (-1 : ℤ) ≤ predim E W),
      (∀ W : Submodule ℚ K, W < V_target → 0 ≤ predim E W) ∧
      ¬ StrongSub E ⊥ V_target ∧
      ¬ IsStrong E ⊥ ∧
      IsStrong E V_target ∧
      (∀ S : Submodule ℚ K, FiniteDimensional ℚ S → IsStrong E S → V_target ≤ S) ∧
      minimalStrongHull E h0 hadd hbd ⊥ = V_target ∧
      predimDim E h0 hadd hbd ⊥ = -1 ∧
      (V_target : Set K) ⊆ predimCl E h0 hadd hbd ⊥ := by
  have hbd : ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → (-1 : ℤ) ≤ predim E W := by
    intro W hW
    by_cases hVW : V_target ≤ W
    · obtain ⟨d₀, hd₀, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      let x : W := ⟨d₀, hVW hd₀⟩
      have hx0 : x ≠ 0 := fun h => hd₀_ne (congrArg Subtype.val h)
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl (ℚ ∙ x)
      let W' : Submodule ℚ K := C.map W.subtype
      have hW'le : W' ≤ W := Submodule.map_subtype_le W C
      have hd₀W' : d₀ ∉ W' := by
        rintro ⟨c, hcC, hc⟩
        have hcx : c = x := Subtype.ext hc
        have hmem : x ∈ (ℚ ∙ x) ⊓ C := ⟨Submodule.mem_span_singleton_self x, hcx ▸ hcC⟩
        rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
        exact hx0 hmem
      have hnot : ¬ V_target ≤ W' := fun h => hd₀W' (h hd₀)
      have hW'_fd : FiniteDimensional ℚ W' := Submodule.finiteDimensional_of_le hW'le
      have hpredW' : 0 ≤ predim E W' := havoid W' hW'_fd hnot
      have h1 := Submodule.finrank_add_eq_of_isCompl hC
      rw [finrank_span_singleton hx0] at h1
      have h3 : Module.finrank ℚ W' = Module.finrank ℚ C :=
        (Submodule.equivMapOfInjective W.subtype W.injective_subtype C).finrank_eq.symm
      have htr_le : trdegNat E W' ≤ trdegNat E W := trdegNat_mono E h0 hadd hW'le
      unfold predim at hpredW' ⊢
      omega
    · exact le_trans (by decide : (-1 : ℤ) ≤ 0) (havoid W hW hVW)
  have hprop : ∀ W : Submodule ℚ K, W < V_target → 0 ≤ predim E W := by
    intro W hlt
    have hW_fd : FiniteDimensional ℚ W := Submodule.finiteDimensional_of_le hlt.le
    exact havoid W hW_fd (not_le_of_gt hlt)
  have hnot_strongSub : ¬ StrongSub E ⊥ V_target := by
    intro h
    have h1 := h.2 V_target inferInstance bot_le le_rfl
    rw [predim_bot E h0, hneg] at h1
    omega
  have hnot_isStrong : ¬ IsStrong E ⊥ := by
    intro h
    have h1 := h V_target inferInstance bot_le
    rw [predim_bot E h0, hneg] at h1
    omega
  have hstrong_V : IsStrong E V_target := by
    intro W hW hVW
    rw [hneg]
    exact hbd W hW
  have hleast_V : ∀ S : Submodule ℚ K, FiniteDimensional ℚ S → IsStrong E S → V_target ≤ S := by
    intro S hS_fd hS_strong
    have hsup_fd : FiniteDimensional ℚ ↥(S ⊔ V_target) := Submodule.finiteDimensional_sup S V_target
    have hinf_fd : FiniteDimensional ℚ ↥(S ⊓ V_target) := Submodule.finiteDimensional_of_le inf_le_left
    have hS_sup : predim E S ≤ predim E (S ⊔ V_target) := hS_strong (S ⊔ V_target) hsup_fd le_sup_left
    have hsub := predim_submodular E h0 hadd S V_target
    have hinf_le : predim E (S ⊓ V_target) ≤ -1 := by omega
    by_contra hnot_le
    have hnot_V_inf : ¬ V_target ≤ S ⊓ V_target := fun h => hnot_le (h.trans inf_le_left)
    have hnonneg := havoid (S ⊓ V_target) hinf_fd hnot_V_inf
    omega
  have hhull_eq : minimalStrongHull E h0 hadd hbd ⊥ = V_target := by
    obtain ⟨_, _, _, _, hhull_least⟩ := minimalStrongHull_spec E h0 hadd hbd ⊥
    exact le_antisymm (hhull_least V_target inferInstance bot_le hstrong_V)
      (hleast_V (minimalStrongHull E h0 hadd hbd ⊥)
        (minimalStrongHull_spec E h0 hadd hbd ⊥).1
        (minimalStrongHull_spec E h0 hadd hbd ⊥).2.2.1)
  have hdim_eq : predimDim E h0 hadd hbd ⊥ = -1 := by
    unfold predimDim
    rw [hhull_eq, hneg]
  have hcl_sub : (V_target : Set K) ⊆ predimCl E h0 hadd hbd ⊥ := by
    rw [← hhull_eq]
    exact minimalStrongHull_le_predimClSubmodule E h0 hadd hbd ⊥
  exact ⟨hbd, hprop, hnot_strongSub, hnot_isStrong, hstrong_V, hleast_V, hhull_eq, hdim_eq, hcl_sub⟩

private theorem predim_avoiding_of_zilber_qbar {K : Type} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (D₀ : Submodule ℚ K)
    (hpred : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) :
    ∀ W : Submodule ℚ K, FiniteDimensional ℚ W → ¬ D₀ ≤ W → 0 ≤ predim E W := by
  intro W hW hnot
  have hZ := hpred W hW hnot
  unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar at hZ
  rw [trdeg_adjoin_algCl_eq, ← Module.finrank_eq_rank ℚ W, ← expGraph_eq_expGraphSet] at hZ
  exact (zero_le_predim_iff E h0 hadd W).mpr hZ

/-! ### Subsection 3.4: Concrete Lock-1 Collapse for All Four Round 8 Targets -/

/-- **Target 1 Concrete Lock-1 Collapse (`^4 π_K = N`):**
For every `N ≥ 2`, there exists a countable algebraically closed char-0 exponential field `(K, E)`
realizing `^4 π_K = N` on the 5-dimensional subspace `D₀` where `predim E D₀ = -1`, `0 ≤ predim E W`
for all `W < D₀`, `⊥` fails to be strong, and `D₀` itself is the unique minimal strong hull of `⊥`
(both inside `D₀` and globally in `K`). -/
theorem lock1_predim_collapse_tet4 (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (D₀ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ 2 = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      Module.finrank ℚ D₀ = 5 ∧
      predim E D₀ = -1 ∧
      (∀ W : Submodule ℚ K, W < D₀ → 0 ≤ predim E W) ∧
      ¬ StrongSub E ⊥ D₀ ∧
      ¬ IsStrong E ⊥ ∧
      IsStrong E D₀ ∧
      (∀ U : Submodule ℚ K, U ≤ D₀ → StrongSub E U D₀ → U = D₀) ∧
      (∀ S : Submodule ℚ K, FiniteDimensional ℚ S → IsStrong E S → D₀ ≤ S) := by
  obtain ⟨K, i1, i2, i3, i4, E, i_K, g, D₀, h0, hadd, hsurj, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core 2 N (by omega)
  let ℓ : K := g 0
  let π_K : K := g 1
  let w₂ : K := g 2
  let w₃ : K := g 3
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by simpa [towerY, towerEv, towerXn, π_K] using hEv 0
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 1
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = w₂ := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K, w₂] using hEv 2
  have hE3 : ((E (w₂ * ℓ) : Kˣ) : K) = w₃ := by
    simpa [towerY, towerEv, towerXn, ℓ, w₂, w₃] using hEv 3
  have hE4 : ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) := by
    simpa [towerY, towerEv, towerXn, ℓ, w₃] using hEv 4
  have hrank : Module.finrank ℚ D₀ = 5 := by
    rw [hD, finrank_span_eq_card hy_ind, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hD_ne : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨towerY i_K g 0, hD ▸ Submodule.subset_span ⟨0, rfl⟩, hy_ind.ne_zero 0⟩
  have htr_le : Algebra.trdeg ℚ ↥(expFieldGen E D₀) ≤ ((4 : ℕ) : Cardinal) := by
    rw [hD, expFieldGen_span_trdeg_eq E h0 hadd]
    let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
    have hialg : IsAlgebraic ℚ i_K :=
      IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi]; exact isAlgebraic_one.neg)
    have halg : ∀ x ∈ Set.range (towerY i_K g) ∪
        Set.range (fun j => ((E (towerY i_K g j) : Kˣ) : K)), IsAlgebraic ↥G x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j <;> simp only [towerY, towerXn, Nat.reduceEqDiff, ↓reduceDIte, Nat.lt_irrefl]
        · exact (hialg.tower_top _).mul (isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨g 1, IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩⟩)
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨g 0, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨_, G.mul_mem (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
              (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨_, G.mul_mem (IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩)
              (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨_, G.mul_mem (IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩)
              (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)⟩
      · dsimp only
        rw [hEv]
        fin_cases j <;> simp only [towerEv, towerXn, Nat.reduceEqDiff, ↓reduceDIte, Nat.lt_irrefl]
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨-1, G.neg_mem G.one_mem⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨g 1, IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨g 2, IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨g 3, IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨_, G.intCast_mem N⟩
    exact (trdeg_adjoin_le_of_forall_isAlgebraic G halg).trans
      ((trdeg_adjoin_le_card (Set.range g)).trans (by simpa using Cardinal.mk_range_le (f := g)))
  have htr_ge : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥(expFieldGen E D₀) := by
    let D' : Submodule ℚ K := Submodule.span ℚ (Set.range (fun j : Fin 4 => towerY i_K g j.castSucc))
    have hli4 : LinearIndependent ℚ (fun j : Fin 4 => towerY i_K g j.castSucc) :=
      hy_ind.comp Fin.castSucc (Fin.castSucc_injective 4)
    have hrank4 : Module.finrank ℚ D' = 4 := by
      rw [finrank_span_eq_card hli4, Fintype.card_fin]
    have : FiniteDimensional ℚ D' := Module.finite_of_finrank_pos (by omega)
    have hD'_le : D' ≤ D₀ := by
      rw [hD, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.castSucc, rfl⟩
    have hnot : ¬ D₀ ≤ D' := by
      intro h
      have h54 := Submodule.finrank_mono h
      rw [hrank, hrank4] at h54
      omega
    have hZ := predim_avoiding_of_zilber_qbar E h0 hadd D₀ hpred D' inferInstance hnot
    rw [zero_le_predim_iff E h0 hadd D', hrank4] at hZ
    exact hZ.trans (trdeg_le_of_injective (IntermediateField.inclusion (expFieldGen_mono E hD'_le))
      (IntermediateField.inclusion_injective _))
  have hneg : predim E D₀ = -1 := by
    rw [predim_eq_neg_one_iff E h0 hadd D₀, hrank]
    have heq4 : Algebra.trdeg ℚ ↥(expFieldGen E D₀) = ((4 : ℕ) : Cardinal) :=
      le_antisymm htr_le htr_ge
    rw [heq4]
    norm_num
  have havoid := predim_avoiding_of_zilber_qbar E h0 hadd D₀ hpred
  obtain ⟨_, hprop, hnot_sub, hnot_glob, hstrong_D, hleast_D, _, _, _⟩ :=
    lock1_global_collapse_of_avoiding E h0 hadd hD_ne hneg havoid
  have huniq := (lock1_collapse_in_target E h0 hneg hprop).2.2.1
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, D₀, h0, hadd, hsurj, hi, hπ,
    hE0, hE1, hE2, hE3, hE4, hrank, hneg, hprop, hnot_sub, hnot_glob, hstrong_D, huniq, hleast_D⟩

/-- **Target 2 Concrete Lock-1 Collapse (`π_K ^ π_K = N`):**
For every `N ≥ 2`, there exists a countable algebraically closed char-0 exponential field `(K, E)`
realizing `π_K ^ π_K = N` on the 3-dimensional subspace `D₀ = span_ℚ {i_K π_K, ℓ, π_K ℓ}` where
`predim E D₀ = -1`, `0 ≤ predim E W` for all `W < D₀`, `⊥` fails to be strong, and `D₀` itself
is the unique minimal strong hull of `⊥`. -/
theorem lock1_predim_collapse_pipi (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ : K) (D₀ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ 2 = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = (N : K) ∧
      Module.finrank ℚ D₀ = 3 ∧
      predim E D₀ = -1 ∧
      (∀ W : Submodule ℚ K, W < D₀ → 0 ≤ predim E W) ∧
      ¬ StrongSub E ⊥ D₀ ∧
      ¬ IsStrong E ⊥ ∧
      IsStrong E D₀ ∧
      (∀ U : Submodule ℚ K, U ≤ D₀ → StrongSub E U D₀ → U = D₀) ∧
      (∀ S : Submodule ℚ K, FiniteDimensional ℚ S → IsStrong E S → D₀ ≤ S) := by
  obtain ⟨K, i1, i2, i3, i4, E, i_K, g, D₀, h0, hadd, hsurj, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core 0 N (by omega)
  let ℓ : K := g 0
  let π_K : K := g 1
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by simpa [towerY, towerEv, towerXn, π_K] using hEv 0
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 1
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = (N : K) := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 2
  have hrank : Module.finrank ℚ D₀ = 3 := by
    rw [hD, finrank_span_eq_card hy_ind, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hD_ne : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨towerY i_K g 0, hD ▸ Submodule.subset_span ⟨0, rfl⟩, hy_ind.ne_zero 0⟩
  have htr_le : Algebra.trdeg ℚ ↥(expFieldGen E D₀) ≤ ((2 : ℕ) : Cardinal) := by
    rw [hD, expFieldGen_span_trdeg_eq E h0 hadd]
    let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
    have hialg : IsAlgebraic ℚ i_K :=
      IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi]; exact isAlgebraic_one.neg)
    have halg : ∀ x ∈ Set.range (towerY i_K g) ∪
        Set.range (fun j => ((E (towerY i_K g j) : Kˣ) : K)), IsAlgebraic ↥G x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j <;> simp only [towerY, towerXn, Nat.reduceEqDiff, ↓reduceDIte, Nat.lt_irrefl]
        · exact (hialg.tower_top _).mul (isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨g 1, IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩⟩)
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨g 0, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨_, G.mul_mem (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)
              (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)⟩
      · dsimp only
        rw [hEv]
        fin_cases j <;> simp only [towerEv, towerXn, Nat.reduceEqDiff, ↓reduceDIte, Nat.lt_irrefl]
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨-1, G.neg_mem G.one_mem⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K)
            ⟨g 1, IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩⟩
        · exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨_, G.intCast_mem N⟩
    exact (trdeg_adjoin_le_of_forall_isAlgebraic G halg).trans
      ((trdeg_adjoin_le_card (Set.range g)).trans (by simpa using Cardinal.mk_range_le (f := g)))
  have htr_ge : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥(expFieldGen E D₀) := by
    let D' : Submodule ℚ K := Submodule.span ℚ (Set.range (fun j : Fin 2 => towerY i_K g j.castSucc))
    have hli2 : LinearIndependent ℚ (fun j : Fin 2 => towerY i_K g j.castSucc) :=
      hy_ind.comp Fin.castSucc (Fin.castSucc_injective 2)
    have hrank2 : Module.finrank ℚ D' = 2 := by
      rw [finrank_span_eq_card hli2, Fintype.card_fin]
    have : FiniteDimensional ℚ D' := Module.finite_of_finrank_pos (by omega)
    have hD'_le : D' ≤ D₀ := by
      rw [hD, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.castSucc, rfl⟩
    have hnot : ¬ D₀ ≤ D' := by
      intro h
      have h32 := Submodule.finrank_mono h
      rw [hrank, hrank2] at h32
      omega
    have hZ := predim_avoiding_of_zilber_qbar E h0 hadd D₀ hpred D' inferInstance hnot
    rw [zero_le_predim_iff E h0 hadd D', hrank2] at hZ
    exact hZ.trans (trdeg_le_of_injective (IntermediateField.inclusion (expFieldGen_mono E hD'_le))
      (IntermediateField.inclusion_injective _))
  have hneg : predim E D₀ = -1 := by
    rw [predim_eq_neg_one_iff E h0 hadd D₀, hrank]
    have heq2 : Algebra.trdeg ℚ ↥(expFieldGen E D₀) = ((2 : ℕ) : Cardinal) :=
      le_antisymm htr_le htr_ge
    rw [heq2]
    norm_num
  have havoid := predim_avoiding_of_zilber_qbar E h0 hadd D₀ hpred
  obtain ⟨_, hprop, hnot_sub, hnot_glob, hstrong_D, hleast_D, _, _, _⟩ :=
    lock1_global_collapse_of_avoiding E h0 hadd hD_ne hneg havoid
  have huniq := (lock1_collapse_in_target E h0 hneg hprop).2.2.1
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, D₀, h0, hadd, hsurj, hi, hπ,
    hE0, hE1, hE2, hrank, hneg, hprop, hnot_sub, hnot_glob, hstrong_D, huniq, hleast_D⟩

/-- **Target 3 Concrete Lock-1 Collapse (`^4_λ r = N`, including `N = 2`):**
For every non-integer rational `r > 1` and every `N ≥ 2`, there exists a countable algebraically
closed char-0 exponential field `(K, E)` realizing `^4_λ r = N` on `T_r = span_ℚ {λ, β λ, γ λ}`
where `predim E T_r = -1`, `0 ≤ predim E W` for all `W < T_r`, `⊥` fails to be strong, and
`T_r` itself is the unique minimal strong hull of `⊥`. -/
theorem lock1_predim_collapse_t2 (r : ℚ) (hr : 1 < r) (hnint : ¬ ∃ m : ℤ, r = (m : ℚ))
    (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (lam β γ : K) (T_r : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      Module.finrank ℚ T_r = 3 ∧
      predim E T_r = -1 ∧
      (∀ W : Submodule ℚ K, W < T_r → 0 ≤ predim E W) ∧
      ¬ StrongSub E ⊥ T_r ∧
      ¬ IsStrong E ⊥ ∧
      IsStrong E T_r ∧
      (∀ U : Submodule ℚ K, U ≤ T_r → StrongSub E U T_r → U = T_r) ∧
      (∀ S : Submodule ℚ K, FiniteDimensional ℚ S → IsStrong E S → T_r ≤ S) := by
  obtain ⟨K, i1, i2, i3, i4, E, _τ, lam, β, γ, T_r, t, h0, hadd, hsurj, _hτ, hβ, hβirr, hγ,
    ht0, ht1, ht2, hE1, hE2, hE3, hE4, hli, hspan, _hker, hpred⟩ :=
    PiTower.FrozenRound4.frozen_R4_1b r hr hnint N hN
  have hrank : Module.finrank ℚ T_r = 3 :=
    PiTower.AsymmetricGelfondAndBarrierLw.finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ T_r := Module.finite_of_finrank_pos (by omega)
  have hT_ne : T_r ≠ ⊥ := ne_bot_of_linearIndependent_subtype hli
  have havoid := predim_avoiding_of_zilber_qbar E h0 hadd T_r hpred
  let lamt : Fin 3 → K := fun j => (t j : K)
  have hlit : LinearIndependent ℚ lamt := hli.map' T_r.subtype T_r.ker_subtype
  have htr_le : Algebra.trdeg ℚ ↥(expFieldGen E T_r) ≤ ((2 : ℕ) : Cardinal) := by
    rw [hspan, expFieldGen_span_trdeg_eq E h0 hadd lamt]
    let g : Fin 2 → K := ![lam, γ]
    let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
    have hlamG : lam ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hγG : γ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
      isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
    have hβG : IsAlgebraic ↥G β := hβ.tower_top ↥G
    have halg : ∀ x ∈ Set.range lamt ∪ Set.range (fun i => ((E (lamt i) : Kˣ) : K)),
        IsAlgebraic ↥G x := by
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · fin_cases j
        · change IsAlgebraic ↥G (t 0 : K); rw [ht0]; exact hmemAlg _ hlamG
        · change IsAlgebraic ↥G (t 1 : K); rw [ht1]; exact hβG.mul (hmemAlg _ hlamG)
        · change IsAlgebraic ↥G (t 2 : K); rw [ht2]; exact hmemAlg _ (G.mul_mem hγG hlamG)
      · fin_cases j
        · change IsAlgebraic ↥G ((E (t 0 : K) : Kˣ) : K); rw [ht0, hE1]
          exact hmemAlg _ (SubfieldClass.ratCast_mem G r)
        · change IsAlgebraic ↥G ((E (t 1 : K) : Kˣ) : K); rw [ht1, hE3]
          exact hmemAlg _ hγG
        · change IsAlgebraic ↥G ((E (t 2 : K) : Kˣ) : K); rw [ht2, hE4]
          exact hmemAlg _ (G.intCast_mem N)
    exact (trdeg_adjoin_le_of_forall_isAlgebraic G halg).trans
      ((trdeg_adjoin_le_card (Set.range g)).trans (by simpa using Cardinal.mk_range_le (f := g)))
  have htr_ge : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥(expFieldGen E T_r) := by
    let T' : Submodule ℚ K := Submodule.span ℚ (Set.range (fun j : Fin 2 => lamt j.castSucc))
    have hli2 : LinearIndependent ℚ (fun j : Fin 2 => lamt j.castSucc) :=
      hlit.comp Fin.castSucc (Fin.castSucc_injective 2)
    have hrank2 : Module.finrank ℚ T' = 2 := by
      rw [finrank_span_eq_card hli2, Fintype.card_fin]
    have : FiniteDimensional ℚ T' := Module.finite_of_finrank_pos (by omega)
    have hT'_le : T' ≤ T_r := by
      rw [hspan, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.castSucc, rfl⟩
    have hnot : ¬ T_r ≤ T' := by
      intro h
      have h32 := Submodule.finrank_mono h
      rw [hrank, hrank2] at h32
      omega
    have hZ := havoid T' inferInstance hnot
    rw [zero_le_predim_iff E h0 hadd T', hrank2] at hZ
    exact hZ.trans (trdeg_le_of_injective (IntermediateField.inclusion (expFieldGen_mono E hT'_le))
      (IntermediateField.inclusion_injective _))
  have hneg : predim E T_r = -1 := by
    rw [predim_eq_neg_one_iff E h0 hadd T_r, hrank]
    have heq2 : Algebra.trdeg ℚ ↥(expFieldGen E T_r) = ((2 : ℕ) : Cardinal) :=
      le_antisymm htr_le htr_ge
    rw [heq2]
    norm_num
  obtain ⟨_, hprop, hnot_sub, hnot_glob, hstrong_T, hleast_T, _, _, _⟩ :=
    lock1_global_collapse_of_avoiding E h0 hadd hT_ne hneg havoid
  have huniq := (lock1_collapse_in_target E h0 hneg hprop).2.2.1
  exact ⟨K, i1, i2, i3, i4, E, lam, β, γ, T_r, h0, hadd, hsurj, hβ, hβirr, hγ,
    hE1, hE2, hE3, hE4, hrank, hneg, hprop, hnot_sub, hnot_glob, hstrong_T, huniq, hleast_T⟩

private theorem twosqrt2_rat_trdeg_lift_aux
    {B Ω : Type} [Field B] [CharZero B] [Field Ω] [Algebra B Ω]
    (toC : Ω →+* ℂ) (toC_inj : Function.Injective toC)
    (toC_rat : ∀ q : ℚ, toC (algebraMap B Ω (algebraMap ℚ B q)) = (q : ℂ))
    (toC_nat : ∀ n : ℕ, toC (n : Ω) = (n : ℂ))
    [Algebra ℚ B]
    (gen : Fin 4 → ℂ) (genΩ : Fin 4 → Ω)
    (hgenΩ_eq : ∀ r : Fin 4, toC (genΩ r) = gen r)
    (φ : Frac4 B →ₐ[B] Ω)
    (hφ_X : ∀ i : Fin 4, φ (algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X i)) = genΩ i)
    (αC : ℂ) (αB : B) (hαB_eq : toC (algebraMap B Ω αB) = αC)
    (hαB : ∀ c : ℚ, (c : B) ≠ αB)
    {k : ℕ} (hk_lt : k < 4)
    (q : Fin k → Fin 4 → ℚ) (hq_li : LinearIndependent ℚ q)
    (hT' : k = 3 → ∃ s, q s 0 ≠ 0)
    (m : ℕ) (hm_pos : 0 < m)
    (a : Fin k → Fin 4 → ℤ)
    (ha : ∀ s j, (a s j : ℚ) = (m : ℚ) * q s j)
    (c : Fin k → B) (hc : ∀ s, c s ≠ 0)
    (hc_eq : ∀ s, toC (algebraMap B Ω (c s)) = (2 : ℂ) ^ (a s 1) * (6 : ℂ) ^ (a s 3))
    (y_C : Fin 4 → ℂ)
    (hy_C : y_C = ![gen 1, gen 0, αC * gen 0, gen 2 * gen 0])
    (bW_Ω : Fin k → Ω)
    (hv_sum : ∀ s : Fin k, toC (bW_Ω s) = ∑ j : Fin 4, (q s j : ℂ) * y_C j)
    (E_Ω : Fin k → Ω)
    (hE_eq : ∀ s : Fin k, toC (E_Ω s) ^ m = (2 : ℂ) ^ (a s 1) * gen 2 ^ (a s 2) * (6 : ℂ) ^ (a s 3))
    (L_W : IntermediateField B Ω)
    (hbW_in_L : ∀ s : Fin k, (m : Ω) * bW_Ω s ∈ L_W)
    (hE_in_L : ∀ s : Fin k, E_Ω s ^ m ∈ L_W) :
    (k : Cardinal) ≤ Algebra.trdeg B ↥L_W := by
  have hφ_int : ∀ z : ℤ, toC (φ (z : Frac4 B)) = (z : ℂ) := by
    intro z
    rw [map_intCast φ z, map_intCast toC z]
  have hφ_alg : ∀ u : B, φ (algebraMap B (Frac4 B) u) = algebraMap B Ω u := fun u => φ.commutes u
  refine rat_trdeg_of_lift hαB hk_lt q hq_li hT' m hm_pos a ha c hc φ L_W ?_ ?_
  · intro s
    have hEq : φ ((a s 0 : Frac4 B) *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 1) +
          (a s 1 : Frac4 B) *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 0) +
          (a s 2 : Frac4 B) * algebraMap B (Frac4 B) αB *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 0) +
          (a s 3 : Frac4 B) *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 2) *
            algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 0)) =
        (m : Ω) * bW_Ω s := by
      apply toC_inj
      simp only [map_add, map_mul, hφ_X, hφ_alg, hφ_int, hgenΩ_eq, hαB_eq, toC_nat]
      change (a s 0 : ℂ) * gen 1 + (a s 1 : ℂ) * gen 0 + (a s 2 : ℂ) * αC * gen 0 +
        (a s 3 : ℂ) * gen 2 * gen 0 = (m : ℂ) * toC (bW_Ω s)
      rw [hv_sum, Fin.sum_univ_four, hy_C]
      have haC : ∀ j : Fin 4, (a s j : ℂ) = (m : ℂ) * (q s j : ℂ) := by
        intro j; exact_mod_cast ha s j
      rw [haC 0, haC 1, haC 2, haC 3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hEq]
    exact hbW_in_L s
  · intro s
    have hEq : φ (algebraMap B (Frac4 B) (c s) *
          (algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X 2)) ^ (a s 2)) =
        E_Ω s ^ m := by
      apply toC_inj
      simp only [map_mul, map_zpow₀, map_pow, hφ_alg, hφ_X, hgenΩ_eq, hc_eq]
      rw [hE_eq s]
      exact mul_right_comm ((2 : ℂ) ^ (a s 1)) ((6 : ℂ) ^ (a s 3)) (gen 2 ^ (a s 2))
    rw [hEq]
    exact hE_in_L s

private theorem twosqrt2_yC_linearIndependent
    (B₀ : IntermediateField ℚ ℂ) (gen : Fin 4 → ℂ)
    (hgen : AlgebraicIndependent ↥B₀ gen)
    (αC : ℂ) (hαC_B₀ : αC ∈ B₀) (hαC_irr : ∀ q : ℚ, (q : ℂ) ≠ αC) :
    LinearIndependent ℚ ![gen 1, gen 0, αC * gen 0, gen 2 * gen 0] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : (c 0 : ℂ) * gen 1 + ((c 1 : ℂ) + (c 2 : ℂ) * αC + (c 3 : ℂ) * gen 2) * gen 0 = 0 := by
    have h1 : ∑ j : Fin 4, c j • ![gen 1, gen 0, αC * gen 0, gen 2 * gen 0] j = 0 := hc
    rw [Fin.sum_univ_four] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Rat.smul_def] at h1
    linear_combination h1
  let a₀ : ↥B₀ := ⟨(c 0 : ℂ), SubfieldClass.ratCast_mem B₀ _⟩
  let a₁₂ : ↥B₀ := ⟨(c 1 : ℂ) + (c 2 : ℂ) * αC,
    B₀.add_mem (SubfieldClass.ratCast_mem B₀ _)
      (B₀.mul_mem (SubfieldClass.ratCast_mem B₀ _) hαC_B₀)⟩
  let a₃ : ↥B₀ := ⟨(c 3 : ℂ), SubfieldClass.ratCast_mem B₀ _⟩
  let P_lin : MvPolynomial (Fin 4) ↥B₀ :=
    MvPolynomial.monomial (Finsupp.single 1 1) a₀ +
    MvPolynomial.monomial (Finsupp.single 0 1) a₁₂ +
    MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 0 1) a₃
  have hP_eval : MvPolynomial.aeval gen P_lin = 0 := by
    simp only [P_lin, map_add, MvPolynomial.aeval_monomial,
      Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ b₁ b₂ => pow_add _ b₁ b₂),
      Finsupp.prod_single_index, pow_zero, pow_one, add_zero, one_mul, a₀, a₁₂, a₃]
    change (c 0 : ℂ) * gen 1 + ((c 1 : ℂ) + (c 2 : ℂ) * αC) * gen 0 +
      (c 3 : ℂ) * (gen 2 * gen 0) = 0
    linear_combination hsum
  have hP_zero : P_lin = 0 := (algebraicIndependent_iff.mp hgen) P_lin hP_eval
  have hne10 : Finsupp.single (1 : Fin 4) 1 ≠ Finsupp.single 0 1 := fun h => by
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h; simp at this
  have hne120 : Finsupp.single (1 : Fin 4) 1 ≠ Finsupp.single 2 1 + Finsupp.single 0 1 := fun h => by
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h; simp at this
  have hne020 : Finsupp.single (0 : Fin 4) 1 ≠ Finsupp.single 2 1 + Finsupp.single 0 1 := fun h => by
    have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h; simp at this
  have hc0 : c 0 = 0 := by
    have hcoeff := congrArg (fun P : MvPolynomial (Fin 4) ↥B₀ => P.coeff (Finsupp.single 1 1)) hP_zero
    simp only [P_lin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero,
      hne10.symm, hne120.symm, ↓reduceIte, add_zero] at hcoeff
    exact Rat.cast_eq_zero.mp (congrArg Subtype.val hcoeff)
  have hc3 : c 3 = 0 := by
    have hcoeff := congrArg (fun P : MvPolynomial (Fin 4) ↥B₀ =>
      P.coeff (Finsupp.single 2 1 + Finsupp.single 0 1)) hP_zero
    simp only [P_lin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero,
      hne120, hne020, ↓reduceIte, zero_add] at hcoeff
    exact Rat.cast_eq_zero.mp (congrArg Subtype.val hcoeff)
  have h12 : (c 1 : ℂ) + (c 2 : ℂ) * αC = 0 := by
    have hcoeff := congrArg (fun P : MvPolynomial (Fin 4) ↥B₀ => P.coeff (Finsupp.single 0 1)) hP_zero
    simp only [P_lin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero,
      hne10, hne020.symm, ↓reduceIte, zero_add, add_zero] at hcoeff
    exact congrArg Subtype.val hcoeff
  have hc2 : c 2 = 0 := by
    by_contra h2
    have h2C : (c 2 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h2
    apply hαC_irr (-(c 1 / c 2))
    push_cast
    field_simp [h2C]
    linear_combination -h12
  have hc1 : c 1 = 0 := by
    rw [hc2, Rat.cast_zero, zero_mul, add_zero] at h12
    exact Rat.cast_eq_zero.mp h12
  intro i; fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

private theorem twosqrt2_trdeg_le_two
    {K : Type} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (ℓ α γ : K) (hα_sq : α ^ 2 = 2)
    (hEℓ : ((E ℓ : Kˣ) : K) = 2)
    (hEαℓ : ((E (α * ℓ) : Kˣ) : K) = γ)
    (hEγℓ : ((E (γ * ℓ) : Kˣ) : K) = 6) :
    Algebra.trdeg ℚ ↥(expFieldGen E (Submodule.span ℚ (Set.range ![ℓ, α * ℓ, γ * ℓ]))) ≤
      ((2 : ℕ) : Cardinal) := by
  let tK : Fin 3 → K := ![ℓ, α * ℓ, γ * ℓ]
  rw [expFieldGen_span_trdeg_eq E h0 hadd tK]
  let g2 : Fin 2 → K := ![ℓ, γ]
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g2)
  have hℓG : ℓ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγG : γ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hα_alg : IsAlgebraic ℚ α :=
    IsAlgebraic.of_pow (n := 2) two_pos
      (by rw [hα_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) (2 : ℚ))
  have halg : ∀ x ∈ Set.range tK ∪ Set.range (fun i => ((E (tK i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · change IsAlgebraic ↥G ℓ
        exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨ℓ, hℓG⟩
      · change IsAlgebraic ↥G (α * ℓ)
        exact (hα_alg.tower_top ↥G).mul (isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨ℓ, hℓG⟩)
      · change IsAlgebraic ↥G (γ * ℓ)
        exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨_, G.mul_mem hγG hℓG⟩
    · fin_cases j
      · change IsAlgebraic ↥G ((E ℓ : Kˣ) : K); rw [hEℓ]
        exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨2, G.natCast_mem 2⟩
      · change IsAlgebraic ↥G ((E (α * ℓ) : Kˣ) : K); rw [hEαℓ]
        exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨γ, hγG⟩
      · change IsAlgebraic ↥G ((E (γ * ℓ) : Kˣ) : K); rw [hEγℓ]
        exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨6, G.natCast_mem 6⟩
  exact (trdeg_adjoin_le_of_forall_isAlgebraic G halg).trans
    ((trdeg_adjoin_le_card (Set.range g2)).trans (by simpa using Cardinal.mk_range_le (f := g2)))

private theorem twosqrt2_trdeg_ge_two
    {K : Type} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (tK : Fin 3 → K) (htK_li : LinearIndependent ℚ tK)
    (hrank_T : Module.finrank ℚ (Submodule.span ℚ (Set.range tK)) = 3)
    (hpred_avoid : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V →
      ¬ Submodule.span ℚ (Set.range tK) ≤ V → 0 ≤ predim E V) :
    ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥(expFieldGen E (Submodule.span ℚ (Set.range tK))) := by
  let T' : Submodule ℚ K := Submodule.span ℚ (Set.range (fun j : Fin 2 => tK j.castSucc))
  have hli2 : LinearIndependent ℚ (fun j : Fin 2 => tK j.castSucc) :=
    htK_li.comp Fin.castSucc (Fin.castSucc_injective 2)
  have hrank2 : Module.finrank ℚ T' = 2 := by
    rw [finrank_span_eq_card hli2, Fintype.card_fin]
  have : FiniteDimensional ℚ T' := Module.finite_of_finrank_pos (by omega)
  have hT'_le : T' ≤ Submodule.span ℚ (Set.range tK) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.castSucc, rfl⟩
  have hnot : ¬ Submodule.span ℚ (Set.range tK) ≤ T' := by
    intro h
    have h32 := Submodule.finrank_mono h
    rw [hrank_T, hrank2] at h32
    omega
  have hZ := hpred_avoid T' inferInstance hnot
  rw [zero_le_predim_iff E h0 hadd T', hrank2] at hZ
  exact hZ.trans (trdeg_le_of_injective (IntermediateField.inclusion (expFieldGen_mono E hT'_le))
    (IntermediateField.inclusion_injective _))

private theorem twosqrt2_elafield_predim_avoiding
    (P₀ : PartialExpSubfield)
    (gen : Fin 4 → ℂ)
    (hgen : AlgebraicIndependent ↥(algCl (⊥ : IntermediateField ℚ ℂ)) gen)
    (hB₀_le_Ω : algCl (⊥ : IntermediateField ℚ ℂ) ≤ P₀.F)
    (hgen_mem : ∀ r : Fin 4, gen r ∈ P₀.F)
    (αC : ℂ) (hαC_Ω : αC ∈ P₀.F) (hαC_B₀ : αC ∈ algCl (⊥ : IntermediateField ℚ ℂ))
    (hαC_irr : ∀ q : ℚ, (q : ℂ) ≠ αC)
    (y_C : Fin 4 → ℂ) (hy_C_eq : y_C = ![gen 1, gen 0, αC * gen 0, gen 2 * gen 0])
    (hy_ind : LinearIndependent ℚ y_C)
    (hD₀_eq : P₀.D = Submodule.span ℚ (Set.range y_C))
    (ev_C : Fin 4 → ℂ) (hev_C_eq : ev_C = ![1, 2, gen 2, 6])
    (hy_P₀ : ∀ j : Fin 4, y_C j ∈ P₀.D)
    (hE₀_y : ∀ j : Fin 4, ((P₀.E ⟨y_C j, hy_P₀ j⟩ : ℂˣ) : ℂ) = ev_C j)
    (tK : Fin 3 → ↥(elaField P₀))
    (htK_val : ∀ i : Fin 3, (tK i : ℂ) = y_C i.succ) :
    ∀ V : Submodule ℚ ↥(elaField P₀), FiniteDimensional ℚ V →
      ¬ Submodule.span ℚ (Set.range tK) ≤ V → 0 ≤ predim (elaExp P₀) V := by
  classical
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  let Ω_sub : IntermediateField ℚ ℂ := P₀.F
  let D₀ : Submodule ℚ ℂ := P₀.D
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  let E : K → Kˣ := elaExp P₀
  have h0 : E 0 = 1 := elaExp_zero P₀
  have hadd : ∀ a b : K, E (a + b) = E a * E b := elaExp_add P₀
  have hD₀_le : ∀ x ∈ D₀, x ∈ Ω_sub := P₀.hD_le
  let bD₀ : Module.Basis (Fin 4) ℚ D₀ :=
    (Module.Basis.span hy_ind).map (LinearEquiv.ofEq _ _ hD₀_eq.symm)
  have hbD₀_apply : ∀ j : Fin 4, (bD₀ j : ℂ) = y_C j := by
    intro j; simp [bD₀, Module.Basis.span_apply]
  let B₀_in_Ω : IntermediateField ℚ ↥Ω_sub := B₀.comap Ω_sub.val
  have hB₀_in_Ω_alg : Algebra.IsAlgebraic ℚ ↥B₀_in_Ω := by
    constructor
    intro x
    have hx : (x : ℂ) ∈ B₀ := x.2
    have hx_alg : IsAlgebraic ℚ (x : ℂ) :=
      ((mem_algCl_iff ⊥ (x : ℂ)).mp hx).restrictScalars ℚ
    rcases hx_alg with ⟨p, hp_ne, hp_eval⟩
    refine ⟨p, hp_ne, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have h1 := Polynomial.aeval_algHom_apply (Ω_sub.val.comp B₀_in_Ω.val) x p
    change (Ω_sub.val.comp B₀_in_Ω.val) (Polynomial.aeval x p) = 0
    rw [← h1]
    exact hp_eval
  let eB₀ : ↥B₀ ≃ₐ[ℚ] ↥B₀_in_Ω :=
    { toFun := fun x => ⟨⟨x.1, hB₀_le_Ω x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let genΩ : Fin 4 → ↥Ω_sub := fun r => ⟨gen r, hgen_mem r⟩
  have hgenΩ_ind : AlgebraicIndependent ↥B₀_in_Ω genΩ := by
    rw [algebraicIndependent_iff]
    intro P hP
    let P_B₀ : MvPolynomial (Fin 4) ↥B₀ := MvPolynomial.map eB₀.symm.toRingHom P
    have hPB0 : P_B₀ = 0 := by
      apply (algebraicIndependent_iff.mp hgen) P_B₀
      let lhsH : MvPolynomial (Fin 4) ↥B₀_in_Ω →+* ℂ :=
        (MvPolynomial.aeval gen).toRingHom.comp (MvPolynomial.map eB₀.symm.toRingHom)
      let rhsH : MvPolynomial (Fin 4) ↥B₀_in_Ω →+* ℂ :=
        Ω_sub.val.toRingHom.comp (MvPolynomial.aeval genΩ).toRingHom
      have hheq : lhsH = rhsH := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [lhsH, rhsH, eB₀]
        · intro i; simp [lhsH, rhsH, genΩ]
      have h1 := congrArg (fun f => f P) hheq
      change MvPolynomial.aeval gen P_B₀ = ((MvPolynomial.aeval genΩ P : ↥Ω_sub) : ℂ) at h1
      rw [h1, hP]
      rfl
    exact MvPolynomial.map_injective eB₀.symm.toRingHom eB₀.symm.injective
      (by simpa [P_B₀] using hPB0)
  let φ : FractionRing (MvPolynomial (Fin 4) ↥B₀_in_Ω) →ₐ[↥B₀_in_Ω] ↥Ω_sub :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hgenΩ_ind)
  have hφ_X : ∀ i : Fin 4, φ (algebraMap (MvPolynomial (Fin 4) ↥B₀_in_Ω)
      (FractionRing (MvPolynomial (Fin 4) ↥B₀_in_Ω)) (MvPolynomial.X i)) = genΩ i := by
    intro i
    dsimp only [φ]
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X genΩ i
  let E₀_in_Ω : (D₀.comap (Submodule.subtype Ω_sub.toSubmodule)) → (↥Ω_sub)ˣ := fun d =>
    ⟨⟨((P₀.E ⟨d.1.1, d.2⟩ : ℂˣ) : ℂ), P₀.hE_mem ⟨d.1.1, d.2⟩⟩,
     ⟨((P₀.E ⟨d.1.1, d.2⟩)⁻¹ : ℂˣ), by
       have hinv_eq : (((P₀.E ⟨d.1.1, d.2⟩)⁻¹ : ℂˣ) : ℂ) = ((P₀.E ⟨d.1.1, d.2⟩ : ℂˣ) : ℂ)⁻¹ :=
         Units.val_inv_eq_inv_val _
       rw [hinv_eq]
       exact Ω_sub.inv_mem (P₀.hE_mem ⟨d.1.1, d.2⟩)⟩,
     Subtype.ext (Units.mul_inv _), Subtype.ext (Units.inv_mul _)⟩
  intro V hV_fd hnot_T
  have hZ : PiTower.FrozenRound4.ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top := by
    unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar
    rw [trdeg_adjoin_algCl_eq, ← Module.finrank_eq_rank ℚ V]
    let emb : K →ₗ[ℚ] ℂ := Submodule.subtype K_sub.toSubmodule
    have hemb_inj : Function.Injective emb := Subtype.val_injective
    let V_C : Submodule ℚ ℂ := V.map emb
    have hV_fin_eq : Module.finrank ℚ V_C = Module.finrank ℚ V :=
      (Submodule.equivMapOfInjective emb hemb_inj V).finrank_eq.symm
    have hV_C_fd : FiniteDimensional ℚ V_C :=
      (Submodule.equivMapOfInjective emb hemb_inj V).finiteDimensional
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
    have hS3 := S3_relative_predim_chain (elaChain P₀) (elaChain_isFreeStep P₀) M V_C hV_C_fd hVM
    let W_C : Submodule ℚ ℂ := V_C ⊓ P₀.D
    have hW_le : W_C ≤ P₀.D := inf_le_right
    have hW_C_fd : FiniteDimensional ℚ W_C := Submodule.finiteDimensional_of_le inf_le_left
    let D₀_in_Ω : Submodule ℚ ↥Ω_sub := D₀.comap (Submodule.subtype Ω_sub.toSubmodule)
    let W_Ω : Submodule ℚ ↥Ω_sub := W_C.comap (Submodule.subtype Ω_sub.toSubmodule)
    have hW_Ω_le : W_Ω ≤ D₀_in_Ω := fun _ hx => hx.2
    have hW_not_T : ∃ j : Fin 4, j ≠ 0 ∧ y_C j ∉ W_C := by
      by_contra hcon
      push Not at hcon
      apply hnot_T
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨v, hvV, hvy⟩ := (hcon i.succ (Fin.succ_ne_zero i)).1
      have hv_eq : v = tK i := by
        apply Subtype.ext
        change (emb v : ℂ) = ((tK i : K) : ℂ)
        rw [hvy, htK_val i]
      exact hv_eq ▸ hvV
    let eW : W_Ω ≃ₗ[ℚ] W_C :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hD₀_le x.1 (hW_le x.2)⟩, x.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hW_fin_eq : Module.finrank ℚ W_Ω = Module.finrank ℚ W_C := eW.finrank_eq
    have hW_Ω_fd : FiniteDimensional ℚ W_Ω := eW.symm.finiteDimensional
    let k := Module.finrank ℚ W_C
    have hk_lt : k < 4 := by
      have hD_fin : Module.finrank ℚ P₀.D = 4 := by
        change Module.finrank ℚ D₀ = 4
        rw [Module.finrank_eq_card_basis bD₀, Fintype.card_fin]
      have : FiniteDimensional ℚ P₀.D := Module.Finite.of_basis bD₀
      have hle4 : k ≤ 4 := hD_fin ▸ Submodule.finrank_mono hW_le
      by_contra hge4
      have hk4 : k = 4 := by omega
      have hWeq : W_C = P₀.D := Submodule.eq_of_le_of_finrank_eq hW_le (hk4.trans hD_fin.symm)
      obtain ⟨j, _, hj⟩ := hW_not_T
      exact hj (hWeq ▸ hy_P₀ j)
    let bW := Module.finBasis ℚ W_C
    let q : Fin k → Fin 4 → ℚ := fun s j => bD₀.repr ⟨(bW s : ℂ), hW_le (bW s).2⟩ j
    have hq_li : LinearIndependent ℚ q := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum0 : ∑ s : Fin k, c s • bW s = 0 := by
        apply Subtype.ext
        have hrepr0 : bD₀.repr ⟨(∑ s : Fin k, c s • bW s : W_C).1,
            hW_le (∑ s : Fin k, c s • bW s).2⟩ = 0 := by
          ext j
          have hlin : (⟨(∑ s : Fin k, c s • bW s : W_C).1,
              hW_le (∑ s : Fin k, c s • bW s).2⟩ : D₀) =
              ∑ s : Fin k, c s • (⟨(bW s : ℂ), hW_le (bW s).2⟩ : D₀) := by
            apply Subtype.ext; simp
          have hsum_apply : ∀ (s : Finset (Fin k)) (g : Fin k → (Fin 4 →₀ ℚ)),
              (∑ x ∈ s, g x) j = ∑ x ∈ s, g x j := by
            intro s g
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
          rw [hlin, map_sum, hsum_apply]
          simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply]
          simpa [q] using congrFun hc j
        have hd0 := bD₀.repr.injective (hrepr0.trans (map_zero bD₀.repr).symm)
        exact congrArg (fun x : D₀ => (x : ℂ)) hd0
      exact (Fintype.linearIndependent_iff.mp bW.linearIndependent) c hsum0
    have hv_sum : ∀ s : Fin k, (bW s : ℂ) = ∑ j : Fin 4, (q s j : ℂ) * y_C j := by
      intro s
      have h1 := congrArg (fun x : D₀ => (x : ℂ))
        (bD₀.sum_repr ⟨(bW s : ℂ), hW_le (bW s).2⟩).symm
      rw [Submodule.coe_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      change q s j • (bD₀ j : ℂ) = (q s j : ℂ) * y_C j
      rw [Rat.smul_def, hbD₀_apply]
    have hT' : k = 3 → ∃ s, q s 0 ≠ 0 := by
      intro hk3
      by_contra hall
      push Not at hall
      let T_C : Submodule ℚ ℂ := Submodule.span ℚ (Set.range fun i : Fin 3 => y_C i.succ)
      have hWT : W_C ≤ T_C := by
        intro w hw
        have hw_sum : (⟨w, hw⟩ : W_C) = ∑ s, bW.repr ⟨w, hw⟩ s • bW s := (bW.sum_repr _).symm
        have hwC : w = ∑ s, bW.repr ⟨w, hw⟩ s • (bW s : ℂ) := by
          have h1 := congrArg (fun u : W_C => (u : ℂ)) hw_sum
          rw [Submodule.coe_sum] at h1
          exact h1
        rw [hwC]
        refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
        rw [hv_sum s, Fin.sum_univ_four, hall s, Rat.cast_zero, zero_mul, zero_add]
        refine T_C.add_mem (T_C.add_mem ?_ ?_) ?_
        · exact (T_C.smul_mem (q s 1) (Submodule.subset_span ⟨0, rfl⟩)) |>
            fun h => by simpa [Rat.smul_def] using h
        · exact (T_C.smul_mem (q s 2) (Submodule.subset_span ⟨1, rfl⟩)) |>
            fun h => by simpa [Rat.smul_def] using h
        · exact (T_C.smul_mem (q s 3) (Submodule.subset_span ⟨2, rfl⟩)) |>
            fun h => by simpa [Rat.smul_def] using h
      have : FiniteDimensional ℚ T_C := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
      have hT_fin : Module.finrank ℚ T_C = 3 := by
        have hli : LinearIndependent ℚ (fun i : Fin 3 => y_C i.succ) :=
          hy_ind.comp Fin.succ (Fin.succ_injective 3)
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hWT_eq : W_C = T_C :=
        Submodule.eq_of_le_of_finrank_eq hWT (by rw [hT_fin]; exact hk3)
      obtain ⟨j, hj0, hjW⟩ := hW_not_T
      apply hjW
      rw [hWT_eq]
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj0
      exact Submodule.subset_span ⟨i, rfl⟩
    let m : ℕ := ∏ s : Fin k, ∏ j : Fin 4, (q s j).den
    have hm_pos : 0 < m :=
      Finset.prod_pos fun s _ => Finset.prod_pos fun j _ => (q s j).pos
    have hex_a : ∀ s j, ∃ z : ℤ, (z : ℚ) = (m : ℚ) * q s j := by
      intro s j
      have hdvd : (q s j).den ∣ m :=
        dvd_trans (Finset.dvd_prod_of_mem (fun j' => (q s j').den) (Finset.mem_univ j))
          (Finset.dvd_prod_of_mem (fun s' => ∏ j' : Fin 4, (q s' j').den) (Finset.mem_univ s))
      rcases hdvd with ⟨c, hc⟩
      refine ⟨(c : ℤ) * (q s j).num, ?_⟩
      rw [hc]
      have hqj := Rat.mul_den_eq_num (q s j)
      push_cast
      linear_combination (c : ℚ) * hqj.symm
    choose a ha using hex_a
    let αB : ↥B₀_in_Ω := ⟨⟨αC, hαC_Ω⟩, hαC_B₀⟩
    have hαB : ∀ c : ℚ, (c : ↥B₀_in_Ω) ≠ αB := by
      intro c h
      apply hαC_irr c
      have h1 := congrArg (fun x : ↥B₀_in_Ω => ((x : ↥Ω_sub) : ℂ)) h
      simpa [αB] using h1
    let c : Fin k → ↥B₀_in_Ω := fun s =>
      algebraMap ℚ ↥B₀_in_Ω ((2 : ℚ) ^ (a s 1) * (6 : ℚ) ^ (a s 3))
    have hc : ∀ s, c s ≠ 0 := by
      intro s h
      have h1 : (2 : ℚ) ^ (a s 1) * (6 : ℚ) ^ (a s 3) = 0 :=
        (algebraMap ℚ ↥B₀_in_Ω).injective (h.trans (map_zero _).symm)
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)) h1
    let L_W : IntermediateField ↥B₀_in_Ω ↥Ω_sub :=
      IntermediateField.adjoin ↥B₀_in_Ω (PiTower.FrozenRound4.expGraphSet E₀_in_Ω W_Ω hW_Ω_le)
    have hE_eq_pow : ∀ s : Fin k,
        (((E₀_in_Ω ⟨⟨(bW s : ℂ), hD₀_le _ (hW_le (bW s).2)⟩, hW_le (bW s).2⟩ :
          (↥Ω_sub)ˣ) : ↥Ω_sub) : ℂ) ^ m =
        (2 : ℂ) ^ (a s 1) * gen 2 ^ (a s 2) * (6 : ℂ) ^ (a s 3) := by
      intro s
      have hv_sum' : (⟨(bW s : ℂ), hW_le (bW s).2⟩ : D₀) =
          ∑ j : Fin 4, q s j • bD₀ j := (bD₀.sum_repr _).symm
      have hE_zsmul : ∀ (u : D₀) (z : ℤ), P₀.E (z • u) = P₀.E u ^ z := by
        intro u z
        have hnat : ∀ n : ℕ, P₀.E (n • u) = P₀.E u ^ n := by
          intro n; induction n with
          | zero => simp [P₀.hE_zero]
          | succ n ih => rw [succ_nsmul, P₀.hE_add, ih, pow_succ]
        have hneg : ∀ v : D₀, P₀.E (-v) = (P₀.E v)⁻¹ := by
          intro v; apply eq_inv_of_mul_eq_one_left; rw [← P₀.hE_add, neg_add_cancel, P₀.hE_zero]
        cases z with
        | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
        | negSucc n => rw [negSucc_zsmul, hneg, hnat (n + 1), zpow_negSucc]
      have hE_nsmul : ∀ (u : D₀) (n : ℕ), P₀.E (n • u) = P₀.E u ^ n := fun u n =>
        by simpa using hE_zsmul u (n : ℤ)
      have hmd : m • (⟨(bW s : ℂ), hW_le (bW s).2⟩ : D₀) =
          ∑ j : Fin 4, a s j • bD₀ j := by
        rw [hv_sum', Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℚ (a s j), ha s j, ← Nat.cast_smul_eq_nsmul ℚ m,
          smul_smul]
      have hE_sum : ∀ S : Finset (Fin 4), ∀ f : Fin 4 → D₀,
          P₀.E (∑ j ∈ S, f j) = ∏ j ∈ S, P₀.E (f j) := by
        intro S f
        induction S using Finset.induction with
        | empty => simp [P₀.hE_zero]
        | insert j S hj ih => rw [Finset.sum_insert hj, P₀.hE_add, Finset.prod_insert hj, ih]
      have hunit_eq : P₀.E ⟨(bW s : ℂ), hW_le (bW s).2⟩ ^ m =
          ∏ j : Fin 4, P₀.E (bD₀ j) ^ (a s j) := by
        rw [← hE_nsmul, hmd, hE_sum]
        exact Finset.prod_congr rfl fun j _ => hE_zsmul (bD₀ j) (a s j)
      have hC_eq := congrArg (fun u : ℂˣ => (u : ℂ)) hunit_eq
      have hb_val : ∀ j : Fin 4, ((P₀.E (bD₀ j) : ℂˣ) : ℂ) = ev_C j := by
        intro j
        have hEqj : bD₀ j = ⟨y_C j, hy_P₀ j⟩ := Subtype.ext (hbD₀_apply j)
        rw [hEqj]
        exact hE₀_y j
      simp only [Fin.prod_univ_four, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_zpow_eq_zpow_val, hb_val, hev_C_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        one_zpow, one_mul] at hC_eq
      exact hC_eq
    have htr_LW : (k : Cardinal) ≤ Algebra.trdeg ↥B₀_in_Ω ↥L_W :=
      twosqrt2_rat_trdeg_lift_aux Ω_sub.val Subtype.val_injective
        (fun q => by
          change ((algebraMap ℚ ↥Ω_sub q : ↥Ω_sub) : ℂ) = (q : ℂ)
          exact map_ratCast Ω_sub.val q)
        (fun n => by
          change ((n : ↥Ω_sub) : ℂ) = (n : ℂ)
          exact map_natCast Ω_sub.val n)
        gen genΩ (fun _ => rfl) φ hφ_X αC αB rfl hαB hk_lt q hq_li hT'
        m hm_pos a ha c hc
        (fun s => by
          change (((c s : ↥B₀_in_Ω) : ↥Ω_sub) : ℂ) = _
          change (((2 : ℚ) ^ (a s 1) * (6 : ℚ) ^ (a s 3) : ℚ) : ℂ) = _
          push_cast; rfl)
        y_C hy_C_eq
        (fun s => ⟨(bW s : ℂ), hD₀_le _ (hW_le (bW s).2)⟩) hv_sum
        (fun s => ((E₀_in_Ω ⟨⟨(bW s : ℂ), hD₀_le _ (hW_le (bW s).2)⟩, hW_le (bW s).2⟩ :
          (↥Ω_sub)ˣ) : ↥Ω_sub))
        hE_eq_pow L_W
        (fun s => L_W.mul_mem (L_W.natCast_mem m)
          (IntermediateField.subset_adjoin ↥B₀_in_Ω _ (Or.inl (bW s).2)))
        (fun s => L_W.pow_mem
          (IntermediateField.subset_adjoin ↥B₀_in_Ω _ (Or.inr ⟨⟨_, (bW s).2⟩, rfl⟩)) m)
    let L₀_C : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (expGraphSetC P₀ W_C hW_le)
    let L₀_Ω : IntermediateField ℚ ↥Ω_sub :=
      IntermediateField.adjoin ℚ (PiTower.FrozenRound4.expGraphSet E₀_in_Ω W_Ω hW_Ω_le)
    have htr_L0 : Algebra.trdeg ℚ ↥L₀_Ω ≤ Algebra.trdeg ℚ ↥L₀_C := by
      have hmap_le : L₀_Ω.map Ω_sub.val ≤ L₀_C := by
        rintro _ ⟨u, hu, rfl⟩
        have hsub : L₀_Ω ≤ L₀_C.comap Ω_sub.val := by
          rw [IntermediateField.adjoin_le_iff]
          rintro z (hz | ⟨x, rfl⟩)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hz)
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨x.1.1, x.2⟩, rfl⟩)
        exact hsub hu
      let ψ : ↥L₀_Ω →ₐ[ℚ] ↥L₀_C :=
        (IntermediateField.inclusion hmap_le).comp (L₀_Ω.equivMap Ω_sub.val).toAlgHom
      exact trdeg_le_of_injective ψ
        ((IntermediateField.inclusion_injective hmap_le).comp (L₀_Ω.equivMap Ω_sub.val).injective)
    have htr_eq_B : Algebra.trdeg ↥B₀_in_Ω ↥L_W = Algebra.trdeg ℚ ↥L₀_Ω :=
      trdeg_adjoin_of_isAlgebraic_base B₀_in_Ω _
    have htr_W_C : (k : Cardinal) ≤ Algebra.trdeg ℚ ↥L₀_C :=
      htr_LW.trans (htr_eq_B.le.trans htr_L0)
    let L_V_C : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ (expGraphSetC (elaChain P₀ M) V_C hVM)
    have hL₀_le : L₀_C ≤ L_V_C := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | ⟨x, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl hz.1)
      · dsimp only
        have hext := elaChain_extends P₀ (Nat.zero_le M)
        have hEeq : P₀.E ⟨x.1, hW_le x.2⟩ = (elaChain P₀ M).E ⟨x.1, hVM x.2.1⟩ :=
          (hext.hE x.1 (hW_le x.2)).symm
        rw [hEeq]
        exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨⟨x.1, x.2.1⟩, rfl⟩)
    have hadd_base : Algebra.trdeg ℚ ↥L₀_C +
        Algebra.trdeg ↥P₀.F ↥(IntermediateField.adjoin ↥P₀.F (expGraphSetC (elaChain P₀ M) V_C hVM)) ≤
        Algebra.trdeg ℚ ↥L_V_C :=
      trdeg_add_base_le (show L₀_C ≤ P₀.F from by
        rw [IntermediateField.adjoin_le_iff]
        rintro z (hz | ⟨x, rfl⟩)
        · exact hD₀_le z (hW_le hz)
        · exact P₀.hE_mem ⟨x.1, hW_le x.2⟩) (expGraphSetC (elaChain P₀ M) V_C hVM) hL₀_le
    let L_V_K : IntermediateField ℚ K :=
      IntermediateField.adjoin ℚ (PiTower.FrozenRound4.expGraphSet (D := ⊤) (fun x => E x.1) V le_top)
    have htr_LV : Algebra.trdeg ℚ ↥L_V_C ≤ Algebra.trdeg ℚ ↥L_V_K := by
      have hsub : L_V_C ≤ L_V_K.map K_sub.val := by
        rw [IntermediateField.adjoin_le_iff]
        rintro z (⟨v, hvV, hvw⟩ | ⟨⟨v', hv'⟩, rfl⟩)
        · exact ⟨v, IntermediateField.subset_adjoin ℚ _ (Or.inl hvV), hvw⟩
        · rcases hv' with ⟨v, hvV, hvw⟩
          refine ⟨((E v : Kˣ) : K),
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
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F (expGraphSetC (elaChain P₀ M) V_C hVM)) +
            (Module.finrank ℚ W_C : Cardinal) := hS3
      _ ≤ Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F (expGraphSetC (elaChain P₀ M) V_C hVM)) +
            Algebra.trdeg ℚ ↥L₀_C := by gcongr
      _ = Algebra.trdeg ℚ ↥L₀_C +
            Algebra.trdeg ↥P₀.F (IntermediateField.adjoin ↥P₀.F (expGraphSetC (elaChain P₀ M) V_C hVM)) :=
          add_comm _ _
      _ ≤ Algebra.trdeg ℚ ↥L_V_C := hadd_base
      _ ≤ Algebra.trdeg ℚ ↥L_V_K := htr_LV
  unfold PiTower.FrozenRound4.ZilberPredimNonnegOverQBar at hZ
  rw [trdeg_adjoin_algCl_eq, ← Module.finrank_eq_rank ℚ V, ← expGraph_eq_expGraphSet] at hZ
  exact (zero_le_predim_iff E h0 hadd V).mpr hZ

/-- **Target 4 Concrete Lock-1 Collapse (`2^(2^√2) = 6`):**
There exists a countable algebraically closed char-0 exponential field `(K, E)` realizing
`E ℓ = 2`, `α^2 = 2` (`α ∉ ℚ`), `E (α * ℓ) = γ` (transcendental), `E (γ * ℓ) = 6` on the
3-dimensional subspace `T_q = span_ℚ {ℓ, α ℓ, γ ℓ}` where `predim E T_q = -1`, `0 ≤ predim E W`
for all `W < T_q`, `⊥` fails to be strong, and `T_q` itself is the unique minimal strong hull
of `⊥`. -/
theorem lock1_predim_collapse_twosqrt2 :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (ℓ α γ : K) (T_q : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      α ^ 2 = 2 ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧ Transcendental ℚ γ ∧
      ((E ℓ : Kˣ) : K) = 2 ∧ ((E (α * ℓ) : Kˣ) : K) = γ ∧ ((E (γ * ℓ) : Kˣ) : K) = 6 ∧
      Module.finrank ℚ T_q = 3 ∧
      predim E T_q = -1 ∧
      (∀ W : Submodule ℚ K, W < T_q → 0 ≤ predim E W) ∧
      ¬ StrongSub E ⊥ T_q ∧
      ¬ IsStrong E ⊥ ∧
      IsStrong E T_q ∧
      (∀ U : Submodule ℚ K, U ≤ T_q → StrongSub E U T_q → U = T_q) ∧
      (∀ S : Submodule ℚ K, FiniteDimensional ℚ S → IsStrong E S → T_q ≤ S) := by
  classical
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot 4
  let B₀ : IntermediateField ℚ ℂ := algCl ⊥
  let Ω_sub : IntermediateField ℚ ℂ := algCl (IntermediateField.adjoin ℚ (Set.range gen))
  have hΩ_count : Countable ↥Ω_sub := by
    have : Countable ↥(IntermediateField.adjoin ℚ (Set.range gen)) :=
      countable_adjoin_rat (Set.countable_range gen)
    exact countable_algCl _
  have hΩ_algCl : ∀ z : ℂ, IsAlgebraic ↥Ω_sub z → z ∈ Ω_sub := algCl_relAlgClosed _
  have hbot_alg : Algebra.IsAlgebraic ℚ ↥(⊥ : IntermediateField ℚ ℂ) := by
    constructor; intro y
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp y.2
    have hy_eq : y = algebraMap ℚ ↥(⊥ : IntermediateField ℚ ℂ) q := Subtype.ext hq.symm
    rw [hy_eq]
    exact isAlgebraic_algebraMap (R := ℚ) (A := ↥(⊥ : IntermediateField ℚ ℂ)) q
  have hB₀_le_Ω : B₀ ≤ Ω_sub := by
    intro z hz
    have hz_bot : IsAlgebraic ↥(⊥ : IntermediateField ℚ ℂ) z := (mem_algCl_iff ⊥ z).mp hz
    exact hΩ_algCl z ((hz_bot.restrictScalars ℚ).tower_top _)
  have hgen_mem : ∀ r : Fin 4, gen r ∈ Ω_sub := fun r =>
    le_algCl _ (IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩)
  have hgen_ne : ∀ r : Fin 4, gen r ≠ 0 := by
    intro r h0
    exact hgen.transcendental r (by rw [h0]; exact isAlgebraic_zero)
  let αC : ℂ := (Real.sqrt 2 : ℂ)
  have hαC_sq : αC ^ 2 = 2 := by
    dsimp only [αC]
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hαC_algQ : IsAlgebraic ℚ αC :=
    IsAlgebraic.of_pow (n := 2) two_pos (by
      rw [hαC_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ))
  have hαC_B₀ : αC ∈ B₀ := (mem_algCl_iff ⊥ αC).mpr (hαC_algQ.tower_top _)
  have hαC_Ω : αC ∈ Ω_sub := hB₀_le_Ω hαC_B₀
  have hαC_irr : ∀ q : ℚ, (q : ℂ) ≠ αC := by
    intro q hq
    apply irrational_sqrt_two
    refine ⟨q, ?_⟩
    exact Complex.ofReal_injective (by simpa [αC] using hq)
  let ℓC : ℂ := gen 0
  let τC : ℂ := gen 1
  let γC : ℂ := gen 2
  let y_C : Fin 4 → ℂ := ![τC, ℓC, αC * ℓC, γC * ℓC]
  have hy_mem : ∀ j : Fin 4, y_C j ∈ Ω_sub := by
    intro j
    fin_cases j
    · exact hgen_mem 1
    · exact hgen_mem 0
    · exact Ω_sub.mul_mem hαC_Ω (hgen_mem 0)
    · exact Ω_sub.mul_mem (hgen_mem 2) (hgen_mem 0)
  have hy_ind : LinearIndependent ℚ y_C :=
    twosqrt2_yC_linearIndependent B₀ gen hgen αC hαC_B₀ hαC_irr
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
  let bD₀ : Module.Basis (Fin 4) ℚ D₀ := Module.Basis.span hy_ind
  let ev_C : Fin 4 → ℂ := ![1, 2, γC, 6]
  have hev_ne : ∀ j : Fin 4, ev_C j ≠ 0 := by
    intro j; fin_cases j <;> simp [ev_C]
    exact hgen_ne 2
  have hev_mem : ∀ j : Fin 4, ev_C j ∈ Ω_sub := by
    intro j; fin_cases j
    · exact Ω_sub.one_mem
    · exact Ω_sub.natCast_mem 2
    · exact hgen_mem 2
    · exact Ω_sub.natCast_mem 6
  let U : Fin 4 → ℚ → ℂˣ := fun j t =>
    if j.val = 0 then qRootUnit (2 * t) else qPowUnit (ev_C j) t
  have hU_zero : ∀ j, U j 0 = 1 := by
    intro j; apply Units.ext; simp only [U]
    split_ifs <;> simp [qRootUnit, qPowUnit, qRoot_zero, qPow_zero]
  have hU_add : ∀ j t₁ t₂, U j (t₁ + t₂) = U j t₁ * U j t₂ := by
    intro j t₁ t₂; apply Units.ext; simp only [U]
    split_ifs
    · simp [qRootUnit, mul_add, qRoot_add]
    · simp [qPowUnit, qPow_add]
  have hqRoot2 : qRoot 2 = 1 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, qRoot_add, qRoot_one]
    ring
  have hU_one : ∀ j, ((U j 1 : ℂˣ) : ℂ) = ev_C j := by
    intro j; simp only [U]
    split_ifs with h0
    · have hj0 : j = 0 := Fin.ext h0
      subst hj0
      dsimp [qRootUnit, ev_C]
      rw [mul_one, hqRoot2]
    · simp [qPowUnit, qPow_one (hev_ne j)]
  have hU_mem : ∀ j t, ((U j t : ℂˣ) : ℂ) ∈ Ω_sub := by
    intro j t; simp only [U]
    split_ifs
    · exact qRoot_mem_of_relAlgClosed hΩ_algCl (2 * t)
    · exact qPow_mem_of_relAlgClosed hΩ_algCl (hev_mem j) (hev_ne j) t
  let E₀ : D₀ → ℂˣ := fun d => ∏ j, U j (bD₀.repr d j)
  have hE₀_zero : E₀ 0 = 1 := by simp [E₀, hU_zero]
  have hE₀_add : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b := by
    intro a b; simp only [E₀, map_add, Finsupp.add_apply, hU_add]; exact Finset.prod_mul_distrib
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
    refine ⟨(q0 / 2) • bD₀ 0, ?_⟩
    rw [hE₀_single]
    simpa [U, mul_div_cancel₀] using hq0
  let P₀ : PartialExpSubfield :=
    { F := Ω_sub, hF_count := hΩ_count, hF_algCl := hΩ_algCl, D := D₀, hD_le := hD₀_le,
      E := E₀, hE_zero := hE₀_zero, hE_add := hE₀_add, hE_mem := hE₀_mem, hE_roots := hE₀_roots }
  have hy_P₀ : ∀ j : Fin 4, y_C j ∈ P₀.D := fun j => Submodule.subset_span ⟨j, rfl⟩
  have hE₀_y : ∀ j : Fin 4, ((P₀.E ⟨y_C j, hy_P₀ j⟩ : ℂˣ) : ℂ) = ev_C j := by
    intro j
    have hbj : (⟨y_C j, hy_P₀ j⟩ : D₀) = (1 : ℚ) • bD₀ j := by
      rw [one_smul]; exact (Module.Basis.span_apply hy_ind j).symm
    change ((E₀ ⟨y_C j, hy_P₀ j⟩ : ℂˣ) : ℂ) = ev_C j
    rw [hbj, hE₀_single, hU_one]
  let K_sub : IntermediateField ℚ ℂ := elaField P₀
  let K := ↥K_sub
  have : IsAlgClosed K := isAlgClosed_elaField P₀
  have : Countable K := countable_elaField P₀
  let E : K → Kˣ := elaExp P₀
  have h0 : E 0 = 1 := elaExp_zero P₀
  have hadd : ∀ a b : K, E (a + b) = E a * E b := elaExp_add P₀
  have hsurj : Function.Surjective E := elaExp_surjective P₀
  have hΩ_le_K : Ω_sub ≤ K_sub := elaChain_F_le_elaField P₀ 0
  let ℓ : K := ⟨ℓC, hΩ_le_K (hgen_mem 0)⟩
  let γ : K := ⟨γC, hΩ_le_K (hgen_mem 2)⟩
  let α : K := ⟨αC, hΩ_le_K hαC_Ω⟩
  let tK : Fin 3 → K := ![ℓ, α * ℓ, γ * ℓ]
  let T_q : Submodule ℚ K := Submodule.span ℚ (Set.range tK)
  have hα_sq : α ^ 2 = 2 := Subtype.ext hαC_sq
  have hα_irr : ¬ (∃ q : ℚ, (q : K) = α) := by
    rintro ⟨q, hq⟩
    apply hαC_irr q
    exact (map_ratCast K_sub.val q).symm.trans (congrArg Subtype.val hq)
  have hγ_tr : Transcendental ℚ γ := by
    intro halg
    apply hgen.transcendental 2
    rcases halg with ⟨p, hp, hpeval⟩
    refine ⟨p.map (algebraMap ℚ ↥B₀), Polynomial.map_ne_zero hp, ?_⟩
    have hcomp : Polynomial.aeval γC (p.map (algebraMap ℚ ↥B₀)) =
        ((Polynomial.aeval γ p : K) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ p (algebraMap ℚ K) K_sub.val.toRingHom γ).symm
    rw [hcomp, hpeval]; rfl
  have hyK : ∀ j : Fin 4, y_C j ∈ K_sub := fun j => hΩ_le_K (hD₀_le _ (hy_P₀ j))
  have hE_y : ∀ j : Fin 4, ((E ⟨y_C j, hyK j⟩ : Kˣ) : ℂ) = ev_C j := by
    intro j
    change ((elaExpC P₀ ⟨y_C j, hyK j⟩ : ℂˣ) : ℂ) = _
    rw [elaExpC_eq_stage P₀ ⟨y_C j, hyK j⟩ 0 (hy_P₀ j)]
    exact hE₀_y j
  have hEℓ : ((E ℓ : Kˣ) : K) = 2 := by
    apply Subtype.ext
    have hℓ_eq : ℓ = ⟨y_C 1, hyK 1⟩ := Subtype.ext rfl
    change ((E ℓ : Kˣ) : ℂ) = ((2 : K) : ℂ)
    rw [hℓ_eq, hE_y 1]
    simp only [ev_C, Matrix.cons_val_one, Matrix.head_cons]
    push_cast; rfl
  have hEαℓ : ((E (α * ℓ) : Kˣ) : K) = γ := by
    apply Subtype.ext
    have hαℓ_eq : α * ℓ = ⟨y_C 2, hyK 2⟩ := Subtype.ext rfl
    rw [hαℓ_eq, hE_y 2]
    rfl
  have hEγℓ : ((E (γ * ℓ) : Kˣ) : K) = 6 := by
    apply Subtype.ext
    have hγℓ_eq : γ * ℓ = ⟨y_C 3, hyK 3⟩ := Subtype.ext rfl
    change ((E (γ * ℓ) : Kˣ) : ℂ) = ((6 : K) : ℂ)
    rw [hγℓ_eq, hE_y 3]
    simp only [ev_C, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    push_cast; rfl
  have htK_li : LinearIndependent ℚ tK := by
    have hC : LinearIndependent ℚ (fun j : Fin 3 => y_C j.succ) :=
      hy_ind.comp Fin.succ (Fin.succ_injective 3)
    apply LinearIndependent.of_comp (Submodule.subtype K_sub.toSubmodule)
    convert hC using 1
    funext j; fin_cases j <;> rfl
  have hrank_T : Module.finrank ℚ T_q = 3 := by
    rw [finrank_span_eq_card htK_li, Fintype.card_fin]
  have : FiniteDimensional ℚ T_q := Module.finite_of_finrank_pos (by omega)
  have hT_ne : T_q ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨tK 0, Submodule.subset_span ⟨0, rfl⟩, htK_li.ne_zero 0⟩
  have hpred_avoid : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ T_q ≤ V →
      0 ≤ predim E V :=
    twosqrt2_elafield_predim_avoiding P₀ gen hgen hB₀_le_Ω hgen_mem αC hαC_Ω hαC_B₀ hαC_irr
      y_C rfl hy_ind rfl ev_C rfl hy_P₀ hE₀_y tK (fun i => by fin_cases i <;> rfl)
  have htr_le : Algebra.trdeg ℚ ↥(expFieldGen E T_q) ≤ ((2 : ℕ) : Cardinal) :=
    twosqrt2_trdeg_le_two E h0 hadd ℓ α γ hα_sq hEℓ hEαℓ hEγℓ
  have htr_ge : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ ↥(expFieldGen E T_q) :=
    twosqrt2_trdeg_ge_two E h0 hadd tK htK_li hrank_T hpred_avoid
  have hneg : predim E T_q = -1 := by
    rw [predim_eq_neg_one_iff E h0 hadd T_q, hrank_T]
    have heq2 : Algebra.trdeg ℚ ↥(expFieldGen E T_q) = ((2 : ℕ) : Cardinal) :=
      le_antisymm htr_le htr_ge
    rw [heq2]
    norm_num
  obtain ⟨_, hprop, hnot_sub, hnot_glob, hstrong_T, hleast_T, _, _, _⟩ :=
    lock1_global_collapse_of_avoiding E h0 hadd hT_ne hneg hpred_avoid
  have huniq := (lock1_collapse_in_target E h0 hneg hprop).2.2.1
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, ℓ, α, γ, T_q,
    h0, hadd, hsurj, hα_sq, hα_irr, hγ_tr, hEℓ, hEαℓ, hEγℓ, hrank_T, hneg, hprop,
    hnot_sub, hnot_glob, hstrong_T, huniq, hleast_T⟩

end Round8Targets

/-! ## Section 4: O3 Controls (Equality vs. Strict Submodularity) -/

section O3Controls

open PiTower.ExponentialFieldBarrier PiTower.HeightUniformBarrierAndNivenExp

/-- Universal helper: extend any values `u : Fin n → ℂˣ` on a `ℚ`-linearly independent tuple
`x : Fin n → ℂ` to a group homomorphism `E : ℂ → ℂˣ` (`E 0 = 1`, `E (a + b) = E a * E b`). -/
private theorem exists_exp_on_linIndep {n : ℕ} (x : Fin n → ℂ) (hli : LinearIndependent ℚ x)
    (u : Fin n → ℂˣ) :
    ∃ E : ℂ → ℂˣ, E 0 = 1 ∧ (∀ a b : ℂ, E (a + b) = E a * E b) ∧ ∀ i : Fin n, E (x i) = u i := by
  let D : Submodule ℚ ℂ := Submodule.span ℚ (Set.range x)
  let b : Module.Basis (Fin n) ℚ D := Module.Basis.span hli
  obtain ⟨C, hDC⟩ := Submodule.exists_isCompl D
  let p : ℂ →ₗ[ℚ] D := Submodule.projectionOnto D C hDC
  let E : ℂ → ℂˣ := fun z => ∏ i : Fin n, qPowUnit (u i : ℂ) (b.repr (p z) i)
  refine ⟨E, ?_, ?_, ?_⟩
  · apply Units.ext
    simp [E, qPowUnit, qPow_zero]
  · intro a b'
    apply Units.ext
    simp only [E, map_add, Finsupp.add_apply, Units.coe_prod, Units.val_mul]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact qPow_add (u i : ℂ) (b.repr (p a) i) (b.repr (p b') i)
  · intro i
    have hxi : x i ∈ D := Submodule.subset_span ⟨i, rfl⟩
    have hpx : p (x i) = b i := by
      apply Subtype.ext
      have h1 : (p (x i) : ℂ) = x i :=
        congrArg Subtype.val (Submodule.projectionOnto_apply_left hDC ⟨x i, hxi⟩)
      exact h1.trans (congrArg Subtype.val (Module.Basis.span_apply hli i)).symm
    apply Units.ext
    simp only [E, hpx, b.repr_self, Finsupp.single_apply]
    rw [Finset.prod_eq_single i]
    · simp only [↓reduceIte, qPowUnit, Units.val_mk0]
      exact qPow_one (Units.ne_zero (u i))
    · intro j _ hji
      simp [Ne.symm hji, qPowUnit, qPow_zero]
    · simp

private theorem trdeg_adjoin_pair_eq_two {x y : ℂ} (h : AlgebraicIndependent ℚ ![x, y]) :
    Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ ({x, y} : Set ℂ)) = ((2 : ℕ) : Cardinal) := by
  have hrange : Set.range ![x, y] = ({x, y} : Set ℂ) := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange]
  have hle : Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (Set.range ![x, y])) ≤ ((2 : ℕ) : Cardinal) :=
    (trdeg_adjoin_le_card (Set.range ![x, y])).trans (by simpa using Cardinal.mk_range_le (f := ![x, y]))
  let L := IntermediateField.adjoin ℚ (Set.range ![x, y])
  let f : Fin 2 → L := fun i => ⟨![x, y] i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hf : AlgebraicIndependent ℚ f := by
    rw [algebraicIndependent_iff] at h ⊢
    intro P hP; apply h P
    have hcomp : L.val.comp (MvPolynomial.aeval f) = MvPolynomial.aeval ![x, y] :=
      MvPolynomial.algHom_ext fun i => by simp [f]
    have h1 := congrArg (fun φ => φ P) hcomp
    change L.val (MvPolynomial.aeval f P) = MvPolynomial.aeval ![x, y] P at h1
    rw [← h1, hP, map_zero]
  exact le_antisymm hle (by simpa using hf.cardinalMk_le_trdeg)

/-- **O3 Control 1 (Trivial Equality in `(ℂ, exp)`):**
`U = ⊥` and `V = ℚ · 1` give equality `0 + 0 = 0 + 0`. -/
theorem o3_submodular_eq_complex_bot :
    let U : Submodule ℚ ℂ := ⊥
    let V : Submodule ℚ ℂ := Submodule.span ℚ {(1 : ℂ)}
    predim complexExpUnit (U ⊔ V) + predim complexExpUnit (U ⊓ V) =
      predim complexExpUnit U + predim complexExpUnit V := by
  intro U V
  simp [U, predim_bot complexExpUnit complexExpUnit_zero]

/-- **O3 Control 2 (Nontrivial Equality on Algebraically Independent Generators):**
With 4 algebraically independent elements `x₁, x₂, y₁, y₂` over `ℚ` and `E x₁ = y₁`, `E x₂ = y₂`,
`U = ℚ · x₁`, `V = ℚ · x₂` satisfy `U ⊓ V = ⊥`, `predim U = 1`, `predim V = 1`,
`predim (U ⊔ V) = 2`, `predim (U ⊓ V) = 0`, achieving exact equality `2 + 0 = 1 + 1`. -/
theorem o3_submodular_eq_algIndep :
    ∃ (E : ℂ → ℂˣ) (U V : Submodule ℚ ℂ),
      E 0 = 1 ∧ (∀ a b : ℂ, E (a + b) = E a * E b) ∧
      U ⊓ V = ⊥ ∧
      predim E U = 1 ∧ predim E V = 1 ∧
      predim E (U ⊔ V) = 2 ∧ predim E (U ⊓ V) = 0 ∧
      predim E (U ⊔ V) + predim E (U ⊓ V) = predim E U + predim E V := by
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot 4
  have hgenQ : AlgebraicIndependent ℚ gen :=
    hgen.restrictScalars (algebraMap ℚ ↥(algCl (⊥ : IntermediateField ℚ ℂ))).injective
  let x : Fin 2 → ℂ := ![gen 0, gen 1]
  have hx_alg : AlgebraicIndependent ℚ x := by
    have : x = gen ∘ (Fin.castLE (by decide : 2 ≤ 4)) := by
      ext i; fin_cases i <;> rfl
    rw [this]; exact hgenQ.comp _ (Fin.castLE_injective _)
  have hx_li : LinearIndependent ℚ x := hx_alg.linearIndependent
  have hne2 : gen 2 ≠ 0 := fun h => hgenQ.transcendental 2 (by rw [h]; exact isAlgebraic_zero)
  have hne3 : gen 3 ≠ 0 := fun h => hgenQ.transcendental 3 (by rw [h]; exact isAlgebraic_zero)
  let u : Fin 2 → ℂˣ := ![Units.mk0 (gen 2) hne2, Units.mk0 (gen 3) hne3]
  obtain ⟨E, h0, hadd, hEx⟩ := exists_exp_on_linIndep x hx_li u
  let U : Submodule ℚ ℂ := Submodule.span ℚ {x 0}
  let V : Submodule ℚ ℂ := Submodule.span ℚ {x 1}
  have : FiniteDimensional ℚ U := FiniteDimensional.span_of_finite ℚ (Set.finite_singleton _)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_singleton _)
  have : FiniteDimensional ℚ ↥(U ⊔ V) := Submodule.finiteDimensional_sup U V
  have hdisj : U ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzU, hzV⟩
    obtain ⟨q₁, rfl⟩ := Submodule.mem_span_singleton.mp hzU
    obtain ⟨q₂, hq₂⟩ := Submodule.mem_span_singleton.mp hzV
    have hlin := Fintype.linearIndependent_iff.mp hx_li ![q₁, -q₂]
      (by rw [Fin.sum_univ_two]; simp [Rat.smul_def, hq₂])
    have hq10 : q₁ = 0 := hlin 0
    simp [hq10]
  have hfinU : Module.finrank ℚ U = 1 := finrank_span_singleton (hx_li.ne_zero 0)
  have hfinV : Module.finrank ℚ V = 1 := finrank_span_singleton (hx_li.ne_zero 1)
  have hfinUV : Module.finrank ℚ ↥(U ⊔ V) = 2 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hdisj, finrank_bot, add_zero, hfinU, hfinV] at hmod
    exact hmod
  have htrU : trdegNat E U = 2 := by
    have hcard : ((trdegNat E U : ℕ) : Cardinal) = ((2 : ℕ) : Cardinal) := by
      rw [trdegNat_cast_eq E h0 hadd U]
      have hspanU : U = Submodule.span ℚ (Set.range ![x 0]) := by
        simp [U, Matrix.range_cons]
      rw [hspanU, expFieldGen_span_trdeg_eq E h0 hadd]
      have hEx0 : ((E (x 0) : ℂˣ) : ℂ) = gen 2 := by rw [hEx 0]; rfl
      have hset : Set.range ![x 0] ∪ Set.range (fun i => ((E (![x 0] i) : ℂˣ) : ℂ)) =
          ({gen 0, gen 2} : Set ℂ) := by
        ext z
        simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_one, Matrix.cons_val_zero,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hEx0]
        simp only [x, Matrix.cons_val_zero]
        tauto
      rw [hset]
      have h02 : AlgebraicIndependent ℚ ![gen 0, gen 2] := by
        let f : Fin 2 → Fin 4 := ![0, 2]
        have hf : Function.Injective f := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f]
        have hcomp : ![gen 0, gen 2] = gen ∘ f := by ext i; fin_cases i <;> rfl
        rw [hcomp]; exact hgenQ.comp f hf
      exact trdeg_adjoin_pair_eq_two h02
    exact_mod_cast hcard
  have htrV : trdegNat E V = 2 := by
    have hcard : ((trdegNat E V : ℕ) : Cardinal) = ((2 : ℕ) : Cardinal) := by
      rw [trdegNat_cast_eq E h0 hadd V]
      have hspanV : V = Submodule.span ℚ (Set.range ![x 1]) := by
        simp [V, Matrix.range_cons]
      rw [hspanV, expFieldGen_span_trdeg_eq E h0 hadd]
      have hEx1 : ((E (x 1) : ℂˣ) : ℂ) = gen 3 := by rw [hEx 1]; rfl
      have hset : Set.range ![x 1] ∪ Set.range (fun i => ((E (![x 1] i) : ℂˣ) : ℂ)) =
          ({gen 1, gen 3} : Set ℂ) := by
        ext z
        simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_one, Matrix.cons_val_zero,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hEx1]
        simp only [x, Matrix.cons_val_one, Matrix.head_cons]
        tauto
      rw [hset]
      have h13 : AlgebraicIndependent ℚ ![gen 1, gen 3] := by
        let f : Fin 2 → Fin 4 := ![1, 3]
        have hf : Function.Injective f := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f]
        have hcomp : ![gen 1, gen 3] = gen ∘ f := by ext i; fin_cases i <;> rfl
        rw [hcomp]; exact hgenQ.comp f hf
      exact trdeg_adjoin_pair_eq_two h13
    exact_mod_cast hcard
  have htrUV : trdegNat E (U ⊔ V) = 4 := by
    have hcard : ((trdegNat E (U ⊔ V) : ℕ) : Cardinal) = ((4 : ℕ) : Cardinal) := by
      rw [trdegNat_cast_eq E h0 hadd (U ⊔ V)]
      have hspanUV : U ⊔ V = Submodule.span ℚ (Set.range x) := by
        rw [Submodule.span_range_eq_iSup]
        apply le_antisymm
        · refine sup_le ?_ ?_
          · rw [Submodule.span_le]; rintro _ rfl
            exact (le_iSup (fun i : Fin 2 => Submodule.span ℚ {x i}) 0)
              (Submodule.mem_span_singleton_self _)
          · rw [Submodule.span_le]; rintro _ rfl
            exact (le_iSup (fun i : Fin 2 => Submodule.span ℚ {x i}) 1)
              (Submodule.mem_span_singleton_self _)
        · refine iSup_le fun i => ?_
          fin_cases i
          · exact le_sup_left
          · exact le_sup_right
      rw [hspanUV, expFieldGen_span_trdeg_eq E h0 hadd]
      have hset : Set.range x ∪ Set.range (fun i => ((E (x i) : ℂˣ) : ℂ)) = Set.range gen := by
        ext z
        simp only [Set.mem_union, Set.mem_range, x, hEx]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact Or.inl ⟨0, rfl⟩
          · exact Or.inl ⟨1, rfl⟩
          · exact Or.inr ⟨0, rfl⟩
          · exact Or.inr ⟨1, rfl⟩
      rw [hset]
      have hle4 : Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (Set.range gen)) ≤ ((4 : ℕ) : Cardinal) :=
        (trdeg_adjoin_le_card (Set.range gen)).trans (by simpa using Cardinal.mk_range_le (f := gen))
      let L := IntermediateField.adjoin ℚ (Set.range gen)
      let f : Fin 4 → L := fun i => ⟨gen i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
      have hf : AlgebraicIndependent ℚ f := by
        rw [algebraicIndependent_iff] at hgenQ ⊢
        intro P hP; apply hgenQ P
        have hcomp : L.val.comp (MvPolynomial.aeval f) = MvPolynomial.aeval gen :=
          MvPolynomial.algHom_ext fun i => by simp [f]
        have h1 := congrArg (fun φ => φ P) hcomp
        change L.val (MvPolynomial.aeval f P) = MvPolynomial.aeval gen P at h1
        rw [← h1, hP, map_zero]
      exact le_antisymm hle4 (by simpa using hf.cardinalMk_le_trdeg)
    exact_mod_cast hcard
  have hpU : predim E U = 1 := by unfold predim; rw [htrU, hfinU]; norm_num
  have hpV : predim E V = 1 := by unfold predim; rw [htrV, hfinV]; norm_num
  have hpUV : predim E (U ⊔ V) = 2 := by unfold predim; rw [htrUV, hfinUV]; norm_num
  have hpInf : predim E (U ⊓ V) = 0 := by rw [hdisj, predim_bot E h0]
  exact ⟨E, U, V, h0, hadd, hdisj, hpU, hpV, hpUV, hpInf, by omega⟩

/-- **O3 Control 3 (Strict Submodularity `<` via Overlapping Transcendental Image):**
With 3 algebraically independent elements `x₁, x₂, y` over `ℚ` and `E x₁ = y`, `E x₂ = y`,
`U = ℚ · x₁`, `V = ℚ · x₂` satisfy `U ⊓ V = ⊥`, `predim U = 1`, `predim V = 1`,
`predim (U ⊔ V) = 1`, `predim (U ⊓ V) = 0`, giving **strict** submodularity `1 + 0 < 1 + 1`. -/
theorem o3_submodular_strict_overlapping_image :
    ∃ (E : ℂ → ℂˣ) (U V : Submodule ℚ ℂ),
      E 0 = 1 ∧ (∀ a b : ℂ, E (a + b) = E a * E b) ∧
      U ⊓ V = ⊥ ∧
      predim E U = 1 ∧ predim E V = 1 ∧
      predim E (U ⊔ V) = 1 ∧ predim E (U ⊓ V) = 0 ∧
      predim E (U ⊔ V) + predim E (U ⊓ V) < predim E U + predim E V := by
  obtain ⟨gen, hgen⟩ := exists_algebraicIndependent_algCl_bot 3
  have hgenQ : AlgebraicIndependent ℚ gen :=
    hgen.restrictScalars (algebraMap ℚ ↥(algCl (⊥ : IntermediateField ℚ ℂ))).injective
  let x : Fin 2 → ℂ := ![gen 0, gen 1]
  have hx_alg : AlgebraicIndependent ℚ x := by
    have : x = gen ∘ (Fin.castLE (by decide : 2 ≤ 3)) := by
      ext i; fin_cases i <;> rfl
    rw [this]; exact hgenQ.comp _ (Fin.castLE_injective _)
  have hx_li : LinearIndependent ℚ x := hx_alg.linearIndependent
  have hne2 : gen 2 ≠ 0 := fun h => hgenQ.transcendental 2 (by rw [h]; exact isAlgebraic_zero)
  let u2 := Units.mk0 (gen 2) hne2
  obtain ⟨E, h0, hadd, hEx⟩ := exists_exp_on_linIndep x hx_li ![u2, u2]
  let U : Submodule ℚ ℂ := Submodule.span ℚ {x 0}
  let V : Submodule ℚ ℂ := Submodule.span ℚ {x 1}
  have : FiniteDimensional ℚ U := FiniteDimensional.span_of_finite ℚ (Set.finite_singleton _)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_singleton _)
  have : FiniteDimensional ℚ ↥(U ⊔ V) := Submodule.finiteDimensional_sup U V
  have hdisj : U ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzU, hzV⟩
    obtain ⟨q₁, rfl⟩ := Submodule.mem_span_singleton.mp hzU
    obtain ⟨q₂, hq₂⟩ := Submodule.mem_span_singleton.mp hzV
    have hlin := Fintype.linearIndependent_iff.mp hx_li ![q₁, -q₂]
      (by rw [Fin.sum_univ_two]; simp [Rat.smul_def, hq₂])
    have hq10 : q₁ = 0 := hlin 0
    simp [hq10]
  have hfinU : Module.finrank ℚ U = 1 := finrank_span_singleton (hx_li.ne_zero 0)
  have hfinV : Module.finrank ℚ V = 1 := finrank_span_singleton (hx_li.ne_zero 1)
  have hfinUV : Module.finrank ℚ ↥(U ⊔ V) = 2 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hdisj, finrank_bot, add_zero, hfinU, hfinV] at hmod
    exact hmod
  have htrU : trdegNat E U = 2 := by
    have hcard : ((trdegNat E U : ℕ) : Cardinal) = ((2 : ℕ) : Cardinal) := by
      rw [trdegNat_cast_eq E h0 hadd U]
      have hspanU : U = Submodule.span ℚ (Set.range ![x 0]) := by simp [U, Matrix.range_cons]
      rw [hspanU, expFieldGen_span_trdeg_eq E h0 hadd]
      have hEx0 : ((E (x 0) : ℂˣ) : ℂ) = gen 2 := by rw [hEx 0]; rfl
      have hset : Set.range ![x 0] ∪ Set.range (fun i => ((E (![x 0] i) : ℂˣ) : ℂ)) =
          ({gen 0, gen 2} : Set ℂ) := by
        ext z
        simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_one, Matrix.cons_val_zero,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hEx0]
        simp only [x, Matrix.cons_val_zero]
        tauto
      rw [hset]
      have h02 : AlgebraicIndependent ℚ ![gen 0, gen 2] := by
        let f : Fin 2 → Fin 3 := ![0, 2]
        have hf : Function.Injective f := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f]
        have hcomp : ![gen 0, gen 2] = gen ∘ f := by ext i; fin_cases i <;> rfl
        rw [hcomp]; exact hgenQ.comp f hf
      exact trdeg_adjoin_pair_eq_two h02
    exact_mod_cast hcard
  have htrV : trdegNat E V = 2 := by
    have hcard : ((trdegNat E V : ℕ) : Cardinal) = ((2 : ℕ) : Cardinal) := by
      rw [trdegNat_cast_eq E h0 hadd V]
      have hspanV : V = Submodule.span ℚ (Set.range ![x 1]) := by simp [V, Matrix.range_cons]
      rw [hspanV, expFieldGen_span_trdeg_eq E h0 hadd]
      have hEx1 : ((E (x 1) : ℂˣ) : ℂ) = gen 2 := by rw [hEx 1]; rfl
      have hset : Set.range ![x 1] ∪ Set.range (fun i => ((E (![x 1] i) : ℂˣ) : ℂ)) =
          ({gen 1, gen 2} : Set ℂ) := by
        ext z
        simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_one, Matrix.cons_val_zero,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hEx1]
        simp only [x, Matrix.cons_val_one, Matrix.head_cons]
        tauto
      rw [hset]
      have h12 : AlgebraicIndependent ℚ ![gen 1, gen 2] := by
        let f : Fin 2 → Fin 3 := ![1, 2]
        have hf : Function.Injective f := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f]
        have hcomp : ![gen 1, gen 2] = gen ∘ f := by ext i; fin_cases i <;> rfl
        rw [hcomp]; exact hgenQ.comp f hf
      exact trdeg_adjoin_pair_eq_two h12
    exact_mod_cast hcard
  have htrUV : trdegNat E (U ⊔ V) = 3 := by
    have hcard : ((trdegNat E (U ⊔ V) : ℕ) : Cardinal) = ((3 : ℕ) : Cardinal) := by
      rw [trdegNat_cast_eq E h0 hadd (U ⊔ V)]
      have hspanUV : U ⊔ V = Submodule.span ℚ (Set.range x) := by
        rw [Submodule.span_range_eq_iSup]
        apply le_antisymm
        · refine sup_le ?_ ?_
          · rw [Submodule.span_le]; rintro _ rfl
            exact (le_iSup (fun i : Fin 2 => Submodule.span ℚ {x i}) 0)
              (Submodule.mem_span_singleton_self _)
          · rw [Submodule.span_le]; rintro _ rfl
            exact (le_iSup (fun i : Fin 2 => Submodule.span ℚ {x i}) 1)
              (Submodule.mem_span_singleton_self _)
        · refine iSup_le fun i => ?_
          fin_cases i
          · exact le_sup_left
          · exact le_sup_right
      rw [hspanUV, expFieldGen_span_trdeg_eq E h0 hadd]
      have hset : Set.range x ∪ Set.range (fun i => ((E (x i) : ℂˣ) : ℂ)) = Set.range gen := by
        ext z
        simp only [Set.mem_union, Set.mem_range, x, hEx]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨2, rfl⟩
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact Or.inl ⟨0, rfl⟩
          · exact Or.inl ⟨1, rfl⟩
          · exact Or.inr ⟨0, rfl⟩
      rw [hset]
      have hle3 : Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (Set.range gen)) ≤ ((3 : ℕ) : Cardinal) :=
        (trdeg_adjoin_le_card (Set.range gen)).trans (by simpa using Cardinal.mk_range_le (f := gen))
      let L := IntermediateField.adjoin ℚ (Set.range gen)
      let f : Fin 3 → L := fun i => ⟨gen i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
      have hf : AlgebraicIndependent ℚ f := by
        rw [algebraicIndependent_iff] at hgenQ ⊢
        intro P hP; apply hgenQ P
        have hcomp : L.val.comp (MvPolynomial.aeval f) = MvPolynomial.aeval gen :=
          MvPolynomial.algHom_ext fun i => by simp [f]
        have h1 := congrArg (fun φ => φ P) hcomp
        change L.val (MvPolynomial.aeval f P) = MvPolynomial.aeval gen P at h1
        rw [← h1, hP, map_zero]
      exact le_antisymm hle3 (by simpa using hf.cardinalMk_le_trdeg)
    exact_mod_cast hcard
  have hpU : predim E U = 1 := by unfold predim; rw [htrU, hfinU]; norm_num
  have hpV : predim E V = 1 := by unfold predim; rw [htrV, hfinV]; norm_num
  have hpUV : predim E (U ⊔ V) = 1 := by unfold predim; rw [htrUV, hfinUV]; norm_num
  have hpInf : predim E (U ⊓ V) = 0 := by rw [hdisj, predim_bot E h0]
  exact ⟨E, U, V, h0, hadd, hdisj, hpU, hpV, hpUV, hpInf, by omega⟩

/-- **O3 Control 4 (Strict Submodularity `<` inside the `T4.2` Lock-1 Model):**
Splitting `D₀ = U ⊔ V` with `U < D₀`, `V < D₀`, `U ⊓ V = ⊥` gives `predim U ≥ 0`, `predim V ≥ 0`,
`predim (U ⊔ V) = -1`, `predim (U ⊓ V) = 0`, hence strict submodularity
`predim (U ⊔ V) + predim (U ⊓ V) = -1 < 0 ≤ predim U + predim V`. -/
theorem o3_submodular_strict_lock1_t42 :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (E : K → Kˣ) (U V : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      U ⊓ V = ⊥ ∧
      0 ≤ predim E U ∧ 0 ≤ predim E V ∧
      predim E (U ⊔ V) = -1 ∧ predim E (U ⊓ V) = 0 ∧
      predim E (U ⊔ V) + predim E (U ⊓ V) < predim E U + predim E V := by
  obtain ⟨K, _, _, _, _, E, i_K, π_K, ℓ, w₂, w₃, D₀, h0, hadd, _, _, _,
    _, _, _, _, _, hrank, hneg, hprop, _, _, _, _, _⟩ :=
    lock1_predim_collapse_tet4 2 (by decide)
  haveI : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis ℚ D₀
  have h5 : Module.finrank ℚ D₀ = 5 := hrank
  let U : Submodule ℚ K := Submodule.span ℚ (Set.range (fun j : Fin 4 => (b (Fin.cast h5.symm j.castSucc) : K)))
  let V : Submodule ℚ K := Submodule.span ℚ {(b (Fin.cast h5.symm ⟨4, by decide⟩) : K)}
  have hUV_eq : U ⊔ V = D₀ := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (b _).2
      · rw [Submodule.span_le]; rintro _ rfl; exact (b _).2
    · intro x hx
      have hsum : (⟨x, hx⟩ : D₀) = ∑ j : Fin (Module.finrank ℚ D₀), b.repr ⟨x, hx⟩ j • b j :=
        (b.sum_repr _).symm
      have hx_eq : x = ∑ j : Fin (Module.finrank ℚ D₀), b.repr ⟨x, hx⟩ j • (b j : K) := by
        have h1 := congrArg (fun v : D₀ => (v : K)) hsum
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [hx_eq]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      have hj_val : j.1 < 5 := h5 ▸ j.2
      by_cases hj4 : j.1 < 4
      · refine Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j.1, hj4⟩, ?_⟩)
        congr 1
      · have hj_eq : j = Fin.cast h5.symm ⟨4, by decide⟩ := Fin.ext (by simp; omega)
        rw [hj_eq]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hdisj : U ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxV⟩
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hxV
    by_cases hq0 : q = 0
    · simp [hq0]
    · exfalso
      have hmem : (b (Fin.cast h5.symm ⟨4, by decide⟩) : K) ∈ U := by
        have h1 : q⁻¹ • (q • (b (Fin.cast h5.symm ⟨4, by decide⟩) : K)) ∈ U := U.smul_mem q⁻¹ hxU
        simpa [smul_smul, inv_mul_cancel₀ hq0] using h1
      have hli_b : LinearIndependent ℚ (fun j : Fin (Module.finrank ℚ D₀) => (b j : K)) :=
        b.linearIndependent.map' D₀.subtype D₀.ker_subtype
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      let d : Fin (Module.finrank ℚ D₀) → ℚ := fun j =>
        if hj : j.1 < 4 then c ⟨j.1, hj⟩ else -1
      have hsum0 : ∑ j : Fin (Module.finrank ℚ D₀), d j • (b j : K) = 0 := by
        have hsplit : (∑ j : Fin (Module.finrank ℚ D₀), d j • (b j : K)) =
            (∑ j : Fin 4, c j • (b (Fin.cast h5.symm j.castSucc) : K)) -
              (b (Fin.cast h5.symm ⟨4, by decide⟩) : K) := by
          have hcast : ∑ j : Fin (Module.finrank ℚ D₀), d j • (b j : K) =
              ∑ j : Fin 5, d (Fin.cast h5.symm j) • (b (Fin.cast h5.symm j) : K) :=
            (Fintype.sum_equiv (finCongr h5.symm) _ _ fun _ => rfl).symm
          have hsum4 : (∑ j : Fin 4, d (Fin.cast h5.symm j.castSucc) •
                (b (Fin.cast h5.symm j.castSucc) : K)) =
              ∑ j : Fin 4, c j • (b (Fin.cast h5.symm j.castSucc) : K) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj4 : (Fin.cast h5.symm j.castSucc : Fin (Module.finrank ℚ D₀)).1 < 4 := j.isLt
            simp only [d, hj4, ↓reduceDIte]
            rfl
          have hlast : d (Fin.cast h5.symm (Fin.last 4)) •
                (b (Fin.cast h5.symm (Fin.last 4)) : K) =
              -(b (Fin.cast h5.symm ⟨4, by decide⟩) : K) := by
            have h4 : ¬ ((Fin.cast h5.symm (Fin.last 4) : Fin (Module.finrank ℚ D₀)).1 < 4) := by simp
            simp only [d, h4, ↓reduceDIte, neg_smul, one_smul]
            rfl
          rw [hcast, Fin.sum_univ_castSucc, hsum4, hlast, sub_eq_add_neg]
        rw [hsplit, hc, sub_self]
      have hd0 := Fintype.linearIndependent_iff.mp hli_b d hsum0 (Fin.cast h5.symm ⟨4, by decide⟩)
      simp [d] at hd0
  have hU_lt : U < D₀ := by
    refine lt_of_le_of_ne (hUV_eq ▸ le_sup_left) ?_
    intro hEq
    have hV_le : V ≤ U := by rw [hEq]; exact hUV_eq ▸ le_sup_right
    have hbot : V = ⊥ := (inf_eq_right.mpr hV_le).symm.trans hdisj
    have h0' : (b (Fin.cast h5.symm ⟨4, by decide⟩) : K) = 0 := by
      have hmem : (b (Fin.cast h5.symm ⟨4, by decide⟩) : K) ∈ (⊥ : Submodule ℚ K) :=
        hbot ▸ Submodule.mem_span_singleton_self _
      exact hmem
    have hne0 := (b.linearIndependent.map' D₀.subtype D₀.ker_subtype).ne_zero
      (Fin.cast h5.symm ⟨4, by decide⟩)
    exact hne0 h0'
  have hV_lt : V < D₀ := by
    refine lt_of_le_of_ne (hUV_eq ▸ le_sup_right) ?_
    intro hEq
    have hfinV : Module.finrank ℚ V ≤ 1 := finrank_span_le_card _ |>.trans (by simp)
    rw [hEq, hrank] at hfinV
    omega
  have hpU : 0 ≤ predim E U := hprop U hU_lt
  have hpV : 0 ≤ predim E V := hprop V hV_lt
  have hpUV : predim E (U ⊔ V) = -1 := by rw [hUV_eq, hneg]
  have hpInf : predim E (U ⊓ V) = 0 := by rw [hdisj, predim_bot E h0]
  exact ⟨K, inferInstance, inferInstance, E, U, V, h0, hadd, hdisj, hpU, hpV, hpUV, hpInf, by omega⟩

end O3Controls

end PiTower.Staging.W7B6ZilberKirbyPredim
