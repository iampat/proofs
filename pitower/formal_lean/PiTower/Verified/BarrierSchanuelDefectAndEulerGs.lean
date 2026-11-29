import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.SchanuelImpliesTet4
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries

/-!
# R5.12a: defect-1 Schanuel on the height-4 barrier models, and the Euler–Gelfond–Schneider
family `exp(π β)`

## Part I: defect-`k` Schanuel over `ℚ̄`

* `SatisfiesSchanuelDefect K E k` (tuple form): `n ≤ trdeg_{ℚ̄} ℚ̄(λ, E λ) + k` for every
  `ℚ`-independent `λ : Fin n → K`. `SatisfiesSchanuelDefectSubspace K E k`: the same with
  `dim_ℚ V` and `ℚ̄(V ∪ E V)` for every finite-dimensional `ℚ`-subspace `V`.
  `satisfiesSchanuelDefect_iff_subspace`: the two forms agree when `E` is a homomorphism.
  Tuple ⇒ subspace needs no hypothesis (evaluate on a basis). Subspace ⇒ tuple uses
  `trdeg_expGraphSet_span_eq`: for a homomorphism, every `E v` with `v ∈ span_ℚ λ` is algebraic
  over `ℚ(λ, E λ)` (`E(q x)^den = E(x)^num`), so `ℚ̄(V ∪ E V)` and `ℚ̄(λ, E λ)` have equal `trdeg`.
* `schanuelConjecture_iff_satisfiesSchanuelDefect_zero`: `PiTower.SchanuelConjecture` is
  defect 0 for `(ℂ, exp)`.
* Engine `satisfiesSchanuelDefectSubspace_one_of_predim_avoiding` (no homomorphism needed): if
  `D₀ ≠ ⊥` and `δ_{ℚ̄}(V) ≥ 0` whenever `¬ D₀ ≤ V`, then defect 1 holds for every `V`. If
  `D₀ ≤ V`, fix `d₀ ∈ D₀ \ {0}`; a complement `W` of `ℚ d₀` inside `V` is a hyperplane
  `V' ≤ V` with `d₀ ∉ V'`, so `dim V - 1 = dim V' ≤ trdeg ℚ̄(V' ∪ E V') ≤ trdeg ℚ̄(V ∪ E V)`.
  The tuple form `satisfiesSchanuelDefect_one_of_predim_avoiding` adds `E 0 = 1` and
  `E (a + b) = E a * E b`.
* `not_satisfiesSchanuelDefect_of_isAlgebraic`: if `λ ∪ E λ` is algebraic over `ℚ(g)`,
  `g : Fin m → K`, and `m + k < n`, defect `k` fails.

## Part II: the barrier models

* `t4_2_barrier_schanuel_defect_one`: for every `N ≥ 2`, the `T4.2` model (`^4 π_K = N`)
  satisfies defect 1 in both forms and fails defect 0 in both forms
  (`ExponentialFieldBarrier.w_t4_2_proper_subspace`: every element of `D₀ ∪ E D₀` is algebraic
  over `ℚ(π_K, ℓ, w₂, w₃)`),
  with `trdeg_{ℚ̄} ℚ̄(D₀ ∪ E D₀) + 1 = 5` exactly. It also carries LW over `ℚ̄` and `ℚ`, the AIL
  suite (AIL, HL, GS, Baker, 4E, 5E, 6E), and the grid bound
  `dim span_ℚ {xᵢ yⱼ} ≤ trdeg_{ℚ̄} ℚ̄(V ∪ E V) + 1` for all `x : Fin d → K`, `y : Fin l → K`.
* `r4_1b_barrier_schanuel_defect_one`: the same for `R4.1b` (`^4_λ r = N`): `dim T_r = 3`, the
  tuple `(λ, β λ, γ λ)` and its values `(r, γ, N)` are algebraic over `ℚ(λ, γ)` (`β` algebraic),
  so `ℚ̄(T_r ∪ E T_r)` is algebraic over `ℚ(λ, γ)`, and
  `trdeg_{ℚ̄} ℚ̄(T_r ∪ E T_r) + 1 = 3` exactly.
* `schanuel_defect_zero_vs_one_contrast`: defect 0 for `(ℂ, exp)` implies `^4 π ∉ ℤ`
  (`schanuel_implies_not_int_tet4`), while for every `N ≥ 2` some exponential field with
  `^4 π_K = N` satisfies defect 1 at every tuple size together with LW and the AIL suite.
  So these properties cannot refute `^4 π = N` by an argument valid in all exponential fields.
  This is a statement about abstract exponential fields, not about `(ℂ, exp)`.

## Part III: `exp(π β)`

* `transcendental_exp_pi_mul`: for algebraic `β ∉ iℚ`, `exp(π β)` is transcendental
  (Gelfond–Schneider at `α = -1 = exp(iπ)` with exponent `-iβ`).
* `transcendental_real_exp_pi_mul`, `irrational_real_exp_pi_mul`: real `r ≠ 0` algebraic.
  This is `FrozenRound3.T_T1_3` (proved as `GelfondSchneiderCorollaries.t1_3`), derived again
  here from the complex form. Instances `e^π`, `e^{-π}`, `e^{π √2}`.
* O3: `o3_euler_gs_imag_rat_witness` (every `β = q i`, `q ∈ ℚ`, gives algebraic `exp(π β)`;
  `β = i` gives `-1`), `o3_euler_gs_i_div_three`, `o3_euler_gs_transcendental_witness`
  (`β = log 2 / π ∉ iℚ` has `exp(π β) = 2`, so `β` is transcendental),
  `o3_defect_engine_nonbot_necessary` (`(ℂ, E = 1)`, `D₀ = ⊥`: hypothesis holds vacuously and
  defect 1 fails at `![1, i]`).

## O5 (dated check 2026-11-29)
Pinned Mathlib `fc4f59e5` (`lake-manifest.json`): a case-insensitive grep of `Mathlib/` for
`schanuel`, `zilber`, `predimension`, `pseudo-exponential` returns no file. Repository at
`5406870`: a grep of `Verified/` for `Defect` returns nothing; the nearest notion is
`SatisfiesSchanuelPredimUpTo` (`δ(V) ≥ 0` for `dim V ≤ k`) in `AsymmetricGelfondAndBarrierLw`.
Novelty: Parts I-II (unconditional content) first formalization; the predimension-to-Schanuel
argument is standard (B. Zilber, Ann. Pure Appl. Logic 132 (2005); J. Kirby, Bull. LMS 42 (2010)).
The first conjunct of `schanuel_defect_zero_vs_one_contrast` assumes Schanuel for `(ℂ, exp)`
(`SatisfiesSchanuelDefect ℂ complexExpUnit 0`, equivalent to `PiTower.SchanuelConjecture`):
restatement (conditional) of `schanuel_implies_not_int_tet4`, no unconditional credit.
Part III: routine corollaries of Gelfond–Schneider (1934); the real case is a re-formalization
(prior: `GelfondSchneiderCorollaries.t1_3`). Evidence class: Lean kernel. No `new mathematics`
claim.
-/

namespace PiTower.BarrierSchanuelDefectAndEulerGs

open PiTower.FrozenRound4
open scoped Cardinal

/-! ## Section 1: defect-`k` Schanuel over `ℚ̄` and the hyperplane-avoidance engine -/

section Defect

variable {K : Type} [Field K] [CharZero K]

/-- Defect-`k` Schanuel property of `(K, E)` over `ℚ̄ = algebraicClosure ℚ K`, tuple form:
for every `ℚ`-independent `λ : Fin n → K`, `n ≤ trdeg_{ℚ̄} ℚ̄(λ, E λ) + k`. -/
def SatisfiesSchanuelDefect (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (lam : Fin n → K), LinearIndependent ℚ lam →
    (n : Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)))) + k

/-- Defect-`k` Schanuel property, subspace form: `dim_ℚ V ≤ trdeg_{ℚ̄} ℚ̄(V ∪ E V) + k` for
every finite-dimensional `ℚ`-subspace `V ≤ K`. -/
def SatisfiesSchanuelDefectSubspace (K : Type) [Field K] [CharZero K] (E : K → Kˣ) (k : ℕ) :
    Prop :=
  ∀ V : Submodule ℚ K, FiniteDimensional ℚ V →
    (Module.finrank ℚ V : Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (expGraphSet (D := ⊤) (fun x => E x.1) V le_top)) + k

omit [CharZero K] in
/-- `Algebra.trdeg` is monotone along inclusions of generating sets. -/
theorem trdeg_adjoin_mono (B : Type) [Field B] [Algebra B K] {S T : Set K} (h : S ⊆ T) :
    Algebra.trdeg B ↥(IntermediateField.adjoin B S) ≤
      Algebra.trdeg B ↥(IntermediateField.adjoin B T) :=
  trdeg_le_of_injective (IntermediateField.inclusion (IntermediateField.adjoin.mono B S T h))
    (IntermediateField.inclusion_injective _)

/-- If every element of `S` is algebraic over an intermediate field `G`, then
`trdeg_ℚ ℚ(S) ≤ trdeg_ℚ G`. -/
theorem trdeg_adjoin_le_of_forall_isAlgebraic (G : IntermediateField ℚ K) {S : Set K}
    (hS : ∀ x ∈ S, IsAlgebraic ↥G x) :
    Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ S) ≤ Algebra.trdeg ℚ ↥G := by
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ S
  let LG : IntermediateField ↥G K := IntermediateField.adjoin ↥G S
  have : Algebra.IsAlgebraic ↥G ↥LG :=
    IntermediateField.isAlgebraic_adjoin fun z hz => (hS z hz).isIntegral
  have hadd := trdeg_add_eq (A := ↥LG) ℚ ↥G
  have htr0 : Algebra.trdeg ↥G ↥LG = 0 := trdeg_eq_zero
  rw [htr0, add_zero] at hadd
  have hL_le_LG : L ≤ LG.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact IntermediateField.subset_adjoin ↥G _ hx
  let ι : ↥L →ₐ[ℚ] ↥LG :=
    { toFun := fun x => ⟨x.1, hL_le_LG x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hle := trdeg_le_of_injective ι
    (fun a b h => Subtype.ext (congrArg (fun z : ↥LG => (z : K)) h))
  exact hle.trans hadd.symm.le

/-- `E` maps the `ℚ`-span of `S` to elements algebraic over any intermediate field `G`
containing all `E s` (`s ∈ S`), provided `E` is a homomorphism. -/
theorem isAlgebraic_E_of_mem_span_over {E : K → Kˣ} (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (G : IntermediateField ℚ K) {S : Set K}
    (hS : ∀ s ∈ S, ((E s : Kˣ) : K) ∈ G) {v : K} (hv : v ∈ Submodule.span ℚ S) :
    IsAlgebraic ↥G ((E v : Kˣ) : K) := by
  rw [← mem_algebraicClosure_iff]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨_, hS x hx⟩
  | zero => rw [h0, Units.val_one]; exact one_mem _
  | add x y _ _ hx hy => rw [hadd, Units.val_mul]; exact mul_mem hx hy
  | smul q x _ hx =>
    rw [mem_algebraicClosure_iff]
    have hden : ((q.den : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hkey : (q.den : ℕ) • (q • x) = (q.num : ℤ) • x := by
      rw [nsmul_eq_mul, zsmul_eq_mul, Rat.smul_def, ← mul_assoc, Rat.cast_def,
        mul_div_cancel₀ _ hden]
    have hpow : ((E (q • x) : Kˣ) : K) ^ q.den = ((E x : Kˣ) : K) ^ q.num := by
      rw [← Units.val_pow_eq_pow_val, ← PiTower.BarrierModelsSatisfyAil.E_nsmul h0 hadd, hkey,
        PiTower.BarrierModelsSatisfyAil.E_zsmul h0 hadd, Units.val_zpow_eq_zpow_val]
    refine IsAlgebraic.of_pow q.pos ?_
    rw [hpow, ← mem_algebraicClosure_iff]
    exact zpow_mem hx _

/-- The tuple generating set `λ ∪ E λ` is contained in the graph set of `span_ℚ λ`. -/
theorem tupleSet_subset_expGraphSet (E : K → Kˣ) {n : ℕ} (lam : Fin n → K) :
    Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)) ⊆
      expGraphSet (D := ⊤) (fun x => E x.1) (Submodule.span ℚ (Set.range lam)) le_top := by
  rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Or.inl (Submodule.subset_span ⟨i, rfl⟩)
  · exact Or.inr ⟨⟨lam i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩

/-- **Transfer lemma.** For a homomorphism `E`, `trdeg_{ℚ̄} ℚ̄(V ∪ E V) = trdeg_{ℚ̄} ℚ̄(λ, E λ)`
for `V = span_ℚ λ`. -/
theorem trdeg_expGraphSet_span_eq (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) {n : ℕ} (lam : Fin n → K) :
    Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (expGraphSet (D := ⊤) (fun x => E x.1) (Submodule.span ℚ (Set.range lam)) le_top)) =
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)))) := by
  refine le_antisymm ?_ (trdeg_adjoin_mono _ (tupleSet_subset_expGraphSet E lam))
  rw [PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq,
    PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq]
  set T : Set K := Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))
  set G : IntermediateField ℚ K := IntermediateField.adjoin ℚ T
  refine trdeg_adjoin_le_of_forall_isAlgebraic G ?_
  rintro x (hx | ⟨⟨v, hv⟩, rfl⟩)
  · have hxG : x ∈ G := by
      have hxV : x ∈ Submodule.span ℚ (Set.range lam) := hx
      clear hx
      induction hxV using Submodule.span_induction with
      | mem z hz => exact IntermediateField.subset_adjoin ℚ T (Or.inl hz)
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul q a _ ha =>
        rw [Rat.smul_def]
        exact mul_mem (SubfieldClass.ratCast_mem _ q) ha
    exact isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨x, hxG⟩
  · refine isAlgebraic_E_of_mem_span_over h0 hadd G ?_ hv
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ T (Or.inr ⟨i, rfl⟩)

/-- Tuple form ⇒ subspace form (no homomorphism hypothesis): evaluate on a basis of `V`. -/
theorem satisfiesSchanuelDefectSubspace_of_satisfiesSchanuelDefect {E : K → Kˣ} {k : ℕ}
    (h : SatisfiesSchanuelDefect K E k) : SatisfiesSchanuelDefectSubspace K E k := by
  intro V hV
  let b := Module.finBasis ℚ V
  let lam : Fin (Module.finrank ℚ V) → K := fun i => (b i : K)
  have hli : LinearIndependent ℚ lam := b.linearIndependent.map' V.subtype V.ker_subtype
  refine (h _ lam hli).trans (add_le_add_left (trdeg_adjoin_mono _ ?_) _)
  rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Or.inl (b i).2
  · exact Or.inr ⟨b i, rfl⟩

/-- Subspace form ⇒ tuple form, for a homomorphism `E`. -/
theorem satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace {E : K → Kˣ} {k : ℕ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (h : SatisfiesSchanuelDefectSubspace K E k) : SatisfiesSchanuelDefect K E k := by
  intro n lam hli
  have hfin : FiniteDimensional ℚ (Submodule.span ℚ (Set.range lam)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range lam)
  have hrank : Module.finrank ℚ (Submodule.span ℚ (Set.range lam)) = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have := h _ hfin
  rwa [hrank, trdeg_expGraphSet_span_eq E h0 hadd lam] at this

/-- **Equivalence of the two forms** for a homomorphism `E`. -/
theorem satisfiesSchanuelDefect_iff_subspace {E : K → Kˣ} {k : ℕ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b) :
    SatisfiesSchanuelDefect K E k ↔ SatisfiesSchanuelDefectSubspace K E k :=
  ⟨satisfiesSchanuelDefectSubspace_of_satisfiesSchanuelDefect,
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd⟩

/-- The defect property is monotone in `k`. -/
theorem SatisfiesSchanuelDefect.mono {E : K → Kˣ} {k l : ℕ} (hkl : k ≤ l)
    (h : SatisfiesSchanuelDefect K E k) : SatisfiesSchanuelDefect K E l := fun n lam hli =>
  (h n lam hli).trans (add_le_add_right (by exact_mod_cast hkl) _)

/-- **Hyperplane-avoidance engine, subspace form.** If `D₀ ≠ ⊥` and `δ_{ℚ̄}(V) ≥ 0` for every
finite-dimensional `V` with `¬ D₀ ≤ V`, then `dim V ≤ trdeg_{ℚ̄} ℚ̄(V ∪ E V) + 1` for every
finite-dimensional `V`. If `D₀ ≤ V`, pick `d₀ ∈ D₀ \ {0}`; a complement `W` of `ℚ d₀` inside `V`
gives `V' = W ≤ V` with `d₀ ∉ V'` and `dim V = dim V' + 1`. No homomorphism hypothesis. -/
theorem satisfiesSchanuelDefectSubspace_one_of_predim_avoiding (E : K → Kˣ)
    (D₀ : Submodule ℚ K) (hD₀ : D₀ ≠ ⊥)
    (hpredim : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) :
    SatisfiesSchanuelDefectSubspace K E 1 := by
  intro V hV
  by_cases hDV : D₀ ≤ V
  · obtain ⟨d₀, hd₀, hd₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD₀
    let x : V := ⟨d₀, hDV hd₀⟩
    have hx0 : x ≠ 0 := fun h => hd₀ne (congrArg Subtype.val h)
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℚ ∙ x)
    let V' : Submodule ℚ K := W.map V.subtype
    have hV'le : V' ≤ V := Submodule.map_subtype_le V W
    have hd₀V' : d₀ ∉ V' := by
      rintro ⟨w, hwW, hw⟩
      have hwx : w = x := Subtype.ext hw
      have hmem : x ∈ (ℚ ∙ x) ⊓ W := ⟨Submodule.mem_span_singleton_self x, hwx ▸ hwW⟩
      rw [hW.inf_eq_bot, Submodule.mem_bot] at hmem
      exact hx0 hmem
    have hnot : ¬ D₀ ≤ V' := fun h => hd₀V' (h hd₀)
    have hV'fin : FiniteDimensional ℚ V' := Submodule.finiteDimensional_of_le hV'le
    have hP := hpredim V' hV'fin hnot
    unfold ZilberPredimNonnegOverQBar at hP
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hx0] at h1
    have h3 : Module.finrank ℚ V' = Module.finrank ℚ W :=
      (Submodule.equivMapOfInjective V.subtype V.injective_subtype W).finrank_eq.symm
    have hmono : expGraphSet (D := ⊤) (fun x => E x.1) V' le_top ⊆
        expGraphSet (D := ⊤) (fun x => E x.1) V le_top := by
      rintro z (hz | ⟨⟨v, hv⟩, rfl⟩)
      · exact Or.inl (hV'le hz)
      · exact Or.inr ⟨⟨v, hV'le hv⟩, rfl⟩
    rw [← Module.finrank_eq_rank, h3] at hP
    rw [← h1, add_comm, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (hP.trans (trdeg_adjoin_mono _ hmono)) _
  · have hP := hpredim V hV hDV
    unfold ZilberPredimNonnegOverQBar at hP
    rw [← Module.finrank_eq_rank] at hP
    exact hP.trans le_self_add

/-- **Hyperplane-avoidance engine, tuple form (`SatisfiesSchanuelDefect K E 1` at every size
`n`).** Same hypotheses as the subspace form, plus `E` a homomorphism. -/
theorem satisfiesSchanuelDefect_one_of_predim_avoiding (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (D₀ : Submodule ℚ K) (hD₀ : D₀ ≠ ⊥)
    (hpredim : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) :
    SatisfiesSchanuelDefect K E 1 :=
  satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd
    (satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD₀ hpredim)

/-- If all of `λ ∪ E λ` is algebraic over `ℚ(g)` for some `g : Fin m → K`, then
`trdeg_{ℚ̄} ℚ̄(λ, E λ) ≤ m`. -/
theorem trdeg_tupleSet_le_of_isAlgebraic (E : K → Kˣ) {n m : ℕ} (lam : Fin n → K)
    (g : Fin m → K)
    (halg : ∀ x ∈ Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)),
      IsAlgebraic ↥(IntermediateField.adjoin ℚ (Set.range g)) x) :
    Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)))) ≤ m := by
  rw [PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq]
  exact (trdeg_adjoin_le_of_forall_isAlgebraic _ halg).trans
    ((PiTower.ExponentialFieldBarrier.trdeg_adjoin_le_card (K := ℚ) (E := K) (Set.range g)).trans
      (by simpa using Cardinal.mk_range_le (f := g)))

/-- **Defect-`k` failure criterion.** If a `ℚ`-independent `λ : Fin n → K` has all of `λ ∪ E λ`
algebraic over `ℚ(g)` for some `g : Fin m → K` with `m + k < n`, then defect `k` fails. -/
theorem not_satisfiesSchanuelDefect_of_isAlgebraic (E : K → Kˣ) (k : ℕ) {n m : ℕ}
    (lam : Fin n → K) (hli : LinearIndependent ℚ lam) (g : Fin m → K)
    (halg : ∀ x ∈ Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K)),
      IsAlgebraic ↥(IntermediateField.adjoin ℚ (Set.range g)) x)
    (hmn : m + k < n) : ¬ SatisfiesSchanuelDefect K E k := by
  intro h
  have h4 : (n : Cardinal) ≤ (m + k : ℕ) := by
    rw [Nat.cast_add]
    exact (h n lam hli).trans
      (add_le_add_left (trdeg_tupleSet_le_of_isAlgebraic E lam g halg) _)
  have h5 : n ≤ m + k := by exact_mod_cast h4
  omega

/-- Cardinal bookkeeping: `n ≤ T + 1` and `¬ n ≤ T` force `T + 1 = n`. -/
theorem cardinal_add_one_eq_of_le_of_not_le {T : Cardinal} {n : ℕ}
    (h1 : (n : Cardinal) ≤ T + 1) (h2 : ¬ (n : Cardinal) ≤ T) : T + 1 = n := by
  have hlt : T < n := lt_of_not_ge h2
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 (hlt.trans Cardinal.natCast_lt_aleph0)
  have hm1 : n ≤ m + 1 := by exact_mod_cast h1
  have hm2 : m < n := by exact_mod_cast hlt
  have : m + 1 = n := by omega
  exact_mod_cast this

/-- **Grid corollary.** Under defect `k` (subspace form), every `(d × l)` product grid
`V = span_ℚ {xᵢ yⱼ}` has `dim V ≤ trdeg_{ℚ̄} ℚ̄(V ∪ E V) + k`. -/
theorem grid_finrank_le_trdeg_add_of_defect {E : K → Kˣ} {k : ℕ}
    (h : SatisfiesSchanuelDefectSubspace K E k) {d l : ℕ} (x : Fin d → K) (y : Fin l → K) :
    (Module.finrank ℚ (Submodule.span ℚ (Set.range fun p : Fin d × Fin l => x p.1 * y p.2)) :
        Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (expGraphSet (D := ⊤) (fun z => E z.1)
            (Submodule.span ℚ (Set.range fun p : Fin d × Fin l => x p.1 * y p.2)) le_top)) + k :=
  h _ (FiniteDimensional.span_of_finite ℚ (Set.finite_range _))

end Defect

/-! ## Section 2: both height-4 barrier models satisfy defect-1 Schanuel and fail defect 0 -/

section Barrier

open PiTower.BarrierModelsSatisfyAil PiTower.AsymmetricGelfondAndBarrierLw

/-- A submodule containing `m + 1` independent vectors is not `⊥`. -/
theorem ne_bot_of_linearIndependent_subtype {K : Type} [Field K] [CharZero K] {D : Submodule ℚ K} {m : ℕ}
    {y : Fin (m + 1) → D} (hli : LinearIndependent ℚ y) : D ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine ⟨y 0, (y 0).2, fun h => hli.ne_zero 0 (Subtype.ext ?_)⟩
  simpa using h

/-- **T4.2 barrier: defect-1 Schanuel at every tuple size, defect 0 fails.** For every `N ≥ 2`
the barrier model with `^4 π_K = N` satisfies `SatisfiesSchanuelDefect K E 1` (both forms),
violates `SatisfiesSchanuelDefect K E 0` (both forms), has `trdeg_{ℚ̄} ℚ̄(D₀ ∪ E D₀) + 1 = 5`
exactly, satisfies LW (over `ℚ̄` and `ℚ`) and the full AIL suite, and every product grid
`V = span_ℚ {xᵢ yⱼ}` has `dim V ≤ trdeg_{ℚ̄} ℚ̄(V ∪ E V) + 1`. -/
theorem t4_2_barrier_schanuel_defect_one : ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (D₀ : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      D₀ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      Module.finrank ℚ D₀ = 5 ∧
      SatisfiesSchanuelDefect K E 1 ∧ SatisfiesSchanuelDefectSubspace K E 1 ∧
      ¬ SatisfiesSchanuelDefect K E 0 ∧ ¬ SatisfiesSchanuelDefectSubspace K E 0 ∧
      Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
            (expGraphSet (D := ⊤) (fun x => E x.1) D₀ le_top)) + 1 = 5 ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧
      SatisfiesSixExp K E ∧
      (∀ (d l : ℕ) (x : Fin d → K) (y : Fin l → K),
        (Module.finrank ℚ (Submodule.span ℚ (Set.range fun p : Fin d × Fin l => x p.1 * y p.2)) :
            Cardinal) ≤
          Algebra.trdeg ↥(algebraicClosure ℚ K)
            (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
              (expGraphSet (D := ⊤) (fun z => E z.1)
                (Submodule.span ℚ (Set.range fun p : Fin d × Fin l => x p.1 * y p.2)) le_top)) +
            1) := by
  intro N hN
  obtain ⟨K, _, _, _, _, E, i_K, π_K, ℓ, w₂, w₃, D₀, y, h0, hadd, hsurj, hy0, hy1, hy2, hy3,
    hy4, hE0, hE1, hE2, hE3, hE4, hi, hπ, hli, hspan, hker, hpred⟩ :=
    PiTower.FrozenRound3.frozen_T4_2 N hN
  have hpred' : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top :=
    fun V hV hle => (zilberPredim_round3_iff_round4 _ V le_top).1 (hpred V hV hle)
  have hrank : Module.finrank ℚ D₀ = 5 := finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hD₀ : D₀ ≠ ⊥ := ne_bot_of_linearIndependent_subtype hli
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD₀ hpred'
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  have hneg : ¬ ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) D₀ le_top :=
    PiTower.ExponentialFieldBarrier.w_t4_2_proper_subspace N K D₀ (fun d => E d.1)
      (by simpa using h0) (fun a b => hadd a b) i_K π_K ℓ w₂ w₃ y hy0 hy1 hy2 hy3 hy4
      hE0 hE1 hE2 hE3 hE4 hi hli hspan
  have hneg' : ¬ (Module.finrank ℚ D₀ : Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (expGraphSet (D := ⊤) (fun x => E x.1) D₀ le_top)) := by
    intro h
    apply hneg
    unfold ZilberPredimNonnegOverQBar
    rwa [← Module.finrank_eq_rank]
  have hS0 : ¬ SatisfiesSchanuelDefectSubspace K E 0 := by
    intro h
    apply hneg'
    simpa using h D₀ inferInstance
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 := fun h =>
    hS0 (satisfiesSchanuelDefectSubspace_of_satisfiesSchanuelDefect h)
  have hexact := cardinal_add_one_eq_of_le_of_not_le (hS1 D₀ inferInstance) hneg'
  rw [hrank] at hexact
  have hi0 : i_K ≠ 0 := by
    rintro rfl
    norm_num at hi
  have hialg : IsAlgebraic ℚ i_K := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [hi]
    exact isAlgebraic_one.neg
  have hanchor : ∃ d₁ ∈ D₀, Transcendental ℚ d₁ :=
    ⟨y 0, (y 0).2, by rw [hy0]; exact transcendental_mul_of_isAlgebraic hialg hi0 hπ⟩
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd D₀ hanchor hpred'
  have hAIL : SatisfiesAIL K E := by
    refine satisfiesAIL_of_predim_avoiding_subspace E h0 hadd D₀ ⟨y 1, (y 1).2, ?_⟩ hpred'
    rw [hE1]
    exact hπ
  have hrange : Set.range (fun j : Fin 5 => (y j : K)) =
      Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ] := by
    congr 1
    funext j
    fin_cases j <;> simp [hy0, hy1, hy2, hy3, hy4]
  rw [hy0] at hE0
  rw [hy1] at hE1
  rw [hy2] at hE2
  rw [hy3] at hE3
  rw [hy4] at hE4
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, i_K, π_K, ℓ, w₂, w₃,
    D₀, h0, hadd, hsurj, hi, hπ, hE0, hE1, hE2, hE3, hE4, hker, hspan.trans (by rw [hrange]),
    hrank, hT1, hS1, hT0, hS0, by exact_mod_cast hexact, hLWQ,
    satisfiesLW_of_satisfiesLWOverQBar hLWQ, h1, h2, h3, h4, h5, h6, h7,
    fun d l x y' => grid_finrank_le_trdeg_add_of_defect hS1 x y'⟩

/-- **R4.1b barrier: defect-1 Schanuel at every tuple size, defect 0 fails.** For every
non-integer rational `r > 1` and `N ≥ 2` the barrier model with `^4_λ r = N` satisfies
`SatisfiesSchanuelDefect K E 1` (both forms), violates defect 0 (both forms) because
`ℚ̄(T_r ∪ E T_r)` is algebraic over `ℚ(λ, γ)`, has `trdeg_{ℚ̄} ℚ̄(T_r ∪ E T_r) + 1 = 3` exactly, and satisfies LW
and the full AIL suite. -/
theorem r4_1b_barrier_schanuel_defect_one :
    ∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K) (T_r : Submodule ℚ K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      T_r = Submodule.span ℚ (Set.range ![lam, β * lam, γ * lam]) ∧
      Module.finrank ℚ T_r = 3 ∧
      SatisfiesSchanuelDefect K E 1 ∧ SatisfiesSchanuelDefectSubspace K E 1 ∧
      ¬ SatisfiesSchanuelDefect K E 0 ∧ ¬ SatisfiesSchanuelDefectSubspace K E 0 ∧
      Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
            (expGraphSet (D := ⊤) (fun x => E x.1) T_r le_top)) + 1 = 3 ∧
      SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
      SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧ SatisfiesGelfondSchneider K E ∧
      SatisfiesBaker K E ∧ SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧
      SatisfiesSixExp K E := by
  intro r hr hnint N hN
  obtain ⟨K, _, _, _, _, E, τ, lam, β, γ, T_r, t, h0, hadd, hsurj, hτ, hβ, hβirr, hγ, ht0, ht1,
    ht2, hE1, hE2, hE3, hE4, hli, hspan, hker, hpred⟩ :=
    PiTower.FrozenRound4.frozen_R4_1b r hr hnint N hN
  have hrank : Module.finrank ℚ T_r = 3 := finrank_span_eq_of_linearIndependent_subtype hli hspan
  have : FiniteDimensional ℚ T_r := Module.finite_of_finrank_pos (by omega)
  have hD₀ : T_r ≠ ⊥ := ne_bot_of_linearIndependent_subtype hli
  have hS1 : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E T_r hD₀ hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1
  -- the tuple `t = (λ, β λ, γ λ)` and its `E`-values `(r, γ, N)` are algebraic over `ℚ(λ, γ)`
  let lamt : Fin 3 → K := fun j => (t j : K)
  have hlit : LinearIndependent ℚ lamt := hli.map' T_r.subtype T_r.ker_subtype
  let g : Fin 2 → K := ![lam, γ]
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hlamG : lam ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγG : γ ∈ G := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have hβG : IsAlgebraic ↥G β := hβ.tower_top ↥G
  have key : ∀ j : Fin 3, IsAlgebraic ↥G (lamt j) ∧ IsAlgebraic ↥G ((E (lamt j) : Kˣ) : K) := by
    intro j
    fin_cases j
    · show IsAlgebraic ↥G (t 0 : K) ∧ IsAlgebraic ↥G ((E (t 0 : K) : Kˣ) : K)
      rw [ht0, hE1]
      exact ⟨hmemAlg _ hlamG, hmemAlg _ (SubfieldClass.ratCast_mem G r)⟩
    · show IsAlgebraic ↥G (t 1 : K) ∧ IsAlgebraic ↥G ((E (t 1 : K) : Kˣ) : K)
      rw [ht1, hE3]
      exact ⟨hβG.mul (hmemAlg _ hlamG), hmemAlg _ hγG⟩
    · show IsAlgebraic ↥G (t 2 : K) ∧ IsAlgebraic ↥G ((E (t 2 : K) : Kˣ) : K)
      rw [ht2, hE4]
      exact ⟨hmemAlg _ (G.mul_mem hγG hlamG), hmemAlg _ (G.intCast_mem N)⟩
  have halg : ∀ x ∈ Set.range lamt ∪ Set.range (fun i => ((E (lamt i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (key j).1
    · exact (key j).2
  have hT0 : ¬ SatisfiesSchanuelDefect K E 0 :=
    not_satisfiesSchanuelDefect_of_isAlgebraic E 0 lamt hlit g halg (by norm_num)
  have hS0 : ¬ SatisfiesSchanuelDefectSubspace K E 0 := fun h =>
    hT0 (satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd h)
  -- exact value of `trdeg_{ℚ̄} ℚ̄(T_r ∪ E T_r)`
  have hspan' : T_r = Submodule.span ℚ (Set.range lamt) := hspan
  have hgraph : Algebra.trdeg ↥(algebraicClosure ℚ K)
      (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
        (expGraphSet (D := ⊤) (fun x => E x.1) T_r le_top)) ≤ 2 := by
    have h := trdeg_tupleSet_le_of_isAlgebraic E lamt g halg
    rw [← trdeg_expGraphSet_span_eq E h0 hadd lamt, ← hspan'] at h
    exact_mod_cast h
  have hneg' : ¬ (Module.finrank ℚ T_r : Cardinal) ≤
      Algebra.trdeg ↥(algebraicClosure ℚ K)
        (IntermediateField.adjoin ↥(algebraicClosure ℚ K)
          (expGraphSet (D := ⊤) (fun x => E x.1) T_r le_top)) := by
    intro h
    rw [hrank] at h
    have h32 : ((3 : ℕ) : Cardinal) ≤ ((2 : ℕ) : Cardinal) := h.trans (by exact_mod_cast hgraph)
    have : (3 : ℕ) ≤ 2 := by exact_mod_cast h32
    omega
  have hexact := cardinal_add_one_eq_of_le_of_not_le (hS1 T_r inferInstance) hneg'
  rw [hrank] at hexact
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hE1
    have : r = 1 := by exact_mod_cast hE1.symm
    linarith
  have hanchor : ∃ d₁ ∈ T_r, Transcendental ℚ d₁ := by
    by_cases hlam : IsAlgebraic ℚ lam
    · refine ⟨t 2, (t 2).2, ?_⟩
      rw [ht2, mul_comm]
      exact transcendental_mul_of_isAlgebraic hlam hlam0 hγ
    · exact ⟨t 0, (t 0).2, by rw [ht0]; exact hlam⟩
  have hLWQ : SatisfiesLWOverQBar K E :=
    satisfiesLWOverQBar_of_predim_avoiding_subspace E h0 hadd T_r hanchor hpred
  have hAIL : SatisfiesAIL K E := by
    refine satisfiesAIL_of_predim_avoiding_subspace E h0 hadd T_r ⟨t 1, (t 1).2, ?_⟩ hpred
    rw [ht1, hE3]
    exact hγ
  have hrange : Set.range (fun j : Fin 3 => (t j : K)) = Set.range ![lam, β * lam, γ * lam] := by
    congr 1
    funext j
    fin_cases j <;> simp [ht0, ht1, ht2]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, τ, lam, β, γ, T_r,
    h0, hadd, hsurj, hτ, hβ, hβirr, hγ, hE1, hE2, hE3, hE4, hker, hspan.trans (by rw [hrange]),
    hrank, hT1, hS1, hT0, hS0, by exact_mod_cast hexact, hLWQ,
    satisfiesLW_of_satisfiesLWOverQBar hLWQ, h1, h2, h3, h4, h5, h6, h7⟩

/-- The complex exponential as a map `ℂ → ℂˣ`. -/
noncomputable def complexExpUnit (z : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

/-- Schanuel's conjecture (`PiTower.SchanuelConjecture`, over `ℚ`) is exactly defect-0
Schanuel over `ℚ̄` for `(ℂ, exp)`. -/
theorem schanuelConjecture_iff_satisfiesSchanuelDefect_zero :
    PiTower.SchanuelConjecture ↔ SatisfiesSchanuelDefect ℂ complexExpUnit 0 := by
  unfold PiTower.SchanuelConjecture SatisfiesSchanuelDefect
  refine forall_congr' fun n => forall_congr' fun z => imp_congr_right fun _ => ?_
  rw [PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq, Nat.cast_zero, add_zero]
  rfl

/-- **Sharp structural contrast.** Defect-0 Schanuel for `(ℂ, exp)` implies `^4 π ∉ ℤ`
(`schanuel_implies_not_int_tet4`). Defect-1 Schanuel at every tuple size, together with
LW, AIL, HL, GS, Baker, 4E, 5E and 6E, holds in an exponential field with `^4 π_K = N` for every
integer `N ≥ 2`, where defect 0 fails. So no argument that uses only defect-1 Schanuel (plus
these properties) and is valid in all exponential fields can show `^4 π ∉ ℤ`. -/
theorem schanuel_defect_zero_vs_one_contrast :
    (SatisfiesSchanuelDefect ℂ complexExpUnit 0 →
        ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)) ∧
    (∀ N : ℤ, 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
        i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
        ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
        ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
        ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
        SatisfiesSchanuelDefect K E 1 ∧ ¬ SatisfiesSchanuelDefect K E 0 ∧
        SatisfiesLW K E ∧ SatisfiesAIL K E ∧ SatisfiesHermiteLindemann K E ∧
        SatisfiesGelfondSchneider K E ∧ SatisfiesBaker K E ∧ SatisfiesFourExp K E ∧
        SatisfiesFiveExp K E ∧ SatisfiesSixExp K E) := by
  refine ⟨fun h => PiTower.schanuel_implies_not_int_tet4
    (schanuelConjecture_iff_satisfiesSchanuelDefect_zero.2 h), fun N hN => ?_⟩
  obtain ⟨K, _, _, _, _, E, i_K, π_K, ℓ, w₂, w₃, _, h0, hadd, _, hi, hπ, hE0, hE1, hE2, hE3,
    hE4, _, _, _, hT1, _, hT0, _, _, _, hLW, hAIL, hHL, hGS, hB, h4, h5, h6, _⟩ :=
    t4_2_barrier_schanuel_defect_one N hN
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, i_K, π_K, ℓ, w₂, w₃,
    h0, hadd, hi, hπ, hE0, hE1, hE2, hE3, hE4, hT1, hT0, hLW, hAIL, hHL, hGS, hB, h4, h5, h6⟩

end Barrier

/-! ## Section 3: uniform O2 Euler–Gelfond–Schneider family `exp(π β)` -/

section EulerGs

/-- `i` is algebraic over `ℚ`. -/
theorem isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h0
    have := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
    simp at this
  · simp

/-- **Euler–Gelfond–Schneider family.** For every algebraic `β ∉ iℚ`, `exp(π β)` is
transcendental. Gelfond–Schneider at `α = -1 = exp(iπ)` with exponent `-iβ`. -/
theorem transcendental_exp_pi_mul {β : ℂ} (hβ : IsAlgebraic ℚ β)
    (hβI : ¬ ∃ q : ℚ, β = (q : ℂ) * Complex.I) :
    Transcendental ℚ (Complex.exp ((Real.pi : ℂ) * β)) := by
  have hneg1 : IsAlgebraic ℚ (-1 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ))
  have hβ' : IsAlgebraic ℚ (-Complex.I * β) :=
    ((isAlgebraic_I.neg).isIntegral.mul hβ.isIntegral).isAlgebraic
  have hβ'irr : ¬ ∃ q : ℚ, -Complex.I * β = (q : ℂ) := by
    rintro ⟨q, hq⟩
    refine hβI ⟨q, ?_⟩
    have hβeq : β = Complex.I * (-Complex.I * β) := by
      linear_combination β * Complex.I_mul_I
    rw [hβeq, hq, mul_comm]
  have hlam : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h := PiTower.gelfond_schneider_complex hneg1 hβ' hβ'irr hlam hexp
  have harg : -Complex.I * β * (Complex.I * (Real.pi : ℂ)) = (Real.pi : ℂ) * β := by
    linear_combination (-(β * (Real.pi : ℂ))) * Complex.I_mul_I
  rwa [harg] at h

/-- Real form: `exp(π r)` is transcendental for every non-zero real algebraic `r`
(`FrozenRound3.T_T1_3`, re-derived from `transcendental_exp_pi_mul`). -/
theorem transcendental_real_exp_pi_mul {r : ℝ} (hr : r ≠ 0) (halg : IsAlgebraic ℚ r) :
    Transcendental ℚ (Real.exp (Real.pi * r)) := by
  have hC : IsAlgebraic ℚ (r : ℂ) := PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg
  have hI : ¬ ∃ q : ℚ, (r : ℂ) = (q : ℂ) * Complex.I := by
    rintro ⟨q, hq⟩
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    simp at hre him
    exact hr (by rw [hre])
  have h := transcendental_exp_pi_mul hC hI
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp] at h
  exact PiTower.transcendental_real_of_ofReal h

/-- `exp(π r)` is irrational for every non-zero real algebraic `r`. -/
theorem irrational_real_exp_pi_mul {r : ℝ} (hr : r ≠ 0) (halg : IsAlgebraic ℚ r) :
    Irrational (Real.exp (Real.pi * r)) :=
  (transcendental_real_exp_pi_mul hr halg).irrational

/-- Gelfond's constant `e^π` is transcendental (`r = 1`). -/
theorem transcendental_exp_pi' : Transcendental ℚ (Real.exp Real.pi) := by
  simpa using transcendental_real_exp_pi_mul one_ne_zero isAlgebraic_one

/-- `e^{-π}` is transcendental (`r = -1`). -/
theorem transcendental_exp_neg_pi : Transcendental ℚ (Real.exp (-Real.pi)) := by
  simpa using transcendental_real_exp_pi_mul (neg_ne_zero.2 one_ne_zero) isAlgebraic_one.neg

/-- `e^{π √2}` is transcendental (`r = √2`). -/
theorem transcendental_exp_pi_mul_sqrt_two :
    Transcendental ℚ (Real.exp (Real.pi * Real.sqrt 2)) := by
  have halg : IsAlgebraic ℚ (Real.sqrt 2) := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  exact transcendental_real_exp_pi_mul (by positivity) halg

/-! ## Section 4: O3 sharpness and hypothesis-necessity witnesses -/

/-- `exp(π q i)` is algebraic for every rational `q`: `exp(π q i)^(2 den q) = 1`. -/
theorem isAlgebraic_exp_pi_mul_rat_mul_I (q : ℚ) :
    IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * ((q : ℂ) * Complex.I))) := by
  refine IsAlgebraic.of_pow (n := 2 * q.den) (by have := q.pos; omega) ?_
  have hden : ((q.den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hq : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hden]
  have h1 : Complex.exp ((Real.pi : ℂ) * ((q : ℂ) * Complex.I)) ^ (2 * q.den) = 1 := by
    rw [← Complex.exp_nat_mul]
    have : ((2 * q.den : ℕ) : ℂ) * ((Real.pi : ℂ) * ((q : ℂ) * Complex.I)) =
        (q.num : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hq
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1]
  exact isAlgebraic_one

/-- **O3: `β ∉ iℚ` is necessary.** Every `β = q i` (`q ∈ ℚ`) is algebraic and lies in `iℚ`, and
`exp(π β)` is algebraic; at `β = i`, `exp(π i) = -1`. -/
theorem o3_euler_gs_imag_rat_witness :
    (∀ q : ℚ, IsAlgebraic ℚ ((q : ℂ) * Complex.I) ∧
      (∃ q' : ℚ, (q : ℂ) * Complex.I = (q' : ℂ) * Complex.I) ∧
      IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * ((q : ℂ) * Complex.I)))) ∧
    (IsAlgebraic ℚ Complex.I ∧ (∃ q : ℚ, Complex.I = (q : ℂ) * Complex.I) ∧
      Complex.exp ((Real.pi : ℂ) * Complex.I) = -1) := by
  refine ⟨fun q => ⟨?_, ⟨q, rfl⟩, isAlgebraic_exp_pi_mul_rat_mul_I q⟩,
    isAlgebraic_I, ⟨1, by simp⟩, Complex.exp_pi_mul_I⟩
  exact ((isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q).isIntegral.mul
    isAlgebraic_I.isIntegral).isAlgebraic

/-- The `β = i/3` instance: `exp(π i / 3)` is algebraic (it is a primitive 6th root of unity). -/
theorem o3_euler_gs_i_div_three :
    IsAlgebraic ℚ (Complex.I / 3) ∧ (∃ q : ℚ, Complex.I / 3 = (q : ℂ) * Complex.I) ∧
      IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * (Complex.I / 3))) := by
  have hq : Complex.I / 3 = (((1 / 3 : ℚ) : ℚ) : ℂ) * Complex.I := by
    push_cast
    ring
  refine ⟨?_, ⟨1 / 3, hq⟩, ?_⟩
  · rw [hq]
    exact ((isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1 / 3 : ℚ)).isIntegral.mul
      isAlgebraic_I.isIntegral).isAlgebraic
  · rw [hq]
    exact isAlgebraic_exp_pi_mul_rat_mul_I (1 / 3)

/-- **O3: algebraicity of `β` is necessary.** At `β = log 2 / π` (real, non-zero, so `β ∉ iℚ`),
`exp(π β) = 2`; by `transcendental_exp_pi_mul`, `β` is transcendental. -/
theorem o3_euler_gs_transcendental_witness :
    Complex.exp ((Real.pi : ℂ) * ((Real.log 2 / Real.pi : ℝ) : ℂ)) = 2 ∧
      (¬ ∃ q : ℚ, ((Real.log 2 / Real.pi : ℝ) : ℂ) = (q : ℂ) * Complex.I) ∧
      Transcendental ℚ ((Real.log 2 / Real.pi : ℝ) : ℂ) := by
  have hexp : Complex.exp ((Real.pi : ℂ) * ((Real.log 2 / Real.pi : ℝ) : ℂ)) = 2 := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ Real.pi_ne_zero, ← Complex.ofReal_exp,
      Real.exp_log (by norm_num)]
    norm_num
  have hne : Real.log 2 / Real.pi ≠ 0 :=
    div_ne_zero (Real.log_pos (by norm_num)).ne' Real.pi_ne_zero
  have hI : ¬ ∃ q : ℚ, ((Real.log 2 / Real.pi : ℝ) : ℂ) = (q : ℂ) * Complex.I := by
    rintro ⟨q, hq⟩
    have hre := congrArg Complex.re hq
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ratCast_re, Complex.I_re, mul_zero,
      Complex.ratCast_im, Complex.I_im, mul_one, sub_zero] at hre
    exact hne hre
  refine ⟨hexp, hI, fun halg => transcendental_exp_pi_mul halg hI ?_⟩
  rw [hexp]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ))

/-- **O3: `D₀ ≠ ⊥` is necessary in the hyperplane-avoidance engine.** On `(ℂ, E = 1)` with
`D₀ = ⊥` the predimension hypothesis holds (vacuously: `⊥ ≤ V` always), `E` is a homomorphism,
and defect 1 fails at `![1, i]`: `2 > trdeg_{ℚ̄} ℚ̄(1, i) + 1 = 1`. -/
theorem o3_defect_engine_nonbot_necessary :
    ∃ (E : ℂ → ℂˣ) (D₀ : Submodule ℚ ℂ),
      E 0 = 1 ∧ (∀ a b : ℂ, E (a + b) = E a * E b) ∧ D₀ = ⊥ ∧
      (∀ V : Submodule ℚ ℂ, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
        ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) ∧
      ¬ SatisfiesSchanuelDefect ℂ E 1 := by
  refine ⟨fun _ => 1, ⊥, rfl, fun _ _ => (mul_one 1).symm, rfl,
    fun V _ hV => absurd bot_le hV, ?_⟩
  have hli : LinearIndependent ℚ ![(1 : ℂ), Complex.I] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [Rat.smul_def, Rat.smul_def, mul_one] at hst
    have hre := congrArg Complex.re hst
    have him := congrArg Complex.im hst
    simp at hre him
    exact ⟨hre, him⟩
  let g : Fin 0 → ℂ := ![]
  refine not_satisfiesSchanuelDefect_of_isAlgebraic _ 1 ![(1 : ℂ), Complex.I] hli g ?_
    (by norm_num)
  have hQ : ∀ z : ℂ, IsAlgebraic ℚ z →
      IsAlgebraic ↥(IntermediateField.adjoin ℚ (Set.range g)) z := fun z hz =>
    hz.tower_top _
  rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · fin_cases j
    · exact hQ _ (by simpa using isAlgebraic_one)
    · exact hQ _ isAlgebraic_I
  · exact hQ _ (by simpa using isAlgebraic_one)

end EulerGs

end PiTower.BarrierSchanuelDefectAndEulerGs
