import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.PiTranscendental
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8ElementaryEMeasure
import PiTower.Verified.Round8BivarSiegelGmGeneral
import PiTower.Verified.Round8ScaleSteppingTrdegThree
import PiTower.Verified.Round8PureGmTrdegTwo
import PiTower.Verified.Round8Height2SuperRootTranscendence

/-!
# Round 8 Wave 11 (`w11_a1_unconditional_trdeg_three_suite`): Unconditional `3 ≤ Algebra.trdeg ℚ K` Master Engine & Ten-Family Corollary Suite

Formalizes unconditionally in Lean 4 (zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

1. **Section 1 — Parametric Master `3 ≤ Algebra.trdeg ℚ K` Engines:**
   - `two_le_trdeg_of_gm_grid`: automatic `(2 : Cardinal) ≤ Algebra.trdeg ℚ K` for any `q ≥ 4`
     from the `5 × 4` subgrid (`PiTower.Round8PureGmTrdegTwo.gm_trdeg_two_five_four`).
   - `three_le_trdeg_pure_gm_general_of_poly_measure_exp` (and log-measure variant):
     for any `q ≥ 4`, any `α ∈ K` with `HasPolyTranscendenceMeasureExp α A B` and
     `2 * (A + 1) * (2 * q + 1) < q * (q + 1)`, proves `(3 : Cardinal) ≤ Algebra.trdeg ℚ K`.
   - `three_le_trdeg_pure_gm_25_24_with_e`: unconditional `25 × 24` master theorem using
     `e = Complex.exp 1` (`A = 5, B = 4`, `588 < 600`).
   - `three_le_trdeg_pure_gm_13_12_of_measure_A2`: reusable `13 × 12` specialization (`A = 2`, `150 < 156`).
   - `exists_algIndep_triple_of_three_le_trdeg`: extracts `a, b, c ∈ K` with `AlgebraicIndependent ℚ ![a, b, c]`.
   - `three_le_trdeg_real_adjoin_of_complex`: clean `ℝ ↔ ℂ` `trdeg` lift via `Complex.ofRealHom`.

2. **Section 2 — Master Real `ℤ`-Sumset `25 × 24` Combinators (With Rational Dropouts):**
   - `three_le_trdeg_real_exp_zpow_sumset_with_e` and four standard grid templates:
     48-value exponential powers, 47-value rational-base powers, 46-value dual-rational powers,
     and 47-value centered rational powers.

3. **Section 3 — Ten Unconditional `3 ≤ Algebra.trdeg ℚ K` Families (Track A & Track B).**

4. **Section 4 — O3 Hypothesis-Necessity Controls (`θ = 2` and `x = 0` Collapse to `trdeg = 1`).**
-/

namespace PiTower.Staging.W11A1UnconditionalTrdegThree

open scoped Cardinal Polynomial
open IntermediateField
open PiTower.Round8ElementaryEMeasure
open PiTower.Round8BivarSiegelGmGeneral
open PiTower.Round8ScaleSteppingTrdegThree
open PiTower.Round8PureGmTrdegTwo
open PiTower.Round8Height2SuperRootTranscendence

noncomputable section

/-! ## Section 1: Parametric Master `3 ≤ Algebra.trdeg ℚ K` Engines -/

section MasterEngines

/-- Inclusion `K →ₐ[ℚ] F` aligned with `DivisionRing.toRatAlgebra` on `↥K`. -/
private def fieldValAlgHom {F : Type*} [Field F] [Algebra ℚ F]
    (K : IntermediateField ℚ F) : K →ₐ[ℚ] F where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  commutes' q := by
    let f : ℚ →+* F := K.toSubfield.subtype.comp (algebraMap ℚ K)
    exact RingHom.congr_fun (RingHom.ext_rat f (algebraMap ℚ F)) q

@[simp]
private lemma fieldValAlgHom_apply {F : Type*} [Field F] [Algebra ℚ F]
    (K : IntermediateField ℚ F) (x : K) : fieldValAlgHom K x = x.1 := rfl

/-- Helper: an algebraically independent `Fin n`-tuple inside `K` bounds `Algebra.trdeg ℚ K` below
by `(n : Cardinal)`. -/
theorem le_trdeg_of_algIndep_fin {F : Type*} [Field F] [Algebra ℚ F]
    (K : IntermediateField ℚ F) {n : ℕ} {f : Fin n → F}
    (hf_mem : ∀ i, f i ∈ K) (hf : AlgebraicIndependent ℚ f) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ K := by
  let fK : Fin n → K := fun i => ⟨f i, hf_mem i⟩
  have hf' : AlgebraicIndependent ℚ (fun i => (fieldValAlgHom K) (fK i)) := hf
  have hfK : AlgebraicIndependent ℚ fK :=
    (AlgHom.algebraicIndependent_iff (fieldValAlgHom K) (fun _ _ h => Subtype.ext h)).mp hf'
  simpa using hfK.lift_cardinalMk_le_trdeg

/-- Automatic `(2 : Cardinal) ≤ Algebra.trdeg ℚ K` from any `(q + 1) × q` pure exponential grid
(`q ≥ 4`) by restricting to the `5 × 4` subgrid and applying `gm_trdeg_two_five_four`. -/
theorem two_le_trdeg_of_gm_grid {q : ℕ} (hq : 4 ≤ q) (K : IntermediateField ℚ ℂ)
    {x : Fin (q + 1) → ℂ} {y : Fin q → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hmem : ∀ (i : Fin (q + 1)) (j : Fin q), Complex.exp (x i * y j) ∈ K) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ K := by
  let x₅ : Fin 5 → ℂ := fun i => x (Fin.castLE (by omega) i)
  let y₄ : Fin 4 → ℂ := fun j => y (Fin.castLE (by omega) j)
  have hx₅ : LinearIndependent ℚ x₅ := hx.comp _ (Fin.castLE_injective (by omega))
  have hy₄ : LinearIndependent ℚ y₄ := hy.comp _ (Fin.castLE_injective (by omega))
  have hnot0 := gm_trdeg_two_five_four hx₅ hy₄ 0
  push Not at hnot0
  obtain ⟨i₀, j₀, htr0⟩ := hnot0
  let u : ℂ := Complex.exp (x₅ i₀ * y₄ j₀)
  have hu_tr : Transcendental ℚ u := Transcendental.of_tower_top ℚ htr0
  have hnotu := gm_trdeg_two_five_four hx₅ hy₄ u
  push Not at hnotu
  obtain ⟨i₁, j₁, htru⟩ := hnotu
  let v : ℂ := Complex.exp (x₅ i₁ * y₄ j₁)
  have hind : AlgebraicIndependent ℚ ![u, v] :=
    PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental hu_tr htru
  refine le_trdeg_of_algIndep_fin K (f := ![u, v]) (fun k => ?_) hind
  fin_cases k
  · exact hmem _ _
  · exact hmem _ _

/-- Parametric master `3 ≤ Algebra.trdeg ℚ K` engine from any `α ∈ K` satisfying
`HasPolyTranscendenceMeasureExp α A B` and a `(q + 1) × q` pure exponential grid (`q ≥ 4`) with
exponent margin `2 * (A + 1) * (2 * q + 1) < q * (q + 1)`. -/
theorem three_le_trdeg_pure_gm_general_of_poly_measure_exp
    {q : ℕ} (hq : 4 ≤ q) (K : IntermediateField ℚ ℂ)
    {α : ℂ} (hαK : α ∈ K) {A B : ℕ}
    (hmeas : HasPolyTranscendenceMeasureExp α A B)
    (hgap : 2 * (A + 1) * (2 * q + 1) < q * (q + 1))
    {x : Fin (q + 1) → ℂ} {y : Fin q → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hmem : ∀ (i : Fin (q + 1)) (j : Fin q), Complex.exp (x i * y j) ∈ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K := by
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K := two_le_trdeg_of_gm_grid hq K hx hy hmem
  refine three_le_trdeg_of_poly_measure_exp_and_bivar_engine K hαK htr2 hmeas (by omega) hgap ?_
  intro β _ hαβ hKalg
  exact bivar_gm_general_exists_small_poly_seq q (by omega) hαβ hx hy
    fun i j => hKalg _ (hmem i j)

/-- Log-measure variant of `three_le_trdeg_pure_gm_general_of_poly_measure_exp`. -/
theorem three_le_trdeg_pure_gm_general_of_poly_measure
    {q : ℕ} (hq : 4 ≤ q) (K : IntermediateField ℚ ℂ)
    {α : ℂ} (hαK : α ∈ K) (hα : Transcendental ℚ α) {A B : ℕ}
    (hmeas : HasPolyTranscendenceMeasure α A B)
    (hgap : 2 * (A + 1) * (2 * q + 1) < q * (q + 1))
    {x : Fin (q + 1) → ℂ} {y : Fin q → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hmem : ∀ (i : Fin (q + 1)) (j : Fin q), Complex.exp (x i * y j) ∈ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K :=
  three_le_trdeg_pure_gm_general_of_poly_measure_exp hq K hαK
    (hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure.mpr ⟨hα, hmeas⟩)
    hgap hx hy hmem

/-- Bridge `Round8ElementaryEMeasure.elementary_e_transcendence_measure_exp` to
`HasPolyTranscendenceMeasureExp (Complex.exp 1) 5 4`. -/
theorem hasPolyTranscendenceMeasureExp_exp_one :
    HasPolyTranscendenceMeasureExp (Complex.exp 1) 5 4 :=
  elementary_e_transcendence_measure_exp

/-- Bridge `Round8ElementaryEMeasure.elementary_e_transcendence_measure_sharp` to
`HasPolyTranscendenceMeasureExp (Complex.exp 1) 5 3`. -/
theorem hasPolyTranscendenceMeasureExp_exp_one_sharp :
    HasPolyTranscendenceMeasureExp (Complex.exp 1) 5 3 :=
  hasPolyTranscendenceMeasureExp_exp_one_iff.mpr elementary_e_transcendence_measure_sharp

/-- Unconditional `25 × 24` pure-exponential `3 ≤ Algebra.trdeg ℚ K` theorem using `e = Complex.exp 1`
(`q = 24`, `A = 5`, `2 * (5 + 1) * 49 = 588 < 600`). -/
theorem three_le_trdeg_pure_gm_25_24_with_e (K : IntermediateField ℚ ℂ)
    (heK : Complex.exp 1 ∈ K)
    {x : Fin 25 → ℂ} {y : Fin 24 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hmem : ∀ (i : Fin 25) (j : Fin 24), Complex.exp (x i * y j) ∈ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K :=
  three_le_trdeg_pure_gm_general_of_poly_measure_exp (q := 24) (by norm_num) K heK
    hasPolyTranscendenceMeasureExp_exp_one (by norm_num) hx hy hmem

/-- Reusable `13 × 12` specialization (`q = 12`, `A = 2`, `2 * (2 + 1) * 25 = 150 < 156`) for any
`α ∈ K` satisfying `HasPolyTranscendenceMeasureExp α 2 B`. -/
theorem three_le_trdeg_pure_gm_13_12_of_measure_A2 (K : IntermediateField ℚ ℂ)
    {α : ℂ} (hαK : α ∈ K) {B : ℕ}
    (hmeas : HasPolyTranscendenceMeasureExp α 2 B)
    {x : Fin 13 → ℂ} {y : Fin 12 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hmem : ∀ (i : Fin 13) (j : Fin 12), Complex.exp (x i * y j) ∈ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K :=
  three_le_trdeg_pure_gm_general_of_poly_measure_exp (q := 12) (by norm_num) K hαK
    hmeas (by norm_num) hx hy hmem

/-- Extract an algebraically independent triple `a, b, c ∈ K` from `(3 : Cardinal) ≤ Algebra.trdeg ℚ K`. -/
theorem exists_algIndep_triple_of_three_le_trdeg {F : Type*} [Field F] [Algebra ℚ F]
    (K : IntermediateField ℚ F) (h3 : (3 : Cardinal) ≤ Algebra.trdeg ℚ K) :
    ∃ a b c : F, a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ AlgebraicIndependent ℚ ![a, b, c] := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ K
  have hle : #(ULift (Fin 3)) ≤ #t := by
    simpa [ht.cardinalMk_eq_trdeg] using h3
  obtain ⟨f⟩ := (Cardinal.le_def (ULift (Fin 3)) t).mp hle
  let g : Fin 3 → t := fun i => f (ULift.up i)
  have hg_inj : Function.Injective g := fun i j hij =>
    ULift.up_injective (f.injective hij)
  have hgK : AlgebraicIndependent ℚ (fun i : Fin 3 => ((g i : K))) :=
    ht.1.comp g hg_inj
  have hgF : AlgebraicIndependent ℚ (fun i : Fin 3 => (fieldValAlgHom K) (g i : K)) :=
    (AlgHom.algebraicIndependent_iff (fieldValAlgHom K) (fun _ _ h => Subtype.ext h)).mpr hgK
  refine ⟨((g 0 : K) : F), ((g 1 : K) : F), ((g 2 : K) : F),
    (g 0).1.2, (g 1).1.2, (g 2).1.2, ?_⟩
  have hfun : (![((g 0 : K) : F), ((g 1 : K) : F), ((g 2 : K) : F)] : Fin 3 → F) =
      fun i : Fin 3 => (fieldValAlgHom K) (g i : K) := by
    funext i
    fin_cases i <;> rfl
  rw [hfun]
  exact hgF

/-- `ℝ →ₐ[ℚ] ℂ` algebra homomorphism built from `Complex.ofRealHom`. -/
def ofRealAlgHom : ℝ →ₐ[ℚ] ℂ where
  toRingHom := Complex.ofRealHom
  commutes' q := by simp

/-- General `ℝ ↔ ℂ` `trdeg` lift via `Complex.ofRealHom`: any lower bound on
`Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Complex.ofReal '' S))` transfers to
`Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)`. -/
theorem trdeg_real_adjoin_ge_of_complex (S : Set ℝ) {κ : Cardinal}
    (hC : κ ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Complex.ofReal '' S))) :
    κ ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) := by
  let KR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  let KC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Complex.ofReal '' S)
  have hle : KC ≤ KR.map ofRealAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, hxS, rfl⟩
    exact ⟨x, IntermediateField.subset_adjoin ℚ S hxS, rfl⟩
  have hre : ∀ z ∈ KC, z.re ∈ KR ∧ ((z.re : ℝ) : ℂ) = z := by
    intro z hz
    obtain ⟨x, hxKR, rfl⟩ := hle hz
    simpa [ofRealAlgHom] using hxKR
  let g : KC →ₐ[ℚ] KR :=
    { toFun := fun z => ⟨z.1.re, (hre z.1 z.2).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (Complex.ofReal_injective (by
        simp only [IntermediateField.coe_mul]
        push_cast
        rw [(hre _ (KC.mul_mem a.2 b.2)).2, (hre a.1 a.2).2, (hre b.1 b.2).2]))
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      commutes' := fun q => Subtype.ext (by simp) }
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hre_eq : a.1.re = b.1.re := congrArg (fun x : KR => (x : ℝ)) hab
    apply Subtype.ext
    rw [← (hre a.1 a.2).2, ← (hre b.1 b.2).2, hre_eq]
  exact hC.trans (trdeg_le_of_injective g hg_inj)

/-- Clean `ℝ ↔ ℂ` `trdeg ≥ 3` lift via `Complex.ofRealHom`. -/
theorem three_le_trdeg_real_adjoin_of_complex (S : Set ℝ)
    (hC : (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Complex.ofReal '' S))) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) :=
  trdeg_real_adjoin_ge_of_complex S hC

end MasterEngines

/-! ## Section 2: Master Real `ℤ`-Sumset `25 × 24` Combinators (With Rational Dropouts) -/

section RealSumsetCombinators

private lemma trdeg_real_adjoin_congr {S₁ S₂ : Set ℝ}
    (h : (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₁)) (hS : S₁ = S₂) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) :=
  hS ▸ h

private lemma log_rat_ne_zero {q : ℚ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    Real.log (q : ℝ) ≠ 0 := by
  have hq0R : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq0
  have hq1R : (q : ℝ) ≠ 1 := by exact_mod_cast hq1
  rcases lt_or_gt_of_ne hq1R with hlt | hgt
  · exact (Real.log_neg hq0R hlt).ne
  · exact (Real.log_pos hgt).ne'

/-- Master real `ℤ`-sumset `25 × 24` theorem with `e` and rational dropouts:
for any `θ : ℝ` transcendental over `ℚ`, `c ≠ 0`, injective `a : Fin 25 → ℤ`, `b : Fin 24 → ℤ`,
and `S : Set ℝ` containing `Real.exp 1` such that every `Real.exp (c * θ ^ (a i + b j))`
either lies in `S` or is rational, `(3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)`. -/
theorem three_le_trdeg_real_exp_zpow_sumset_with_e
    {θ : ℝ} (hθ : Transcendental ℚ θ) {c : ℝ} (hc : c ≠ 0)
    {a : Fin 25 → ℤ} {b : Fin 24 → ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    {S : Set ℝ} (heS : Real.exp 1 ∈ S)
    (hcover : ∀ (i : Fin 25) (j : Fin 24),
      Real.exp (c * θ ^ (a i + b j)) ∈ S ∨
      ∃ q : ℚ, Real.exp (c * θ ^ (a i + b j)) = (q : ℝ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) := by
  refine three_le_trdeg_real_adjoin_of_complex S ?_
  let KC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Complex.ofReal '' S)
  have heKC : Complex.exp 1 ∈ KC := by
    refine IntermediateField.subset_adjoin ℚ _ ⟨Real.exp 1, heS, ?_⟩
    simp [Complex.ofReal_exp]
  have hθ0 : θ ≠ 0 := fun h0 => hθ (h0 ▸ isAlgebraic_zero)
  have hθC : Transcendental ℚ ((θ : ℝ) : ℂ) := transcendental_complex_of_real hθ
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let x : Fin 25 → ℂ := fun i => (1 : ℂ) * ((θ : ℝ) : ℂ) ^ (a i)
  let y : Fin 24 → ℂ := fun j => ((c : ℝ) : ℂ) * ((θ : ℝ) : ℂ) ^ (b j)
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental hθC one_ne_zero ha
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental hθC hcC hb
  refine three_le_trdeg_pure_gm_25_24_with_e KC heKC hx hy fun i j => ?_
  have hexp : Complex.exp (x i * y j) =
      ((Real.exp (c * θ ^ (a i + b j)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [x, y]
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, one_mul, zpow_add₀ hθ0 (a i) (b j)]
    push_cast
    ring
  rw [hexp]
  rcases hcover i j with hmem | ⟨q, hq⟩
  · exact IntermediateField.subset_adjoin ℚ _ ⟨_, hmem, rfl⟩
  · rw [hq, show ((q : ℝ) : ℂ) = algebraMap ℚ ℂ q by simp]
    exact KC.algebraMap_mem q

/-- Template 1 (`48` values, `a_i = i`, `b_j = j + 1`): unconditional `trdeg_ℚ ≥ 3` for
`{Real.exp 1} ∪ (fun k : Fin 48 => Real.exp (c * θ ^ ((k : ℕ) + 1))) '' Set.univ`. -/
theorem three_le_trdeg_real_exp_powers_48_with_e
    {θ : ℝ} (hθ : Transcendental ℚ θ) {c : ℝ} (hc : c ≠ 0) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 48 => Real.exp (c * θ ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  let a : Fin 25 → ℤ := fun i => (i : ℤ)
  let b : Fin 24 → ℤ := fun j => (j : ℤ) + 1
  have ha : Function.Injective a := fun i₁ i₂ h => Fin.ext (by dsimp [a] at h; omega)
  have hb : Function.Injective b := fun j₁ j₂ h => Fin.ext (by dsimp [b] at h; omega)
  refine three_le_trdeg_real_exp_zpow_sumset_with_e hθ hc ha hb (Or.inl rfl) fun i j => ?_
  left
  right
  refine ⟨⟨(i : ℕ) + (j : ℕ), by omega⟩, Set.mem_univ _, ?_⟩
  have hexp : a i + b j = (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℤ) := by dsimp [a, b]; omega
  rw [hexp, zpow_natCast]

/-- Template 2 (`47` values, `a_i = i`, `b_j = j`, `(0, 0) ↦ q ∈ ℚ` drops out): unconditional
`trdeg_ℚ ≥ 3` for `{Real.exp 1} ∪ (fun k : Fin 47 => (q : ℝ) ^ (θ ^ ((k : ℕ) + 1))) '' Set.univ`
for any rational `q > 0, q ≠ 1`. -/
theorem three_le_trdeg_real_rat_base_powers_47_with_e
    {θ : ℝ} (hθ : Transcendental ℚ θ) {q : ℚ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 47 => (q : ℝ) ^ (θ ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  have hq0R : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq0
  let a : Fin 25 → ℤ := fun i => (i : ℤ)
  let b : Fin 24 → ℤ := fun j => (j : ℤ)
  have ha : Function.Injective a := fun i₁ i₂ h => Fin.ext (by dsimp [a] at h; omega)
  have hb : Function.Injective b := fun j₁ j₂ h => Fin.ext (by dsimp [b] at h; omega)
  refine three_le_trdeg_real_exp_zpow_sumset_with_e hθ (log_rat_ne_zero hq0 hq1) ha hb
    (Or.inl rfl) fun i j => ?_
  by_cases h0 : (i : ℕ) + (j : ℕ) = 0
  · right
    refine ⟨q, ?_⟩
    have hexp : a i + b j = 0 := by dsimp [a, b]; omega
    rw [hexp, zpow_zero, mul_one, Real.exp_log hq0R]
  · left
    right
    refine ⟨⟨(i : ℕ) + (j : ℕ) - 1, by omega⟩, Set.mem_univ _, ?_⟩
    have hexp : a i + b j = (((i : ℕ) + (j : ℕ) - 1 + 1 : ℕ) : ℤ) := by dsimp [a, b]; omega
    rw [hexp, zpow_natCast, ← Real.rpow_def_of_pos hq0R]

/-- Template 3a (general dual-rational exponential form, `46` values): when `Real.exp c = (r : ℝ)`
and `Real.exp (c * θ) = (N : ℝ)` (`r, N : ℚ`), `k = 0` and `k = 1` drop out, leaving `46` values. -/
theorem three_le_trdeg_real_dual_rat_exp_powers_46_with_e
    {θ c : ℝ} (hθ : Transcendental ℚ θ) (hc : c ≠ 0)
    (hc_rat : ∃ r : ℚ, Real.exp c = (r : ℝ))
    (hcθ_rat : ∃ N : ℚ, Real.exp (c * θ) = (N : ℝ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 46 => Real.exp (c * θ ^ ((k : ℕ) + 2))) '' Set.univ)) := by
  let a : Fin 25 → ℤ := fun i => (i : ℤ)
  let b : Fin 24 → ℤ := fun j => (j : ℤ)
  have ha : Function.Injective a := fun i₁ i₂ h => Fin.ext (by dsimp [a] at h; omega)
  have hb : Function.Injective b := fun j₁ j₂ h => Fin.ext (by dsimp [b] at h; omega)
  refine three_le_trdeg_real_exp_zpow_sumset_with_e hθ hc ha hb (Or.inl rfl) fun i j => ?_
  by_cases h0 : (i : ℕ) + (j : ℕ) = 0
  · right
    obtain ⟨r, hr⟩ := hc_rat
    refine ⟨r, ?_⟩
    have hexp : a i + b j = 0 := by dsimp [a, b]; omega
    rw [hexp, zpow_zero, mul_one, hr]
  · by_cases h1 : (i : ℕ) + (j : ℕ) = 1
    · right
      obtain ⟨N, hN⟩ := hcθ_rat
      refine ⟨N, ?_⟩
      have hexp : a i + b j = 1 := by dsimp [a, b]; omega
      rw [hexp, zpow_one, hN]
    · left
      right
      refine ⟨⟨(i : ℕ) + (j : ℕ) - 2, by omega⟩, Set.mem_univ _, ?_⟩
      have hexp : a i + b j = (((i : ℕ) + (j : ℕ) - 2 + 2 : ℕ) : ℤ) := by dsimp [a, b]; omega
      rw [hexp, zpow_natCast]

/-- Template 3 (`46` values, `c = log r`, `θ = log N / log r`): `(0, 0) ↦ r` and
`(0, 1)/(1, 0) ↦ N` drop out, leaving `{Real.exp 1} ∪ {N ^ (θ ^ k) | 1 ≤ k ≤ 46}`. -/
theorem three_le_trdeg_real_dual_rat_powers_46_with_e
    {r N : ℚ} (hr0 : 0 < r) (hr1 : r ≠ 1) (hN0 : 0 < N)
    {θ : ℝ} (hθ : Transcendental ℚ θ)
    (hθ_eq : θ = Real.log (N : ℝ) / Real.log (r : ℝ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 46 => (N : ℝ) ^ (θ ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  have hr0R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr0
  have hN0R : (0 : ℝ) < (N : ℝ) := Rat.cast_pos.mpr hN0
  have hlogr : Real.log (r : ℝ) ≠ 0 := log_rat_ne_zero hr0 hr1
  have hcθ : Real.log (r : ℝ) * θ = Real.log (N : ℝ) := by
    rw [hθ_eq, mul_div_cancel₀ _ hlogr]
  have hbase := three_le_trdeg_real_dual_rat_exp_powers_46_with_e hθ hlogr
    ⟨r, Real.exp_log hr0R⟩ ⟨N, by rw [hcθ, Real.exp_log hN0R]⟩
  refine trdeg_real_adjoin_congr hbase ?_
  have hrew : ∀ k : Fin 46,
      Real.exp (Real.log (r : ℝ) * θ ^ ((k : ℕ) + 2)) = (N : ℝ) ^ (θ ^ ((k : ℕ) + 1)) := by
    intro k
    rw [Real.rpow_def_of_pos hN0R, ← hcθ]
    congr 1
    rw [show (k : ℕ) + 2 = ((k : ℕ) + 1) + 1 by ring, pow_succ']
    ring
  simp only [hrew]

/-- Template 4 (`47` values, centered grid `a_i = (i - 12) * m`, `b_j = (j - 11) * m`):
drops `k = 0 ↦ q ∈ ℚ`, leaving `{Real.exp 1} ∪ {q ^ (θ ^ (k * m)) | k ∈ [-23, 24] \ {0}}`. -/
theorem three_le_trdeg_real_centered_rat_powers_47_with_e
    {θ : ℝ} (hθ : Transcendental ℚ θ) {q : ℚ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {m : ℤ} (hm : m ≠ 0) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : ℤ => (q : ℝ) ^ (θ ^ (k * m))) '' {k : ℤ | -23 ≤ k ∧ k ≤ 24 ∧ k ≠ 0})) := by
  have hq0R : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq0
  let a : Fin 25 → ℤ := fun i => ((i : ℤ) - 12) * m
  let b : Fin 24 → ℤ := fun j => ((j : ℤ) - 11) * m
  have ha : Function.Injective a := fun i₁ i₂ h => by
    dsimp [a] at h
    have hsub := mul_right_cancel₀ hm h
    exact Fin.ext (by omega)
  have hb : Function.Injective b := fun j₁ j₂ h => by
    dsimp [b] at h
    have hsub := mul_right_cancel₀ hm h
    exact Fin.ext (by omega)
  refine three_le_trdeg_real_exp_zpow_sumset_with_e hθ (log_rat_ne_zero hq0 hq1) ha hb
    (Or.inl rfl) fun i j => ?_
  have hsum : a i + b j = ((i : ℤ) + (j : ℤ) - 23) * m := by
    dsimp [a, b]
    ring
  rw [hsum]
  by_cases h0 : (i : ℤ) + (j : ℤ) - 23 = 0
  · right
    refine ⟨q, ?_⟩
    rw [h0, zero_mul, zpow_zero, mul_one, Real.exp_log hq0R]
  · left
    right
    refine ⟨(i : ℤ) + (j : ℤ) - 23, ⟨by omega, by omega, h0⟩, ?_⟩
    rw [← Real.rpow_def_of_pos hq0R]

end RealSumsetCombinators

/-! ## Section 3: Ten Unconditional `3 ≤ Algebra.trdeg ℚ K` Families -/

section TenFamilies

/-- **Family 1 (`e^e` powers, 48 values):**
`3 ≤ trdeg_ℚ ℚ({e} ∪ {e^(e^k) | 1 ≤ k ≤ 48})`. -/
theorem three_le_trdeg_exp_e_powers_48 :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 48 => (Real.exp 1) ^ (Real.exp 1 ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  refine trdeg_real_adjoin_congr
    (three_le_trdeg_real_exp_powers_48_with_e PiTower.transcendental_exp_one one_ne_zero) ?_
  have hrew : ∀ t : ℝ, Real.exp (1 * t) = (Real.exp 1) ^ t := fun t => by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
  simp only [hrew]

/-- **Family 2 (`e^π` powers, 48 values):**
`3 ≤ trdeg_ℚ ℚ({e} ∪ {e^(π^k) | 1 ≤ k ≤ 48})`. -/
theorem three_le_trdeg_exp_pi_powers_48 :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 48 => Real.exp (Real.pi ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  refine trdeg_real_adjoin_congr
    (three_le_trdeg_real_exp_powers_48_with_e PiTower.transcendental_pi one_ne_zero) ?_
  simp only [one_mul]

/-- **Family 3 (`π^π` powers — Track B, excludes `π`, 48 values):**
`3 ≤ trdeg_ℚ ℚ({e} ∪ {π^(π^k) | 1 ≤ k ≤ 48})`. -/
theorem three_le_trdeg_pi_pow_pi_powers_48 :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 48 => Real.pi ^ (Real.pi ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  refine trdeg_real_adjoin_congr
    (three_le_trdeg_real_exp_powers_48_with_e
      PiTower.transcendental_pi PiTower.PiTowerTrdegTwo.log_pi_ne_zero) ?_
  simp only [← Real.rpow_def_of_pos Real.pi_pos]

/-- **Family 4 (`2^e` powers, 47 values):**
`3 ≤ trdeg_ℚ ℚ({e} ∪ {2^(e^k) | 1 ≤ k ≤ 47})`. -/
theorem three_le_trdeg_two_pow_e_powers_47 :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 47 => (2 : ℝ) ^ (Real.exp 1 ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  refine trdeg_real_adjoin_congr
    (three_le_trdeg_real_rat_base_powers_47_with_e
      PiTower.transcendental_exp_one (q := 2) (by norm_num) (by norm_num)) ?_
  simp only [Rat.cast_ofNat]

private lemma two_sqrt2_zpow_mul (k m : ℤ) :
    ((2 : ℝ) ^ Real.sqrt 2) ^ (k * m) = (2 : ℝ) ^ ((k : ℝ) * (m : ℝ) * Real.sqrt 2) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast
  ring

/-- **Family 5 (`2^(2^(k * m * √2))` centered — Track B, 47 values, zero `log 2`, zero `2^√2`):**
for every nonzero `m : ℤ`, `3 ≤ trdeg_ℚ ℚ({e} ∪ {2^(2^(k * m * √2)) | k ∈ [-23, 24] \ {0}})`. -/
theorem three_le_trdeg_two_pow_two_sqrt2_centered_47 (m : ℤ) (hm : m ≠ 0) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : ℤ => (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * (m : ℝ) * Real.sqrt 2))) ''
          {k : ℤ | -23 ≤ k ∧ k ≤ 24 ∧ k ≠ 0})) := by
  refine trdeg_real_adjoin_congr
    (three_le_trdeg_real_centered_rat_powers_47_with_e
      PiTower.transcendental_two_rpow_sqrt_two (q := 2) (by norm_num) (by norm_num) hm) ?_
  simp only [Rat.cast_ofNat, two_sqrt2_zpow_mul]

/-- **Family 6a (rational log-ratio — Track B, 46 values):** for every rational `r > 1` with
`r.den ≠ 1`, setting `θ = Real.log 2 / Real.log (r : ℝ)`,
`3 ≤ trdeg_ℚ ℚ({e} ∪ {2^(θ^k) | 1 ≤ k ≤ 46})`. -/
theorem three_le_trdeg_two_pow_log_ratio_46 {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    let θ : ℝ := Real.log 2 / Real.log (r : ℝ)
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 46 => (2 : ℝ) ^ (θ ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  dsimp only
  refine trdeg_real_adjoin_congr
    (three_le_trdeg_real_dual_rat_powers_46_with_e (r := r) (N := 2)
      (zero_lt_one.trans hr) hr.ne' (by norm_num)
      (transcendental_log_two_div_log_rat hr hden) (by norm_num)) ?_
  simp only [Rat.cast_ofNat]

/-- **Family 6b (`^4 r = 2` specialization — Track B, 46 values):** for any rational `r > 1` with
`PiTower.tetration (r : ℝ) 4 = 2`, `3 ≤ trdeg_ℚ ℚ({e} ∪ {2^((^3 r)^k) | 1 ≤ k ≤ 46})`. -/
theorem three_le_trdeg_tet4_rat_eq_two_46 {r : ℚ} (hr : 1 < r)
    (htet : PiTower.tetration (r : ℝ) 4 = 2) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 46 => (2 : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ ((k : ℕ) + 1))) ''
          Set.univ)) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hden : r.den ≠ 1 := by
    intro h1
    have hnum_ge2 : (2 : ℤ) ≤ r.num := by
      have hr_int : ((r.num : ℤ) : ℚ) = r := by
        rw [← Rat.num_div_den r, h1]
        simp
      have : (1 : ℤ) < r.num := by
        exact_mod_cast (hr_int.symm ▸ hr : (1 : ℚ) < ((r.num : ℤ) : ℚ))
      omega
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by
      have : (2 : ℚ) ≤ r := by
        rw [← Rat.num_div_den r, h1]
        simp
        exact_mod_cast hnum_ge2
      exact_mod_cast this
    have hpow2 : (4 : ℝ) ≤ (r : ℝ) ^ (r : ℝ) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast 2 2).symm
        _ ≤ (r : ℝ) ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow (by norm_num) hr_ge2 (by norm_num)
        _ ≤ (r : ℝ) ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hr_ge2
    have hpow3 : (16 : ℝ) ≤ PiTower.tetration (r : ℝ) 3 := by
      rw [PiTower.tetration_three]
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        _ = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast 2 4).symm
        _ ≤ (r : ℝ) ^ ((4 : ℕ) : ℝ) := Real.rpow_le_rpow (by norm_num) hr_ge2 (by norm_num)
        _ ≤ (r : ℝ) ^ ((r : ℝ) ^ (r : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hpow2
    have hpow4 : (65536 : ℝ) ≤ PiTower.tetration (r : ℝ) 4 := by
      rw [PiTower.tetration_succ]
      calc (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
        _ = (2 : ℝ) ^ ((16 : ℕ) : ℝ) := (Real.rpow_natCast 2 16).symm
        _ ≤ (r : ℝ) ^ ((16 : ℕ) : ℝ) := Real.rpow_le_rpow (by norm_num) hr_ge2 (by norm_num)
        _ ≤ (r : ℝ) ^ (PiTower.tetration (r : ℝ) 3) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hpow3
    linarith
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hrR
  have htet3_eq : PiTower.tetration (r : ℝ) 3 = Real.log 2 / Real.log (r : ℝ) := by
    have hpow : (r : ℝ) ^ (PiTower.tetration (r : ℝ) 3) = 2 := by
      simpa [PiTower.tetration_succ] using htet
    have hlog := congrArg Real.log hpow
    rw [Real.log_rpow (zero_lt_one.trans hrR)] at hlog
    exact eq_div_of_mul_eq hlogr_pos.ne' hlog
  have h46 := three_le_trdeg_two_pow_log_ratio_46 hr hden
  dsimp only at h46
  rwa [← htet3_eq] at h46

/-- **Family 7 (`^4 π = N` conditional — Track A, 47 values):**
if `PiTower.tetration Real.pi 4 = (N : ℝ)`, then
`3 ≤ trdeg_ℚ ℚ({e} ∪ {N^(π^k) | 1 ≤ k ≤ 47})`. -/
theorem three_le_trdeg_tet4_pi_eq_int_47 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 47 => (N : ℝ) ^ (Real.pi ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  have hN1 : (1 : ℚ) < (N : ℚ) := by
    exact_mod_cast (hN ▸ PiTower.one_lt_tetration_pi (by decide : 1 ≤ 4) : (1 : ℝ) < (N : ℝ))
  refine trdeg_real_adjoin_congr
    (three_le_trdeg_real_rat_base_powers_47_with_e PiTower.transcendental_pi
      (zero_lt_one.trans hN1) hN1.ne') ?_
  simp only [Rat.cast_intCast]

/-- **Family 8a (Unconditional Height-3 Dichotomy for `^3 π`, 48 values):**
`IsAlgebraic ℚ (π^π) ∨ 3 ≤ trdeg_ℚ ℚ({e} ∪ {π^((π^π)^k) | 1 ≤ k ≤ 48})` (where `k = 0` is `^3 π`). -/
theorem isAlgebraic_pi_pow_pi_or_three_le_trdeg_tet3_pi_48 :
    IsAlgebraic ℚ (Real.pi ^ Real.pi) ∨
      (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        ({Real.exp 1} ∪
          (fun k : Fin 48 => Real.pi ^ ((Real.pi ^ Real.pi) ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  by_cases halg : IsAlgebraic ℚ (Real.pi ^ Real.pi)
  · exact Or.inl halg
  · right
    refine trdeg_real_adjoin_congr
      (three_le_trdeg_real_exp_powers_48_with_e halg PiTower.PiTowerTrdegTwo.log_pi_ne_zero) ?_
    simp only [← Real.rpow_def_of_pos Real.pi_pos]

/-- **Family 8b (Unconditional Height-3 Dichotomy for `^3 e`, 48 values):**
`IsAlgebraic ℚ (e^e) ∨ 3 ≤ trdeg_ℚ ℚ({e} ∪ {e^((e^e)^k) | 1 ≤ k ≤ 48})` (where `k = 0` is `^3 e`). -/
theorem isAlgebraic_e_pow_e_or_three_le_trdeg_tet3_e_48 :
    IsAlgebraic ℚ ((Real.exp 1) ^ (Real.exp 1)) ∨
      (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        ({Real.exp 1} ∪
          (fun k : Fin 48 =>
            (Real.exp 1) ^ (((Real.exp 1) ^ (Real.exp 1)) ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  by_cases halg : IsAlgebraic ℚ ((Real.exp 1) ^ (Real.exp 1))
  · exact Or.inl halg
  · right
    refine trdeg_real_adjoin_congr
      (three_le_trdeg_real_exp_powers_48_with_e halg one_ne_zero) ?_
    have hrew : ∀ t : ℝ, Real.exp (1 * t) = (Real.exp 1) ^ t := fun t => by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
    simp only [hrew]

/-- **Family 9a (Height-2 Super-Roots `superRoot2 N` — Track B, 47 values):**
for every `N ≥ 2` with `¬ ∃ k ≥ 2, k ^ k = N`,
`3 ≤ trdeg_ℚ ℚ({e} ∪ {N^(superRoot2 N ^ k) | 1 ≤ k ≤ 47})`. -/
theorem three_le_trdeg_superRoot2_powers_47 {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 47 => (N : ℝ) ^ ((superRoot2 N) ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  have htr : Transcendental ℚ (superRoot2 N) := (transcendental_superRoot2_iff hN).mpr hno
  have hNq0 : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hNq1 : (N : ℚ) ≠ 1 := by exact_mod_cast (show N ≠ 1 by omega)
  refine trdeg_real_adjoin_congr (three_le_trdeg_real_rat_base_powers_47_with_e htr hNq0 hNq1) ?_
  simp only [Rat.cast_natCast]

/-- **Family 9b (`s_2 = superRoot2 2` specialization, 47 values):**
`3 ≤ trdeg_ℚ ℚ({e} ∪ {2^(superRoot2 2 ^ k) | 1 ≤ k ≤ 47})`. -/
theorem three_le_trdeg_superRoot2_two_powers_47 :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 47 => (2 : ℝ) ^ ((superRoot2 2) ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  simpa using three_le_trdeg_superRoot2_powers_47 (N := 2) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- **Family 10a (General transcendental base `b > 0`, 48 values):**
for every `b : ℝ` with `0 < b` and `Transcendental ℚ b`,
`3 ≤ trdeg_ℚ ℚ({e} ∪ {b^(b^k) | 1 ≤ k ≤ 48})`. -/
theorem three_le_trdeg_transcendental_base_powers_48 {b : ℝ} (hb0 : 0 < b)
    (hb : Transcendental ℚ b) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 48 => b ^ (b ^ ((k : ℕ) + 1))) '' Set.univ)) := by
  have hne1 : b ≠ 1 := fun h1 => hb (h1 ▸ isAlgebraic_one)
  have hlog : Real.log b ≠ 0 := fun h0 =>
    hne1 ((Real.log_eq_zero.mp h0).resolve_left hb0.ne' |>.resolve_right (by linarith))
  refine trdeg_real_adjoin_congr (three_le_trdeg_real_exp_powers_48_with_e hb hlog) ?_
  simp only [← Real.rpow_def_of_pos hb0]

/-- **Family 10b (`2^(e^(k * π))` powers, 47 values):**
`3 ≤ trdeg_ℚ ℚ({e} ∪ {2^(e^(k * π)) | 1 ≤ k ≤ 47})`. -/
theorem three_le_trdeg_two_pow_exp_mul_pi_47 :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 47 => (2 : ℝ) ^ Real.exp (((k : ℕ) + 1 : ℕ) * Real.pi)) '' Set.univ)) := by
  have hpow : ∀ k : ℕ, Real.exp Real.pi ^ k = Real.exp ((k : ℝ) * Real.pi) :=
    fun k => (Real.exp_nat_mul Real.pi k).symm
  refine trdeg_real_adjoin_congr
    (three_le_trdeg_real_rat_base_powers_47_with_e
      PiTower.transcendental_exp_pi (q := 2) (by norm_num) (by norm_num)) ?_
  simp only [Rat.cast_ofNat, hpow, Nat.cast_add, Nat.cast_one]

/-- **Family 10c (`e^(π * e^(k * π))` powers, 48 values):**
`3 ≤ trdeg_ℚ ℚ({e} ∪ {e^(π * e^(k * π)) | 1 ≤ k ≤ 48})`. -/
theorem three_le_trdeg_exp_pi_mul_exp_mul_pi_48 :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 48 =>
          Real.exp (Real.pi * Real.exp (((k : ℕ) + 1 : ℕ) * Real.pi))) '' Set.univ)) := by
  have hpow : ∀ k : ℕ, Real.exp Real.pi ^ k = Real.exp ((k : ℝ) * Real.pi) :=
    fun k => (Real.exp_nat_mul Real.pi k).symm
  refine trdeg_real_adjoin_congr
    (three_le_trdeg_real_exp_powers_48_with_e
      PiTower.transcendental_exp_pi Real.pi_ne_zero) ?_
  simp only [hpow, Nat.cast_add, Nat.cast_one]

end TenFamilies

/-! ## Section 4: O3 Hypothesis-Necessity Controls -/

section O3Controls

/-- Transcendence degree of a simple transcendental extension `ℚ(α)` is `1`. -/
theorem trdeg_adjoin_singleton_of_transcendental {F : Type*} [Field F] [Algebra ℚ F]
    {α : F} (hα : Transcendental ℚ α) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({α} : Set F)) = 1 := by
  let K := IntermediateField.adjoin ℚ ({α} : Set F)
  let αK : K := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hαK : Transcendental ℚ αK := by
    intro ⟨p, hp_ne, hp_eval⟩
    apply hα
    refine ⟨p, hp_ne, ?_⟩
    have hmap := Polynomial.aeval_algHom_apply (fieldValAlgHom K) αK p
    rw [fieldValAlgHom_apply, hp_eval, map_zero] at hmap
    simpa [αK] using hmap
  have hind : AlgebraicIndependent ℚ (fun _ : Unit => αK) :=
    algebraicIndependent_unique_type_iff.mpr hαK
  have h1_le : (1 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    simpa using hind.lift_cardinalMk_le_trdeg
  let A0 : Subalgebra ℚ K := Algebra.adjoin ℚ ({αK} : Set K)
  let αA : A0 := ⟨αK, Algebra.subset_adjoin rfl⟩
  have halg : Algebra.IsAlgebraic A0 K := by
    refine ⟨fun z => ?_⟩
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ z.1).mp z.2
    have haeval_coe : ∀ r : ℚ[X], ((Polynomial.aeval αA r : A0) : F) = Polynomial.aeval α r := by
      intro r
      have h1 := Polynomial.aeval_algHom_apply ((fieldValAlgHom K).comp A0.val) αA r
      simpa [AlgHom.comp_apply, fieldValAlgHom_apply, αA, αK] using h1.symm
    by_cases hq0 : Polynomial.aeval α q = 0
    · have hz0 : z = 0 := Subtype.ext (by simp [hpq, hq0])
      rw [hz0]
      exact isAlgebraic_zero
    · let R : Polynomial A0 :=
        Polynomial.C (Polynomial.aeval αA q) * Polynomial.X - Polynomial.C (Polynomial.aeval αA p)
      have hqA0 : Polynomial.aeval αA q ≠ 0 := by
        intro h0
        apply hq0
        rw [← haeval_coe q, h0]
        simp
      have hR0 : R ≠ 0 := by
        intro h0
        have hc1 := congrArg (fun s : Polynomial A0 => s.coeff 1) h0
        simp [R] at hc1
        exact hqA0 hc1
      refine ⟨R, hR0, ?_⟩
      apply (fun _ _ h => Subtype.ext h : Function.Injective (fieldValAlgHom K))
      rw [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Polynomial.aeval_C, map_sub, map_mul, map_zero]
      change ((Polynomial.aeval αA q : A0) : F) * z.1 - ((Polynomial.aeval αA p : A0) : F) = 0
      rw [haeval_coe q, haeval_coe p, hpq]
      field_simp [hq0]
      ring
  have hle_1 : Algebra.trdeg ℚ K ≤ 1 := by
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ ({αK} : Set K)
  exact le_antisymm hle_1 h1_le

/-- Reusable O3 helper: if `α ∈ S` is transcendental and every element of `S` equals either `α` or
a rational number, then `IntermediateField.adjoin ℚ S = IntermediateField.adjoin ℚ {α}`, with
`Algebra.trdeg ℚ = 1`, `¬ 2 ≤ trdeg`, and `¬ 3 ≤ trdeg`. -/
theorem adjoin_eq_singleton_and_trdeg_one_of_forall_eq_or_rat
    {F : Type*} [Field F] [Algebra ℚ F] {S : Set F} {α : F}
    (hα : Transcendental ℚ α) (hαS : α ∈ S)
    (hS : ∀ x ∈ S, x = α ∨ ∃ q : ℚ, x = algebraMap ℚ F q) :
    IntermediateField.adjoin ℚ S = IntermediateField.adjoin ℚ ({α} : Set F) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 1 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)) ∧
    ¬ ((3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)) := by
  have heq : IntermediateField.adjoin ℚ S = IntermediateField.adjoin ℚ ({α} : Set F) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hS x hx with hxα | ⟨q, hxq⟩
      · rw [hxα]
        exact IntermediateField.mem_adjoin_simple_self ℚ α
      · rw [hxq]
        exact (IntermediateField.adjoin ℚ ({α} : Set F)).algebraMap_mem q
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ S hαS
  have htr : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 1 := by
    rw [heq]
    exact trdeg_adjoin_singleton_of_transcendental hα
  refine ⟨heq, htr, ?_, ?_⟩
  · rw [htr]
    exact not_le_of_gt (by exact_mod_cast (by decide : 1 < 2))
  · rw [htr]
    exact not_le_of_gt (by exact_mod_cast (by decide : 1 < 3))

/-- **O3 Control 1 (`θ = 2` decoy collapse in `25 × 24`):**
at `θ = 2` (`IsAlgebraic ℚ 2`, `¬ Transcendental ℚ 2`, `¬ LinearIndependent ℚ (fun i : Fin 25 => 2^i)`)
and `c = Real.log 2`, `K = IntermediateField.adjoin ℚ ({Real.exp 1} ∪ {Real.exp (Real.log 2 * 2^k) | 1 ≤ k ≤ 48})`
collapses to `IntermediateField.adjoin ℚ {Real.exp 1}` of `Algebra.trdeg ℚ K = 1`, failing both
`2 ≤ trdeg` and `3 ≤ trdeg`. -/
theorem o3_theta_eq_two_exp_powers_48_with_e_collapses :
    IsAlgebraic ℚ (2 : ℝ) ∧
    ¬ Transcendental ℚ (2 : ℝ) ∧
    ¬ LinearIndependent ℚ (fun i : Fin 25 => (2 : ℝ) ^ (i : ℤ)) ∧
    let K := IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        (fun k : Fin 48 => Real.exp (Real.log 2 * (2 : ℝ) ^ ((k : ℕ) + 1))) '' Set.univ)
    K = IntermediateField.adjoin ℚ {Real.exp 1} ∧
    Algebra.trdeg ℚ K = 1 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ K) ∧
    ¬ ((3 : Cardinal) ≤ Algebra.trdeg ℚ K) := by
  have halg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  have hnotlin : ¬ LinearIndependent ℚ (fun i : Fin 25 => (2 : ℝ) ^ (i : ℤ)) := by
    intro hlin
    rw [Fintype.linearIndependent_iff] at hlin
    let c : Fin 25 → ℚ := fun i => if i = 0 then -2 else if i = 1 then 1 else 0
    have hsum : ∑ i : Fin 25, c i • (2 : ℝ) ^ (i : ℤ) = 0 := by
      have hsub : ∑ i : Fin 25, c i • (2 : ℝ) ^ (i : ℤ) =
          ∑ i ∈ ({(0 : Fin 25), (1 : Fin 25)} : Finset (Fin 25)), c i • (2 : ℝ) ^ (i : ℤ) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        have hne : i ≠ 0 ∧ i ≠ 1 := by simpa using hi
        simp [c, hne.1, hne.2]
      rw [hsub, Finset.sum_pair (by decide)]
      simp [c, Rat.smul_def]
    have hc1 := hlin c hsum 1
    simp [c] at hc1
  have hcol := adjoin_eq_singleton_and_trdeg_one_of_forall_eq_or_rat
    (F := ℝ) PiTower.transcendental_exp_one (Or.inl rfl) (S := {Real.exp 1} ∪
      (fun k : Fin 48 => Real.exp (Real.log 2 * (2 : ℝ) ^ ((k : ℕ) + 1))) '' Set.univ) (by
        intro x hx
        rcases hx with rfl | ⟨k, _, rfl⟩
        · exact Or.inl rfl
        · right
          refine ⟨((2 ^ (2 ^ ((k : ℕ) + 1)) : ℕ) : ℚ), ?_⟩
          dsimp only
          have hexp : ((2 : ℝ) ^ ((k : ℕ) + 1)) = ((2 ^ ((k : ℕ) + 1) : ℕ) : ℝ) := by
            push_cast; rfl
          rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hexp, Real.rpow_natCast]
          simp)
  exact ⟨halg, fun htr => htr halg, hnotlin, hcol⟩

/-- **O3 Control 2 (`x = 0` collapses `three_le_trdeg_pure_gm_25_24_with_e`):**
dropping `LinearIndependent ℚ x` (`x = 0`, `y_j = e^j` `ℚ`-LI) collapses
`K = IntermediateField.adjoin ℚ ({Complex.exp 1} ∪ Set.range (fun p : Fin 25 × Fin 24 => Complex.exp (x p.1 * y p.2)))`
to `IntermediateField.adjoin ℚ {Complex.exp 1}` of `trdeg = 1`, failing both `2 ≤ trdeg` and `3 ≤ trdeg`. -/
theorem o3_pure_gm_25_24_x_zero_collapses :
    ∃ (x : Fin 25 → ℂ) (y : Fin 24 → ℂ),
      LinearIndependent ℚ y ∧
      ¬ LinearIndependent ℚ x ∧
      let K := IntermediateField.adjoin ℚ
        ({Complex.exp 1} ∪ Set.range (fun p : Fin 25 × Fin 24 => Complex.exp (x p.1 * y p.2)))
      Complex.exp 1 ∈ K ∧
      (∀ (i : Fin 25) (j : Fin 24), Complex.exp (x i * y j) ∈ K) ∧
      K = IntermediateField.adjoin ℚ {Complex.exp 1} ∧
      Algebra.trdeg ℚ K = 1 ∧
      ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ K) ∧
      ¬ ((3 : Cardinal) ≤ Algebra.trdeg ℚ K) := by
  have he : Transcendental ℚ (Complex.exp 1) :=
    PiTower.transcendental_exp_of_isAlgebraic_ne_zero isAlgebraic_one one_ne_zero
  let x : Fin 25 → ℂ := fun _ => 0
  let y : Fin 24 → ℂ := fun j => (Complex.exp 1) ^ (j : ℕ)
  have hy : LinearIndependent ℚ y :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental he 24
  have hx : ¬ LinearIndependent ℚ x := by
    intro hlin
    have h0 := Fintype.linearIndependent_iff.mp hlin (fun _ => 1) (by simp [x]) 0
    exact one_ne_zero h0
  let S : Set ℂ :=
    {Complex.exp 1} ∪ Set.range (fun p : Fin 25 × Fin 24 => Complex.exp (x p.1 * y p.2))
  have hcol := adjoin_eq_singleton_and_trdeg_one_of_forall_eq_or_rat
    (F := ℂ) he (Or.inl rfl) (S := S) (by
      intro z hz
      rcases hz with rfl | ⟨⟨i, j⟩, rfl⟩
      · exact Or.inl rfl
      · right
        exact ⟨1, by simp [x]⟩)
  refine ⟨x, y, hy, hx,
    IntermediateField.subset_adjoin ℚ S (Or.inl rfl),
    fun i j => IntermediateField.subset_adjoin ℚ S (Or.inr ⟨(i, j), rfl⟩),
    hcol⟩

end O3Controls

end

end PiTower.Staging.W11A1UnconditionalTrdegThree
