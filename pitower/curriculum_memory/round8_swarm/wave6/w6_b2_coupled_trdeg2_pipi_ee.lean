import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.LogTranscendence
import PiTower.Verified.NesterenkoModular
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental

/-!
# Round 8 Wave 6 (`w6_b2_coupled_trdeg2_pipi_ee`): Coupled `3 × 2` (`𝔾_a × 𝔾_m³` with Derivatives) Three-Element Power-Tower `trdeg ≥ 2` Theorems for `b^b`, `π^π`, `e^e`, `e^π`, and Euler Hybrids

Track B (`pi_pow_pi_irrational`), Niche `N6_recombination`.

## Summary of Formalized Results (`PiTower.Staging.W6B2CoupledPiPiEE`)

1. **General Transcendental-Base Coupled `3 × 2` Engine (`Section 1`):**
   - Applies `PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two` (`3 × 2` with
     derivatives) to `x = ![1, b, b^2]` (`d = 3`) and `y = ![log b, b * log b]` (`ℓ = 2`) for any
     transcendental real base `b > 1` (and more generally any `b > 0` with `Transcendental ℚ b`,
     since `b ≠ 1` follows automatically from transcendence).
   - The `3 × 2 = 6` grid exponentials collapse onto `{b, b^b, b^(b^2), b^(b^3)}` — only **3**
     non-`b` exponential values.
   - Proves `two_le_trdeg_coupled_selfPow_three` and `exists_algIndep_coupled_selfPow_three`:
     `2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {b, Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)})`
     and `∃ x ∈ {Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)}, AlgebraicIndependent ℚ ![b, x]`.
   - Moreover, when `Real.log b` is algebraic over `ℚ⟮(b : ℂ)⟯`, `Real.log b` drops out completely
     (`exists_algIndep_selfPow_pure_three_of_isAlgebraic_log`), leaving only the **3** pure
     self-powers `{b^b, b^(b^2), b^(b^3)}`.

2. **Ultra-Sharp Specializations for `π^π`, `e^e`, and `e^π` (`Section 2`):**
   - `two_le_trdeg_coupled_pi_pow_pi_three`:
     `2 ≤ Algebra.trdeg ℚ ℚ(π, log π, π^π, π^(π^2), π^(π^3))` (at least one of
     `{log π, π^π, π^(π^2), π^(π^3)}` is algebraically independent of `π` over `ℚ`).
   - `two_le_trdeg_coupled_e_pow_e_three` (**4 numbers total, zero `log`**):
     Since `Real.log (Real.exp 1) = 1 ∈ ℚ` drops out completely,
     `2 ≤ Algebra.trdeg ℚ ℚ(e, e^e, e^(e^2), e^(e^3))`, and **at least one of only three numbers
     `{e^e, e^(e^2), e^(e^3)}` is algebraically independent of `e` over `ℚ`** (and transcendental
     over `ℚ`)! Generalized uniformly to `b = Real.exp α` for every nonzero real algebraic `α`
     (`two_le_trdeg_coupled_exp_alg_selfPow_three`).
   - `two_le_trdeg_coupled_e_pi_pow_three`:
     For Gelfond's base `b = e^π` (`Real.log (e^π) = π`),
     `2 ≤ Algebra.trdeg ℚ ℚ(π, e^π, (e^π)^(e^π), (e^π)^((e^π)^2), (e^π)^((e^π)^3))`.

3. **Euler-Coupled `3 × 2` Hybrid for `π^π` (`Section 3`):**
   - Unified imaginary-real `3 × 2` engine (`euler_pi_real_coupled_not_all_algebraic_over`) on
     `x = ![1, π, π^2]` and `y = ![I * π, r]` (`r : ℝ`, `r ≠ 0`), using `IsAlgebraic ℚ Complex.I`
     so `I` never enters the generating set and `exp(1 * I * π) = -1` drops out at `(0, 0)`.
   - Specializing to `r = π * log π` proves `two_le_trdeg_coupled_pi_euler_hybrid`:
     `2 ≤ Algebra.trdeg ℚ ℚ(π, log π, π^π, π^(π^2), π^(π^3), e^(i π^2), e^(i π^3))`.

4. **Conditional `^4 π = N` Dual-Dropout Specialization (`Section 4`):**
   - Specializing `y = ![I * π, log N]` under `^4 π = N` (`N : ℤ`, hence `N ≥ 4`), **both**
     `exp(1 * I * π) = -1` and `exp(1 * log N) = N` drop out, proving
     `tet4_int_two_le_trdeg_coupled_euler_N`:
     `2 ≤ Algebra.trdeg ℚ ℚ(π, log N, N^π, N^(π^2), e^(i π^2), e^(i π^3))`
     (along with algebraic-independence pairs over both `π` and `log N`, plus the `log N = ^3 π * log π`
     tower rewrite).

5. **O3 Hypothesis-Necessity Controls (`Section 5`):**
   - Verifies that `b = 2` satisfies `1 < 2` but fails `Transcendental ℚ (2 : ℝ)`, collapsing
     `ℚ(2, log 2, 2^2, 2^(2^2), 2^(2^3))` to `ℚ(log 2)` with exact transcendence degree `1 ≤ 1`
     (`¬ 2 ≤ trdeg`).
-/

namespace PiTower.Staging.W6B2CoupledPiPiEE

open scoped Cardinal Polynomial
open IntermediateField
open PiTower.PiTowerTrdegTwo
open PiTower.CoupledPiTowerTrdegTwo

/-! ## Section 0: Shared Field & Transcendence-Degree Helpers -/

/-- Monotonicity of `Algebra.trdeg ℚ` under inclusion of `IntermediateField.adjoin ℚ` subfields
(using `RingHom.toRatAlgHom` to avoid `DivisionRing.toRatAlgebra` vs `IntermediateField.algebra'`
instance mismatches). -/
theorem trdeg_adjoin_mono {F : Type} [Field F] [Algebra ℚ F] {S₁ S₂ : Set F}
    (hle : IntermediateField.adjoin ℚ S₁ ≤ IntermediateField.adjoin ℚ S₂) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₁) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) := by
  let f0 : IntermediateField.adjoin ℚ S₁ →+* IntermediateField.adjoin ℚ S₂ :=
    { toFun := fun z => ⟨z.1, hle z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f0.toRatAlgHom := by
    intro u v huv
    have h1 : (f0 u : F) = (f0 v : F) := congrArg Subtype.val huv
    exact Subtype.ext h1
  exact trdeg_le_of_injective f0.toRatAlgHom hf

/-- Congruence of `Algebra.trdeg ℚ` when two generating sets generate the same intermediate field. -/
theorem trdeg_adjoin_eq_of_adjoin_eq {F : Type} [Field F] [Algebra ℚ F] {S₁ S₂ : Set F}
    (heq : IntermediateField.adjoin ℚ S₁ = IntermediateField.adjoin ℚ S₂) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₁) =
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) := by
  rw [heq]

/-- Lifting `Transcendental ℚ` from `ℝ` to `ℂ`. -/
theorem transcendental_complex_of_real {b : ℝ} (hb : Transcendental ℚ b) :
    Transcendental ℚ (b : ℂ) :=
  (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr hb

/-- Lifting `IsAlgebraic ℚ` from `ℝ` to `ℂ`. -/
theorem isAlgebraic_complex_of_real {x : ℝ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (x : ℂ) := by
  rcases hx with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval (x : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) x p)
  rw [hcomp, hpeval, Complex.ofReal_zero]

/-- Lifting `IsAlgebraic ℚ z` in `ℂ` to `IsAlgebraic ℚ⟮θ⟯ z` for any `θ : ℂ`. -/
theorem isAlgebraic_over_of_rat {θ z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ⟮θ⟯ z := by
  rcases hz with ⟨p, hp_ne, hp_eval⟩
  refine ⟨p.map (algebraMap ℚ ℚ⟮θ⟯), Polynomial.map_ne_zero hp_ne, ?_⟩
  rw [Polynomial.aeval_map_algebraMap, hp_eval]

/-- Every positive real number `b` that is transcendental over `ℚ` satisfies `b ≠ 1` and
`Real.log b ≠ 0`. -/
theorem log_ne_zero_of_transcendental_pos {b : ℝ} (hb_tr : Transcendental ℚ b) (hb_pos : 0 < b) :
    Real.log b ≠ 0 := by
  have hb_ne_one : b ≠ 1 := by
    rintro rfl
    exact hb_tr isAlgebraic_one
  exact Real.log_ne_zero_of_pos_of_ne_one hb_pos hb_ne_one

/-! ## Section 1: General Transcendental-Base Coupled `3 × 2` Self-Power Engine -/

/-- The `3`-element row tuple `x = ![1, b, b^2]` in `ℂ`. -/
noncomputable def selfPowX (b : ℝ) : Fin 3 → ℂ :=
  ![1, (b : ℂ), (b : ℂ) ^ 2]

/-- The `2`-element column tuple `y = ![log b, b * log b]` in `ℂ`. -/
noncomputable def selfPowY (b : ℝ) : Fin 2 → ℂ :=
  ![(Real.log b : ℂ), (b : ℂ) * (Real.log b : ℂ)]

/-- `selfPowX b` agrees pointwise with `CoupledPiTowerTrdegTwo.cplX b`. -/
theorem selfPowX_eq_cplX (b : ℝ) : selfPowX b = cplX b := by
  funext i
  fin_cases i <;> simp [selfPowX, cplX]

/-- `selfPowY b` agrees pointwise with `CoupledPiTowerTrdegTwo.cplY b b`. -/
theorem selfPowY_eq_cplY (b : ℝ) : selfPowY b = cplY b b := by
  funext j
  fin_cases j <;> simp [selfPowY, cplY]

/-- Explicit evaluation of all `3 × 2 = 6` grid exponentials for `x = ![1, b, b^2]` and
`y = ![log b, b * log b]`: `exp (x i * y j) = b ^ (b ^ (i + j))`. -/
theorem exp_selfPowX_mul_selfPowY {b : ℝ} (hb_pos : 0 < b) (i : Fin 3) (j : Fin 2) :
    Complex.exp (selfPowX b i * selfPowY b j) =
      ((b ^ (b ^ ((i : ℕ) + (j : ℕ))) : ℝ) : ℂ) := by
  rw [selfPowX_eq_cplX, selfPowY_eq_cplY]
  exact exp_cplX_mul_cplY hb_pos b i j

/-- The `6` exponentials `{exp (x i * y j) | i : Fin 3, j : Fin 2}` collapse onto the `4`-element
set `{b, b^b, b^(b^2), b^(b^3)}` (only **3** non-`b` values). -/
theorem range_exp_selfPow_eq {b : ℝ} (hb_pos : 0 < b) :
    Set.range (fun q : Fin 3 × Fin 2 => Complex.exp (selfPowX b q.1 * selfPowY b q.2)) =
      {(b : ℂ), ((b ^ b : ℝ) : ℂ), ((b ^ (b ^ 2) : ℝ) : ℂ), ((b ^ (b ^ 3) : ℝ) : ℂ)} := by
  ext z
  simp only [Set.mem_range, Prod.exists, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    rw [exp_selfPowX_mul_selfPowY hb_pos]
    fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨0, 0, ?_⟩
      rw [exp_selfPowX_mul_selfPowY hb_pos]
      simp
    · refine ⟨1, 0, ?_⟩
      rw [exp_selfPowX_mul_selfPowY hb_pos]
      simp
    · refine ⟨1, 1, ?_⟩
      rw [exp_selfPowX_mul_selfPowY hb_pos]
      norm_num
    · refine ⟨2, 1, ?_⟩
      rw [exp_selfPowX_mul_selfPowY hb_pos]
      norm_num

/-- `x = ![1, b, b^2]` is `ℚ`-linearly independent for every transcendental real `b`. -/
theorem linearIndependent_selfPowX {b : ℝ} (hb_tr : Transcendental ℚ b) :
    LinearIndependent ℚ (selfPowX b) := by
  rw [selfPowX_eq_cplX]
  exact linearIndependent_pow_of_transcendental (transcendental_complex_of_real hb_tr) 3

/-- `y = ![log b, b * log b]` is `ℚ`-linearly independent for every positive transcendental `b`. -/
theorem linearIndependent_selfPowY {b : ℝ} (hb_tr : Transcendental ℚ b) (hb_pos : 0 < b) :
    LinearIndependent ℚ (selfPowY b) := by
  rw [selfPowY_eq_cplY]
  refine linearIndependent_cplY (log_ne_zero_of_transcendental_pos hb_tr hb_pos) ?_
  rw [← selfPowX_eq_cplX]
  exact linearIndependent_selfPowX hb_tr

/-- **General Coupled Self-Power Engine over Arbitrary `ℚ(θ)`:**
For any positive transcendental `b : ℝ` and any `θ : ℂ`, the five numbers
`b, log b, b^b, b^(b^2), b^(b^3)` are not all algebraic over `ℚ(θ)`
(proved directly from `ga2_gm2_trdeg_two_three_two` on `selfPowX b = ![1, b, b^2]` and
`selfPowY b = ![log b, b * log b]`). -/
theorem coupled_selfPow_not_all_algebraic_over {b : ℝ}
    (hb_tr : Transcendental ℚ b) (hb_pos : 0 < b) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (b : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.log b : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((b ^ b : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((b ^ (b ^ 2) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((b ^ (b ^ 3) : ℝ) : ℂ)) := by
  rintro ⟨hbA, hlogA, h1, h2, h3⟩
  have hpow : ∀ n : ℕ, n < 4 → IsAlgebraic ℚ⟮θ⟯ ((b ^ (b ^ n) : ℝ) : ℂ) := by
    intro n hn
    interval_cases n
    · simpa using hbA
    · simpa using h1
    · exact h2
    · exact h3
  refine ga2_gm2_trdeg_two_three_two
    (linearIndependent_selfPowX hb_tr) (linearIndependent_selfPowY hb_tr hb_pos) θ
    ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · rw [selfPowX_eq_cplX]
    exact hbA.pow (i : ℕ)
  · rw [selfPowY_eq_cplY]
    exact (hbA.pow (j : ℕ)).mul hlogA
  · rw [exp_selfPowX_mul_selfPowY hb_pos]
    have hi := i.isLt
    have hj := j.isLt
    exact hpow _ (by omega)

/-- Specializing `θ = b`: for any positive transcendental `b : ℝ`, the four numbers
`{log b, b^b, b^(b^2), b^(b^3)}` are not all algebraic over `ℚ(b)`. -/
theorem coupled_selfPow_not_forall_isAlgebraic_over_base {b : ℝ}
    (hb_tr : Transcendental ℚ b) (hb_pos : 0 < b) :
    ¬ ∀ u ∈ ({Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)} : Finset ℝ),
        IsAlgebraic ℚ⟮(b : ℂ)⟯ ((u : ℝ) : ℂ) := by
  intro hall
  exact coupled_selfPow_not_all_algebraic_over hb_tr hb_pos (b : ℂ)
    ⟨isAlgebraic_gen (b : ℂ),
     hall (Real.log b) (by simp),
     hall (b ^ b) (by simp),
     hall (b ^ (b ^ 2)) (by simp),
     hall (b ^ (b ^ 3)) (by simp)⟩

/-- **Algebraic-Independence Pair (`0 < b` form):**
For every positive transcendental `b : ℝ`, at least one element of
`{log b, b^b, b^(b^2), b^(b^3)}` is algebraically independent of `b` over `ℚ`. -/
theorem exists_algIndep_coupled_selfPow_three_of_pos {b : ℝ}
    (hb_tr : Transcendental ℚ b) (hb_pos : 0 < b) :
    ∃ x ∈ ({Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![b, x] := by
  obtain ⟨x, hx, hind⟩ := exists_algebraicIndependent_of_not_forall
    (transcendental_complex_of_real hb_tr)
    (coupled_selfPow_not_forall_isAlgebraic_over_base hb_tr hb_pos)
  refine ⟨x, ?_, hind⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- **Algebraic-Independence Pair (`1 < b` form):**
For every transcendental `b > 1`, at least one element of `{log b, b^b, b^(b^2), b^(b^3)}` is
algebraically independent of `b` over `ℚ`. -/
theorem exists_algIndep_coupled_selfPow_three {b : ℝ}
    (hb_tr : Transcendental ℚ b) (hb : 1 < b) :
    ∃ x ∈ ({Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![b, x] :=
  exists_algIndep_coupled_selfPow_three_of_pos hb_tr (zero_lt_one.trans hb)

/-- Explicit 4-way algebraic-independence disjunction for any transcendental `b > 1`. -/
theorem coupled_selfPow_three_algIndep_disjunction {b : ℝ}
    (hb_tr : Transcendental ℚ b) (hb : 1 < b) :
    AlgebraicIndependent ℚ ![b, Real.log b] ∨
    AlgebraicIndependent ℚ ![b, b ^ b] ∨
    AlgebraicIndependent ℚ ![b, b ^ (b ^ 2)] ∨
    AlgebraicIndependent ℚ ![b, b ^ (b ^ 3)] := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_selfPow_three hb_tr hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl hind
  · exact Or.inr (Or.inl hind)
  · exact Or.inr (Or.inr (Or.inl hind))
  · exact Or.inr (Or.inr (Or.inr hind))

/-- **General Coupled Self-Power `trdeg ≥ 2` (`0 < b` form):**
`2 ≤ Algebra.trdeg ℚ ℚ(b, log b, b^b, b^(b^2), b^(b^3))` for any positive transcendental `b`. -/
theorem two_le_trdeg_coupled_selfPow_three_of_pos {b : ℝ}
    (hb_tr : Transcendental ℚ b) (hb_pos : 0 < b) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {b, Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)}) := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_selfPow_three_of_pos hb_tr hb_pos
  have hb_mem : b ∈ ({b, Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)} : Set ℝ) := by simp
  have hx_mem : x ∈ ({b, Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)} : Set ℝ) :=
    Set.mem_insert_of_mem b hx
  exact two_le_trdeg_field_adjoin_of_pair hb_mem hx_mem hind

/-- **Deliverable 1 (`two_le_trdeg_coupled_selfPow_three`):**
For every transcendental real base `b > 1`,
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {b, Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)})`. -/
theorem two_le_trdeg_coupled_selfPow_three {b : ℝ}
    (hb_tr : Transcendental ℚ b) (hb : 1 < b) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {b, Real.log b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)}) :=
  two_le_trdeg_coupled_selfPow_three_of_pos hb_tr (zero_lt_one.trans hb)

/-- **Log-Dropout Refinement (`log b` algebraic over `ℚ(b)`):**
Whenever `b > 0` is transcendental over `ℚ` and `(Real.log b : ℂ)` is algebraic over `ℚ⟮(b : ℂ)⟯`,
`log b` drops out completely: **at least one of the three pure self-powers
`{b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)}` is algebraically independent of `b` over `ℚ`**, and
`2 ≤ Algebra.trdeg ℚ ℚ(b, b^b, b^(b^2), b^(b^3))`. -/
theorem exists_algIndep_selfPow_pure_three_of_isAlgebraic_log {b : ℝ}
    (hb_tr : Transcendental ℚ b) (hb_pos : 0 < b)
    (hlog_alg : IsAlgebraic ℚ⟮(b : ℂ)⟯ (Real.log b : ℂ)) :
    ∃ x ∈ ({b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![b, x] := by
  have hnot : ¬ ∀ u ∈ ({b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)} : Finset ℝ),
      IsAlgebraic ℚ⟮(b : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_selfPow_not_all_algebraic_over hb_tr hb_pos (b : ℂ)
      ⟨isAlgebraic_gen (b : ℂ), hlog_alg,
       hall (b ^ b) (by simp),
       hall (b ^ (b ^ 2)) (by simp),
       hall (b ^ (b ^ 3)) (by simp)⟩
  obtain ⟨x, hx, hind⟩ := exists_algebraicIndependent_of_not_forall
    (transcendental_complex_of_real hb_tr) hnot
  refine ⟨x, ?_, hind⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp

/-- Field-`trdeg ≥ 2` corollary when `Real.log b` is algebraic over `ℚ⟮(b : ℂ)⟯`:
only `4` generators `{b, b^b, b^(b^2), b^(b^3)}` (zero `log`) suffice. -/
theorem two_le_trdeg_coupled_selfPow_pure_three_of_isAlgebraic_log {b : ℝ}
    (hb_tr : Transcendental ℚ b) (hb_pos : 0 < b)
    (hlog_alg : IsAlgebraic ℚ⟮(b : ℂ)⟯ (Real.log b : ℂ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)}) := by
  obtain ⟨x, hx, hind⟩ :=
    exists_algIndep_selfPow_pure_three_of_isAlgebraic_log hb_tr hb_pos hlog_alg
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem b hx) hind

/-! ## Section 2: Ultra-Sharp Specializations for `π^π`, `e^e`, and `e^π` -/

/-- **Deliverable 2a (`two_le_trdeg_coupled_pi_pow_pi_three`):**
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {π, log π, π^π, π^(π^2), π^(π^3)})`. -/
theorem two_le_trdeg_coupled_pi_pow_pi_three :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, Real.log Real.pi, Real.pi ^ Real.pi,
       Real.pi ^ (Real.pi ^ 2), Real.pi ^ (Real.pi ^ 3)}) :=
  two_le_trdeg_coupled_selfPow_three PiTower.transcendental_pi PiTower.one_lt_pi

/-- Algebraic-independence companion for `π^π`: at least one of
`{log π, π^π, π^(π^2), π^(π^3)}` is algebraically independent of `π` over `ℚ`. -/
theorem exists_algIndep_coupled_pi_pow_pi_three :
    ∃ x ∈ ({Real.log Real.pi, Real.pi ^ Real.pi,
            Real.pi ^ (Real.pi ^ 2), Real.pi ^ (Real.pi ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.pi, x] :=
  exists_algIndep_coupled_selfPow_three PiTower.transcendental_pi PiTower.one_lt_pi

/-- Conditional pure `π^π` corollary: if `(Real.log Real.pi : ℂ)` were algebraic over `ℚ⟮(π : ℂ)⟯`
(in particular if `log π` were algebraic over `ℚ`), then at least one of `{π^π, π^(π^2), π^(π^3)}`
would be algebraically independent of `π` over `ℚ` and `2 ≤ trdeg_ℚ ℚ(π, π^π, π^(π^2), π^(π^3))`. -/
theorem two_le_trdeg_pi_pow_pi_pure_three_of_isAlgebraic_log_pi
    (hlog : IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ (Real.log Real.pi : ℂ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, Real.pi ^ Real.pi, Real.pi ^ (Real.pi ^ 2), Real.pi ^ (Real.pi ^ 3)}) :=
  two_le_trdeg_coupled_selfPow_pure_three_of_isAlgebraic_log
    PiTower.transcendental_pi Real.pi_pos hlog

/-- **Uniform Hermite–Lindemann Self-Power Theorem (`b = exp α` for any nonzero algebraic `α : ℝ`):**
Since `b = Real.exp α` is transcendental over `ℚ` by Hermite–Lindemann and `Real.log (Real.exp α) = α`
is algebraic over `ℚ`, `log b` drops out completely: at least one of the three numbers
`{(e^α)^(e^α), (e^α)^((e^α)^2), (e^α)^((e^α)^3)}` is algebraically independent of `e^α` over `ℚ`! -/
theorem exists_algIndep_coupled_exp_alg_selfPow_three {α : ℝ}
    (hα_alg : IsAlgebraic ℚ α) (hα_ne : α ≠ 0) :
    let b := Real.exp α
    ∃ x ∈ ({b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![b, x] := by
  dsimp only
  have hb_tr : Transcendental ℚ (Real.exp α) :=
    PiTower.transcendental_real_exp_of_isAlgebraic_ne_zero hα_alg hα_ne
  have hlog_alg : IsAlgebraic ℚ⟮(Real.exp α : ℂ)⟯ (Real.log (Real.exp α) : ℂ) := by
    rw [Real.log_exp]
    exact isAlgebraic_over_of_rat (isAlgebraic_complex_of_real hα_alg)
  exact exists_algIndep_selfPow_pure_three_of_isAlgebraic_log hb_tr (Real.exp_pos α) hlog_alg

/-- Field-`trdeg ≥ 2` form of the uniform Hermite–Lindemann self-power theorem (`4` numbers total,
zero `log`). -/
theorem two_le_trdeg_coupled_exp_alg_selfPow_three {α : ℝ}
    (hα_alg : IsAlgebraic ℚ α) (hα_ne : α ≠ 0) :
    let b := Real.exp α
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {b, b ^ b, b ^ (b ^ 2), b ^ (b ^ 3)}) := by
  dsimp only
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_exp_alg_selfPow_three hα_alg hα_ne
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hx) hind

/-- **Algebraic Independence Among Only Three `e`-Power-Tower Numbers (`{e^e, e^(e^2), e^(e^3)}`):**
At least one of `{e^e, e^(e^2), e^(e^3)}` is algebraically independent of `e = Real.exp 1` over `ℚ`! -/
theorem exists_algIndep_coupled_e_pow_e_three :
    ∃ x ∈ ({(Real.exp 1) ^ (Real.exp 1),
            (Real.exp 1) ^ ((Real.exp 1) ^ 2),
            (Real.exp 1) ^ ((Real.exp 1) ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.exp 1, x] :=
  exists_algIndep_coupled_exp_alg_selfPow_three isAlgebraic_one one_ne_zero

/-- Explicit 3-way disjunction: `e` is algebraically independent over `ℚ` of `e^e`, `e^(e^2)`,
or `e^(e^3)`. -/
theorem coupled_e_pow_e_three_algIndep_disjunction :
    AlgebraicIndependent ℚ ![Real.exp 1, (Real.exp 1) ^ (Real.exp 1)] ∨
    AlgebraicIndependent ℚ ![Real.exp 1, (Real.exp 1) ^ ((Real.exp 1) ^ 2)] ∨
    AlgebraicIndependent ℚ ![Real.exp 1, (Real.exp 1) ^ ((Real.exp 1) ^ 3)] := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_e_pow_e_three
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl hind
  · exact Or.inr (Or.inl hind)
  · exact Or.inr (Or.inr hind)

/-- Unconditional transcendence among only 3 numbers: at least one of `{e^e, e^(e^2), e^(e^3)}`
is transcendental over `ℚ`. -/
theorem exists_transcendental_e_pow_e_three :
    ∃ x ∈ ({(Real.exp 1) ^ (Real.exp 1),
            (Real.exp 1) ^ ((Real.exp 1) ^ 2),
            (Real.exp 1) ^ ((Real.exp 1) ^ 3)} : Set ℝ),
      Transcendental ℚ x := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_e_pow_e_three
  exact ⟨x, hx, hind.transcendental 1⟩

/-- **Deliverable 2b (`two_le_trdeg_coupled_e_pow_e_three` — ONLY 4 NUMBERS TOTAL, ZERO `log`):**
Since `Real.log (Real.exp 1) = 1 ∈ ℚ` drops out completely,
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {e, e^e, e^(e^2), e^(e^3)})`. -/
theorem two_le_trdeg_coupled_e_pow_e_three :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp 1,
       (Real.exp 1) ^ (Real.exp 1),
       (Real.exp 1) ^ ((Real.exp 1) ^ 2),
       (Real.exp 1) ^ ((Real.exp 1) ^ 3)}) :=
  two_le_trdeg_coupled_exp_alg_selfPow_three isAlgebraic_one one_ne_zero

/-- Explicit field-equality witness showing `Real.log (Real.exp 1) = 1` drops out of
`IntermediateField.adjoin ℚ`. -/
theorem adjoin_coupled_e_pow_e_eq_without_log :
    IntermediateField.adjoin ℚ
      {Real.exp 1, Real.log (Real.exp 1),
       (Real.exp 1) ^ (Real.exp 1),
       (Real.exp 1) ^ ((Real.exp 1) ^ 2),
       (Real.exp 1) ^ ((Real.exp 1) ^ 3)} =
    IntermediateField.adjoin ℚ
      {Real.exp 1,
       (Real.exp 1) ^ (Real.exp 1),
       (Real.exp 1) ^ ((Real.exp 1) ^ 2),
       (Real.exp 1) ^ ((Real.exp 1) ^ 3)} := by
  rw [Real.log_exp]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · exact one_mem _
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    refine IntermediateField.subset_adjoin ℚ _ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> tauto

/-- **Deliverable 2c (`two_le_trdeg_coupled_e_pi_pow_three`):**
Specializing `two_le_trdeg_coupled_selfPow_three` to Gelfond's constant `b = Real.exp Real.pi`
(where `Real.log (Real.exp Real.pi) = Real.pi`):
`2 ≤ Algebra.trdeg ℚ ℚ(π, e^π, (e^π)^(e^π), (e^π)^((e^π)^2), (e^π)^((e^π)^3))`. -/
theorem two_le_trdeg_coupled_e_pi_pow_three :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, Real.exp Real.pi,
       (Real.exp Real.pi) ^ (Real.exp Real.pi),
       (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 2),
       (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 3)}) := by
  have hb_gt : 1 < Real.exp Real.pi := Real.one_lt_exp_iff.mpr Real.pi_pos
  have hmain := two_le_trdeg_coupled_selfPow_three PiTower.transcendental_exp_pi hb_gt
  rw [Real.log_exp] at hmain
  have hset :
      ({Real.exp Real.pi, Real.pi,
        (Real.exp Real.pi) ^ (Real.exp Real.pi),
        (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 2),
        (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 3)} : Set ℝ) =
      {Real.pi, Real.exp Real.pi,
       (Real.exp Real.pi) ^ (Real.exp Real.pi),
       (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 2),
       (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 3)} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hset] at hmain

/-- Algebraic-independence companion over `e^π`: at least one of
`{π, (e^π)^(e^π), (e^π)^((e^π)^2), (e^π)^((e^π)^3)}` is algebraically independent of `e^π` over `ℚ`. -/
theorem exists_algIndep_coupled_e_pi_pow_three :
    ∃ x ∈ ({Real.pi,
            (Real.exp Real.pi) ^ (Real.exp Real.pi),
            (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 2),
            (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.exp Real.pi, x] := by
  have h := exists_algIndep_coupled_selfPow_three
    PiTower.transcendental_exp_pi (Real.one_lt_exp_iff.mpr Real.pi_pos)
  rwa [Real.log_exp] at h

/-- Dual algebraic-independence companion over `π` (`θ = π` in `coupled_selfPow_not_all_algebraic_over`
at `b = e^π`): at least one of `{e^π, (e^π)^(e^π), (e^π)^((e^π)^2), (e^π)^((e^π)^3)}` is
algebraically independent of `π` over `ℚ`. -/
theorem exists_algIndep_over_pi_coupled_e_pi_pow_three :
    ∃ x ∈ ({Real.exp Real.pi,
            (Real.exp Real.pi) ^ (Real.exp Real.pi),
            (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 2),
            (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.pi, x] := by
  have hnot : ¬ ∀ u ∈ ({Real.exp Real.pi,
      (Real.exp Real.pi) ^ (Real.exp Real.pi),
      (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 2),
      (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 3)} : Finset ℝ),
      IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    have h := coupled_selfPow_not_all_algebraic_over
      PiTower.transcendental_exp_pi (Real.exp_pos Real.pi) (Real.pi : ℂ)
    rw [Real.log_exp] at h
    exact h ⟨hall (Real.exp Real.pi) (by simp),
      isAlgebraic_gen (Real.pi : ℂ),
      hall ((Real.exp Real.pi) ^ (Real.exp Real.pi)) (by simp),
      hall ((Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 2)) (by simp),
      hall ((Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ 3)) (by simp)⟩
  obtain ⟨x, hx, hind⟩ := exists_algebraicIndependent_of_not_forall transcendental_pi_complex hnot
  refine ⟨x, ?_, hind⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-! ## Section 3: Unified Euler-Coupled `3 × 2` Engine & `π^π` Hybrid -/

/-- `Complex.I` is algebraic over `ℚ` (root of `X^2 + 1`), hence algebraic over every `ℚ⟮θ⟯`. -/
theorem isAlgebraic_I_over (θ : ℂ) : IsAlgebraic ℚ⟮θ⟯ Complex.I := by
  have hQ : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : ℚ[X] => p.coeff 2) h0
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at hc
      norm_num at hc
    · simp [Complex.I_sq]
  exact isAlgebraic_over_of_rat hQ

/-- Any imaginary-real pair `![Complex.I * (ω : ℂ), (r : ℂ)]` with `ω ≠ 0` and `r ≠ 0` is
`ℚ`-linearly independent in `ℂ` (via real and imaginary parts). -/
theorem linearIndependent_imag_real_pair {ω r : ℝ} (hω : ω ≠ 0) (hr : r ≠ 0) :
    LinearIndependent ℚ ![Complex.I * (ω : ℂ), (r : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def] at hc
  have him : (c 0 : ℝ) * ω = 0 := by
    have h := congrArg Complex.im hc
    simpa [Complex.add_im, Complex.mul_im] using h
  have hre : (c 1 : ℝ) * r = 0 := by
    have h := congrArg Complex.re hc
    simpa [Complex.add_re, Complex.mul_re] using h
  have hc0 : c 0 = 0 := by
    exact_mod_cast (mul_eq_zero.mp him).resolve_right hω
  have hc1 : c 1 = 0 := by
    exact_mod_cast (mul_eq_zero.mp hre).resolve_right hr
  fin_cases i
  · exact hc0
  · exact hc1

/-- Euler's identity in `I * π` order: `Complex.exp (Complex.I * Real.pi) = -1`. -/
theorem exp_I_mul_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]

/-- **Unified Euler-Coupled `3 × 2` Master Engine (`x = ![1, π, π^2]`, `y = ![I * π, r]`):**
For any nonzero real `r : ℝ` and any `θ : ℂ`, because `Complex.I` is algebraic over `ℚ` and
`Complex.exp (1 * (I * π)) = -1 ∈ ℚ` drops out at `(0, 0)`, the seven complex numbers
`π, r, e^r, e^(π r), e^(π^2 r), e^(i π^2), e^(i π^3)` cannot all be algebraic over `ℚ⟮θ⟯`. -/
theorem euler_pi_real_coupled_not_all_algebraic_over {r : ℝ} (hr : r ≠ 0) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (Real.pi : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (r : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp (r : ℂ)) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp ((Real.pi : ℂ) * (r : ℂ))) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp ((Real.pi : ℂ) ^ 2 * (r : ℂ))) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp (Complex.I * Real.pi ^ 2)) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp (Complex.I * Real.pi ^ 3))) := by
  rintro ⟨hpi, hrA, he0, he1, he2, hi2, hi3⟩
  let y : Fin 2 → ℂ := ![Complex.I * (Real.pi : ℂ), (r : ℂ)]
  have hx : LinearIndependent ℚ (cplX Real.pi) := linearIndependent_cplX_pi
  have hy : LinearIndependent ℚ y := linearIndependent_imag_real_pair Real.pi_ne_zero hr
  refine ga2_gm2_trdeg_two_three_two hx hy θ ⟨fun i => hpi.pow (i : ℕ), fun j => ?_, fun i j => ?_⟩
  · fin_cases j
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.I * (Real.pi : ℂ))
      exact (isAlgebraic_I_over θ).mul hpi
    · change IsAlgebraic ℚ⟮θ⟯ (r : ℂ)
      exact hrA
  · fin_cases i <;> fin_cases j
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (cplX Real.pi 0 * y 0))
      have hexp00 : Complex.exp (cplX Real.pi 0 * y 0) = -1 := by
        have h00 : cplX Real.pi 0 * y 0 = Complex.I * (Real.pi : ℂ) := by simp [cplX, y]
        rw [h00, exp_I_mul_pi]
      rw [hexp00]
      exact isAlgebraic_one.neg
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (cplX Real.pi 0 * y 1))
      have h01 : cplX Real.pi 0 * y 1 = (r : ℂ) := by simp [cplX, y]
      rw [h01]
      exact he0
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (cplX Real.pi 1 * y 0))
      have h10 : cplX Real.pi 1 * y 0 = Complex.I * Real.pi ^ 2 := by
        simp [cplX, y]; ring
      rw [h10]
      exact hi2
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (cplX Real.pi 1 * y 1))
      have h11 : cplX Real.pi 1 * y 1 = (Real.pi : ℂ) * (r : ℂ) := by simp [cplX, y]
      rw [h11]
      exact he1
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (cplX Real.pi 2 * y 0))
      have h20 : cplX Real.pi 2 * y 0 = Complex.I * Real.pi ^ 3 := by
        simp [cplX, y]; ring
      rw [h20]
      exact hi3
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (cplX Real.pi 2 * y 1))
      have h21 : cplX Real.pi 2 * y 1 = (Real.pi : ℂ) ^ 2 * (r : ℂ) := by simp [cplX, y]
      rw [h21]
      exact he2

/-- Over `ℚ(θ)` for any `θ : ℂ`, the 7 Euler-hybrid generators
`{π, log π, π^π, π^(π^2), π^(π^3), e^(i π^2), e^(i π^3)}` are not all algebraic. -/
theorem coupled_pi_euler_hybrid_not_all_algebraic_over (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (Real.pi : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.log Real.pi : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((Real.pi ^ Real.pi : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((Real.pi ^ (Real.pi ^ 2) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((Real.pi ^ (Real.pi ^ 3) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp (Complex.I * Real.pi ^ 2)) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp (Complex.I * Real.pi ^ 3))) := by
  rintro ⟨hpi, hlog, hp1, hp2, hp3, hi2, hi3⟩
  have hr_ne : Real.pi * Real.log Real.pi ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero log_pi_ne_zero
  have hr_cast : ((Real.pi * Real.log Real.pi : ℝ) : ℂ) =
      (Real.pi : ℂ) * (Real.log Real.pi : ℂ) := Complex.ofReal_mul _ _
  have he0 : Complex.exp (((Real.pi * Real.log Real.pi : ℝ) : ℂ)) =
      ((Real.pi ^ Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos Real.pi_pos, mul_comm]
  have he1 : Complex.exp ((Real.pi : ℂ) * ((Real.pi * Real.log Real.pi : ℝ) : ℂ)) =
      ((Real.pi ^ (Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have he2 : Complex.exp ((Real.pi : ℂ) ^ 2 * ((Real.pi * Real.log Real.pi : ℝ) : ℂ)) =
      ((Real.pi ^ (Real.pi ^ 3) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    congr 1; push_cast; ring
  refine euler_pi_real_coupled_not_all_algebraic_over hr_ne θ
    ⟨hpi, ?_, ?_, ?_, ?_, hi2, hi3⟩
  · rw [hr_cast]; exact hpi.mul hlog
  · rw [he0]; exact hp1
  · rw [he1]; exact hp2
  · rw [he2]; exact hp3

/-- Algebraic-independence companion for the Euler-coupled `π^π` hybrid:
at least one of `{log π, π^π, π^(π^2), π^(π^3), e^(i π^2), e^(i π^3)}` (in `ℂ`) is algebraically
independent of `π` over `ℚ`. -/
theorem exists_algIndep_coupled_pi_euler_hybrid :
    ∃ z ∈ ({(Real.log Real.pi : ℂ),
            ((Real.pi ^ Real.pi : ℝ) : ℂ),
            ((Real.pi ^ (Real.pi ^ 2) : ℝ) : ℂ),
            ((Real.pi ^ (Real.pi ^ 3) : ℝ) : ℂ),
            Complex.exp (Complex.I * Real.pi ^ 2),
            Complex.exp (Complex.I * Real.pi ^ 3)} : Set ℂ),
      AlgebraicIndependent ℚ ![(Real.pi : ℂ), z] := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ z ∈ ({(Real.log Real.pi : ℂ),
      ((Real.pi ^ Real.pi : ℝ) : ℂ),
      ((Real.pi ^ (Real.pi ^ 2) : ℝ) : ℂ),
      ((Real.pi ^ (Real.pi ^ 3) : ℝ) : ℂ),
      Complex.exp (Complex.I * Real.pi ^ 2),
      Complex.exp (Complex.I * Real.pi ^ 3)} : Set ℂ),
      IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ z := by
    intro z hz
    by_contra htr
    exact hcon z hz (algebraicIndependent_pair_of_transcendental transcendental_pi_complex htr)
  exact coupled_pi_euler_hybrid_not_all_algebraic_over (Real.pi : ℂ)
    ⟨isAlgebraic_gen (Real.pi : ℂ),
     hall _ (by simp),
     hall _ (by simp),
     hall _ (by simp),
     hall _ (by simp),
     hall _ (by simp),
     hall _ (by simp)⟩

/-- **Deliverable 3 (`two_le_trdeg_coupled_pi_euler_hybrid`):**
`2 ≤ Algebra.trdeg ℚ ℚ(π, log π, π^π, π^(π^2), π^(π^3), e^(i π^2), e^(i π^3))`
from `x = ![1, π, π^2]` and `y = ![I * π, π * log π]`, with `exp(1 * I * π) = -1` dropping out. -/
theorem two_le_trdeg_coupled_pi_euler_hybrid :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(Real.pi : ℂ), (Real.log Real.pi : ℂ),
       ((Real.pi ^ Real.pi : ℝ) : ℂ),
       ((Real.pi ^ (Real.pi ^ 2) : ℝ) : ℂ),
       ((Real.pi ^ (Real.pi ^ 3) : ℝ) : ℂ),
       Complex.exp (Complex.I * Real.pi ^ 2),
       Complex.exp (Complex.I * Real.pi ^ 3)}) := by
  obtain ⟨z, hz, hind⟩ := exists_algIndep_coupled_pi_euler_hybrid
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hz) hind

/-! ## Section 4: Dual-Dropout Euler-Coupled `3 × 2` Theorem Under `^4 π = N` -/

/-- General dual-dropout Euler-coupled `3 × 2` theorem for every integer `N ≥ 2`:
At `x = ![1, π, π^2]` and `y = ![I * π, log N]`, **both** `exp(1 * I * π) = -1` and
`exp(1 * log N) = N` drop out over `ℚ⟮θ⟯`, so the `6` numbers
`{π, log N, N^π, N^(π^2), e^(i π^2), e^(i π^3)}` are not all algebraic over any `ℚ(θ)`. -/
theorem coupled_euler_int_not_all_algebraic_over {N : ℤ} (hN : 2 ≤ N) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (Real.pi : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.log N : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((N : ℝ) ^ Real.pi : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp (Complex.I * Real.pi ^ 2)) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp (Complex.I * Real.pi ^ 3))) := by
  rintro ⟨hpi, hlogN, hNpi, hNpi2, hi2, hi3⟩
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt1
  have hlog_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN_gt1).ne'
  have hexp0 : Complex.exp (Real.log (N : ℝ) : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hN_pos]
    norm_cast
  have hexp1 : Complex.exp ((Real.pi : ℂ) * (Real.log (N : ℝ) : ℂ)) =
      (((N : ℝ) ^ Real.pi : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hN_pos, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hexp2 : Complex.exp ((Real.pi : ℂ) ^ 2 * (Real.log (N : ℝ) : ℂ)) =
      (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hN_pos, Complex.ofReal_exp]
    congr 1; push_cast; ring
  refine euler_pi_real_coupled_not_all_algebraic_over hlog_ne θ
    ⟨hpi, hlogN, ?_, ?_, ?_, hi2, hi3⟩
  · rw [hexp0]
    exact isAlgebraic_intCast (R := ℚ⟮θ⟯) (A := ℂ) N
  · rw [hexp1]
    exact hNpi
  · rw [hexp2]
    exact hNpi2

/-- Algebraic-independence pair over `π` for any integer `N ≥ 2`: at least one of the `5` numbers
`{log N, N^π, N^(π^2), e^(i π^2), e^(i π^3)}` is algebraically independent of `π` over `ℚ`. -/
theorem exists_algIndep_over_pi_coupled_euler_int {N : ℤ} (hN : 2 ≤ N) :
    ∃ z ∈ ({(Real.log N : ℂ),
            (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
            (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
            Complex.exp (Complex.I * Real.pi ^ 2),
            Complex.exp (Complex.I * Real.pi ^ 3)} : Set ℂ),
      AlgebraicIndependent ℚ ![(Real.pi : ℂ), z] := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ z ∈ ({(Real.log N : ℂ),
      (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
      (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
      Complex.exp (Complex.I * Real.pi ^ 2),
      Complex.exp (Complex.I * Real.pi ^ 3)} : Set ℂ),
      IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ z := by
    intro z hz
    by_contra htr
    exact hcon z hz (algebraicIndependent_pair_of_transcendental transcendental_pi_complex htr)
  exact coupled_euler_int_not_all_algebraic_over hN (Real.pi : ℂ)
    ⟨isAlgebraic_gen (Real.pi : ℂ),
     hall _ (by simp),
     hall _ (by simp),
     hall _ (by simp),
     hall _ (by simp),
     hall _ (by simp)⟩

/-- Dual algebraic-independence pair over `log N` for any integer `N ≥ 2` (using Lindemann
transcendence `PiTower.transcendental_log_nat`): at least one of
`{π, N^π, N^(π^2), e^(i π^2), e^(i π^3)}` is algebraically independent of `log N` over `ℚ`. -/
theorem exists_algIndep_over_log_coupled_euler_int {N : ℤ} (hN : 2 ≤ N) :
    ∃ z ∈ ({(Real.pi : ℂ),
            (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
            (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
            Complex.exp (Complex.I * Real.pi ^ 2),
            Complex.exp (Complex.I * Real.pi ^ 3)} : Set ℂ),
      AlgebraicIndependent ℚ ![(Real.log N : ℂ), z] := by
  have hN_nat : 2 ≤ N.toNat := by omega
  have hN_eq : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ N)
  have htr_log : Transcendental ℚ (Real.log N : ℂ) := by
    rw [← hN_eq]
    exact transcendental_complex_of_real (PiTower.transcendental_log_nat hN_nat)
  by_contra hcon
  push Not at hcon
  have hall : ∀ z ∈ ({(Real.pi : ℂ),
      (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
      (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
      Complex.exp (Complex.I * Real.pi ^ 2),
      Complex.exp (Complex.I * Real.pi ^ 3)} : Set ℂ),
      IsAlgebraic ℚ⟮(Real.log N : ℂ)⟯ z := by
    intro z hz
    by_contra htr
    exact hcon z hz (algebraicIndependent_pair_of_transcendental htr_log htr)
  exact coupled_euler_int_not_all_algebraic_over hN (Real.log N : ℂ)
    ⟨hall _ (by simp),
     isAlgebraic_gen (Real.log N : ℂ),
     hall _ (by simp),
     hall _ (by simp),
     hall _ (by simp),
     hall _ (by simp)⟩

/-- Unconditional `trdeg ≥ 2` for every integer `N ≥ 2` on the `6`-element dual-dropout set
`{π, log N, N^π, N^(π^2), e^(i π^2), e^(i π^3)}`. -/
theorem two_le_trdeg_coupled_euler_int {N : ℤ} (hN : 2 ≤ N) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(Real.pi : ℂ), (Real.log N : ℂ),
       (((N : ℝ) ^ Real.pi : ℝ) : ℂ), (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
       Complex.exp (Complex.I * Real.pi ^ 2),
       Complex.exp (Complex.I * Real.pi ^ 3)}) := by
  obtain ⟨z, hz, hind⟩ := exists_algIndep_over_pi_coupled_euler_int hN
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hz) hind

/-- **Deliverable 4 (`tet4_int_two_le_trdeg_coupled_euler_N`):**
Under `PiTower.tetration Real.pi 4 = N` (`N : ℤ`), both `exp(1 * I * π) = -1` and
`exp(1 * log N) = N` drop out of `x = ![1, π, π^2]`, `y = ![I * π, log N]`, yielding
`2 ≤ Algebra.trdeg ℚ ℚ(π, log N, N^π, N^(π^2), e^(i π^2), e^(i π^3))`. -/
theorem tet4_int_two_le_trdeg_coupled_euler_N {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(Real.pi : ℂ), (Real.log N : ℂ),
       (((N : ℝ) ^ Real.pi : ℝ) : ℂ), (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
       Complex.exp (Complex.I * Real.pi ^ 2),
       Complex.exp (Complex.I * Real.pi ^ 3)}) := by
  have hN_gt3 : (3 : ℝ) < (N : ℝ) := hN ▸ PiTower.tetration_pi_gt_three (by decide : 1 ≤ 4)
  have hN_ge2 : 2 ≤ N := by
    have h3 : (3 : ℤ) < N := by exact_mod_cast hN_gt3
    omega
  exact two_le_trdeg_coupled_euler_int hN_ge2

/-- Complex-power (`cpow`) spelling of `tet4_int_two_le_trdeg_coupled_euler_N`, matching
`(N : ℂ) ^ (Real.pi : ℂ)` and `(N : ℂ) ^ ((Real.pi : ℂ) ^ 2)`. -/
theorem tet4_int_two_le_trdeg_coupled_euler_N_cpow {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(Real.pi : ℂ), (Real.log N : ℂ),
       (N : ℂ) ^ (Real.pi : ℂ), (N : ℂ) ^ ((Real.pi : ℂ) ^ 2),
       Complex.exp (Complex.I * Real.pi ^ 2),
       Complex.exp (Complex.I * Real.pi ^ 3)}) := by
  have hN_pos : (0 : ℝ) ≤ (N : ℝ) :=
    (hN ▸ PiTower.tetration_pi_pos 4 : (0 : ℝ) < (N : ℝ)).le
  have hc1 : (((N : ℝ) ^ Real.pi : ℝ) : ℂ) = (N : ℂ) ^ (Real.pi : ℂ) := by
    rw [Complex.ofReal_cpow hN_pos]; norm_cast
  have hc2 : (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ) = (N : ℂ) ^ ((Real.pi : ℂ) ^ 2) := by
    rw [Complex.ofReal_cpow hN_pos]; push_cast; rfl
  rw [← hc1, ← hc2]
  exact tet4_int_two_le_trdeg_coupled_euler_N hN

/-- Under `^4 π = N`, `Real.log N = ^3 π * Real.log π`, so adjoining
`{π, ^3 π, log π, N^π, N^(π^2), e^(i π^2), e^(i π^3)}` contains `Real.log N` and also has
transcendence degree `≥ 2`. -/
theorem tet4_int_two_le_trdeg_coupled_euler_tet3 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Real.log (N : ℝ) = PiTower.tetration Real.pi 3 * Real.log Real.pi ∧
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(Real.pi : ℂ), (PiTower.tetration Real.pi 3 : ℂ), (Real.log Real.pi : ℂ),
       (((N : ℝ) ^ Real.pi : ℝ) : ℂ), (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
       Complex.exp (Complex.I * Real.pi ^ 2),
       Complex.exp (Complex.I * Real.pi ^ 3)}) := by
  have hlog : Real.log (N : ℝ) = PiTower.tetration Real.pi 3 * Real.log Real.pi := by
    rw [← hN, PiTower.tetration_exp_log Real.pi_pos 3, Real.log_exp]
  refine ⟨hlog, (tet4_int_two_le_trdeg_coupled_euler_N hN).trans (trdeg_adjoin_mono ?_)⟩
  rw [IntermediateField.adjoin_le_iff]
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact IntermediateField.subset_adjoin ℚ _ (by simp)
  · rw [hlog, Complex.ofReal_mul]
    exact mul_mem
      (IntermediateField.subset_adjoin ℚ _ (by simp))
      (IntermediateField.subset_adjoin ℚ _ (by simp))
  · exact IntermediateField.subset_adjoin ℚ _ (by simp)
  · exact IntermediateField.subset_adjoin ℚ _ (by simp)
  · exact IntermediateField.subset_adjoin ℚ _ (by simp)
  · exact IntermediateField.subset_adjoin ℚ _ (by simp)

/-! ## Section 5: O3 Hypothesis-Necessity Controls (`b = 2` Collapse to `ℚ(log 2)`) -/

/-- **O3 Control 1 (Hypothesis Failure at `b = 2`):**
`b = 2` satisfies `1 < b` (`0 < b`, `log 2 ≠ 0`), but fails `Transcendental ℚ (2 : ℝ)` and fails
`ℚ`-linear independence of `selfPowX 2 = ![1, 2, 4]`. -/
theorem o3_base_two_fails_transcendental :
    (1 : ℝ) < (2 : ℝ) ∧
    IsAlgebraic ℚ (2 : ℝ) ∧
    ¬ Transcendental ℚ (2 : ℝ) ∧
    ¬ LinearIndependent ℚ (selfPowX 2) := by
  have halg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  refine ⟨by norm_num, halg, fun htr => htr halg, fun hlin => ?_⟩
  rw [Fintype.linearIndependent_iff] at hlin
  let c : Fin 3 → ℚ := ![-2, 1, 0]
  have hsum : ∑ i : Fin 3, c i • selfPowX 2 i = 0 := by
    simp only [Fin.sum_univ_three, selfPowX, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, c, Rat.smul_def]
    norm_num
  have hc1 : c 1 = 0 := hlin c hsum 1
  simp [c] at hc1

/-- **O3 Control 2 (Exact Field Collapse to `ℚ(log 2)` at `b = 2`):**
At `b = 2`, the self-powers `{2, 2^2, 2^(2^2), 2^(2^3)} = {2, 4, 16, 256}` all lie in `ℚ`, so
`IntermediateField.adjoin ℚ {2, log 2, 2^2, 2^(2^2), 2^(2^3)} = IntermediateField.adjoin ℚ {log 2}`. -/
theorem o3_base_two_adjoin_eq_log_two :
    IntermediateField.adjoin ℚ
      {(2 : ℝ), Real.log (2 : ℝ),
       (2 : ℝ) ^ (2 : ℝ),
       (2 : ℝ) ^ ((2 : ℝ) ^ 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ 3)} =
    IntermediateField.adjoin ℚ {Real.log (2 : ℝ)} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    let K := IntermediateField.adjoin ℚ ({Real.log (2 : ℝ)} : Set ℝ)
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h2 : (2 : ℝ) = ((2 : ℚ) : ℝ) := by norm_num
      rw [h2]; exact K.algebraMap_mem (2 : ℚ)
    · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    · have h4 : (2 : ℝ) ^ (2 : ℝ) = ((4 : ℚ) : ℝ) := by norm_num
      rw [h4]; exact K.algebraMap_mem (4 : ℚ)
    · have h16 : (2 : ℝ) ^ ((2 : ℝ) ^ 2) = ((16 : ℚ) : ℝ) := by norm_num
      rw [h16]; exact K.algebraMap_mem (16 : ℚ)
    · have h256 : (2 : ℝ) ^ ((2 : ℝ) ^ 3) = ((256 : ℚ) : ℝ) := by norm_num
      rw [h256]; exact K.algebraMap_mem (256 : ℚ)
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact IntermediateField.subset_adjoin ℚ _ (by simp)

/-- **O3 Control 3 (`trdeg ≤ 1` and Exact `trdeg = 1` at `b = 2`):**
At `b = 2`, `Algebra.trdeg ℚ ℚ(2, log 2, 2^2, 2^(2^2), 2^(2^3)) = 1 ≤ 1`, so `2 ≤ trdeg` fails. -/
theorem o3_base_two_trdeg_le_one :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ), Real.log (2 : ℝ),
       (2 : ℝ) ^ (2 : ℝ),
       (2 : ℝ) ^ ((2 : ℝ) ^ 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ 3)}) = 1 ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ), Real.log (2 : ℝ),
       (2 : ℝ) ^ (2 : ℝ),
       (2 : ℝ) ^ ((2 : ℝ) ^ 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ 3)}) ≤ 1 ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ), Real.log (2 : ℝ),
       (2 : ℝ) ^ (2 : ℝ),
       (2 : ℝ) ^ ((2 : ℝ) ^ 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ 3)})) := by
  have htr_eq := trdeg_adjoin_eq_of_adjoin_eq o3_base_two_adjoin_eq_log_two
  let f : Fin 1 → ℝ := ![Real.log (2 : ℝ)]
  have hrange : Set.range f = ({Real.log (2 : ℝ)} : Set ℝ) := by
    ext x
    simp [f]
  have hle1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {Real.log (2 : ℝ)}) ≤ 1 := by
    rw [← hrange]
    simpa using PiTower.trdeg_adjoin_range_real_le f
  let K := IntermediateField.adjoin ℚ ({Real.log (2 : ℝ)} : Set ℝ)
  have htr_log2 : Transcendental ℚ (Real.log (2 : ℝ)) := by
    simpa using PiTower.transcendental_log_nat (N := 2) le_rfl
  have hind1 : AlgebraicIndependent ℚ
      (fun _ : Fin 1 => (⟨Real.log (2 : ℝ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K)) := by
    rw [← AlgHom.algebraicIndependent_iff K.val Subtype.val_injective]
    exact algebraicIndependent_unique_type_iff.mpr htr_log2
  have hge1 : (1 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    simpa using hind1.cardinalMk_le_trdeg
  have heq1 : Algebra.trdeg ℚ K = 1 := le_antisymm hle1 hge1
  rw [htr_eq]
  refine ⟨heq1, hle1, ?_⟩
  rw [heq1]
  norm_num

end PiTower.Staging.W6B2CoupledPiPiEE
