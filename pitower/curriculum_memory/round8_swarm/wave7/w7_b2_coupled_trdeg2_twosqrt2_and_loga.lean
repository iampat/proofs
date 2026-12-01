import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.LogTranscendence
import PiTower.Verified.NesterenkoModular
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental

/-!
# Round 8 Wave 7 (`w7_b2_coupled_trdeg2_twosqrt2_and_loga`): Sharp Minimal-Tuple `3 × 2` Coupled `trdeg ≥ 2` Theorems for `2^(2^√2)`, `log a`, and `e^π`

Track B micro-worker W7-B2.

## Summary of Formalized Results (`PiTower.Staging.W7B2CoupledTwoSqrt2LogA`)

1. **Part 1 — `2^(2^√2)` Shrunk to Only Three Iterated Exponentials + Uniform `a^(a^(k√d))` Family (`Section 1`):**
   - For any integer `a ≥ 2` and non-square `d : ℕ` (`¬ IsSquare d`), let `α = a ^ √d`
     (`Transcendental ℚ α` by Gelfond–Schneider). On `x = ![α⁻¹, 1, α]` and
     `y = ![log a, α * log a]`, the `6` exponentials collapse onto
     `{a, a^(a^(-√d)), a^(a^√d), a^(a^(2√d))}` — two copies of `a ∈ ℚ` drop out and `a^(a^√d)`
     duplicates, leaving only **3** iterated exponentials.
   - Proves `coupled_quad_tower_three_exponentials`, `two_le_trdeg_coupled_quad_tower_three`,
     `exists_algIndep_over_alpha_coupled_quad_tower`, `exists_algIndep_over_log_coupled_quad_tower`,
     the `(a, d) = (2, 2)` specializations `two_le_trdeg_coupled_twosqrt2_three` and
     `exists_algIndep_coupled_twosqrt2_three`, and the shifted positive-exponent forms
     `two_le_trdeg_coupled_quad_tower_shifted_pos` and `two_le_trdeg_coupled_twosqrt2_shifted_pos`
     for `{2^√2, log 2, 2^(2^√2), 2^(4^√2), 2^(8^√2)}`.

2. **Part 2 — Unconditional 4-Number `log a` Family (`Section 3`):**
   - Via the shared polynomial-exponent `3 × 2` master engine (`Section 2`) specialized to
     `t = Real.log a` for any algebraic `a : ℝ` with `0 < a`, `a ≠ 1` (`Transcendental ℚ (log a)` by
     Lindemann / Hermite–Lindemann, and `exp(log a) = a` algebraic dropping out):
     - `two_le_trdeg_coupled_log_alg_four_numbers`:
       `2 ≤ Algebra.trdeg ℚ ℚ(log a, e, a^(log a), a^((log a)^2))` (only 4 numbers total),
       specialized to `a = 2` in `two_le_trdeg_coupled_log2_e_four_numbers`.
     - `two_le_trdeg_coupled_log_alg_no_e_four_numbers` (using `y = ![log a, (log a)^2]`):
       `2 ≤ Algebra.trdeg ℚ ℚ(log a, a^(log a), a^((log a)^2), a^((log a)^3))` (4 numbers, zero `e`),
       specialized to `a = 2` in `two_le_trdeg_coupled_log2_no_e_four_numbers`.

3. **Part 3 — Unconditional `e^π` Towers with Zero `log` (`Section 4`):**
   - Specializing the same `3 × 2` master engine to Gelfond's transcendental `t = e^π`:
     - `two_le_trdeg_coupled_exp_pi_with_e` / `two_le_trdeg_coupled_exp_pi_mul_with_e`:
       `2 ≤ Algebra.trdeg ℚ ℚ(e^π, e, e^(e^π), e^(e^(2π)), e^(e^(3π)))`.
     - `two_le_trdeg_coupled_exp_pi_pure_five` / `two_le_trdeg_coupled_exp_pi_mul_pure_five`:
       `2 ≤ Algebra.trdeg ℚ ℚ(e^π, e^(e^π), e^(e^(2π)), e^(e^(3π)), e^(e^(4π)))`
       (5 numbers, zero `e`, zero `π`, zero `log`).

4. **Part 4 — O3 Hypothesis-Necessity Controls (`Section 5`):**
   - `o3_base_one_fails_li_and_trdeg_collapse` (`a = 1`, `log 1 = 0`): `ℚ`-linear independence
     fails and the generated fields collapse to `trdeg = 0 ≤ 1` (or `trdeg = 1 ≤ 1` with `e`).
   - `o3_square_four_fails_li_and_trdeg_collapse` (`a = 2, d = 4`, `√4 = 2`, `2^√4 = 4 ∈ ℚ`):
     `ℚ`-linear independence fails and both the shifted and conjugate fields collapse to
     `trdeg = 1 ≤ 1`.
-/

namespace PiTower.Staging.W7B2CoupledTwoSqrt2LogA

open scoped Cardinal Polynomial
open IntermediateField
open PiTower.PiTowerTrdegTwo
open PiTower.CoupledPiTowerTrdegTwo

/-! ## Section 0: Shared Field, Transcendence & Linear-Independence Helpers -/

/-- Monotonicity of `Algebra.trdeg ℚ` under inclusion of `IntermediateField.adjoin ℚ` subfields. -/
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

/-- For any transcendental real `t`, `cplX t = ![1, t, t^2]` is `ℚ`-linearly independent. -/
theorem linearIndependent_cplX_of_transcendental {t : ℝ} (ht : Transcendental ℚ t) :
    LinearIndependent ℚ (cplX t) :=
  linearIndependent_pow_of_transcendental (transcendental_complex_of_real ht) 3

/-- For any transcendental real `t`, `Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {t}) = 1`. -/
theorem trdeg_adjoin_singleton_real_eq_one {t : ℝ} (ht : Transcendental ℚ t) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) = 1 := by
  let f : Fin 1 → ℝ := ![t]
  have hrange : Set.range f = ({t} : Set ℝ) := by
    ext x
    simp [f]
  have hle1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) ≤ 1 := by
    rw [← hrange]
    simpa using PiTower.trdeg_adjoin_range_real_le f
  let K := IntermediateField.adjoin ℚ ({t} : Set ℝ)
  have hind1 : AlgebraicIndependent ℚ
      (fun _ : Fin 1 => (⟨t, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K)) := by
    rw [← AlgHom.algebraicIndependent_iff K.val Subtype.val_injective]
    exact algebraicIndependent_unique_type_iff.mpr ht
  have hge1 : (1 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    simpa using hind1.cardinalMk_le_trdeg
  exact le_antisymm hle1 hge1

/-- Helper extracting an `AlgebraicIndependent ℚ ![t, u]` pair over a transcendental `t : ℝ`
from a `¬ (IsAlgebraic ℚ⟮(t : ℂ)⟯ ...)` refutation over a `Set ℝ` written as a `Finset ℝ`. -/
private theorem exists_algIndep_pair_from_finset {t : ℝ} (ht : Transcendental ℚ t)
    (S : Finset ℝ) (hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(t : ℂ)⟯ ((u : ℝ) : ℂ)) :
    ∃ x ∈ (S : Set ℝ), AlgebraicIndependent ℚ ![t, x] := by
  obtain ⟨x, hx, hind⟩ := exists_algebraicIndependent_of_not_forall
    (transcendental_complex_of_real ht) hnot
  exact ⟨x, hx, hind⟩

/-! ## Section 1: Part 1 — `2^(2^√2)` Shrunk to Only Three Iterated Exponentials & Uniform `a^(a^(k√d))` Family -/

/-- The Gelfond–Schneider base `α = a ^ √d` for `a, d : ℕ`. -/
noncomputable def quadAlpha (a d : ℕ) : ℝ :=
  (a : ℝ) ^ Real.sqrt (d : ℝ)

/-- The `3`-element row tuple `x = ![α⁻¹, 1, α]` in `ℂ` with `α = a ^ √d`. -/
noncomputable def quadRowX (a d : ℕ) : Fin 3 → ℂ :=
  ![((quadAlpha a d)⁻¹ : ℂ), 1, (quadAlpha a d : ℂ)]

/-- The `2`-element column tuple `y = ![log a, α * log a]` in `ℂ` with `α = a ^ √d`. -/
noncomputable def quadColY (a d : ℕ) : Fin 2 → ℂ :=
  ![(Real.log (a : ℝ) : ℂ), (quadAlpha a d : ℂ) * (Real.log (a : ℝ) : ℂ)]

/-- Positivity of `quadAlpha a d` for `0 < a`. -/
theorem quadAlpha_pos {a : ℕ} (ha : 0 < a) (d : ℕ) : 0 < quadAlpha a d :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr ha) _

/-- `quadAlpha a d ^ n = (a ^ n : ℕ) ^ √d` for any `n : ℕ` (`0 < a`). -/
theorem quadAlpha_pow_nat_eq {a : ℕ} (_ha : 0 < a) (d n : ℕ) :
    (quadAlpha a d) ^ n = ((a ^ n : ℕ) : ℝ) ^ Real.sqrt (d : ℝ) := by
  unfold quadAlpha
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  rw [← Real.rpow_natCast ((a : ℝ) ^ Real.sqrt (d : ℝ)) n, ← Real.rpow_mul ha_nn,
    mul_comm (Real.sqrt (d : ℝ)) (n : ℝ), Real.rpow_mul ha_nn, Real.rpow_natCast]
  push_cast
  rfl

/-- `(a ^ √d) ^ 2 = a ^ (2 * √d)` for `0 < a`. -/
theorem quadAlpha_sq_eq {a : ℕ} (_ha : 0 < a) (d : ℕ) :
    (quadAlpha a d) ^ 2 = (a : ℝ) ^ (2 * Real.sqrt (d : ℝ)) := by
  unfold quadAlpha
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  rw [← Real.rpow_natCast ((a : ℝ) ^ Real.sqrt (d : ℝ)) 2, ← Real.rpow_mul ha_nn]
  congr 1
  push_cast
  ring

/-- `quadAlpha a d = a ^ √d` is unconditionally transcendental over `ℚ` for every integer `a ≥ 2`
and every `d : ℕ` with `Irrational (Real.sqrt (d : ℝ))`, by Gelfond–Schneider. -/
theorem transcendental_quadAlpha_of_irrational {a d : ℕ} (ha : 2 ≤ a)
    (hd : Irrational (Real.sqrt (d : ℝ))) :
    Transcendental ℚ (quadAlpha a d) := by
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two ha)
  have ha_pos : (0 : ℝ) < (a : ℝ) := zero_lt_one.trans ha_gt1
  have ha_alg : IsAlgebraic ℚ (a : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (a : ℚ))
  have hsqrt_alg : IsAlgebraic ℚ (Real.sqrt (d : ℝ)) := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (d : ℚ))
  exact PiTower.gelfond_schneider_real (a : ℝ) (Real.sqrt (d : ℝ))
    ha_pos ha_gt1.ne' ha_alg hsqrt_alg hd

/-- Equivalent non-square formulation: for `a ≥ 2` and `¬ IsSquare d`, `a ^ √d` is
transcendental over `ℚ`. -/
theorem transcendental_quadAlpha {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    Transcendental ℚ (quadAlpha a d) :=
  transcendental_quadAlpha_of_irrational ha (irrational_sqrt_natCast_iff.mpr hd)

/-- `x = ![α⁻¹, 1, α]` is `ℚ`-linearly independent for `a ≥ 2` and `¬ IsSquare d`. -/
theorem linearIndependent_quadRowX {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    LinearIndependent ℚ (quadRowX a d) := by
  have hα_tr := transcendental_quadAlpha ha hd
  have hα_C_tr : Transcendental ℚ (quadAlpha a d : ℂ) := transcendental_complex_of_real hα_tr
  have hα_ne : (quadAlpha a d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (quadAlpha_pos (by omega) d).ne'
  have hinv_ne : ((quadAlpha a d)⁻¹ : ℂ) ≠ 0 := by
    simpa using inv_ne_zero hα_ne
  have hpow := linearIndependent_pow_of_transcendental hα_C_tr 3
  have hscaled := hpow.map' (LinearMap.mulLeft ℚ ((quadAlpha a d : ℂ)⁻¹))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hinv_ne))
  convert hscaled using 1
  funext i
  fin_cases i
  · simp [quadRowX]
  · simp [quadRowX, inv_mul_cancel₀ hα_ne]
  · simp [quadRowX]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]

/-- `y = ![log a, α * log a]` is `ℚ`-linearly independent for `a ≥ 2` and `¬ IsSquare d`. -/
theorem linearIndependent_quadColY {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    LinearIndependent ℚ (quadColY a d) := by
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two ha)
  have hlog_ne : Real.log (a : ℝ) ≠ 0 := (Real.log_pos ha_gt1).ne'
  have hcplY : quadColY a d = cplY (a : ℝ) (quadAlpha a d) := by
    funext j
    fin_cases j <;> simp [quadColY, cplY]
  rw [hcplY]
  exact linearIndependent_cplY hlog_ne
    (linearIndependent_cplX_of_transcendental (transcendental_quadAlpha ha hd))

/-- Explicit evaluation of all `3 × 2 = 6` grid exponentials `exp (quadRowX a d i * quadColY a d j)`
for `0 < a`. -/
theorem exp_quadRowX_mul_quadColY {a : ℕ} (ha : 0 < a) (d : ℕ) :
    Complex.exp (quadRowX a d 0 * quadColY a d 0) =
      (((a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))) : ℝ) : ℂ) ∧
    Complex.exp (quadRowX a d 0 * quadColY a d 1) = (a : ℂ) ∧
    Complex.exp (quadRowX a d 1 * quadColY a d 0) = (a : ℂ) ∧
    Complex.exp (quadRowX a d 1 * quadColY a d 1) =
      (((a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)) : ℝ) : ℂ) ∧
    Complex.exp (quadRowX a d 2 * quadColY a d 0) =
      (((a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)) : ℝ) : ℂ) ∧
    Complex.exp (quadRowX a d 2 * quadColY a d 1) =
      (((a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))) : ℝ) : ℂ) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hα_pos : 0 < quadAlpha a d := quadAlpha_pos ha d
  have hα_ne : (quadAlpha a d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hexp_log : Complex.exp (Real.log (a : ℝ) : ℂ) = (a : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log haR, Complex.ofReal_natCast]
  have hexp_rpow : ∀ r : ℝ, Complex.exp ((r : ℂ) * (Real.log (a : ℝ) : ℂ)) =
      (((a : ℝ) ^ r : ℝ) : ℂ) := by
    intro r
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos haR, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [quadRowX, quadColY]
    have harg : ((quadAlpha a d : ℂ)⁻¹) * (Real.log (a : ℝ) : ℂ) =
        (((a : ℝ) ^ (-Real.sqrt (d : ℝ)) : ℝ) : ℂ) * (Real.log (a : ℝ) : ℂ) := by
      congr 1
      rw [Real.rpow_neg haR.le]
      push_cast
      rfl
    rw [harg, hexp_rpow]
  · dsimp [quadRowX, quadColY]
    have harg : ((quadAlpha a d : ℂ)⁻¹) * ((quadAlpha a d : ℂ) * (Real.log (a : ℝ) : ℂ)) =
        (Real.log (a : ℝ) : ℂ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
    rw [harg, hexp_log]
  · dsimp [quadRowX, quadColY]
    rw [one_mul, hexp_log]
  · dsimp [quadRowX, quadColY]
    rw [one_mul, hexp_rpow]
    rfl
  · dsimp [quadRowX, quadColY]
    rw [hexp_rpow]
    rfl
  · dsimp [quadRowX, quadColY]
    have harg : (quadAlpha a d : ℂ) * ((quadAlpha a d : ℂ) * (Real.log (a : ℝ) : ℂ)) =
        (((a : ℝ) ^ (2 * Real.sqrt (d : ℝ)) : ℝ) : ℂ) * (Real.log (a : ℝ) : ℂ) := by
      rw [← mul_assoc, ← sq, ← Complex.ofReal_pow, quadAlpha_sq_eq ha d]
    rw [harg, hexp_rpow]

/-- **Six-to-Three Exponential Collapse (`coupled_quad_tower_three_exponentials`):**
For `x = ![α⁻¹, 1, α]` and `y = ![log a, α * log a]` (`α = a ^ √d`), the `6` exponentials
`exp (x i * y j)` collapse onto `{a, a^(a^(-√d)), a^(a^√d), a^(a^(2√d))}` — two copies of
`a ∈ ℚ` drop out and `a^(a^√d)` duplicates, leaving only **3** iterated exponentials. -/
theorem coupled_quad_tower_three_exponentials {a : ℕ} (ha : 0 < a) (d : ℕ) :
    Set.range (fun q : Fin 3 × Fin 2 => Complex.exp (quadRowX a d q.1 * quadColY a d q.2)) =
      {(a : ℂ),
       (((a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))) : ℝ) : ℂ),
       (((a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)) : ℝ) : ℂ),
       (((a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))) : ℝ) : ℂ)} := by
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := exp_quadRowX_mul_quadColY ha d
  ext z
  simp only [Set.mem_range, Prod.exists, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact Or.inr (Or.inl (by simpa using h00))
    · exact Or.inl (by simpa using h01)
    · exact Or.inl (by simpa using h10)
    · exact Or.inr (Or.inr (Or.inl (by simpa using h11)))
    · exact Or.inr (Or.inr (Or.inl (by simpa using h20)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using h21)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, h01⟩
    · exact ⟨0, 0, h00⟩
    · exact ⟨1, 1, h11⟩
    · exact ⟨2, 1, h21⟩

/-- **Coupled Quadratic Tower Engine over Arbitrary `ℚ(θ)`:**
For any integer `a ≥ 2`, non-square `d : ℕ`, and complex `θ`, the five numbers
`a^√d, log a, a^(a^(-√d)), a^(a^√d), a^(a^(2√d))` are not all algebraic over `ℚ⟮θ⟯`. -/
theorem coupled_quad_tower_three_not_all_algebraic_over {a d : ℕ} (ha : 2 ≤ a)
    (hd : ¬ IsSquare d) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (quadAlpha a d : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.log (a : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))) : ℝ) : ℂ)) := by
  rintro ⟨hα, hlog, hm1, h1, h2⟩
  have ha_pos : 0 < a := by omega
  have ha_alg : IsAlgebraic ℚ⟮θ⟯ (a : ℂ) := isAlgebraic_natCast (R := ℚ⟮θ⟯) (A := ℂ) a
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := exp_quadRowX_mul_quadColY ha_pos d
  refine ga2_gm2_trdeg_two_three_two
    (linearIndependent_quadRowX ha hd) (linearIndependent_quadColY ha hd) θ
    ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · fin_cases i
    · exact hα.inv
    · exact isAlgebraic_one
    · exact hα
  · fin_cases j
    · exact hlog
    · exact hα.mul hlog
  · fin_cases i <;> fin_cases j
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (quadRowX a d 0 * quadColY a d 0))
      rw [h00]; exact hm1
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (quadRowX a d 0 * quadColY a d 1))
      rw [h01]; exact ha_alg
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (quadRowX a d 1 * quadColY a d 0))
      rw [h10]; exact ha_alg
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (quadRowX a d 1 * quadColY a d 1))
      rw [h11]; exact h1
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (quadRowX a d 2 * quadColY a d 0))
      rw [h20]; exact h1
    · change IsAlgebraic ℚ⟮θ⟯ (Complex.exp (quadRowX a d 2 * quadColY a d 1))
      rw [h21]; exact h2

/-- **Algebraic-Independence Pair over `α = a^√d` (`exists_algIndep_over_alpha_coupled_quad_tower`):**
For any integer `a ≥ 2` and non-square `d : ℕ`, at least one of
`{log a, a^(a^(-√d)), a^(a^√d), a^(a^(2√d))}` is algebraically independent of `a^√d` over `ℚ`. -/
theorem exists_algIndep_over_alpha_coupled_quad_tower {a d : ℕ} (ha : 2 ≤ a)
    (hd : ¬ IsSquare d) :
    ∃ x ∈ ({Real.log (a : ℝ),
            (a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))),
            (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
            (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ)))} : Set ℝ),
      AlgebraicIndependent ℚ ![(a : ℝ) ^ Real.sqrt (d : ℝ), x] := by
  let S : Finset ℝ :=
    {Real.log (a : ℝ),
     (a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))),
     (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
     (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ)))}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(quadAlpha a d : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_quad_tower_three_not_all_algebraic_over ha hd (quadAlpha a d : ℂ)
      ⟨isAlgebraic_gen _,
       hall _ (by simp [S]),
       hall _ (by simp [S]),
       hall _ (by simp [S]),
       hall _ (by simp [S])⟩
  obtain ⟨x, hx, hind⟩ :=
    exists_algIndep_pair_from_finset (transcendental_quadAlpha ha hd) S hnot
  exact ⟨x, by simpa [S] using hx, hind⟩

/-- Dual algebraic-independence companion over `log a`: at least one of
`{a^√d, a^(a^(-√d)), a^(a^√d), a^(a^(2√d))}` is algebraically independent of `log a` over `ℚ`. -/
theorem exists_algIndep_over_log_coupled_quad_tower {a d : ℕ} (ha : 2 ≤ a)
    (hd : ¬ IsSquare d) :
    ∃ x ∈ ({(a : ℝ) ^ Real.sqrt (d : ℝ),
            (a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))),
            (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
            (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ)))} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.log (a : ℝ), x] := by
  let S : Finset ℝ :=
    {(a : ℝ) ^ Real.sqrt (d : ℝ),
     (a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))),
     (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
     (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ)))}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(Real.log (a : ℝ) : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_quad_tower_three_not_all_algebraic_over ha hd (Real.log (a : ℝ) : ℂ)
      ⟨hall _ (by simp [S, quadAlpha]),
       isAlgebraic_gen _,
       hall _ (by simp [S]),
       hall _ (by simp [S]),
       hall _ (by simp [S])⟩
  obtain ⟨x, hx, hind⟩ :=
    exists_algIndep_pair_from_finset (PiTower.transcendental_log_nat ha) S hnot
  exact ⟨x, by simpa [S] using hx, hind⟩

/-- **Uniform Three-Exponential Quadratic Tower `trdeg ≥ 2` (`two_le_trdeg_coupled_quad_tower_three`):**
For any integer `a ≥ 2` and non-square `d : ℕ`:
`2 ≤ Algebra.trdeg ℚ ℚ(a^√d, log a, a^(a^(-√d)), a^(a^√d), a^(a^(2√d)))`. -/
theorem two_le_trdeg_coupled_quad_tower_three {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(a : ℝ) ^ Real.sqrt (d : ℝ),
       Real.log (a : ℝ),
       (a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))),
       (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ)))}) := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_over_alpha_coupled_quad_tower ha hd
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hx) hind

/-- `2 : ℕ` is not a square. -/
theorem not_isSquare_two : ¬ IsSquare (2 : ℕ) :=
  irrational_sqrt_natCast_iff.mp (by simpa using Nat.prime_two.irrational_sqrt)

/-- **Specialization `a = 2, d = 2` (`two_le_trdeg_coupled_twosqrt2_three`):**
`2 ≤ Algebra.trdeg ℚ ℚ(2^√2, log 2, 2^(2^(-√2)), 2^(2^√2), 2^(2^(2√2)))`. -/
theorem two_le_trdeg_coupled_twosqrt2_three :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 2,
       Real.log 2,
       (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 2))}) := by
  simpa using two_le_trdeg_coupled_quad_tower_three (a := 2) (d := 2) le_rfl not_isSquare_two

/-- Algebraic-independence companion at `a = 2, d = 2`: at least one of
`{log 2, 2^(2^(-√2)), 2^(2^√2), 2^(2^(2√2))}` is algebraically independent of `2^√2` over `ℚ`. -/
theorem exists_algIndep_coupled_twosqrt2_three :
    ∃ x ∈ ({Real.log 2,
            (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)),
            (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
            (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 2))} : Set ℝ),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, x] := by
  simpa using exists_algIndep_over_alpha_coupled_quad_tower (a := 2) (d := 2) le_rfl not_isSquare_two

/-- **Shifted Positive-Exponent Engine over `ℚ(θ)`:**
Applying `coupled_real_tower` to `c = a ^ √d`, the five positive-exponent numbers
`a^√d, log a, a^(a^√d), a^((a^2)^√d), a^((a^3)^√d)` are not all algebraic over any `ℚ⟮θ⟯`. -/
theorem coupled_quad_tower_shifted_pos_not_all_algebraic_over {a d : ℕ} (ha : 2 ≤ a)
    (hd : ¬ IsSquare d) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ Real.sqrt (d : ℝ) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.log (a : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ (((a ^ 2 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ)) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ (((a ^ 3 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ)) : ℝ) : ℂ)) := by
  rintro ⟨hα, hlog, h1, h2, h3⟩
  have ha_pos_N : 0 < a := by omega
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two ha)
  have ha_pos : (0 : ℝ) < (a : ℝ) := zero_lt_one.trans ha_gt1
  have hlog_ne : Real.log (a : ℝ) ≠ 0 := (Real.log_pos ha_gt1).ne'
  have hc_li : LinearIndependent ℚ (cplX (quadAlpha a d)) :=
    linearIndependent_cplX_of_transcendental (transcendental_quadAlpha ha hd)
  have ha_alg : IsAlgebraic ℚ⟮θ⟯ ((a : ℝ) : ℂ) := by
    rw [Complex.ofReal_natCast]
    exact isAlgebraic_natCast (R := ℚ⟮θ⟯) (A := ℂ) a
  refine coupled_real_tower ha_pos hlog_ne hc_li θ ⟨hα, hlog, ha_alg, h1, ?_, ?_⟩
  · have h2eq : (quadAlpha a d) ^ 2 = ((a ^ 2 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ) :=
      quadAlpha_pow_nat_eq ha_pos_N d 2
    change IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ ((quadAlpha a d) ^ 2) : ℝ) : ℂ)
    rw [h2eq]
    exact h2
  · have h3eq : (quadAlpha a d) ^ 3 = ((a ^ 3 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ) :=
      quadAlpha_pow_nat_eq ha_pos_N d 3
    change IsAlgebraic ℚ⟮θ⟯ (((a : ℝ) ^ ((quadAlpha a d) ^ 3) : ℝ) : ℂ)
    rw [h3eq]
    exact h3

/-- Algebraic-independence companion for the shifted positive-exponent quadratic tower. -/
theorem exists_algIndep_coupled_quad_tower_shifted_pos {a d : ℕ} (ha : 2 ≤ a)
    (hd : ¬ IsSquare d) :
    ∃ x ∈ ({Real.log (a : ℝ),
            (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
            (a : ℝ) ^ (((a ^ 2 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ)),
            (a : ℝ) ^ (((a ^ 3 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ))} : Set ℝ),
      AlgebraicIndependent ℚ ![(a : ℝ) ^ Real.sqrt (d : ℝ), x] := by
  let S : Finset ℝ :=
    {Real.log (a : ℝ),
     (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
     (a : ℝ) ^ (((a ^ 2 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ)),
     (a : ℝ) ^ (((a ^ 3 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ))}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(quadAlpha a d : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_quad_tower_shifted_pos_not_all_algebraic_over ha hd (quadAlpha a d : ℂ)
      ⟨isAlgebraic_gen _,
       hall _ (by simp [S]),
       hall _ (by simp [S]),
       hall _ (by simp [S]),
       hall _ (by simp [S])⟩
  obtain ⟨x, hx, hind⟩ :=
    exists_algIndep_pair_from_finset (transcendental_quadAlpha ha hd) S hnot
  exact ⟨x, by simpa [S] using hx, hind⟩

/-- Uniform shifted positive-exponent `trdeg ≥ 2` theorem. -/
theorem two_le_trdeg_coupled_quad_tower_shifted_pos {a d : ℕ} (ha : 2 ≤ a)
    (hd : ¬ IsSquare d) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(a : ℝ) ^ Real.sqrt (d : ℝ),
       Real.log (a : ℝ),
       (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       (a : ℝ) ^ (((a ^ 2 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ)),
       (a : ℝ) ^ (((a ^ 3 : ℕ) : ℝ) ^ Real.sqrt (d : ℝ))}) := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_quad_tower_shifted_pos ha hd
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hx) hind

/-- **Shifted Positive-Exponent Specialization (`a = 2, d = 2`):**
`2 ≤ Algebra.trdeg ℚ ℚ(2^√2, log 2, 2^(2^√2), 2^(4^√2), 2^(8^√2))`. -/
theorem two_le_trdeg_coupled_twosqrt2_shifted_pos :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 2,
       Real.log 2,
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
       (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 2),
       (2 : ℝ) ^ ((8 : ℝ) ^ Real.sqrt 2)}) := by
  have h := two_le_trdeg_coupled_quad_tower_shifted_pos (a := 2) (d := 2) le_rfl not_isSquare_two
  rw [show ((2 ^ 2 : ℕ) : ℝ) = (4 : ℝ) by norm_num,
    show ((2 ^ 3 : ℕ) : ℝ) = (8 : ℝ) by norm_num,
    show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at h
  exact h

/-- Algebraic-independence companion for `{log 2, 2^(2^√2), 2^(4^√2), 2^(8^√2)}` over `2^√2`. -/
theorem exists_algIndep_coupled_twosqrt2_shifted_pos :
    ∃ x ∈ ({Real.log 2,
            (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
            (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 2),
            (2 : ℝ) ^ ((8 : ℝ) ^ Real.sqrt 2)} : Set ℝ),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, x] := by
  have h := exists_algIndep_coupled_quad_tower_shifted_pos (a := 2) (d := 2) le_rfl not_isSquare_two
  rw [show ((2 ^ 2 : ℕ) : ℝ) = (4 : ℝ) by norm_num,
    show ((2 ^ 3 : ℕ) : ℝ) = (8 : ℝ) by norm_num,
    show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at h
  exact h

/-! ## Section 2: Unified Polynomial-Exponent `3 × 2` Master Engine (`x = ![1, t, t^2]`) -/

/-- The `2`-element column tuple `y = ![1, t]` in `ℂ`. -/
noncomputable def polyExpWithOneY (t : ℝ) : Fin 2 → ℂ :=
  fun j => (t : ℂ) ^ (j : ℕ)

/-- The `2`-element shifted column tuple `y = ![t, t^2]` in `ℂ`. -/
noncomputable def polyExpShiftedY (t : ℝ) : Fin 2 → ℂ :=
  fun j => (t : ℂ) ^ ((j : ℕ) + 1)

/-- `polyExpWithOneY t = ![1, t]` is `ℚ`-linearly independent for every transcendental `t : ℝ`. -/
theorem linearIndependent_polyExpWithOneY {t : ℝ} (ht : Transcendental ℚ t) :
    LinearIndependent ℚ (polyExpWithOneY t) :=
  linearIndependent_pow_of_transcendental (transcendental_complex_of_real ht) 2

/-- `polyExpShiftedY t = ![t, t^2]` is `ℚ`-linearly independent for every transcendental `t : ℝ`. -/
theorem linearIndependent_polyExpShiftedY {t : ℝ} (ht : Transcendental ℚ t) :
    LinearIndependent ℚ (polyExpShiftedY t) := by
  have htC : Transcendental ℚ (t : ℂ) := transcendental_complex_of_real ht
  have ht_ne : (t : ℂ) ≠ 0 := fun h0 => htC (h0 ▸ isAlgebraic_zero)
  have hpow := linearIndependent_pow_of_transcendental htC 2
  have hscaled := hpow.map' (LinearMap.mulLeft ℚ (t : ℂ))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ ht_ne))
  convert hscaled using 1
  funext j
  simp [polyExpShiftedY, pow_succ, mul_comm]

/-- Grid exponential evaluation for `x = ![1, t, t^2]` and `y = ![1, t]`. -/
theorem exp_cplX_mul_polyExpWithOneY (t : ℝ) (i : Fin 3) (j : Fin 2) :
    Complex.exp (cplX t i * polyExpWithOneY t j) =
      ((Real.exp (t ^ ((i : ℕ) + (j : ℕ))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  simp only [cplX, polyExpWithOneY]
  push_cast
  rw [pow_add]

/-- Grid exponential evaluation for `x = ![1, t, t^2]` and `y = ![t, t^2]`. -/
theorem exp_cplX_mul_polyExpShiftedY (t : ℝ) (i : Fin 3) (j : Fin 2) :
    Complex.exp (cplX t i * polyExpShiftedY t j) =
      ((Real.exp (t ^ ((i : ℕ) + (j : ℕ) + 1)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  simp only [cplX, polyExpShiftedY]
  push_cast
  rw [pow_add, pow_add]
  ring

/-- **Master Engine A (`x = ![1, t, t^2]`, `y = ![1, t]`):**
For any transcendental `t : ℝ` and any `θ : ℂ`, the five numbers
`t, e, e^t, e^(t^2), e^(t^3)` are not all algebraic over `ℚ⟮θ⟯`. -/
theorem coupled_poly_exp_with_one_not_all_algebraic_over {t : ℝ} (ht : Transcendental ℚ t)
    (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (t : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.exp 1 : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.exp t : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.exp (t ^ 2) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.exp (t ^ 3) : ℂ)) := by
  rintro ⟨htA, he0, he1, he2, he3⟩
  have hpow : ∀ n : ℕ, n < 4 → IsAlgebraic ℚ⟮θ⟯ ((Real.exp (t ^ n) : ℝ) : ℂ) := by
    intro n hn
    interval_cases n
    · simpa using he0
    · simpa using he1
    · exact he2
    · exact he3
  refine ga2_gm2_trdeg_two_three_two
    (linearIndependent_cplX_of_transcendental ht)
    (linearIndependent_polyExpWithOneY ht) θ
    ⟨fun i => htA.pow (i : ℕ), fun j => htA.pow (j : ℕ), fun i j => ?_⟩
  rw [exp_cplX_mul_polyExpWithOneY]
  have hi := i.isLt
  have hj := j.isLt
  exact hpow _ (by omega)

/-- **Master Engine B (`x = ![1, t, t^2]`, `y = ![t, t^2]`):**
For any transcendental `t : ℝ` and any `θ : ℂ`, the five numbers
`t, e^t, e^(t^2), e^(t^3), e^(t^4)` (zero `e`) are not all algebraic over `ℚ⟮θ⟯`. -/
theorem coupled_poly_exp_shifted_not_all_algebraic_over {t : ℝ} (ht : Transcendental ℚ t)
    (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (t : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.exp t : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.exp (t ^ 2) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.exp (t ^ 3) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.exp (t ^ 4) : ℂ)) := by
  rintro ⟨htA, he1, he2, he3, he4⟩
  have hpow : ∀ n : ℕ, 1 ≤ n → n < 5 → IsAlgebraic ℚ⟮θ⟯ ((Real.exp (t ^ n) : ℝ) : ℂ) := by
    intro n hn1 hn5
    interval_cases n
    · simpa using he1
    · exact he2
    · exact he3
    · exact he4
  refine ga2_gm2_trdeg_two_three_two
    (linearIndependent_cplX_of_transcendental ht)
    (linearIndependent_polyExpShiftedY ht) θ
    ⟨fun i => htA.pow (i : ℕ), fun j => htA.pow ((j : ℕ) + 1), fun i j => ?_⟩
  rw [exp_cplX_mul_polyExpShiftedY]
  have hi := i.isLt
  have hj := j.isLt
  exact hpow _ (by omega) (by omega)

/-! ## Section 3: Part 2 — Unconditional 4-Number `log a` Family (With and Without `e`) -/

/-- Helper rewriting `a ^ ((log a) ^ k) = Real.exp ((log a) ^ (k + 1))` for `0 < a`. -/
private theorem rpow_log_pow_eq_exp {a : ℝ} (ha_pos : 0 < a) (k : ℕ) :
    a ^ ((Real.log a) ^ k) = Real.exp ((Real.log a) ^ (k + 1)) := by
  rw [Real.rpow_def_of_pos ha_pos, pow_succ', mul_comm]

/-- **4-Number `log a` Engine over `ℚ(θ)` (with `e`, `a` dropped out):**
For any algebraic `a : ℝ` with `0 < a` and `a ≠ 1`, the four numbers
`log a, e, a^(log a), a^((log a)^2)` are not all algebraic over any `ℚ⟮θ⟯`. -/
theorem coupled_log_alg_four_not_all_algebraic_over {a : ℝ} (ha_pos : 0 < a) (ha_ne1 : a ≠ 1)
    (ha_alg : IsAlgebraic ℚ a) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (Real.log a : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.exp 1 : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((a ^ (Real.log a) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((a ^ ((Real.log a) ^ 2) : ℝ) : ℂ)) := by
  rintro ⟨hlog, he, h1, h2⟩
  have hlog_tr : Transcendental ℚ (Real.log a) :=
    PiTower.transcendental_log_of_isAlgebraic_pos_ne_one ha_pos ha_ne1 ha_alg
  have ha_C : IsAlgebraic ℚ⟮θ⟯ (Real.exp (Real.log a) : ℂ) := by
    rw [Real.exp_log ha_pos]
    exact isAlgebraic_over_of_rat (isAlgebraic_complex_of_real ha_alg)
  have h1' : IsAlgebraic ℚ⟮θ⟯ (Real.exp ((Real.log a) ^ 2) : ℂ) := by
    have hr : a ^ Real.log a = Real.exp ((Real.log a) ^ 2) := by
      simpa using rpow_log_pow_eq_exp ha_pos 1
    rw [← hr]
    exact h1
  have h2' : IsAlgebraic ℚ⟮θ⟯ (Real.exp ((Real.log a) ^ 3) : ℂ) := by
    rw [← rpow_log_pow_eq_exp ha_pos 2]
    exact h2
  exact coupled_poly_exp_with_one_not_all_algebraic_over hlog_tr θ
    ⟨hlog, he, ha_C, h1', h2'⟩

/-- Algebraic-independence pair for the 4-number `log a` family with `e`:
at least one of `{e, a^(log a), a^((log a)^2)}` is algebraically independent of `log a` over `ℚ`. -/
theorem exists_algIndep_coupled_log_alg_four_numbers {a : ℝ} (ha_pos : 0 < a) (ha_ne1 : a ≠ 1)
    (ha_alg : IsAlgebraic ℚ a) :
    ∃ x ∈ ({Real.exp 1, a ^ (Real.log a), a ^ ((Real.log a) ^ 2)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.log a, x] := by
  have hlog_tr : Transcendental ℚ (Real.log a) :=
    PiTower.transcendental_log_of_isAlgebraic_pos_ne_one ha_pos ha_ne1 ha_alg
  let S : Finset ℝ := {Real.exp 1, a ^ (Real.log a), a ^ ((Real.log a) ^ 2)}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(Real.log a : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_log_alg_four_not_all_algebraic_over ha_pos ha_ne1 ha_alg (Real.log a : ℂ)
      ⟨isAlgebraic_gen _, hall _ (by simp [S]), hall _ (by simp [S]), hall _ (by simp [S])⟩
  obtain ⟨x, hx, hind⟩ := exists_algIndep_pair_from_finset hlog_tr S hnot
  exact ⟨x, by simpa [S] using hx, hind⟩

/-- **Unconditional 4-Number `log a` `trdeg ≥ 2` (`two_le_trdeg_coupled_log_alg_four_numbers`):**
For any algebraic `a : ℝ` with `0 < a` and `a ≠ 1`:
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {Real.log a, Real.exp 1, a ^ (Real.log a), a ^ ((Real.log a) ^ 2)})`. -/
theorem two_le_trdeg_coupled_log_alg_four_numbers {a : ℝ} (ha_pos : 0 < a) (ha_ne1 : a ≠ 1)
    (ha_alg : IsAlgebraic ℚ a) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.log a, Real.exp 1, a ^ (Real.log a), a ^ ((Real.log a) ^ 2)}) := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_log_alg_four_numbers ha_pos ha_ne1 ha_alg
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hx) hind

/-- Specialization `a = 2` (`{e, 2^(log 2), 2^((log 2)^2)}`): at least one is algebraically
independent of `log 2` over `ℚ`. -/
theorem exists_algIndep_coupled_log2_e_four_numbers :
    ∃ x ∈ ({Real.exp 1, (2 : ℝ) ^ (Real.log 2), (2 : ℝ) ^ ((Real.log 2) ^ 2)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.log 2, x] :=
  exists_algIndep_coupled_log_alg_four_numbers (by norm_num) (by norm_num)
    (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-- **Specialization `a = 2` (`two_le_trdeg_coupled_log2_e_four_numbers`):**
`2 ≤ Algebra.trdeg ℚ ℚ(log 2, e, 2^(log 2), 2^((log 2)^2))`. -/
theorem two_le_trdeg_coupled_log2_e_four_numbers :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.log 2, Real.exp 1, (2 : ℝ) ^ (Real.log 2), (2 : ℝ) ^ ((Real.log 2) ^ 2)}) :=
  two_le_trdeg_coupled_log_alg_four_numbers (by norm_num) (by norm_num)
    (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-- **4-Number `log a` Engine without `e` (`y = ![log a, (log a)^2]`):**
For any algebraic `a : ℝ` with `0 < a` and `a ≠ 1`, the four numbers
`log a, a^(log a), a^((log a)^2), a^((log a)^3)` (zero `e`) are not all algebraic over any `ℚ⟮θ⟯`. -/
theorem coupled_log_alg_no_e_four_not_all_algebraic_over {a : ℝ} (ha_pos : 0 < a) (ha_ne1 : a ≠ 1)
    (ha_alg : IsAlgebraic ℚ a) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (Real.log a : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((a ^ (Real.log a) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((a ^ ((Real.log a) ^ 2) : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ ((a ^ ((Real.log a) ^ 3) : ℝ) : ℂ)) := by
  rintro ⟨hlog, h1, h2, h3⟩
  have hlog_tr : Transcendental ℚ (Real.log a) :=
    PiTower.transcendental_log_of_isAlgebraic_pos_ne_one ha_pos ha_ne1 ha_alg
  have ha_C : IsAlgebraic ℚ⟮θ⟯ (Real.exp (Real.log a) : ℂ) := by
    rw [Real.exp_log ha_pos]
    exact isAlgebraic_over_of_rat (isAlgebraic_complex_of_real ha_alg)
  have h1' : IsAlgebraic ℚ⟮θ⟯ (Real.exp ((Real.log a) ^ 2) : ℂ) := by
    have hr : a ^ Real.log a = Real.exp ((Real.log a) ^ 2) := by
      simpa using rpow_log_pow_eq_exp ha_pos 1
    rw [← hr]
    exact h1
  have h2' : IsAlgebraic ℚ⟮θ⟯ (Real.exp ((Real.log a) ^ 3) : ℂ) := by
    rw [← rpow_log_pow_eq_exp ha_pos 2]
    exact h2
  have h3' : IsAlgebraic ℚ⟮θ⟯ (Real.exp ((Real.log a) ^ 4) : ℂ) := by
    rw [← rpow_log_pow_eq_exp ha_pos 3]
    exact h3
  exact coupled_poly_exp_shifted_not_all_algebraic_over hlog_tr θ
    ⟨hlog, ha_C, h1', h2', h3'⟩

/-- Algebraic-independence pair for the 4-number `log a` family without `e`:
at least one of `{a^(log a), a^((log a)^2), a^((log a)^3)}` is algebraically independent of
`log a` over `ℚ`. -/
theorem exists_algIndep_coupled_log_alg_no_e_four_numbers {a : ℝ} (ha_pos : 0 < a) (ha_ne1 : a ≠ 1)
    (ha_alg : IsAlgebraic ℚ a) :
    ∃ x ∈ ({a ^ (Real.log a), a ^ ((Real.log a) ^ 2), a ^ ((Real.log a) ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.log a, x] := by
  have hlog_tr : Transcendental ℚ (Real.log a) :=
    PiTower.transcendental_log_of_isAlgebraic_pos_ne_one ha_pos ha_ne1 ha_alg
  let S : Finset ℝ := {a ^ (Real.log a), a ^ ((Real.log a) ^ 2), a ^ ((Real.log a) ^ 3)}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(Real.log a : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_log_alg_no_e_four_not_all_algebraic_over ha_pos ha_ne1 ha_alg (Real.log a : ℂ)
      ⟨isAlgebraic_gen _, hall _ (by simp [S]), hall _ (by simp [S]), hall _ (by simp [S])⟩
  obtain ⟨x, hx, hind⟩ := exists_algIndep_pair_from_finset hlog_tr S hnot
  exact ⟨x, by simpa [S] using hx, hind⟩

/-- **Unconditional 4-Number `log a` `trdeg ≥ 2` without `e` (`two_le_trdeg_coupled_log_alg_no_e_four_numbers`):**
`2 ≤ Algebra.trdeg ℚ ℚ(log a, a^(log a), a^((log a)^2), a^((log a)^3))` (4 numbers total, zero `e`). -/
theorem two_le_trdeg_coupled_log_alg_no_e_four_numbers {a : ℝ} (ha_pos : 0 < a) (ha_ne1 : a ≠ 1)
    (ha_alg : IsAlgebraic ℚ a) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.log a, a ^ (Real.log a), a ^ ((Real.log a) ^ 2), a ^ ((Real.log a) ^ 3)}) := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_log_alg_no_e_four_numbers ha_pos ha_ne1 ha_alg
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hx) hind

/-- Specialization `a = 2` without `e`: at least one of `{2^(log 2), 2^((log 2)^2), 2^((log 2)^3)}`
is algebraically independent of `log 2` over `ℚ`. -/
theorem exists_algIndep_coupled_log2_no_e_four_numbers :
    ∃ x ∈ ({(2 : ℝ) ^ (Real.log 2), (2 : ℝ) ^ ((Real.log 2) ^ 2),
            (2 : ℝ) ^ ((Real.log 2) ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.log 2, x] :=
  exists_algIndep_coupled_log_alg_no_e_four_numbers (by norm_num) (by norm_num)
    (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-- **Specialization `a = 2` without `e` (`two_le_trdeg_coupled_log2_no_e_four_numbers`):**
`2 ≤ Algebra.trdeg ℚ ℚ(log 2, 2^(log 2), 2^((log 2)^2), 2^((log 2)^3))`. -/
theorem two_le_trdeg_coupled_log2_no_e_four_numbers :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.log 2, (2 : ℝ) ^ (Real.log 2), (2 : ℝ) ^ ((Real.log 2) ^ 2),
       (2 : ℝ) ^ ((Real.log 2) ^ 3)}) :=
  two_le_trdeg_coupled_log_alg_no_e_four_numbers (by norm_num) (by norm_num)
    (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-! ## Section 4: Part 3 — Unconditional `e^π` Towers (Zero `log`) -/

/-- Helper rewriting `(Real.exp Real.pi) ^ n = Real.exp (n * Real.pi)` for `n : ℕ`. -/
private theorem exp_pi_pow_nat (n : ℕ) :
    (Real.exp Real.pi) ^ n = Real.exp ((n : ℝ) * Real.pi) := by
  rw [← Real.exp_nat_mul]

/-- **Algebraic-Independence Pair for `e^π` with `e` (`y = ![1, e^π]`, zero `log`):**
At least one of `{e, e^(e^π), e^(e^(2π)), e^(e^(3π))}` is algebraically independent of `e^π` over `ℚ`. -/
theorem exists_algIndep_coupled_exp_pi_with_e :
    ∃ x ∈ ({Real.exp 1,
            Real.exp (Real.exp Real.pi),
            Real.exp ((Real.exp Real.pi) ^ 2),
            Real.exp ((Real.exp Real.pi) ^ 3)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.exp Real.pi, x] := by
  let S : Finset ℝ :=
    {Real.exp 1,
     Real.exp (Real.exp Real.pi),
     Real.exp ((Real.exp Real.pi) ^ 2),
     Real.exp ((Real.exp Real.pi) ^ 3)}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(Real.exp Real.pi : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_poly_exp_with_one_not_all_algebraic_over
      PiTower.transcendental_exp_pi (Real.exp Real.pi : ℂ)
      ⟨isAlgebraic_gen _,
       hall _ (by simp [S]),
       hall _ (by simp [S]),
       hall _ (by simp [S]),
       hall _ (by simp [S])⟩
  obtain ⟨x, hx, hind⟩ :=
    exists_algIndep_pair_from_finset PiTower.transcendental_exp_pi S hnot
  exact ⟨x, by simpa [S] using hx, hind⟩

/-- **Unconditional `e^π` Tower with `e` (`two_le_trdeg_coupled_exp_pi_with_e`):**
`2 ≤ Algebra.trdeg ℚ ℚ(e^π, e, e^(e^π), e^((e^π)^2), e^((e^π)^3))` (zero `π`, zero `log`). -/
theorem two_le_trdeg_coupled_exp_pi_with_e :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp Real.pi, Real.exp 1,
       Real.exp (Real.exp Real.pi),
       Real.exp ((Real.exp Real.pi) ^ 2),
       Real.exp ((Real.exp Real.pi) ^ 3)}) := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_exp_pi_with_e
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hx) hind

/-- `Real.exp (k * Real.pi)` spelling of `two_le_trdeg_coupled_exp_pi_with_e`:
`2 ≤ Algebra.trdeg ℚ ℚ(e^π, e, e^(e^π), e^(e^(2π)), e^(e^(3π)))`. -/
theorem two_le_trdeg_coupled_exp_pi_mul_with_e :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp Real.pi, Real.exp 1,
       Real.exp (Real.exp Real.pi),
       Real.exp (Real.exp (2 * Real.pi)),
       Real.exp (Real.exp (3 * Real.pi))}) := by
  have h := two_le_trdeg_coupled_exp_pi_with_e
  rw [exp_pi_pow_nat 2, exp_pi_pow_nat 3] at h
  simpa using h

/-- **Algebraic-Independence Pair for Pure 5-Number `e^π` Tower (`y = ![e^π, e^(2π)]`):**
At least one of `{e^(e^π), e^(e^(2π)), e^(e^(3π)), e^(e^(4π))}` is algebraically independent
of `e^π` over `ℚ` (zero `e`, zero `π`, zero `log`). -/
theorem exists_algIndep_coupled_exp_pi_pure_five :
    ∃ x ∈ ({Real.exp (Real.exp Real.pi),
            Real.exp ((Real.exp Real.pi) ^ 2),
            Real.exp ((Real.exp Real.pi) ^ 3),
            Real.exp ((Real.exp Real.pi) ^ 4)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.exp Real.pi, x] := by
  let S : Finset ℝ :=
    {Real.exp (Real.exp Real.pi),
     Real.exp ((Real.exp Real.pi) ^ 2),
     Real.exp ((Real.exp Real.pi) ^ 3),
     Real.exp ((Real.exp Real.pi) ^ 4)}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(Real.exp Real.pi : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_poly_exp_shifted_not_all_algebraic_over
      PiTower.transcendental_exp_pi (Real.exp Real.pi : ℂ)
      ⟨isAlgebraic_gen _,
       hall _ (by simp [S]),
       hall _ (by simp [S]),
       hall _ (by simp [S]),
       hall _ (by simp [S])⟩
  obtain ⟨x, hx, hind⟩ :=
    exists_algIndep_pair_from_finset PiTower.transcendental_exp_pi S hnot
  exact ⟨x, by simpa [S] using hx, hind⟩

/-- **Unconditional Pure 5-Number `e^π` Tower (`two_le_trdeg_coupled_exp_pi_pure_five`):**
`2 ≤ Algebra.trdeg ℚ ℚ(e^π, e^(e^π), e^((e^π)^2), e^((e^π)^3), e^((e^π)^4))`
(5 numbers total: ZERO `e`, ZERO `π`, ZERO `log`). -/
theorem two_le_trdeg_coupled_exp_pi_pure_five :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp Real.pi,
       Real.exp (Real.exp Real.pi),
       Real.exp ((Real.exp Real.pi) ^ 2),
       Real.exp ((Real.exp Real.pi) ^ 3),
       Real.exp ((Real.exp Real.pi) ^ 4)}) := by
  obtain ⟨x, hx, hind⟩ := exists_algIndep_coupled_exp_pi_pure_five
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hx) hind

/-- `Real.exp (k * Real.pi)` spelling of `two_le_trdeg_coupled_exp_pi_pure_five`:
`2 ≤ Algebra.trdeg ℚ ℚ(e^π, e^(e^π), e^(e^(2π)), e^(e^(3π)), e^(e^(4π)))`
(5 numbers total: ZERO `e`, ZERO `π`, ZERO `log`). -/
theorem two_le_trdeg_coupled_exp_pi_mul_pure_five :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp Real.pi,
       Real.exp (Real.exp Real.pi),
       Real.exp (Real.exp (2 * Real.pi)),
       Real.exp (Real.exp (3 * Real.pi)),
       Real.exp (Real.exp (4 * Real.pi))}) := by
  have h := two_le_trdeg_coupled_exp_pi_pure_five
  rw [exp_pi_pow_nat 2, exp_pi_pow_nat 3, exp_pi_pow_nat 4] at h
  simpa using h

/-! ## Section 5: Part 4 — O3 Hypothesis-Necessity Controls (`a = 1` and `d = 4`) -/

/-- **O3 Control 1 (`a = 1`, `log 1 = 0`):**
At `a = 1`, `Real.log 1 = 0` is algebraic, `ℚ`-linear independence fails for `cplX (log 1)`,
`polyExpWithOneY (log 1)`, `polyExpShiftedY (log 1)`, and `quadColY 1 d`, and the generated
fields collapse to `trdeg = 0 ≤ 1` (without `e`) and `trdeg = 1 ≤ 1` (with `e`). -/
theorem o3_base_one_fails_li_and_trdeg_collapse (d : ℕ) :
    Real.log (1 : ℝ) = 0 ∧
    ¬ Transcendental ℚ (Real.log (1 : ℝ)) ∧
    ¬ LinearIndependent ℚ (cplX (Real.log (1 : ℝ))) ∧
    ¬ LinearIndependent ℚ (polyExpWithOneY (Real.log (1 : ℝ))) ∧
    ¬ LinearIndependent ℚ (polyExpShiftedY (Real.log (1 : ℝ))) ∧
    ¬ LinearIndependent ℚ (quadColY 1 d) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.log (1 : ℝ), (1 : ℝ) ^ (Real.log (1 : ℝ)), (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 2),
        (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 3)} : Set ℝ)) = 0 ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.log (1 : ℝ), Real.exp 1, (1 : ℝ) ^ (Real.log (1 : ℝ)),
        (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 2)} : Set ℝ)) = 1 ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.log (1 : ℝ), Real.exp 1, (1 : ℝ) ^ (Real.log (1 : ℝ)),
        (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 2)} : Set ℝ))) := by
  have hlog1 : Real.log (1 : ℝ) = 0 := Real.log_one
  have hnot_tr : ¬ Transcendental ℚ (Real.log (1 : ℝ)) := by
    rw [hlog1]
    exact fun h => h isAlgebraic_zero
  have hnot_cplX : ¬ LinearIndependent ℚ (cplX (Real.log (1 : ℝ))) := by
    intro hli
    have h1 := hli.ne_zero (1 : Fin 3)
    simp [cplX, hlog1] at h1
  have hnot_oneY : ¬ LinearIndependent ℚ (polyExpWithOneY (Real.log (1 : ℝ))) := by
    intro hli
    have h1 := hli.ne_zero (1 : Fin 2)
    simp [polyExpWithOneY, hlog1] at h1
  have hnot_shY : ¬ LinearIndependent ℚ (polyExpShiftedY (Real.log (1 : ℝ))) := by
    intro hli
    have h0 := hli.ne_zero (0 : Fin 2)
    simp [polyExpShiftedY, hlog1] at h0
  have hnot_colY : ¬ LinearIndependent ℚ (quadColY 1 d) := by
    intro hli
    have h0 := hli.ne_zero (0 : Fin 2)
    simp [quadColY, hlog1] at h0
  have hadj_no_e :
      IntermediateField.adjoin ℚ
        ({Real.log (1 : ℝ), (1 : ℝ) ^ (Real.log (1 : ℝ)), (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 2),
          (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 3)} : Set ℝ) =
      IntermediateField.adjoin ℚ (∅ : Set ℝ) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [hlog1, Real.one_rpow, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact zero_mem _
      · exact one_mem _
      · exact one_mem _
      · exact one_mem _
    · exact IntermediateField.adjoin_le_iff.mpr (fun _ hx => False.elim hx)
  have htr_no_e :
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        ({Real.log (1 : ℝ), (1 : ℝ) ^ (Real.log (1 : ℝ)), (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 2),
          (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 3)} : Set ℝ)) = 0 := by
    rw [hadj_no_e]
    have hrange0 : Set.range (Fin.elim0 : Fin 0 → ℝ) = (∅ : Set ℝ) := by
      ext x
      simp
    have hle0 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (∅ : Set ℝ)) ≤ 0 := by
      rw [← hrange0]
      simpa using PiTower.trdeg_adjoin_range_real_le (Fin.elim0 : Fin 0 → ℝ)
    exact le_antisymm hle0 zero_le
  have hadj_with_e :
      IntermediateField.adjoin ℚ
        ({Real.log (1 : ℝ), Real.exp 1, (1 : ℝ) ^ (Real.log (1 : ℝ)),
          (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 2)} : Set ℝ) =
      IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [hlog1, Real.one_rpow, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact zero_mem _
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · exact one_mem _
      · exact one_mem _
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have htr_with_e :
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        ({Real.log (1 : ℝ), Real.exp 1, (1 : ℝ) ^ (Real.log (1 : ℝ)),
          (1 : ℝ) ^ ((Real.log (1 : ℝ)) ^ 2)} : Set ℝ)) = 1 := by
    rw [hadj_with_e]
    exact trdeg_adjoin_singleton_real_eq_one PiTower.transcendental_exp_one
  refine ⟨hlog1, hnot_tr, hnot_cplX, hnot_oneY, hnot_shY, hnot_colY, htr_no_e, htr_with_e, ?_⟩
  rw [htr_with_e]
  norm_num

/-- **O3 Control 2 (`d = 4`, `√4 = 2`, `2^√4 = 4 ∈ ℚ`):**
At `a = 2, d = 4`, `IsSquare 4` holds, `quadAlpha 2 4 = 4 ∈ ℚ`, `ℚ`-linear independence fails
for `quadRowX 2 4` and `quadColY 2 4`, the shifted tuple collapses to `ℚ(log 2)` (`trdeg = 1`),
and the conjugate tuple `{2^√4, log 2, 2^(2^(-√4)), 2^(2^√4), 2^(2^(2√4))}` is algebraic over
`ℚ(log 2)` (since `2^(2^(-√4)) = 2^(1/4)` satisfies `X^4 - 2 = 0`), collapsing to `trdeg = 1 ≤ 1`. -/
theorem o3_square_four_fails_li_and_trdeg_collapse :
    IsSquare (4 : ℕ) ∧
    Real.sqrt 4 = 2 ∧
    quadAlpha 2 4 = 4 ∧
    ¬ Transcendental ℚ (quadAlpha 2 4) ∧
    ¬ LinearIndependent ℚ (quadRowX 2 4) ∧
    ¬ LinearIndependent ℚ (quadColY 2 4) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 4,
       Real.log 2,
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
       (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 4),
       (2 : ℝ) ^ ((8 : ℝ) ^ Real.sqrt 4)}) = 1 ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 4,
       Real.log 2,
       (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4))}) = 1 ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 4,
       Real.log 2,
       (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4))})) := by
  have hsq4 : IsSquare (4 : ℕ) := ⟨2, by norm_num⟩
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hα4 : quadAlpha 2 4 = 4 := by
    unfold quadAlpha
    norm_num [hsqrt4]
  have hnot_tr : ¬ Transcendental ℚ (quadAlpha 2 4) := by
    rw [hα4]
    intro htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (4 : ℚ)))
  have hnot_rowX : ¬ LinearIndependent ℚ (quadRowX 2 4) := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let c : Fin 3 → ℚ := ![4, -1, 0]
    have hsum : ∑ i : Fin 3, c i • quadRowX 2 4 i = 0 := by
      simp only [Fin.sum_univ_three, quadRowX, hα4, c, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Rat.smul_def]
      norm_num
    have hc1 : c 1 = 0 := hli c hsum 1
    simp [c] at hc1
  have hnot_colY : ¬ LinearIndependent ℚ (quadColY 2 4) := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let c : Fin 2 → ℚ := ![4, -1]
    have hsum : ∑ j : Fin 2, c j • quadColY 2 4 j = 0 := by
      simp only [Fin.sum_univ_two, quadColY, hα4, c, Matrix.cons_val_zero,
        Matrix.cons_val_one, Rat.smul_def]
      push_cast
      ring
    have hc1 : c 1 = 0 := hli c hsum 1
    simp [c] at hc1
  have hlog2_tr : Transcendental ℚ (Real.log 2) := by
    simpa using PiTower.transcendental_log_nat (N := 2) le_rfl
  let Klog := IntermediateField.adjoin ℚ ({Real.log 2} : Set ℝ)
  have htr_Klog : Algebra.trdeg ℚ Klog = 1 := trdeg_adjoin_singleton_real_eq_one hlog2_tr
  -- Shifted tuple collapses identically to `Klog = ℚ(log 2)`.
  have hadj_shifted :
      IntermediateField.adjoin ℚ
        {(2 : ℝ) ^ Real.sqrt 4,
         Real.log 2,
         (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
         (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 4),
         (2 : ℝ) ^ ((8 : ℝ) ^ Real.sqrt 4)} = Klog := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [hsqrt4, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [show (2 : ℝ) ^ (2 : ℝ) = ((4 : ℚ) : ℝ) by norm_num]
        exact Klog.algebraMap_mem (4 : ℚ)
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ)) = ((16 : ℚ) : ℝ) by norm_num]
        exact Klog.algebraMap_mem (16 : ℚ)
      · rw [show (4 : ℝ) ^ (2 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Klog.pow_mem (by rw [show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num]; exact Klog.algebraMap_mem 2) 16
      · rw [show (8 : ℝ) ^ (2 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Klog.pow_mem (by rw [show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num]; exact Klog.algebraMap_mem 2) 64
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have htr_shifted :
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        {(2 : ℝ) ^ Real.sqrt 4,
         Real.log 2,
         (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
         (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 4),
         (2 : ℝ) ^ ((8 : ℝ) ^ Real.sqrt 4)}) = 1 := by
    rw [hadj_shifted]
    exact htr_Klog
  -- Conjugate tuple: every generator is algebraic over `Klog = ℚ(log 2)` (including `2^(1/4)`).
  have halg_conj : ∀ x ∈ ({(2 : ℝ) ^ Real.sqrt 4,
      Real.log 2,
      (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
      (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4))} : Set ℝ),
      IsAlgebraic ↥Klog x := by
    intro x hx
    simp only [hsqrt4, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hq_mem : ∀ q : ℚ, IsAlgebraic ↥Klog (q : ℝ) := fun q =>
      isAlgebraic_algebraMap (R := ↥Klog) (A := ℝ) ⟨(q : ℝ), Klog.algebraMap_mem q⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [show (2 : ℝ) ^ (2 : ℝ) = ((4 : ℚ) : ℝ) by norm_num]
      exact hq_mem 4
    · exact isAlgebraic_algebraMap (R := ↥Klog) (A := ℝ)
        ⟨Real.log 2, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    · refine IsAlgebraic.of_pow (n := 4) (by decide : 0 < 4) ?_
      have hpow4 : ((2 : ℝ) ^ ((2 : ℝ) ^ (-(2 : ℝ)))) ^ (4 : ℕ) = ((2 : ℚ) : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) ^ (-(2 : ℝ)))) 4,
          ← Real.rpow_mul (by norm_num)]
        have hexp : (2 : ℝ) ^ (-(2 : ℝ)) * ((4 : ℕ) : ℝ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
        norm_num
      rw [hpow4]
      exact hq_mem 2
    · rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ)) = ((16 : ℚ) : ℝ) by norm_num]
      exact hq_mem 16
    · rw [show (2 : ℝ) ^ (2 * (2 : ℝ)) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (hq_mem 2).pow 16
  have htr_conj_le :
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        {(2 : ℝ) ^ Real.sqrt 4,
         Real.log 2,
         (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
         (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
         (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4))}) ≤ 1 := by
    have h1 := PiTower.BarrierSchanuelDefectAndEulerGs.trdeg_adjoin_le_of_forall_isAlgebraic
      Klog halg_conj
    exact h1.trans htr_Klog.le
  have htr_conj_ge :
      1 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        {(2 : ℝ) ^ Real.sqrt 4,
         Real.log 2,
         (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
         (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
         (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4))}) := by
    have hmono : Klog ≤ IntermediateField.adjoin ℚ
        {(2 : ℝ) ^ Real.sqrt 4,
         Real.log 2,
         (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
         (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
         (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4))} := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
    exact htr_Klog.symm.le.trans (trdeg_adjoin_mono hmono)
  have htr_conj :
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        {(2 : ℝ) ^ Real.sqrt 4,
         Real.log 2,
         (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
         (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
         (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4))}) = 1 :=
    le_antisymm htr_conj_le htr_conj_ge
  refine ⟨hsq4, hsqrt4, hα4, hnot_tr, hnot_rowX, hnot_colY, htr_shifted, htr_conj, ?_⟩
  rw [htr_conj]
  norm_num

end PiTower.Staging.W7B2CoupledTwoSqrt2LogA
