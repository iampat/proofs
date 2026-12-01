import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.GCD.Basic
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
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.LogTranscendence
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental

/-!
# Round 8 Wave 8 (`w8_b1_unified_waldschmidt_trdeg2_suite`): Unified Unconditional Waldschmidt `trdeg ≥ 2` Suite

Wave 8 Track B worker W8-B1.

## Summary of Formalized Results (`PiTower.Staging.W8B1UnifiedWaldschmidt`)

1. **Part 1 — Unconditional `trdeg ≥ 2` for ALL Transcendental Height-2 Super-Roots `s_N` (`s_N^{s_N} = N`):**
   - Self-contained height-2 super-root existence, uniqueness (`superRoot2`), rational coprimality
     reduction (`b^a ∣ a^a`), and Gelfond–Schneider transcendence (`transcendental_height2_superRoot`)
     for all `N ≥ 2` with `¬ ∃ k ≥ 2, k ^ k = N`.
   - **Coupled `3 × 2` (`CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two`, ONLY 4 real numbers):**
     - `two_le_trdeg_coupled_height2_superRoot`:
       `2 ≤ Algebra.trdeg ℚ ℚ(s, log N, N^s, N^(s^2))`, plus
       `exists_algIndep_coupled_height2_superRoot`, `two_le_trdeg_coupled_superRoot2`, and
       concrete specializations for `s_2`, `s_3`, `s_10`, and `s_36`.
   - **Zero-Log `4 × 3` (`PiTowerTrdegTwo.ga_gm_trdeg_two_four_three`, ONLY 5 real numbers, ZERO `log N`):**
     - `two_le_trdeg_height2_superRoot_no_log`:
       `2 ≤ Algebra.trdeg ℚ ℚ(s, N^s, N^(s^2), N^(s^3), N^(s^4))`, plus
       `exists_algIndep_height2_superRoot_no_log`, `two_le_trdeg_superRoot2_no_log`, and
       specializations to `s_2`.

2. **Part 2 — General `^4 r = N` (`∀ N ≥ 2`, `r ∈ ℚ_{>1}`, `r.den ≠ 1`) Coupled `3 × 2` & Zero-Log `4 × 3`:**
   - Unconditional Gelfond–Schneider transcendence of `θ = Real.log N / Real.log r` for all
     `N ≥ 2` and `r > 1` with `r.den ≠ 1` (`transcendental_log_nat_div_log_rat`).
   - **Coupled `3 × 2`:** `two_le_trdeg_coupled_log_ratio` and `two_le_trdeg_coupled_general_tet4_rat`:
     `2 ≤ Algebra.trdeg ℚ ℚ(log r, log N, N^(^3 r), N^((^3 r)^2))`.
   - **Zero-Log `4 × 3`:** `two_le_trdeg_log_ratio_no_log` and `two_le_trdeg_general_tet4_rat_no_log`:
     `2 ≤ Algebra.trdeg ℚ ℚ(^3 r, N^(^3 r), N^((^3 r)^2), N^((^3 r)^3), N^((^3 r)^4))`.

3. **Part 3 — Zero-Log `4 × 3` Uniform `a^(a^(k√d))` Family (5 Iterated Exponentials + Base `a^√d`, ZERO `log a`):**
   - With `x = ![α⁻¹, 1, α, α^2]` and `y = ![α⁻¹ log a, log a, α log a]` (`α = a^√d`), the
     sumset `{-2, -1, 0, 1, 2, 3}` drops `0 ↦ a ∈ ℚ` and yields
     `two_le_trdeg_quad_tower_no_log_five`:
     `2 ≤ Algebra.trdeg ℚ ℚ(a^√d, a^(a^(-2√d)), a^(a^(-√d)), a^(a^√d), a^(a^(2√d)), a^(a^(3√d)))`,
     plus `(a, d) = (2, 2)` specializations (`two_le_trdeg_twosqrt2_no_log_five`).

4. **Part 4 — O3 Hypothesis-Necessity Controls:**
   - `o3_height2_selfPow_four_collapse` (`N = 4, s = 2`, `2^2 = 4`): coupled field collapses to
     `trdeg = 1 ≤ 1` and zero-log field collapses to `trdeg = 0 ≤ 1`.
   - `o3_quad_tower_no_log_five_square_four_collapse` (`a = 2, d = 4`, `√4 = 2`): linear
     independence fails and the zero-log 6-number field collapses to `trdeg = 0 ≤ 1`.
-/

namespace PiTower.Staging.W8B1UnifiedWaldschmidt

open scoped Cardinal Polynomial
open IntermediateField
open PiTower.PiTowerTrdegTwo
open PiTower.CoupledPiTowerTrdegTwo
open PiTower.MoonshotSuperRootDichotomyAndBounds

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

/-- Lifting `Transcendental ℚ` from `ℝ` to `ℂ`. -/
theorem transcendental_complex_of_real {b : ℝ} (hb : Transcendental ℚ b) :
    Transcendental ℚ (b : ℂ) :=
  (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr hb

/-- Every rational `q : ℚ` is algebraic over every simple extension `ℚ⟮α⟯` (`α : ℂ`). -/
theorem isAlgebraic_ratCast_over_simple_adjoin (q : ℚ) (α : ℂ) :
    IsAlgebraic ℚ⟮α⟯ ((q : ℝ) : ℂ) := by
  have hq : ((q : ℝ) : ℂ) = algebraMap ℚ⟮α⟯ ℂ (algebraMap ℚ ℚ⟮α⟯ q) := by simp
  rw [hq]
  exact isAlgebraic_algebraMap _

/-- For any transcendental real `t`, `cplX t = ![1, t, t^2]` is `ℚ`-linearly independent. -/
theorem linearIndependent_cplX_of_transcendental {t : ℝ} (ht : Transcendental ℚ t) :
    LinearIndependent ℚ (cplX t) :=
  linearIndependent_pow_of_transcendental (transcendental_complex_of_real ht) 3

/-- The 4-element power grid `powGrid4 t i = t ^ i` (`i : Fin 4`) in `ℂ`. -/
noncomputable def powGrid4 (t : ℝ) : Fin 4 → ℂ := fun i => (t : ℂ) ^ (i : ℕ)

/-- For transcendental `t : ℝ`, `![1, t, t^2, t^3]` is `ℚ`-linearly independent in `ℂ`. -/
theorem linearIndependent_powGrid4 {t : ℝ} (ht : Transcendental ℚ t) :
    LinearIndependent ℚ (powGrid4 t) :=
  linearIndependent_pow_of_transcendental (transcendental_complex_of_real ht) 4

/-- Every `t ^ i` (`i : Fin 4`) lies in `ℚ⟮(t : ℂ)⟯`, hence is algebraic over `ℚ⟮(t : ℂ)⟯`. -/
theorem isAlgebraic_powGrid4 (t : ℝ) (i : Fin 4) :
    IsAlgebraic ℚ⟮(t : ℂ)⟯ (powGrid4 t i) :=
  (isAlgebraic_gen (t : ℂ)).pow (i : ℕ)

/-- For transcendental `t : ℝ` and `c ≠ 0`, `![c, t * c, t^2 * c]` is `ℚ`-linearly independent. -/
theorem linearIndependent_pow3_mul {t c : ℝ} (ht : Transcendental ℚ t) (hc : c ≠ 0) :
    LinearIndependent ℚ (fun j : Fin 3 => (t : ℂ) ^ (j : ℕ) * (c : ℂ)) := by
  have h3 := linearIndependent_cplX_of_transcendental ht
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hscaled := h3.map' (LinearMap.mulRight ℚ (c : ℂ))
    (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hcC))
  convert hscaled using 1
  funext j
  rfl

/-- For any transcendental real `t`, `Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {t}) = 1`. -/
theorem trdeg_adjoin_singleton_real_eq_one {t : ℝ} (ht : Transcendental ℚ t) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) = 1 := by
  let f : Fin 1 → ℝ := ![t]
  have hrange : Set.range f = ({t} : Set ℝ) := by
    ext x
    simp [f]
  have hle1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) ≤ 1 := by
    rw [← hrange]
    simpa using PiTower.RationalTowers.trdeg_adjoin_range_real_le f
  let K := IntermediateField.adjoin ℚ ({t} : Set ℝ)
  have hind1 : AlgebraicIndependent ℚ
      (fun _ : Fin 1 => (⟨t, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K)) := by
    rw [← AlgHom.algebraicIndependent_iff K.val Subtype.val_injective]
    exact algebraicIndependent_unique_type_iff.mpr ht
  have hge1 : (1 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    simpa using hind1.cardinalMk_le_trdeg
  exact le_antisymm hle1 hge1

/-- Extract an `AlgebraicIndependent ℚ ![t, u]` pair over a transcendental `t : ℝ`
from a `¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(t : ℂ)⟯ (u : ℂ)` refutation over a `Finset ℝ`. -/
private theorem exists_algIndep_pair_from_finset {t : ℝ} (ht : Transcendental ℚ t)
    (S : Finset ℝ) (hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(t : ℂ)⟯ ((u : ℝ) : ℂ)) :
    ∃ x ∈ (S : Set ℝ), AlgebraicIndependent ℚ ![t, x] := by
  obtain ⟨x, hx, hind⟩ := exists_algebraicIndependent_of_not_forall
    (transcendental_complex_of_real ht) hnot
  exact ⟨x, hx, hind⟩

/-! ## Section 1: Part 1 — Unconditional `trdeg ≥ 2` for ALL Transcendental Height-2 Super-Roots `s_N` -/

/-- Strict monotonicity of `x ↦ x ^ x` on `[1, ∞)`. -/
theorem rpow_self_strictMonoOn_Ici_one :
    StrictMonoOn (fun x : ℝ => x ^ x) (Set.Ici 1) := by
  have hmono := tetration_strictMonoOn_Ici_one 2 (by decide)
  intro x hx y hy hxy
  simpa only [PiTower.tetration_two] using hmono hx hy hxy

/-- Existence and uniqueness of a real height-2 super-root `x > 1` with `x ^ x = y` for `y > 1`. -/
theorem existsUnique_height2_superRoot {y : ℝ} (hy : 1 < y) :
    ∃! x : ℝ, 1 < x ∧ x ^ x = y := by
  simpa only [PiTower.tetration_two] using existsUnique_superRoot (h := 2) (by decide) hy

/-- The unique real height-2 super-root `superRoot2 N > 1` satisfying `x ^ x = N` for `N ≥ 2`
(and `1` for `N < 2`). -/
noncomputable def superRoot2 (N : ℕ) : ℝ :=
  if h : 2 ≤ N then
    Classical.choose
      (existsUnique_height2_superRoot (y := (N : ℝ)) (by exact_mod_cast (show 1 < N by omega))).exists
  else 1

/-- Specification of `superRoot2 N` for `N ≥ 2`: `1 < superRoot2 N` and
`(superRoot2 N) ^ (superRoot2 N) = N`. -/
theorem superRoot2_spec {N : ℕ} (hN : 2 ≤ N) :
    1 < superRoot2 N ∧ (superRoot2 N) ^ (superRoot2 N) = (N : ℝ) := by
  simp only [superRoot2, hN, ↓reduceDIte]
  exact Classical.choose_spec
    (existsUnique_height2_superRoot (y := (N : ℝ)) (by exact_mod_cast (show 1 < N by omega))).exists

/-- Uniqueness of `superRoot2 N` on `(1, ∞)` for `N ≥ 2`. -/
theorem superRoot2_unique {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 1 < x)
    (hxeq : x ^ x = (N : ℝ)) : x = superRoot2 N := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  exact rpow_self_strictMonoOn_Ici_one.injOn hx.le hs1.le (hxeq.trans hseq.symm)

/-- Any rational `r > 1` with `(r : ℝ) ^ (r : ℝ) = N` (`N ≥ 2`) must be an integer `k ≥ 2`
with `k ^ k = N`, via coprimality (`b ^ a ∣ a ^ a`). -/
theorem height2_rat_eq_nat_imp_nat {r : ℚ} (hr : 1 < r) {N : ℕ} (_hN : 2 ≤ N)
    (heq : (r : ℝ) ^ (r : ℝ) = (N : ℝ)) :
    ∃ k : ℕ, 2 ≤ k ∧ (r : ℝ) = (k : ℝ) ∧ k ^ k = N := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := r.pos
  have hcop_ab : Nat.Coprime a b := by
    have h1 : Nat.Coprime r.num.natAbs r.den := r.reduced
    have h2 : r.num.natAbs = a := by
      have := Int.natAbs_of_nonneg hnum_pos.le
      omega
    rwa [h2] at h1
  have hr_cast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    have : (r.num : ℝ) = (a : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
    rw [this]
  have h1 : ((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ)) = (N : ℝ) := by
    rw [← hr_cast, heq]
  have hpow_R : ((a : ℝ) / (b : ℝ)) ^ a = (N : ℝ) ^ b := by
    have h2 := congrArg (fun x : ℝ => x ^ b) h1
    rw [← Real.rpow_natCast (((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ))) b,
      ← Real.rpow_mul (by positivity)] at h2
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb_pos.ne'), Real.rpow_natCast] at h2
    exact h2
  have hcross_R : (a : ℝ) ^ a = (N : ℝ) ^ b * (b : ℝ) ^ a := by
    rw [div_pow] at hpow_R
    have hba_ne : (b : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr hb_pos.ne')
    exact (div_eq_iff hba_ne).mp hpow_R
  have hcross_N : a ^ a = N ^ b * b ^ a := by exact_mod_cast hcross_R
  have hdvd : b ^ a ∣ a ^ a := ⟨N ^ b, by rw [hcross_N, mul_comm]⟩
  have hcop_ba_aa : Nat.Coprime (b ^ a) (a ^ a) := (hcop_ab.symm).pow a a
  have hba_eq_one : b ^ a = 1 := by
    have hgcd1 := hcop_ba_aa.gcd_eq_one
    have hgcd2 := Nat.gcd_eq_left hdvd
    rw [hgcd2] at hgcd1
    exact hgcd1
  have hb_eq_one : b = 1 := by
    by_contra hb_ne
    have hb_ge2 : 2 ≤ b := by omega
    have hba_ge2 : 2 ≤ b ^ a := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_pos
        _ ≤ b ^ a := Nat.pow_le_pow_left hb_ge2 a
    omega
  have hr_eq_a : (r : ℝ) = (a : ℝ) := by
    rw [hr_cast, hb_eq_one]
    simp
  have ha_pow_N : a ^ a = N := by
    rw [hb_eq_one, pow_one, one_pow, mul_one] at hcross_N
    exact hcross_N
  have ha_ge2 : 2 ≤ a := by
    have h1a : (1 : ℝ) < (a : ℝ) := by
      rw [← hr_eq_a]
      exact_mod_cast hr
    have : 1 < a := by exact_mod_cast h1a
    omega
  exact ⟨a, ha_ge2, hr_eq_a, ha_pow_N⟩

/-- **Unconditional Transcendence of ALL Non-Integer Height-2 Super-Roots:**
For any `N ≥ 2` with `¬ ∃ k ≥ 2, k ^ k = N` and any `s > 1` with `s ^ s = N`, `Transcendental ℚ s`. -/
theorem transcendental_height2_superRoot {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) {s : ℝ} (hs : 1 < s) (heq : s ^ s = (N : ℝ)) :
    Transcendental ℚ s := by
  have hirr : Irrational s := by
    rintro ⟨r, rfl⟩
    have hr1 : (1 : ℚ) < r := by exact_mod_cast hs
    obtain ⟨k, hk2, _, hkk⟩ := height2_rat_eq_nat_imp_nat hr1 hN heq
    exact hno ⟨k, hk2, hkk⟩
  intro halg
  have hgs := PiTower.gelfond_schneider_real s s (lt_trans zero_lt_one hs) hs.ne' halg halg hirr
  rw [heq] at hgs
  exact hgs (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ)))

/-- Unconditional transcendence of `superRoot2 N` whenever `N ≥ 2` is not of the form `k ^ k`. -/
theorem transcendental_superRoot2 {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) : Transcendental ℚ (superRoot2 N) := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  exact transcendental_height2_superRoot hN hno hs1 hseq

/-- Auxiliary lemma: no `N ≤ 255` with `N ≠ 4` and `N ≠ 27` equals `k ^ k` (`k ≥ 2`). -/
lemma not_selfPow_of_le_255 {N : ℕ} (hN : N ≤ 255) (hne4 : N ≠ 4) (hne27 : N ≠ 27) :
    ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N := by
  rintro ⟨k, hk2, heq⟩
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · norm_num at heq; exact hne4 heq.symm
  · rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk4
    · norm_num at heq; exact hne27 heq.symm
    · have hk4_le : 4 ≤ k := by omega
      have hge : 256 ≤ k ^ k := by
        calc 256 = 4 ^ 4 := by norm_num
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk4_le
          _ ≤ k ^ k := Nat.pow_le_pow_left hk4_le k
      omega

/-- Helper: `s * Real.log s = Real.log (N : ℝ)` when `1 < s` and `s ^ s = (N : ℝ)`. -/
private theorem mul_log_eq_log_of_rpow_self {N : ℕ} {s : ℝ} (hs : 1 < s)
    (heq : s ^ s = (N : ℝ)) : s * Real.log s = Real.log (N : ℝ) := by
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  have hlog := congrArg Real.log heq
  rwa [Real.log_rpow hs_pos] at hlog

/-- Helper: for `1 < s` and `s ^ s = (N : ℝ)`, `s ^ (s ^ (k + 1)) = (N : ℝ) ^ (s ^ k)` (`k : ℕ`). -/
private theorem rpow_self_pow_succ_eq {N : ℕ} {s : ℝ} (hs : 1 < s) (heq : s ^ s = (N : ℝ))
    (k : ℕ) : s ^ (s ^ (k + 1)) = (N : ℝ) ^ (s ^ k) := by
  have hs_nn : 0 ≤ s := (lt_trans zero_lt_one hs).le
  calc s ^ (s ^ (k + 1))
      = s ^ (s * s ^ k) := by rw [pow_succ']
    _ = (s ^ s) ^ (s ^ k) := Real.rpow_mul hs_nn s (s ^ k)
    _ = (N : ℝ) ^ (s ^ k) := by rw [heq]

/-- **Coupled `3 × 2` Height-2 Super-Root Engine (`ga2_gm2_trdeg_two_three_two`):**
With `x = ![1, s, s^2]` and `y = ![log s, log N]` (`= ![log s, s * log s]`), the six grid
exponentials collapse to `{s, N, N^s, N^(s^2)}`, leaving ONLY TWO non-base exponentials `N^s, N^(s^2)`.
Hence for NO `θ : ℂ` are `{s, log N, N^s, N^(s^2)}` all algebraic over `ℚ⟮θ⟯`. -/
theorem coupled_height2_superRoot_not_all_algebraic_over {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) {s : ℝ} (hs : 1 < s) (heq : s ^ s = (N : ℝ))
    (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (s : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Real.log (N : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((N : ℝ) ^ s : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (((N : ℝ) ^ (s ^ 2) : ℝ) : ℂ)) := by
  rintro ⟨hsA, hlogNA, h1A, h2A⟩
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  have hs_tr : Transcendental ℚ s := transcendental_height2_superRoot hN hno hs heq
  have hx_li : LinearIndependent ℚ (cplX s) := linearIndependent_cplX_of_transcendental hs_tr
  have hlogs_ne : Real.log s ≠ 0 := (Real.log_pos hs).ne'
  have hy_li : LinearIndependent ℚ (cplY s s) := linearIndependent_cplY hlogs_ne hx_li
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hslogs : s * Real.log s = Real.log (N : ℝ) := mul_log_eq_log_of_rpow_self hs heq
  have hlogs_eq : (Real.log s : ℂ) = (Real.log (N : ℝ) : ℂ) * (s : ℂ)⁻¹ := by
    have hC : (s : ℂ) * (Real.log s : ℂ) = (Real.log (N : ℝ) : ℂ) := by
      exact_mod_cast hslogs
    rw [← hC, mul_comm, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  have hlogsA : IsAlgebraic ℚ⟮θ⟯ (Real.log s : ℂ) := by
    rw [hlogs_eq]
    exact hlogNA.mul hsA.inv
  have hN_alg : IsAlgebraic ℚ⟮θ⟯ ((N : ℝ) : ℂ) := by
    simpa using isAlgebraic_ratCast_over_simple_adjoin N θ
  refine ga2_gm2_trdeg_two_three_two hx_li hy_li θ
    ⟨fun i => hsA.pow (i : ℕ), fun j => (hsA.pow (j : ℕ)).mul hlogsA, fun i j => ?_⟩
  rw [exp_cplX_mul_cplY hs_pos]
  fin_cases i <;> fin_cases j
  · simpa using hsA
  · simpa [heq] using hN_alg
  · simpa [heq] using hN_alg
  · have hpow : s ^ (s ^ ((1 : ℕ) + (1 : ℕ))) = (N : ℝ) ^ s := by
      simpa using rpow_self_pow_succ_eq hs heq 1
    rw [hpow]
    exact h1A
  · have hpow : s ^ (s ^ ((2 : ℕ) + (0 : ℕ))) = (N : ℝ) ^ s := by
      simpa using rpow_self_pow_succ_eq hs heq 1
    rw [hpow]
    exact h1A
  · have hpow : s ^ (s ^ ((2 : ℕ) + (1 : ℕ))) = (N : ℝ) ^ (s ^ 2) := by
      simpa using rpow_self_pow_succ_eq hs heq 2
    rw [hpow]
    exact h2A

/-- **Coupled `3 × 2` Algebraic-Independence Pair for ALL Transcendental Height-2 Super-Roots:**
At least one of `{log N, N^s, N^(s^2)}` is algebraically independent of `s` over `ℚ`. -/
theorem exists_algIndep_coupled_height2_superRoot {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) {s : ℝ} (hs : 1 < s) (heq : s ^ s = (N : ℝ)) :
    ∃ u ∈ ({Real.log (N : ℝ), (N : ℝ) ^ s, (N : ℝ) ^ (s ^ 2)} : Set ℝ),
      AlgebraicIndependent ℚ ![s, u] := by
  have hs_tr : Transcendental ℚ s := transcendental_height2_superRoot hN hno hs heq
  let S : Finset ℝ := {Real.log (N : ℝ), (N : ℝ) ^ s, (N : ℝ) ^ (s ^ 2)}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(s : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_height2_superRoot_not_all_algebraic_over hN hno hs heq (s : ℂ)
      ⟨isAlgebraic_gen _, hall _ (by simp [S]), hall _ (by simp [S]), hall _ (by simp [S])⟩
  obtain ⟨u, hu, hind⟩ := exists_algIndep_pair_from_finset hs_tr S hnot
  exact ⟨u, by simpa [S] using hu, hind⟩

/-- **Coupled `3 × 2` `trdeg ≥ 2` for ALL Transcendental Height-2 Super-Roots (`ONLY 4 REAL NUMBERS`):**
`2 ≤ Algebra.trdeg ℚ ℚ(s, log N, N^s, N^(s^2))`. -/
theorem two_le_trdeg_coupled_height2_superRoot {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) {s : ℝ} (hs : 1 < s) (heq : s ^ s = (N : ℝ)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.log (N : ℝ), (N : ℝ) ^ s, (N : ℝ) ^ (s ^ 2)}) := by
  obtain ⟨u, hu, hind⟩ := exists_algIndep_coupled_height2_superRoot hN hno hs heq
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hu) hind

/-- `superRoot2 N` version of `exists_algIndep_coupled_height2_superRoot`. -/
theorem exists_algIndep_coupled_superRoot2 {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    ∃ u ∈ ({Real.log (N : ℝ), (N : ℝ) ^ (superRoot2 N),
            (N : ℝ) ^ ((superRoot2 N) ^ 2)} : Set ℝ),
      AlgebraicIndependent ℚ ![superRoot2 N, u] := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  exact exists_algIndep_coupled_height2_superRoot hN hno hs1 hseq

/-- `superRoot2 N` version of `two_le_trdeg_coupled_height2_superRoot`. -/
theorem two_le_trdeg_coupled_superRoot2 {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {superRoot2 N, Real.log (N : ℝ), (N : ℝ) ^ (superRoot2 N),
       (N : ℝ) ^ ((superRoot2 N) ^ 2)}) := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  exact two_le_trdeg_coupled_height2_superRoot hN hno hs1 hseq

/-- Coupled `3 × 2` specialization for `N = 2` (`s_2^{s_2} = 2`): at least one of
`{log 2, 2^(s_2), 2^(s_2^2)}` is algebraically independent of `s_2` over `ℚ`. -/
theorem exists_algIndep_coupled_s2 {s : ℝ} (hs : 1 < s) (heq : s ^ s = 2) :
    ∃ u ∈ ({Real.log 2, (2 : ℝ) ^ s, (2 : ℝ) ^ (s ^ 2)} : Set ℝ),
      AlgebraicIndependent ℚ ![s, u] := by
  simpa using exists_algIndep_coupled_height2_superRoot (N := 2) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide)) hs (by exact_mod_cast heq)

/-- **Coupled `3 × 2` Specialization for `s_2` (`s_2^{s_2} = 2`):**
`2 ≤ Algebra.trdeg ℚ ℚ(s_2, log 2, 2^(s_2), 2^(s_2^2))`. -/
theorem two_le_trdeg_coupled_s2 {s : ℝ} (hs : 1 < s) (heq : s ^ s = 2) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.log 2, (2 : ℝ) ^ s, (2 : ℝ) ^ (s ^ 2)}) := by
  simpa using two_le_trdeg_coupled_height2_superRoot (N := 2) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide)) hs (by exact_mod_cast heq)

/-- **Coupled `3 × 2` Specialization for `superRoot2 2`:**
`2 ≤ Algebra.trdeg ℚ ℚ(superRoot2 2, log 2, 2^(superRoot2 2), 2^((superRoot2 2)^2))`. -/
theorem two_le_trdeg_coupled_superRoot2_two :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {superRoot2 2, Real.log 2, (2 : ℝ) ^ (superRoot2 2),
       (2 : ℝ) ^ ((superRoot2 2) ^ 2)}) := by
  simpa using two_le_trdeg_coupled_superRoot2 (N := 2) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- **Coupled `3 × 2` Specialization for `s_3` (`s_3^{s_3} = 3`):**
`2 ≤ Algebra.trdeg ℚ ℚ(s_3, log 3, 3^(s_3), 3^(s_3^2))`. -/
theorem two_le_trdeg_coupled_s3 {s : ℝ} (hs : 1 < s) (heq : s ^ s = 3) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.log 3, (3 : ℝ) ^ s, (3 : ℝ) ^ (s ^ 2)}) := by
  simpa using two_le_trdeg_coupled_height2_superRoot (N := 3) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide)) hs (by exact_mod_cast heq)

/-- **Coupled `3 × 2` Specialization for `superRoot2 3`:**
`2 ≤ Algebra.trdeg ℚ ℚ(superRoot2 3, log 3, 3^(superRoot2 3), 3^((superRoot2 3)^2))`. -/
theorem two_le_trdeg_coupled_superRoot2_three :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {superRoot2 3, Real.log 3, (3 : ℝ) ^ (superRoot2 3),
       (3 : ℝ) ^ ((superRoot2 3) ^ 2)}) := by
  simpa using two_le_trdeg_coupled_superRoot2 (N := 3) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- **Coupled `3 × 2` Specialization for `s_10` (`s_10^{s_10} = 10`):**
`2 ≤ Algebra.trdeg ℚ ℚ(s_10, log 10, 10^(s_10), 10^(s_10^2))`. -/
theorem two_le_trdeg_coupled_s10 {s : ℝ} (hs : 1 < s) (heq : s ^ s = 10) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.log 10, (10 : ℝ) ^ s, (10 : ℝ) ^ (s ^ 2)}) := by
  simpa using two_le_trdeg_coupled_height2_superRoot (N := 10) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide)) hs (by exact_mod_cast heq)

/-- **Coupled `3 × 2` Specialization for `superRoot2 10`:**
`2 ≤ Algebra.trdeg ℚ ℚ(superRoot2 10, log 10, 10^(superRoot2 10), 10^((superRoot2 10)^2))`. -/
theorem two_le_trdeg_coupled_superRoot2_ten :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {superRoot2 10, Real.log 10, (10 : ℝ) ^ (superRoot2 10),
       (10 : ℝ) ^ ((superRoot2 10) ^ 2)}) := by
  simpa using two_le_trdeg_coupled_superRoot2 (N := 10) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- **Coupled `3 × 2` Specialization for `s_36` (`s_36^{s_36} = 36`, the `π^π` decoy):**
`2 ≤ Algebra.trdeg ℚ ℚ(s_36, log 36, 36^(s_36), 36^(s_36^2))`. -/
theorem two_le_trdeg_coupled_s36 {s : ℝ} (hs : 1 < s) (heq : s ^ s = 36) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.log 36, (36 : ℝ) ^ s, (36 : ℝ) ^ (s ^ 2)}) := by
  simpa using two_le_trdeg_coupled_height2_superRoot (N := 36) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide)) hs (by exact_mod_cast heq)

/-- **Coupled `3 × 2` Specialization for `superRoot2 36`:**
`2 ≤ Algebra.trdeg ℚ ℚ(superRoot2 36, log 36, 36^(superRoot2 36), 36^((superRoot2 36)^2))`. -/
theorem two_le_trdeg_coupled_superRoot2_thirtySix :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {superRoot2 36, Real.log 36, (36 : ℝ) ^ (superRoot2 36),
       (36 : ℝ) ^ ((superRoot2 36) ^ 2)}) := by
  simpa using two_le_trdeg_coupled_superRoot2 (N := 36) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-- **Zero-Log `4 × 3` Algebraic-Independence Pair for ALL Transcendental Height-2 Super-Roots:**
Using `PiTowerTrdegTwo.ga_gm_trdeg_two_four_three` with `x = ![1, s, s^2, s^3]` and
`y = ![log s, log N, s * log N]` (`= ![log s, s log s, s^2 log s]`), `s` and `N ∈ ℚ` drop out,
leaving at least one of `{N^s, N^(s^2), N^(s^3), N^(s^4)}` algebraically independent of `s` over `ℚ`. -/
theorem exists_algIndep_height2_superRoot_no_log {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) {s : ℝ} (hs : 1 < s) (heq : s ^ s = (N : ℝ)) :
    ∃ u ∈ ({(N : ℝ) ^ s, (N : ℝ) ^ (s ^ 2), (N : ℝ) ^ (s ^ 3), (N : ℝ) ^ (s ^ 4)} : Set ℝ),
      AlgebraicIndependent ℚ ![s, u] := by
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  have hs_tr : Transcendental ℚ s := transcendental_height2_superRoot hN hno hs heq
  have hx_li : LinearIndependent ℚ (powGrid4 s) := linearIndependent_powGrid4 hs_tr
  have hlogs_ne : Real.log s ≠ 0 := (Real.log_pos hs).ne'
  let y : Fin 3 → ℂ := fun j => (s : ℂ) ^ (j : ℕ) * (Real.log s : ℂ)
  have hy_li : LinearIndependent ℚ y := linearIndependent_pow3_mul hs_tr hlogs_ne
  let S : Finset ℝ := {(N : ℝ) ^ s, (N : ℝ) ^ (s ^ 2), (N : ℝ) ^ (s ^ 3), (N : ℝ) ^ (s ^ 4)}
  have hexp_grid : ∀ (i : Fin 4) (j : Fin 3),
      Complex.exp (powGrid4 s i * y j) =
        (((s ^ (s ^ ((i : ℕ) + (j : ℕ))) : ℝ)) : ℂ) := by
    intro i j
    rw [Real.rpow_def_of_pos hs_pos, Complex.ofReal_exp]
    congr 1
    simp only [powGrid4, y]
    push_cast
    rw [pow_add]
    ring
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(s : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    refine ga_gm_trdeg_two_four_three hx_li hy_li (s : ℂ)
      ⟨isAlgebraic_powGrid4 s, fun i j => ?_⟩
    rw [hexp_grid]
    have hN_alg : IsAlgebraic ℚ⟮(s : ℂ)⟯ ((N : ℝ) : ℂ) := by
      simpa using isAlgebraic_ratCast_over_simple_adjoin N (s : ℂ)
    have hpow_alg : ∀ k ∈ Finset.Icc 1 4,
        IsAlgebraic ℚ⟮(s : ℂ)⟯ (((N : ℝ) ^ (s ^ k) : ℝ) : ℂ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨hk1, hk4⟩ := hk
      interval_cases k
      · simpa [pow_one] using hall ((N : ℝ) ^ s) (by simp [S])
      · exact hall ((N : ℝ) ^ (s ^ 2)) (by simp [S])
      · exact hall ((N : ℝ) ^ (s ^ 3)) (by simp [S])
      · exact hall ((N : ℝ) ^ (s ^ 4)) (by simp [S])
    have hi := i.isLt
    have hj := j.isLt
    by_cases h0 : (i : ℕ) + (j : ℕ) = 0
    · rw [h0, pow_zero, Real.rpow_one]
      exact isAlgebraic_gen (s : ℂ)
    · by_cases h1 : (i : ℕ) + (j : ℕ) = 1
      · rw [h1, pow_one, heq]
        exact hN_alg
      · have hge2 : 2 ≤ (i : ℕ) + (j : ℕ) := by omega
        let k : ℕ := (i : ℕ) + (j : ℕ) - 1
        have hk_eq : (i : ℕ) + (j : ℕ) = k + 1 := by omega
        have hk_mem : k ∈ Finset.Icc 1 4 := by
          rw [Finset.mem_Icc]
          omega
        rw [hk_eq, rpow_self_pow_succ_eq hs heq k]
        exact hpow_alg k hk_mem
  obtain ⟨u, hu, hind⟩ := exists_algIndep_pair_from_finset hs_tr S hnot
  exact ⟨u, by simpa [S] using hu, hind⟩

/-- **Zero-Log `4 × 3` `trdeg ≥ 2` for ALL Transcendental Height-2 Super-Roots (`ONLY 5 NUMBERS, ZERO log N`):**
`2 ≤ Algebra.trdeg ℚ ℚ(s, N^s, N^(s^2), N^(s^3), N^(s^4))`. -/
theorem two_le_trdeg_height2_superRoot_no_log {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) {s : ℝ} (hs : 1 < s) (heq : s ^ s = (N : ℝ)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, (N : ℝ) ^ s, (N : ℝ) ^ (s ^ 2), (N : ℝ) ^ (s ^ 3), (N : ℝ) ^ (s ^ 4)}) := by
  obtain ⟨u, hu, hind⟩ := exists_algIndep_height2_superRoot_no_log hN hno hs heq
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hu) hind

/-- `superRoot2 N` version of `two_le_trdeg_height2_superRoot_no_log`. -/
theorem two_le_trdeg_superRoot2_no_log {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {superRoot2 N, (N : ℝ) ^ (superRoot2 N), (N : ℝ) ^ ((superRoot2 N) ^ 2),
       (N : ℝ) ^ ((superRoot2 N) ^ 3), (N : ℝ) ^ ((superRoot2 N) ^ 4)}) := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hN
  exact two_le_trdeg_height2_superRoot_no_log hN hno hs1 hseq

/-- Zero-log specialization for `s_2` (`s_2^{s_2} = 2`): at least one of
`{2^(s_2), 2^(s_2^2), 2^(s_2^3), 2^(s_2^4)}` is algebraically independent of `s_2` over `ℚ`. -/
theorem exists_algIndep_s2_no_log {s : ℝ} (hs : 1 < s) (heq : s ^ s = 2) :
    ∃ u ∈ ({(2 : ℝ) ^ s, (2 : ℝ) ^ (s ^ 2), (2 : ℝ) ^ (s ^ 3), (2 : ℝ) ^ (s ^ 4)} : Set ℝ),
      AlgebraicIndependent ℚ ![s, u] := by
  simpa using exists_algIndep_height2_superRoot_no_log (N := 2) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide)) hs (by exact_mod_cast heq)

/-- **Zero-Log Specialization for `s_2` (`s_2^{s_2} = 2`):**
`2 ≤ Algebra.trdeg ℚ ℚ(s_2, 2^(s_2), 2^(s_2^2), 2^(s_2^3), 2^(s_2^4))` (ONLY 5 real numbers, ZERO `log 2`!). -/
theorem two_le_trdeg_s2_no_log {s : ℝ} (hs : 1 < s) (heq : s ^ s = 2) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, (2 : ℝ) ^ s, (2 : ℝ) ^ (s ^ 2), (2 : ℝ) ^ (s ^ 3), (2 : ℝ) ^ (s ^ 4)}) := by
  simpa using two_le_trdeg_height2_superRoot_no_log (N := 2) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide)) hs (by exact_mod_cast heq)

/-- **Zero-Log Specialization for `superRoot2 2`:**
`2 ≤ Algebra.trdeg ℚ ℚ(superRoot2 2, 2^(superRoot2 2), 2^((superRoot2 2)^2), 2^((superRoot2 2)^3), 2^((superRoot2 2)^4))`. -/
theorem two_le_trdeg_superRoot2_two_no_log :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {superRoot2 2, (2 : ℝ) ^ (superRoot2 2), (2 : ℝ) ^ ((superRoot2 2) ^ 2),
       (2 : ℝ) ^ ((superRoot2 2) ^ 3), (2 : ℝ) ^ ((superRoot2 2) ^ 4)}) := by
  simpa using two_le_trdeg_superRoot2_no_log (N := 2) (by decide)
    (not_selfPow_of_le_255 (by decide) (by decide) (by decide))

/-! ## Section 2: Part 2 — General `^4 r = N` (`∀ N ≥ 2`, `r ∈ ℚ_{>1}`) Coupled `3 × 2` & Zero-Log `4 × 3` -/

/-- **Unconditional Gelfond–Schneider Transcendence of `θ = log N / log r`:**
For any integer `N ≥ 2` and rational `r > 1` with `r.den ≠ 1`, `Real.log (N : ℝ) / Real.log (r : ℝ)`
is transcendental over `ℚ` (since `r ^ p = N ^ q` forces `r.den = 1`). -/
theorem transcendental_log_nat_div_log_rat {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) :
    Transcendental ℚ (Real.log (N : ℝ) / Real.log (r : ℝ)) := by
  have hNR : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0R : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hrR
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNR
  have hrpow : (r : ℝ) ^ (Real.log (N : ℝ) / Real.log (r : ℝ)) = (N : ℝ) := by
    rw [Real.rpow_def_of_pos hr0R, mul_div_cancel₀ _ hlogr.ne',
      Real.exp_log (zero_lt_one.trans hNR)]
  have hirr : Irrational (Real.log (N : ℝ) / Real.log (r : ℝ)) := by
    rintro ⟨q, hq⟩
    have hq_pos : 0 < q := by
      exact_mod_cast (hq ▸ div_pos hlogN hlogr : (0 : ℝ) < (q : ℝ))
    have hqnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hmul : (q.num.toNat : ℝ) * Real.log (r : ℝ) = (q.den : ℝ) * Real.log (N : ℝ) := by
      have h1 : (q : ℝ) * Real.log (r : ℝ) = Real.log (N : ℝ) := by
        rw [hq, div_mul_cancel₀ _ hlogr.ne']
      have h2 : (q.den : ℝ) * (q : ℝ) = (q.num.toNat : ℝ) := by
        have h3 : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
        rw [h3]; exact_mod_cast (Int.toNat_of_nonneg hqnum_pos.le).symm
      calc (q.num.toNat : ℝ) * Real.log (r : ℝ)
          = ((q.den : ℝ) * (q : ℝ)) * Real.log (r : ℝ) := by rw [h2]
        _ = (q.den : ℝ) * ((q : ℝ) * Real.log (r : ℝ)) := by ring
        _ = (q.den : ℝ) * Real.log (N : ℝ) := by rw [h1]
    have hexp : (r : ℝ) ^ q.num.toNat = (N : ℝ) ^ q.den := by
      have h := congrArg Real.exp hmul
      rwa [mul_comm, ← Real.rpow_def_of_pos hr0R, Real.rpow_natCast,
        mul_comm (q.den : ℝ), ← Real.rpow_def_of_pos (zero_lt_one.trans hNR),
        Real.rpow_natCast] at h
    have hrat : r ^ q.num.toNat = (((N ^ q.den : ℕ) : ℤ) : ℚ) := by
      have hR : ((r ^ q.num.toNat : ℚ) : ℝ) = ((((N ^ q.den : ℕ) : ℤ) : ℚ) : ℝ) := by
        push_cast; exact hexp
      exact_mod_cast hR
    have hden1 : (r ^ q.num.toNat).den = 1 := by rw [hrat, Rat.den_intCast]
    rw [Rat.den_pow] at hden1
    have hge2 : 2 ≤ r.den := by have := r.pos; omega
    have hpow2 : 2 ≤ r.den ^ q.num.toNat := le_trans hge2 (Nat.le_self_pow (by omega) _)
    omega
  intro halg
  have hgs := PiTower.gelfond_schneider_real (r : ℝ) (Real.log (N : ℝ) / Real.log (r : ℝ))
    hr0R hrR.ne' (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)) halg hirr
  rw [hrpow] at hgs
  exact hgs (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ)))

/-- Under `^4 r = N` (`1 < r`), `^3 r = Real.log (N : ℝ) / Real.log (r : ℝ)`. -/
theorem tetration_three_eq_log_div_log {N : ℕ} {r : ℚ} (hr : 1 < r)
    (htet : PiTower.tetration (r : ℝ) 4 = (N : ℝ)) :
    PiTower.tetration (r : ℝ) 3 = Real.log (N : ℝ) / Real.log (r : ℝ) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0R : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hlogr : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have h4 : Real.exp (PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ)) = (N : ℝ) := by
    rw [← PiTower.tetration_exp_log hr0R 3]
    exact htet
  have hlog := congrArg Real.log h4
  rw [Real.log_exp] at hlog
  exact eq_div_of_mul_eq hlogr hlog

/-- Helper: for `1 < r`, `θ = log N / log r`, and `k : ℕ`,
`(r : ℝ) ^ (θ ^ (k + 1)) = (N : ℝ) ^ (θ ^ k)`. -/
private theorem rat_rpow_theta_pow_succ {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r) (k : ℕ) :
    let θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
    (r : ℝ) ^ (θ ^ (k + 1)) = (N : ℝ) ^ (θ ^ k) := by
  dsimp only
  set θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0R : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hN0R : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogr : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hrpow : (r : ℝ) ^ θ = (N : ℝ) := by
    rw [Real.rpow_def_of_pos hr0R, mul_div_cancel₀ _ hlogr, Real.exp_log hN0R]
  calc (r : ℝ) ^ (θ ^ (k + 1))
      = (r : ℝ) ^ (θ * θ ^ k) := by rw [pow_succ']
    _ = ((r : ℝ) ^ θ) ^ (θ ^ k) := Real.rpow_mul hr0R.le θ (θ ^ k)
    _ = (N : ℝ) ^ (θ ^ k) := by rw [hrpow]

/-- **Coupled `3 × 2` Engine for `θ = log N / log r`:**
For any `N ≥ 2`, `r > 1` with `r.den ≠ 1`, and `θ = log N / log r`, for NO `α : ℂ` are
`{log r, log N, N^θ, N^(θ^2)}` all algebraic over `ℚ⟮α⟯`. -/
theorem coupled_log_ratio_not_all_algebraic_over {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) (α : ℂ) :
    let θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
    ¬ (IsAlgebraic ℚ⟮α⟯ (Real.log (r : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮α⟯ (Real.log (N : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮α⟯ (((N : ℝ) ^ θ : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮α⟯ (((N : ℝ) ^ (θ ^ 2) : ℝ) : ℂ)) := by
  dsimp only
  set θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
  rintro ⟨hlogrA, hlogNA, h1A, h2A⟩
  have hθ_tr : Transcendental ℚ θ := transcendental_log_nat_div_log_rat hN hr hden
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0R : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hN0R : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hlogrC_ne : (Real.log (r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogr_ne
  have hθ_eq : (θ : ℂ) = (Real.log (N : ℝ) : ℂ) * (Real.log (r : ℝ) : ℂ)⁻¹ := by
    simp only [θ, ← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv]
  have hθA : IsAlgebraic ℚ⟮α⟯ (θ : ℂ) := by
    rw [hθ_eq]
    exact hlogNA.mul hlogrA.inv
  have hx_li : LinearIndependent ℚ (cplX θ) := linearIndependent_cplX_of_transcendental hθ_tr
  have hy_li : LinearIndependent ℚ (cplY (r : ℝ) θ) := linearIndependent_cplY hlogr_ne hx_li
  have hr_alg : IsAlgebraic ℚ⟮α⟯ ((r : ℝ) : ℂ) := isAlgebraic_ratCast_over_simple_adjoin r α
  have hN_alg : IsAlgebraic ℚ⟮α⟯ ((N : ℝ) : ℂ) := by
    simpa using isAlgebraic_ratCast_over_simple_adjoin N α
  refine ga2_gm2_trdeg_two_three_two hx_li hy_li α
    ⟨fun i => hθA.pow (i : ℕ), fun j => (hθA.pow (j : ℕ)).mul hlogrA, fun i j => ?_⟩
  rw [exp_cplX_mul_cplY hr0R]
  fin_cases i <;> fin_cases j
  · simpa using hr_alg
  · have hpow : (r : ℝ) ^ (θ ^ ((0 : ℕ) + (1 : ℕ))) = (N : ℝ) := by
      simpa using rat_rpow_theta_pow_succ hN hr 0
    rw [hpow]
    exact hN_alg
  · have hpow : (r : ℝ) ^ (θ ^ ((1 : ℕ) + (0 : ℕ))) = (N : ℝ) := by
      simpa using rat_rpow_theta_pow_succ hN hr 0
    rw [hpow]
    exact hN_alg
  · have hpow : (r : ℝ) ^ (θ ^ ((1 : ℕ) + (1 : ℕ))) = (N : ℝ) ^ θ := by
      simpa using rat_rpow_theta_pow_succ hN hr 1
    rw [hpow]
    exact h1A
  · have hpow : (r : ℝ) ^ (θ ^ ((2 : ℕ) + (0 : ℕ))) = (N : ℝ) ^ θ := by
      simpa using rat_rpow_theta_pow_succ hN hr 1
    rw [hpow]
    exact h1A
  · have hpow : (r : ℝ) ^ (θ ^ ((2 : ℕ) + (1 : ℕ))) = (N : ℝ) ^ (θ ^ 2) := by
      simpa using rat_rpow_theta_pow_succ hN hr 2
    rw [hpow]
    exact h2A

/-- Coupled `3 × 2` algebraic-independence pair for `θ = log N / log r`:
at least one of `{log r, N^θ, N^(θ^2)}` is algebraically independent of `log N` over `ℚ`. -/
theorem exists_algIndep_coupled_log_ratio {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) :
    let θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
    ∃ u ∈ ({Real.log (r : ℝ), (N : ℝ) ^ θ, (N : ℝ) ^ (θ ^ 2)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.log (N : ℝ), u] := by
  dsimp only
  have hlogN_tr : Transcendental ℚ (Real.log (N : ℝ)) := PiTower.transcendental_log_nat hN
  let θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
  let S : Finset ℝ := {Real.log (r : ℝ), (N : ℝ) ^ θ, (N : ℝ) ^ (θ ^ 2)}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(Real.log (N : ℝ) : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    exact coupled_log_ratio_not_all_algebraic_over hN hr hden (Real.log (N : ℝ) : ℂ)
      ⟨hall _ (by simp [S]), isAlgebraic_gen _, hall _ (by simp [S, θ]), hall _ (by simp [S, θ])⟩
  obtain ⟨u, hu, hind⟩ := exists_algIndep_pair_from_finset hlogN_tr S hnot
  exact ⟨u, by simpa [S, θ] using hu, hind⟩

/-- **Coupled `3 × 2` `trdeg ≥ 2` for `θ = log N / log r` (`2` non-rational exponentials):**
`2 ≤ Algebra.trdeg ℚ ℚ(log r, log N, N^θ, N^(θ^2))`. -/
theorem two_le_trdeg_coupled_log_ratio {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) :
    let θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.log (r : ℝ), Real.log (N : ℝ), (N : ℝ) ^ θ, (N : ℝ) ^ (θ ^ 2)}) := by
  dsimp only
  obtain ⟨u, hu, hind⟩ := exists_algIndep_coupled_log_ratio hN hr hden
  have hu' : u ∈ ({Real.log (r : ℝ), Real.log (N : ℝ),
      (N : ℝ) ^ (Real.log (N : ℝ) / Real.log (r : ℝ)),
      (N : ℝ) ^ ((Real.log (N : ℝ) / Real.log (r : ℝ)) ^ 2)} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> simp
  exact two_le_trdeg_field_adjoin_of_pair (by simp) hu' hind

/-- Coupled `3 × 2` algebraic-independence pair under `^4 r = N` (`N ≥ 2`, `r > 1`, `r.den ≠ 1`):
at least one of `{log r, N^(^3 r), N^((^3 r)^2)}` is algebraically independent of `log N` over `ℚ`. -/
theorem exists_algIndep_coupled_general_tet4_rat {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) (htet : PiTower.tetration (r : ℝ) 4 = (N : ℝ)) :
    ∃ u ∈ ({Real.log (r : ℝ),
            (N : ℝ) ^ (PiTower.tetration (r : ℝ) 3),
            (N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 2)} : Set ℝ),
      AlgebraicIndependent ℚ ![Real.log (N : ℝ), u] := by
  rw [tetration_three_eq_log_div_log hr htet]
  exact exists_algIndep_coupled_log_ratio hN hr hden

/-- **Coupled `3 × 2` General `^4 r = N` Theorem (`2` non-rational exponentials):**
Under `^4 r = N` (`N ≥ 2`, `r > 1`, `r.den ≠ 1`),
`2 ≤ Algebra.trdeg ℚ ℚ(log r, log N, N^(^3 r), N^((^3 r)^2))`. -/
theorem two_le_trdeg_coupled_general_tet4_rat {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) (htet : PiTower.tetration (r : ℝ) 4 = (N : ℝ)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.log (r : ℝ), Real.log (N : ℝ),
       (N : ℝ) ^ (PiTower.tetration (r : ℝ) 3),
       (N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 2)}) := by
  rw [tetration_three_eq_log_div_log hr htet]
  exact two_le_trdeg_coupled_log_ratio hN hr hden

/-- **Zero-Log `4 × 3` Algebraic-Independence Pair for `θ = log N / log r`:**
At least one of `{N^θ, N^(θ^2), N^(θ^3), N^(θ^4)}` is algebraically independent of `θ` over `ℚ`. -/
theorem exists_algIndep_log_ratio_no_log {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) :
    let θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
    ∃ u ∈ ({(N : ℝ) ^ θ, (N : ℝ) ^ (θ ^ 2), (N : ℝ) ^ (θ ^ 3), (N : ℝ) ^ (θ ^ 4)} : Set ℝ),
      AlgebraicIndependent ℚ ![θ, u] := by
  dsimp only
  set θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
  have hθ_tr : Transcendental ℚ θ := transcendental_log_nat_div_log_rat hN hr hden
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0R : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hlogr_ne : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hx_li : LinearIndependent ℚ (powGrid4 θ) := linearIndependent_powGrid4 hθ_tr
  let y : Fin 3 → ℂ := fun j => (θ : ℂ) ^ (j : ℕ) * (Real.log (r : ℝ) : ℂ)
  have hy_li : LinearIndependent ℚ y := linearIndependent_pow3_mul hθ_tr hlogr_ne
  let S : Finset ℝ := {(N : ℝ) ^ θ, (N : ℝ) ^ (θ ^ 2), (N : ℝ) ^ (θ ^ 3), (N : ℝ) ^ (θ ^ 4)}
  have hexp_grid : ∀ (i : Fin 4) (j : Fin 3),
      Complex.exp (powGrid4 θ i * y j) =
        (((r : ℝ) ^ (θ ^ ((i : ℕ) + (j : ℕ))) : ℝ) : ℂ) := by
    intro i j
    rw [Real.rpow_def_of_pos hr0R, Complex.ofReal_exp]
    congr 1
    simp only [powGrid4, y]
    push_cast
    rw [pow_add]
    ring
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(θ : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    refine ga_gm_trdeg_two_four_three hx_li hy_li (θ : ℂ)
      ⟨isAlgebraic_powGrid4 θ, fun i j => ?_⟩
    rw [hexp_grid]
    have hr_alg : IsAlgebraic ℚ⟮(θ : ℂ)⟯ ((r : ℝ) : ℂ) :=
      isAlgebraic_ratCast_over_simple_adjoin r (θ : ℂ)
    have hN_alg : IsAlgebraic ℚ⟮(θ : ℂ)⟯ ((N : ℝ) : ℂ) := by
      simpa using isAlgebraic_ratCast_over_simple_adjoin N (θ : ℂ)
    have hpow_alg : ∀ k ∈ Finset.Icc 1 4,
        IsAlgebraic ℚ⟮(θ : ℂ)⟯ (((N : ℝ) ^ (θ ^ k) : ℝ) : ℂ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨hk1, hk4⟩ := hk
      interval_cases k
      · simpa [pow_one] using hall ((N : ℝ) ^ θ) (by simp [S])
      · exact hall ((N : ℝ) ^ (θ ^ 2)) (by simp [S])
      · exact hall ((N : ℝ) ^ (θ ^ 3)) (by simp [S])
      · exact hall ((N : ℝ) ^ (θ ^ 4)) (by simp [S])
    have hi := i.isLt
    have hj := j.isLt
    by_cases h0 : (i : ℕ) + (j : ℕ) = 0
    · rw [h0, pow_zero, Real.rpow_one]
      exact hr_alg
    · by_cases h1 : (i : ℕ) + (j : ℕ) = 1
      · rw [h1, pow_one]
        have hrpow := rat_rpow_theta_pow_succ hN hr 0
        dsimp only at hrpow
        rw [pow_one, pow_zero, Real.rpow_one] at hrpow
        rw [hrpow]
        exact hN_alg
      · have hge2 : 2 ≤ (i : ℕ) + (j : ℕ) := by omega
        let k : ℕ := (i : ℕ) + (j : ℕ) - 1
        have hk_eq : (i : ℕ) + (j : ℕ) = k + 1 := by omega
        have hk_mem : k ∈ Finset.Icc 1 4 := by
          rw [Finset.mem_Icc]
          omega
        rw [hk_eq]
        have hrpow := rat_rpow_theta_pow_succ hN hr k
        dsimp only at hrpow
        rw [hrpow]
        exact hpow_alg k hk_mem
  obtain ⟨u, hu, hind⟩ := exists_algIndep_pair_from_finset hθ_tr S hnot
  exact ⟨u, by simpa [S] using hu, hind⟩

/-- **Zero-Log `4 × 3` `trdeg ≥ 2` for `θ = log N / log r` (`4` powers of `N` over `ℚ(θ)`):**
`2 ≤ Algebra.trdeg ℚ ℚ(θ, N^θ, N^(θ^2), N^(θ^3), N^(θ^4))` (ZERO `log r`, ZERO `log N`). -/
theorem two_le_trdeg_log_ratio_no_log {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) :
    let θ : ℝ := Real.log (N : ℝ) / Real.log (r : ℝ)
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, (N : ℝ) ^ θ, (N : ℝ) ^ (θ ^ 2), (N : ℝ) ^ (θ ^ 3), (N : ℝ) ^ (θ ^ 4)}) := by
  dsimp only
  obtain ⟨u, hu, hind⟩ := exists_algIndep_log_ratio_no_log hN hr hden
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hu) hind

/-- Zero-log `4 × 3` algebraic-independence pair under `^4 r = N` (`N ≥ 2`, `r > 1`, `r.den ≠ 1`):
at least one of `{N^(^3 r), N^((^3 r)^2), N^((^3 r)^3), N^((^3 r)^4)}` is algebraically
independent of `^3 r` over `ℚ`. -/
theorem exists_algIndep_general_tet4_rat_no_log {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) (htet : PiTower.tetration (r : ℝ) 4 = (N : ℝ)) :
    ∃ u ∈ ({(N : ℝ) ^ (PiTower.tetration (r : ℝ) 3),
            (N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 2),
            (N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 3),
            (N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 4)} : Set ℝ),
      AlgebraicIndependent ℚ ![PiTower.tetration (r : ℝ) 3, u] := by
  rw [tetration_three_eq_log_div_log hr htet]
  exact exists_algIndep_log_ratio_no_log hN hr hden

/-- **Zero-Log `4 × 3` General `^4 r = N` Theorem (`ZERO log r, ZERO log N`):**
Under `^4 r = N` (`N ≥ 2`, `r > 1`, `r.den ≠ 1`),
`2 ≤ Algebra.trdeg ℚ ℚ(^3 r, N^(^3 r), N^((^3 r)^2), N^((^3 r)^3), N^((^3 r)^4))`. -/
theorem two_le_trdeg_general_tet4_rat_no_log {N : ℕ} (hN : 2 ≤ N) {r : ℚ} (hr : 1 < r)
    (hden : r.den ≠ 1) (htet : PiTower.tetration (r : ℝ) 4 = (N : ℝ)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {PiTower.tetration (r : ℝ) 3,
       (N : ℝ) ^ (PiTower.tetration (r : ℝ) 3),
       (N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 2),
       (N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 3),
       (N : ℝ) ^ ((PiTower.tetration (r : ℝ) 3) ^ 4)}) := by
  rw [tetration_three_eq_log_div_log hr htet]
  exact two_le_trdeg_log_ratio_no_log hN hr hden

/-! ## Section 3: Part 3 — Zero-Log `4 × 3` Uniform `a^(a^(k√d))` Family (5 Exponentials + `a^√d`, ZERO `log a`) -/

/-- The Gelfond–Schneider base `α = a ^ √d` for `a, d : ℕ`. -/
noncomputable def quadAlpha (a d : ℕ) : ℝ :=
  (a : ℝ) ^ Real.sqrt (d : ℝ)

/-- Positivity of `quadAlpha a d` for `0 < a`. -/
theorem quadAlpha_pos {a : ℕ} (ha : 0 < a) (d : ℕ) : 0 < quadAlpha a d :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr ha) _

/-- `quadAlpha a d = a ^ √d` is unconditionally transcendental over `ℚ` for every integer `a ≥ 2`
and non-square `d : ℕ`, by Gelfond–Schneider. -/
theorem transcendental_quadAlpha {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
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
    ha_pos ha_gt1.ne' ha_alg hsqrt_alg (irrational_sqrt_natCast_iff.mpr hd)

/-- The `4`-element row tuple `x = ![α⁻¹, 1, α, α^2]` in `ℂ` with `α = a ^ √d`. -/
noncomputable def quadRowX4 (a d : ℕ) : Fin 4 → ℂ :=
  ![((quadAlpha a d)⁻¹ : ℂ), 1, (quadAlpha a d : ℂ), (quadAlpha a d : ℂ) ^ 2]

/-- The `3`-element column tuple `y = ![α⁻¹ * log a, log a, α * log a]` in `ℂ` with `α = a ^ √d`. -/
noncomputable def quadColY3 (a d : ℕ) : Fin 3 → ℂ :=
  ![((quadAlpha a d)⁻¹ : ℂ) * (Real.log (a : ℝ) : ℂ),
    (Real.log (a : ℝ) : ℂ),
    (quadAlpha a d : ℂ) * (Real.log (a : ℝ) : ℂ)]

/-- `x = ![α⁻¹, 1, α, α^2]` is `ℚ`-linearly independent for `a ≥ 2` and `¬ IsSquare d`. -/
theorem linearIndependent_quadRowX4 {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    LinearIndependent ℚ (quadRowX4 a d) := by
  have hα_tr := transcendental_quadAlpha ha hd
  have hα_C_tr : Transcendental ℚ (quadAlpha a d : ℂ) := transcendental_complex_of_real hα_tr
  have hα_ne : (quadAlpha a d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (quadAlpha_pos (by omega) d).ne'
  have hinv_ne : ((quadAlpha a d)⁻¹ : ℂ) ≠ 0 := by
    simpa using inv_ne_zero hα_ne
  have hpow := linearIndependent_pow_of_transcendental hα_C_tr 4
  have hscaled := hpow.map' (LinearMap.mulLeft ℚ ((quadAlpha a d : ℂ)⁻¹))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hinv_ne))
  convert hscaled using 1
  funext i
  fin_cases i
  · simp [quadRowX4]
  · simp [quadRowX4]; field_simp [hα_ne]
  · simp [quadRowX4]; field_simp [hα_ne]
  · simp [quadRowX4]; field_simp [hα_ne]

/-- `y = ![α⁻¹ * log a, log a, α * log a]` is `ℚ`-linearly independent for `a ≥ 2` and `¬ IsSquare d`. -/
theorem linearIndependent_quadColY3 {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    LinearIndependent ℚ (quadColY3 a d) := by
  have hα_tr := transcendental_quadAlpha ha hd
  have hα_C_tr : Transcendental ℚ (quadAlpha a d : ℂ) := transcendental_complex_of_real hα_tr
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two ha)
  have hlog_ne : (Real.log (a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos ha_gt1).ne'
  have hα_ne : (quadAlpha a d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (quadAlpha_pos (by omega) d).ne'
  have hscale_ne : ((quadAlpha a d : ℂ)⁻¹ * (Real.log (a : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hα_ne) hlog_ne
  have hpow := linearIndependent_pow_of_transcendental hα_C_tr 3
  have hscaled := hpow.map'
    (LinearMap.mulLeft ℚ ((quadAlpha a d : ℂ)⁻¹ * (Real.log (a : ℝ) : ℂ)))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hscale_ne))
  convert hscaled using 1
  funext j
  fin_cases j
  · simp [quadColY3]
  · simp [quadColY3]; field_simp [hα_ne]
  · simp [quadColY3]; field_simp [hα_ne]

/-- Helper evaluating `exp (quadRowX4 a d i * quadColY3 a d j)` for `0 < a` in terms of
`(quadAlpha a d) ^ k`. -/
private theorem exp_quadRowX4_mul_quadColY3_zpow {a : ℕ} (ha : 0 < a) (d : ℕ)
    (i : Fin 4) (j : Fin 3) :
    Complex.exp (quadRowX4 a d i * quadColY3 a d j) =
      (((a : ℝ) ^ ((quadAlpha a d : ℝ) ^ ((i : ℤ) + (j : ℤ) - 2)) : ℝ) : ℂ) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hα_pos : 0 < quadAlpha a d := quadAlpha_pos ha d
  have hα_ne : quadAlpha a d ≠ 0 := hα_pos.ne'
  rw [Real.rpow_def_of_pos haR, Complex.ofReal_exp]
  congr 1
  have hxi : quadRowX4 a d i = (((quadAlpha a d) ^ ((i : ℤ) - 1) : ℝ) : ℂ) := by
    fin_cases i
    · simp [quadRowX4]
    · simp [quadRowX4]
    · simp [quadRowX4]
    · simp [quadRowX4, show (3 : ℤ) - 1 = (2 : ℤ) by norm_num]
  have hyj : quadColY3 a d j =
      (((quadAlpha a d) ^ ((j : ℤ) - 1) * Real.log (a : ℝ) : ℝ) : ℂ) := by
    fin_cases j
    · simp [quadColY3]
    · simp [quadColY3]
    · simp [quadColY3, show (2 : ℤ) - 1 = (1 : ℤ) by norm_num]
  rw [hxi, hyj, ← Complex.ofReal_mul]
  congr 1
  have hexp_eq : ((i : ℤ) - 1) + ((j : ℤ) - 1) = (i : ℤ) + (j : ℤ) - 2 := by ring
  calc (quadAlpha a d) ^ ((i : ℤ) - 1) * ((quadAlpha a d) ^ ((j : ℤ) - 1) * Real.log (a : ℝ))
      = ((quadAlpha a d) ^ ((i : ℤ) - 1) * (quadAlpha a d) ^ ((j : ℤ) - 1)) * Real.log (a : ℝ) := by
          ring
    _ = (quadAlpha a d) ^ (((i : ℤ) - 1) + ((j : ℤ) - 1)) * Real.log (a : ℝ) := by
          rw [← zpow_add₀ hα_ne]
    _ = Real.log (a : ℝ) * (quadAlpha a d) ^ ((i : ℤ) + (j : ℤ) - 2) := by
          rw [hexp_eq, mul_comm]

/-- Helper rewriting `(quadAlpha a d) ^ (m : ℤ) = (a : ℝ) ^ ((m : ℝ) * Real.sqrt (d : ℝ))`
for `0 < a`. -/
private theorem quadAlpha_zpow_eq {a : ℕ} (ha : 0 < a) (d : ℕ) (m : ℤ) :
    (quadAlpha a d) ^ m = (a : ℝ) ^ ((m : ℝ) * Real.sqrt (d : ℝ)) := by
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := (Nat.cast_pos.mpr ha).le
  unfold quadAlpha
  rw [← Real.rpow_intCast ((a : ℝ) ^ Real.sqrt (d : ℝ)) m, ← Real.rpow_mul ha_nn, mul_comm]

/-- **Zero-Log `4 × 3` Algebraic-Independence Pair for Uniform `a^(a^(k√d))`:**
With `x = ![α⁻¹, 1, α, α^2]` and `y = ![α⁻¹ log a, log a, α log a]` (`α = a^√d`), the
exponent `0 ↦ a ∈ ℚ` drops out, leaving at least one of the 5 iterated exponentials
`{a^(a^(-2√d)), a^(a^(-√d)), a^(a^√d), a^(a^(2√d)), a^(a^(3√d))}` algebraically independent
of `a^√d` over `ℚ` (ZERO `log a`!). -/
theorem exists_algIndep_quad_tower_no_log_five {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    ∃ u ∈ ({(a : ℝ) ^ ((a : ℝ) ^ (-2 * Real.sqrt (d : ℝ))),
            (a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))),
            (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
            (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))),
            (a : ℝ) ^ ((a : ℝ) ^ (3 * Real.sqrt (d : ℝ)))} : Set ℝ),
      AlgebraicIndependent ℚ ![(a : ℝ) ^ Real.sqrt (d : ℝ), u] := by
  have ha_pos : 0 < a := by omega
  have hα_tr : Transcendental ℚ (quadAlpha a d) := transcendental_quadAlpha ha hd
  have hx_li : LinearIndependent ℚ (quadRowX4 a d) := linearIndependent_quadRowX4 ha hd
  have hy_li : LinearIndependent ℚ (quadColY3 a d) := linearIndependent_quadColY3 ha hd
  let S : Finset ℝ :=
    {(a : ℝ) ^ ((a : ℝ) ^ (-2 * Real.sqrt (d : ℝ))),
     (a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))),
     (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
     (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))),
     (a : ℝ) ^ ((a : ℝ) ^ (3 * Real.sqrt (d : ℝ)))}
  have hnot : ¬ ∀ u ∈ S, IsAlgebraic ℚ⟮(quadAlpha a d : ℂ)⟯ ((u : ℝ) : ℂ) := by
    intro hall
    refine ga_gm_trdeg_two_four_three hx_li hy_li (quadAlpha a d : ℂ) ⟨fun i => ?_, fun i j => ?_⟩
    · fin_cases i
      · exact (isAlgebraic_gen (quadAlpha a d : ℂ)).inv
      · exact isAlgebraic_one
      · exact isAlgebraic_gen (quadAlpha a d : ℂ)
      · exact (isAlgebraic_gen (quadAlpha a d : ℂ)).pow 2
    · rw [exp_quadRowX4_mul_quadColY3_zpow ha_pos d i j, quadAlpha_zpow_eq ha_pos d]
      have ha_alg : IsAlgebraic ℚ⟮(quadAlpha a d : ℂ)⟯ ((a : ℝ) : ℂ) := by
        simpa using isAlgebraic_ratCast_over_simple_adjoin a (quadAlpha a d : ℂ)
      fin_cases i <;> fin_cases j
      · norm_num; exact hall _ (by simp [S])
      · norm_num; exact hall _ (by simp [S])
      · norm_num; simpa using ha_alg
      · norm_num; exact hall _ (by simp [S])
      · norm_num; simpa using ha_alg
      · norm_num; exact hall _ (by simp [S])
      · norm_num; simpa using ha_alg
      · norm_num; exact hall _ (by simp [S])
      · norm_num; exact hall _ (by simp [S])
      · norm_num; exact hall _ (by simp [S])
      · norm_num; exact hall _ (by simp [S])
      · norm_num; exact hall _ (by simp [S])
  obtain ⟨u, hu, hind⟩ := exists_algIndep_pair_from_finset hα_tr S hnot
  exact ⟨u, by simpa [S] using hu, hind⟩

/-- **Zero-Log `4 × 3` Uniform `a^(a^(k√d))` Theorem (5 Iterated Exponentials + Base `a^√d`, ZERO `log a`):**
For any integer `a ≥ 2` and non-square `d : ℕ`:
`2 ≤ Algebra.trdeg ℚ ℚ(a^√d, a^(a^(-2√d)), a^(a^(-√d)), a^(a^√d), a^(a^(2√d)), a^(a^(3√d)))`. -/
theorem two_le_trdeg_quad_tower_no_log_five {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(a : ℝ) ^ Real.sqrt (d : ℝ),
       (a : ℝ) ^ ((a : ℝ) ^ (-2 * Real.sqrt (d : ℝ))),
       (a : ℝ) ^ ((a : ℝ) ^ (-Real.sqrt (d : ℝ))),
       (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))),
       (a : ℝ) ^ ((a : ℝ) ^ (3 * Real.sqrt (d : ℝ)))}) := by
  obtain ⟨u, hu, hind⟩ := exists_algIndep_quad_tower_no_log_five ha hd
  exact two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hu) hind

/-- `2 : ℕ` is not a square. -/
theorem not_isSquare_two : ¬ IsSquare (2 : ℕ) :=
  irrational_sqrt_natCast_iff.mp (by simpa using Nat.prime_two.irrational_sqrt)

/-- Specialization `(a, d) = (2, 2)` of `exists_algIndep_quad_tower_no_log_five`:
at least one of `{2^(2^(-2√2)), 2^(2^(-√2)), 2^(2^√2), 2^(2^(2√2)), 2^(2^(3√2))}` is
algebraically independent of `2^√2` over `ℚ` (ZERO `log 2`!). -/
theorem exists_algIndep_twosqrt2_no_log_five :
    ∃ u ∈ ({(2 : ℝ) ^ ((2 : ℝ) ^ (-2 * Real.sqrt 2)),
            (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)),
            (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
            (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 2)),
            (2 : ℝ) ^ ((2 : ℝ) ^ (3 * Real.sqrt 2))} : Set ℝ),
      AlgebraicIndependent ℚ ![(2 : ℝ) ^ Real.sqrt 2, u] := by
  simpa using exists_algIndep_quad_tower_no_log_five (a := 2) (d := 2) le_rfl not_isSquare_two

/-- **Specialization `(a, d) = (2, 2)` (`two_le_trdeg_twosqrt2_no_log_five`):**
`2 ≤ Algebra.trdeg ℚ ℚ(2^√2, 2^(2^(-2√2)), 2^(2^(-√2)), 2^(2^√2), 2^(2^(2√2)), 2^(2^(3√2)))`
(5 iterated exponentials + `2^√2`, ZERO `log 2`!). -/
theorem two_le_trdeg_twosqrt2_no_log_five :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 2,
       (2 : ℝ) ^ ((2 : ℝ) ^ (-2 * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (3 * Real.sqrt 2))}) := by
  simpa using two_le_trdeg_quad_tower_no_log_five (a := 2) (d := 2) le_rfl not_isSquare_two

/-! ## Section 4: Part 4 — O3 Hypothesis-Necessity Controls -/

/-- **O3 Control 1 (`N = 4, s = 2`, `2^2 = 4`):**
When `N = 4` (`2^2 = 4`), `superRoot2 4 = 2` is rational, so the zero-log 5-number field
`ℚ(2, 4^2, 4^4, 4^8, 4^16)` collapses to `⊥` with `trdeg = 0`, and the coupled 4-number field
`ℚ(2, log 4, 4^2, 4^4)` collapses to `ℚ(log 4)` with `trdeg = 1 ≤ 1`. -/
theorem o3_height2_selfPow_four_collapse :
    superRoot2 4 = 2 ∧
    ¬ Transcendental ℚ (superRoot2 4) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(2 : ℝ), (4 : ℝ) ^ (2 : ℝ), (4 : ℝ) ^ ((2 : ℝ) ^ 2),
        (4 : ℝ) ^ ((2 : ℝ) ^ 3), (4 : ℝ) ^ ((2 : ℝ) ^ 4)} : Set ℝ)) = 0 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(2 : ℝ), (4 : ℝ) ^ (2 : ℝ), (4 : ℝ) ^ ((2 : ℝ) ^ 2),
        (4 : ℝ) ^ ((2 : ℝ) ^ 3), (4 : ℝ) ^ ((2 : ℝ) ^ 4)} : Set ℝ))) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(2 : ℝ), Real.log 4, (4 : ℝ) ^ (2 : ℝ), (4 : ℝ) ^ ((2 : ℝ) ^ 2)} : Set ℝ)) = 1 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(2 : ℝ), Real.log 4, (4 : ℝ) ^ (2 : ℝ), (4 : ℝ) ^ ((2 : ℝ) ^ 2)} : Set ℝ))) := by
  have hs4 : superRoot2 4 = 2 := by
    refine (superRoot2_unique (N := 4) (by decide) (x := 2) (by norm_num) ?_).symm
    norm_num
  have hnot_tr : ¬ Transcendental ℚ (superRoot2 4) := by
    rw [hs4]
    intro htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))
  let S0 : Set ℝ :=
    {(2 : ℝ), (4 : ℝ) ^ (2 : ℝ), (4 : ℝ) ^ ((2 : ℝ) ^ 2),
     (4 : ℝ) ^ ((2 : ℝ) ^ 3), (4 : ℝ) ^ ((2 : ℝ) ^ 4)}
  have hS0_rat : ∀ x ∈ S0, ∃ q : ℚ, x = (q : ℝ) := by
    intro x hx
    simp only [S0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨256, by norm_num⟩
    · exact ⟨65536, by norm_num⟩
    · exact ⟨4294967296, by norm_num⟩
  have hInt0 : ∀ x ∈ S0, IsIntegral ℚ x := by
    intro x hx
    obtain ⟨q, rfl⟩ := hS0_rat x hx
    exact isIntegral_algebraMap
  have _ : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ S0) :=
    IntermediateField.isAlgebraic_adjoin hInt0
  have htr0 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S0) = 0 := trdeg_eq_zero
  let S1 : Set ℝ := {(2 : ℝ), Real.log 4, (4 : ℝ) ^ (2 : ℝ), (4 : ℝ) ^ ((2 : ℝ) ^ 2)}
  let Klog4 := IntermediateField.adjoin ℚ ({Real.log 4} : Set ℝ)
  have hlog4_tr : Transcendental ℚ (Real.log 4) := by
    simpa using PiTower.transcendental_log_nat (N := 4) (by decide)
  have htr_Klog4 : Algebra.trdeg ℚ Klog4 = 1 := trdeg_adjoin_singleton_real_eq_one hlog4_tr
  have hadj1 : IntermediateField.adjoin ℚ S1 = Klog4 := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Klog4.algebraMap_mem 2
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · rw [show (4 : ℝ) ^ (2 : ℝ) = ((16 : ℚ) : ℝ) by norm_num]
        exact Klog4.algebraMap_mem 16
      · rw [show (4 : ℝ) ^ ((2 : ℝ) ^ 2) = ((256 : ℚ) : ℝ) by norm_num]
        exact Klog4.algebraMap_mem 256
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ _ (by simp [S1])
  have htr1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S1) = 1 := by
    rw [hadj1]
    exact htr_Klog4
  refine ⟨hs4, hnot_tr, htr0, ?_, htr1, ?_⟩
  · rw [htr0]; norm_num
  · rw [htr1]; norm_num

/-- **O3 Control 2 (`a = 2, d = 4`, `√4 = 2`):**
At `a = 2, d = 4`, `IsSquare 4` holds, `quadAlpha 2 4 = 4 ∈ ℚ`, `ℚ`-linear independence fails
for `quadRowX4 2 4` and `quadColY3 2 4`, and every generator of the zero-log 6-number field
`ℚ(2^√4, 2^(2^(-2√4)), 2^(2^(-√4)), 2^(2^√4), 2^(2^(2√4)), 2^(2^(3√4)))` is algebraic over `ℚ`,
collapsing `Algebra.trdeg ℚ` to `0 ≤ 1`. -/
theorem o3_quad_tower_no_log_five_square_four_collapse :
    IsSquare (4 : ℕ) ∧
    Real.sqrt 4 = 2 ∧
    quadAlpha 2 4 = 4 ∧
    ¬ Transcendental ℚ (quadAlpha 2 4) ∧
    ¬ LinearIndependent ℚ (quadRowX4 2 4) ∧
    ¬ LinearIndependent ℚ (quadColY3 2 4) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(2 : ℝ) ^ Real.sqrt 4,
        (2 : ℝ) ^ ((2 : ℝ) ^ (-2 * Real.sqrt 4)),
        (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
        (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
        (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4)),
        (2 : ℝ) ^ ((2 : ℝ) ^ (3 * Real.sqrt 4))} : Set ℝ)) = 0 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(2 : ℝ) ^ Real.sqrt 4,
        (2 : ℝ) ^ ((2 : ℝ) ^ (-2 * Real.sqrt 4)),
        (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
        (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
        (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4)),
        (2 : ℝ) ^ ((2 : ℝ) ^ (3 * Real.sqrt 4))} : Set ℝ))) := by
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
  have hnot_rowX : ¬ LinearIndependent ℚ (quadRowX4 2 4) := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let c : Fin 4 → ℚ := ![4, -1, 0, 0]
    have hsum : ∑ i : Fin 4, c i • quadRowX4 2 4 i = 0 := by
      simp only [Fin.sum_univ_four, quadRowX4, hα4, c, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Rat.smul_def]
      norm_num
    have hc1 : c 1 = 0 := hli c hsum 1
    simp [c] at hc1
  have hnot_colY : ¬ LinearIndependent ℚ (quadColY3 2 4) := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let c : Fin 3 → ℚ := ![4, -1, 0]
    have hsum : ∑ j : Fin 3, c j • quadColY3 2 4 j = 0 := by
      simp [Fin.sum_univ_three, quadColY3, hα4, c, Rat.smul_def]
    have hc1 : c 1 = 0 := hli c hsum 1
    simp [c] at hc1
  let S : Set ℝ :=
    {(2 : ℝ) ^ Real.sqrt 4,
     (2 : ℝ) ^ ((2 : ℝ) ^ (-2 * Real.sqrt 4)),
     (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 4)),
     (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4),
     (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4)),
     (2 : ℝ) ^ ((2 : ℝ) ^ (3 * Real.sqrt 4))}
  have hInt : ∀ x ∈ S, IsIntegral ℚ x := by
    intro x hx
    simp only [S, hsqrt4, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hrat_alg : ∀ q : ℚ, IsAlgebraic ℚ (q : ℝ) := fun q =>
      by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (2 : ℝ) ^ (2 : ℝ) = ((4 : ℚ) : ℝ) by norm_num]
      exact (hrat_alg 4).isIntegral
    · refine (IsAlgebraic.of_pow (n := 16) (by decide : 0 < 16) ?_).isIntegral
      have hpow16 : ((2 : ℝ) ^ ((2 : ℝ) ^ (-2 * (2 : ℝ)))) ^ (16 : ℕ) = ((2 : ℚ) : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) ^ (-2 * (2 : ℝ)))) 16,
          ← Real.rpow_mul (by norm_num)]
        have hexp : (2 : ℝ) ^ (-2 * (2 : ℝ)) * ((16 : ℕ) : ℝ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
        norm_num
      rw [hpow16]
      exact hrat_alg 2
    · refine (IsAlgebraic.of_pow (n := 4) (by decide : 0 < 4) ?_).isIntegral
      have hpow4 : ((2 : ℝ) ^ ((2 : ℝ) ^ (-(2 : ℝ)))) ^ (4 : ℕ) = ((2 : ℚ) : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) ^ (-(2 : ℝ)))) 4,
          ← Real.rpow_mul (by norm_num)]
        have hexp : (2 : ℝ) ^ (-(2 : ℝ)) * ((4 : ℕ) : ℝ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
        norm_num
      rw [hpow4]
      exact hrat_alg 2
    · rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ)) = ((16 : ℚ) : ℝ) by norm_num]
      exact (hrat_alg 16).isIntegral
    · rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (2 : ℝ))) = ((65536 : ℚ) : ℝ) by norm_num]
      exact (hrat_alg 65536).isIntegral
    · rw [show (2 : ℝ) ^ ((2 : ℝ) ^ (3 * (2 : ℝ))) = ((2 : ℝ) ^ (64 : ℕ)) by
          rw [← Real.rpow_natCast]; norm_num]
      exact ((hrat_alg 2).pow 64).isIntegral
  have _ : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.isAlgebraic_adjoin hInt
  have htr0 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 0 := trdeg_eq_zero
  refine ⟨hsq4, hsqrt4, hα4, hnot_tr, hnot_rowX, hnot_colY, htr0, ?_⟩
  rw [htr0]
  norm_num

end PiTower.Staging.W8B1UnifiedWaldschmidt
