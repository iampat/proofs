import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 5 (`w5_a2_unified_pure_gm54_engine`): Unified Pure-Exponential `𝔾_m⁴` (`5 × 4`) `trdeg ≥ 2` Engine Across Ten Exponential-Power Families

Track A (`tet4_pi`), Niche `N6_recombination`.

## Summary of Formalized Results (`PiTower.Staging.W5A2UnifiedGm54`)

1. **Core Pure-Exponential `𝔾_m⁴` (`5 × 4`, `20 > 18`, `L₀ = 0`) Engine (`Section 1`):**
   - `gm_trdeg_two_five_four`: Waldschmidt's pure-exponential `5 × 4` small-transcendence-degree
     engine over `ℂ`, built cleanly atop `PiTower.PiTowerTrdegTwo` (`Rep`, `exists_package`,
     `norm_step`, `EBN`, `gelfond_contradiction`) and `PiTower.TijdemanZeroEstimate` at `L₀ = 0`.

2. **Unified `ℤ`-Sumset Master Combinator & Four Parametric Power-Family Engines (`Section 2`):**
   - `exp_zpow_sumset_five_four_not_all_algebraic_over`, `exists_transcendental_over_simple_adjoin_of_sumset`,
     `exists_algIndep_pair_of_forall_simple_adjoin`, and `two_le_trdeg_adjoin_of_exists_algIndep_pair`:
     a single zero-duplication pipeline deducing `exists_algIndep_pair` and `2 ≤ trdeg_ℚ` from
     any `5 × 4` integer sumset `A + B` with rational drop-outs.
   - `pure_gm54_exp_powers_eight` (and `pure_gm54_exp_powers_eight_exists_algIndep_pair`):
     `2 ≤ trdeg_ℚ ℚ(exp(c * θ), exp(c * θ^2), ..., exp(c * θ^8))` for any transcendental `θ : ℝ`
     and nonzero `c : ℝ`.
   - `pure_gm54_rat_base_powers_seven` (and `pure_gm54_rat_base_powers_seven_exists_algIndep_pair`):
     `2 ≤ trdeg_ℚ ℚ(q^θ, q^(θ^2), ..., q^(θ^7))` (7 values, since `q^1 = q ∈ ℚ` drops out) for
     any transcendental `θ : ℝ` and rational `q : ℚ` with `0 < q` and `q ≠ 1`.
   - `pure_gm54_dual_rat_powers_six` (and `pure_gm54_dual_rat_powers_six_exists_algIndep_pair`,
     plus general `pure_gm54_dual_rat_exp_powers_six`): when both `exp(c) = r ∈ ℚ` and
     `exp(c * θ) = N ∈ ℚ` (`c = log r`, `θ = log N / log r` transcendental), both `(0, 0)` and
     `(0, 1)/(1, 0)` drop out, leaving 6 pure values `{N^θ, N^(θ^2), ..., N^(θ^6)}` with `trdeg_ℚ ≥ 2`.
   - `pure_gm54_centered_rat_powers_seven` (and `pure_gm54_centered_rat_powers_seven_exists_algIndep_pair`):
     centered scaled grids `A_m = ![-2m, -m, 0, m, 2m]`, `B_m = ![-m, 0, m, 2m]` (`m ≠ 0`) drop
     `0 ↦ q ∈ ℚ` and leave 7 pure values `{q^(θ^(-3m)), q^(θ^(-2m)), q^(θ^(-m)), q^(θ^m), q^(θ^(2m)), q^(θ^(3m)), q^(θ^(4m))}`
     with `trdeg_ℚ ≥ 2`.

3. **Uniform Corollaries Across All Ten Exponential-Power Families (`Section 3`):**
   - Family 1: `{π^π, π^(π^2), ..., π^(π^8)}` (excluding `π`)
   - Family 2: `{e^π, e^(π^2), ..., e^(π^8)}` (excluding `e, π`)
   - Family 3: `{e^e, e^(e^2), ..., e^(e^8)}` (excluding `e`)
   - Family 4: `{2^e, 2^(e^2), ..., 2^(e^7)}` (7 values)
   - Family 5: `{2^(e^π), 2^(e^(2π)), ..., 2^(e^(7π))}` (7 values)
   - Family 6: `{e^(π e^π), e^(π e^(2π)), ..., e^(π e^(8π))}` (excluding `e^π`)
   - Family 7: `{2^(2^(-3*m*√2)), ..., 2^(2^(4*m*√2))}` (7 values, `∀ m ≠ 0`)
   - Family 8: `{2^θ, ..., 2^(θ^6)}` (6 values, `θ = log 2 / log r` for non-integer rational `r > 1`)
   - Family 9: `{N^π, ..., N^(π^7)}` under `^4 π = N` (7 values)
   - Family 10: Unconditional height-3 dichotomies for both `^3 π` and `^3 e`.

4. **O3 Hypothesis-Necessity Controls at `θ = 2` (`Section 4`):**
   - Verifies that `θ = 2` violates `Transcendental ℚ θ` and `ℚ`-linear independence of
     `![1, θ, θ^2, θ^3, θ^4]`, and collapses `IntermediateField.adjoin ℚ` to `⊥` (`trdeg = 0`)
     across the 8-value, 7-value, 6-value dual-rational, and 7-value centered families.
-/

namespace PiTower.Staging.W5A2UnifiedGm54

open scoped Cardinal Polynomial
open IntermediateField

/-! ## Section 1: Pure-Exponential `𝔾_m⁴` (`5 × 4`, `20 > 18`, `L₀ = 0`) Engine -/

section PureGmFiveFourEngine

open Polynomial PiTower.PiTowerTrdegTwo

/-- Grid point `∑ i : Fin 5, s i * x i`. -/
def gmGridPt (x : Fin 5 → ℂ) (s : Fin 5 → ℕ) : ℂ :=
  ∑ i : Fin 5, (s i : ℂ) * x i

/-- Frequency `∑ j : Fin 4, μ j * y j`. -/
def gmFreq (y : Fin 4 → ℂ) (μ : Fin 4 → ℕ) : ℂ :=
  ∑ j : Fin 4, (μ j : ℂ) * y j

/-- Pure exponential generator monomial `∏_{q : Fin 5 × Fin 4} E_{q.1, q.2}^{s_{q.1} μ_{q.2}}`
(with zero additive `x_i` factor). -/
def gmWord (E : Fin 5 → Fin 4 → ℂ) (s : Fin 5 → ℕ) (μ : Fin 4 → ℕ) : ℂ :=
  ∏ q : Fin 5 × Fin 4, E q.1 q.2 ^ (s q.1 * μ q.2)

/-- Common denominator exponent on `[0, S]^5 × [0, L1]^4` (`5 * 4 = 20`). -/
def gmParamT (S L1 : ℕ) : ℕ := 20 * S * L1

/-- Uniform `ℓ¹`-length bound for multiplication tables of `gmWord`. -/
def gmWordLen (D h S L1 : ℕ) : ℕ :=
  D ^ 20 * (D * h) ^ gmParamT S L1

/-- Multiplication tables for `gmWord` over `ℤ[X]` (using only `hgE`, zero assumption on `x i`). -/
theorem rep_gmWord {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h : ℕ}
    {E : Fin 5 → Fin 4 → ℂ}
    (hgE : ∀ i j, Rep θ β b 1 δ h (E i j))
    (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hD : 1 ≤ D) (_hh : 1 ≤ h)
    {S L1 : ℕ} (s : Fin 5 → ℕ) (μ : Fin 4 → ℕ)
    (hs : ∀ i, s i ≤ S) (hμ : ∀ j, μ j ≤ L1) :
    Rep θ β b (gmParamT S L1) (δ * gmParamT S L1) (gmWordLen D h S L1) (gmWord E s μ) := by
  have hE : ∀ q ∈ (Finset.univ : Finset (Fin 5 × Fin 4)),
      Rep θ β b (s q.1 * μ q.2) (s q.1 * μ q.2 * δ) ((D * h) ^ (s q.1 * μ q.2))
        (E q.1 q.2 ^ (s q.1 * μ q.2)) := by
    intro q _
    have h1 := (hgE q.1 q.2).pow (s q.1 * μ q.2)
    rw [mul_one] at h1
    exact h1
  have hprod := rep_prod (Finset.univ : Finset (Fin 5 × Fin 4))
    (fun q => E q.1 q.2 ^ (s q.1 * μ q.2)) (fun q => s q.1 * μ q.2) hE
  have hcard : (Finset.univ : Finset (Fin 5 × Fin 4)).card = 20 := by simp
  rw [hcard] at hprod
  have he_le : ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2 ≤ 20 * S * L1 := by
    calc ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2 ≤ ∑ _q : Fin 5 × Fin 4, S * L1 :=
          Finset.sum_le_sum fun q _ => Nat.mul_le_mul (hs q.1) (hμ q.2)
      _ = 20 * S * L1 := by simp [mul_assoc]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he_le
  have hpad := hprod.pad k
  unfold gmWordLen gmParamT gmWord
  rw [hk]
  refine hpad.mono ?_ ?_
  · calc k * b.natDegree + (∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) * δ
        ≤ k * δ + (∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) * δ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left k hbδ) _
      _ = δ * ((∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) + k) := by ring
  · have h1 : polyLen b ^ k ≤ (D * h) ^ k :=
      Nat.pow_le_pow_left (hbh.trans (Nat.le_mul_of_pos_left h hD)) k
    calc polyLen b ^ k * (D ^ 20 * (D * h) ^ ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2)
        ≤ (D * h) ^ k * (D ^ 20 * (D * h) ^ ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) :=
          Nat.mul_le_mul_right _ h1
      _ = D ^ 20 * (D * h) ^ ((∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) + k) := by ring

/-- Siegel's lemma over `ℤ[θ]` for the `5 × 4` pure-exponential grid. -/
theorem gm_siegel_step {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]}
    {E : Fin 5 → Fin 4 → ℂ} {S L1 T d B : ℕ}
    (hw : ∀ (s : Fin 5 → Fin S) (μ : Fin 4 → Fin (L1 + 1)),
      Rep θ β b T d B (gmWord E (fun i => (s i : ℕ)) (fun j => (μ j : ℕ))))
    (hS : 1 ≤ S) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (S ^ 5 * D ^ 2 * (2 * d + 1)) ≤ (L1 + 1) ^ 4 * (d + 1)) :
    ∃ p : (Fin 4 → Fin (L1 + 1)) → ℤ[X],
      (∃ μ, p μ ≠ 0) ∧ (∀ μ, (p μ).natDegree ≤ d) ∧
      (∀ μ, polyLen (p μ) ≤ (d + 1) * ((L1 + 1) ^ 4 * (d + 1) * B)) ∧
      ∀ (s : Fin 5 → Fin S) (j : Fin D),
        (aeval θ b) ^ T * (∑ μ, aeval θ (p μ) *
          gmWord E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ))) * β j = 0 := by
  classical
  choose Q hQd hQl hQ using hw
  let A : ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) →
      ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) → ℤ := fun r c =>
    if (c.2 : ℕ) ≤ (r.2.2.2 : ℕ) then
      (Q r.1 c.1 r.2.1 r.2.2.1).coeff ((r.2.2.2 : ℕ) - (c.2 : ℕ))
    else 0
  have hcardι : Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) =
      S ^ 5 * D ^ 2 * (2 * d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hcardκ : Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) =
      (L1 + 1) ^ 4 * (d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hA : ∀ r c, |A r c| ≤ (B : ℤ) := by
    intro r c
    simp only [A]
    split_ifs with hle
    · have h1 := natAbs_coeff_le_polyLen (Q r.1 c.1 r.2.1 r.2.2.1) ((r.2.2.2 : ℕ) - (c.2 : ℕ))
      have h2 := hQl r.1 c.1 r.2.1 r.2.2.1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    · simp
  have hK1 : 1 ≤ Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B := by
    rw [hcardκ]
    exact Nat.mul_pos (by positivity) hB
  have hM0 : Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]
    have : 0 < S ^ 5 * D ^ 2 * (2 * d + 1) := by positivity
    omega
  have hMN2 : 2 * Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≤
      Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) := by
    rw [hcardι, hcardκ]
    exact hcount
  have hcard :
      (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B *
          (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B) + 1) ^
        Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) <
      (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B + 1) ^
        Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) := by
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega) ?_
    calc (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B) ^
          Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))
        < (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B + 1) ^
          Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0
      _ ≤ (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B + 1) ^
          (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) -
            Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : (Fin 4 → Fin (L1 + 1)) → ℤ[X] := fun μ =>
    ∑ k : Fin (d + 1), C (c (μ, k)) * X ^ (k : ℕ)
  have hpcoeff : ∀ μ (k : Fin (d + 1)), (p μ).coeff (k : ℕ) = c (μ, k) := by
    intro μ k
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : ¬ ((k : ℕ) = (k' : ℕ)) := fun hkk => hk' (Fin.ext hkk.symm)
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  refine ⟨p, ⟨c0.1, ?_⟩, ?_, ?_, ?_⟩
  · intro h0
    have h1 := hpcoeff c0.1 c0.2
    rw [h0, Polynomial.coeff_zero] at h1
    exact hc0 h1.symm
  · intro μ
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
  · intro μ
    refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin (d + 1), polyLen (C (c (μ, k)) * X ^ (k : ℕ))
        ≤ ∑ _k : Fin (d + 1), (L1 + 1) ^ 4 * (d + 1) * B := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [polyLen_C_mul_X_pow]
          have h1 := hcH (μ, k)
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
      _ = (d + 1) * ((L1 + 1) ^ 4 * (d + 1) * B) := by simp
  · intro s j
    have hpoly : ∀ i : Fin D,
        ∑ μ : Fin 4 → Fin (L1 + 1), p μ * Q s μ i j = 0 := by
      intro i
      ext n
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      have hterm : ∀ μ : Fin 4 → Fin (L1 + 1),
          (p μ * Q s μ i j).coeff n =
            ∑ k : Fin (d + 1), c (μ, k) *
              (if (k : ℕ) ≤ n then (Q s μ i j).coeff (n - (k : ℕ)) else 0) := by
        intro μ
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp only [hterm]
      by_cases hn : n < 2 * d + 1
      · have h1 := hcz (s, i, j, ⟨n, hn⟩)
        rw [Fintype.sum_prod_type] at h1
        refine Eq.trans
          (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun k _ => ?_) h1
        exact mul_comm _ _
      · refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun k _ => ?_
        have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hdeg : (Q s μ i j).natDegree < n - (k : ℕ) :=
          lt_of_le_of_lt (hQd s μ i j) (by omega)
        have hle : (k : ℕ) ≤ n := by omega
        simp only [hle, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    calc (aeval θ b) ^ T * (∑ μ, aeval θ (p μ) *
          gmWord E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ))) * β j
        = ∑ μ : Fin 4 → Fin (L1 + 1), aeval θ (p μ) *
            ((aeval θ b) ^ T * gmWord E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ)) * β j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun μ _ => by ring
      _ = ∑ μ : Fin 4 → Fin (L1 + 1), aeval θ (p μ) * ∑ i, aeval θ (Q s μ i j) * β i :=
          Finset.sum_congr rfl fun μ _ => by rw [hQ s μ j]
      _ = ∑ i, aeval θ (∑ μ : Fin 4 → Fin (L1 + 1), p μ * Q s μ i j) * β i := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => by ring
      _ = 0 := by simp [hpoly]

/-- Pure exponential auxiliary function `F(z) = ∑ μ, p_μ(θ) exp((μ · y) z)`. -/
noncomputable def gmAuxFun (θ : ℂ) (y : Fin 4 → ℂ) {L1 : ℕ}
    (p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]) : ℂ → ℂ :=
  fun z => ∑ μ : Fin 4 → Fin (L1 + 1),
    aeval θ (p μ) * Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)

private theorem differentiable_gmAuxFun (θ : ℂ) (y : Fin 4 → ℂ) {L1 : ℕ}
    (p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]) : Differentiable ℂ (gmAuxFun θ y p) := by
  unfold gmAuxFun
  refine Differentiable.fun_sum fun μ _ => ?_
  exact (differentiable_const _).mul
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))

private theorem gmAuxFun_gridPt (θ : ℂ) (x : Fin 5 → ℂ) (y : Fin 4 → ℂ) {L1 : ℕ}
    (p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]) (s : Fin 5 → ℕ) :
    gmAuxFun θ y p (gmGridPt x s) =
      ∑ μ : Fin 4 → Fin (L1 + 1),
        aeval θ (p μ) * gmWord (fun i j => Complex.exp (x i * y j)) s (fun j => (μ j : ℕ)) := by
  unfold gmAuxFun gmWord
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  have hsum : gmFreq y (fun j => (μ j : ℕ)) * gmGridPt x s =
      ∑ q : Fin 5 × Fin 4, ((s q.1 * (μ q.2 : ℕ) : ℕ) : ℂ) * (x q.1 * y q.2) := by
    unfold gmFreq gmGridPt
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hsum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun q _ => Complex.exp_nat_mul _ _

private theorem norm_gmGridPt_le (x : Fin 5 → ℂ) (s : Fin 5 → ℕ) {S : ℕ} (hs : ∀ i, s i ≤ S)
    {X : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) : ‖gmGridPt x s‖ ≤ S * X := by
  unfold gmGridPt
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(s i : ℂ) * x i‖ ≤ ∑ i, (S : ℝ) * ‖x i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (norm_nonneg _)
    _ = S * ∑ i, ‖x i‖ := by rw [Finset.mul_sum]
    _ ≤ S * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)

private theorem norm_gmFreq_le (y : Fin 4 → ℂ) (μ : Fin 4 → ℕ) {L1 : ℕ} (hμ : ∀ j, μ j ≤ L1)
    {Y : ℝ} (hY : ∑ j, ‖y j‖ ≤ Y) : ‖gmFreq y μ‖ ≤ L1 * Y := by
  unfold gmFreq
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(μ j : ℂ) * y j‖ ≤ ∑ j, (L1 : ℝ) * ‖y j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμ j) (norm_nonneg _)
    _ = L1 * ∑ j, ‖y j‖ := by rw [Finset.mul_sum]
    _ ≤ L1 * Y := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)

private theorem gmGridPt_injective {x : Fin 5 → ℂ} (hx : LinearIndependent ℚ x) :
    Function.Injective (gmGridPt x) := by
  intro s s' hEq
  rw [Fintype.linearIndependent_iff] at hx
  have hg := hx (fun i => (s i : ℚ) - (s' i : ℚ)) (by
    simp only [gmGridPt] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.mp (hg i)

private theorem gmFreq_injective {y : Fin 4 → ℂ} (hy : LinearIndependent ℚ y) :
    Function.Injective (gmFreq y) := by
  intro μ μ' hEq
  rw [Fintype.linearIndependent_iff] at hy
  have hg := hy (fun j => (μ j : ℚ) - (μ' j : ℚ)) (by
    simp only [gmFreq] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext j
  exact_mod_cast sub_eq_zero.mp (hg j)

private theorem norm_gmAuxFun_le {θ : ℂ} {y : Fin 4 → ℂ} {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]} {Pmax : ℝ}
    (hp : ∀ μ, ‖aeval θ (p μ)‖ ≤ Pmax) {Rm Y : ℝ} (_hRm0 : 0 ≤ Rm)
    (hY : ∑ j, ‖y j‖ ≤ Y) {z : ℂ} (hz : ‖z‖ ≤ Rm) :
    ‖gmAuxFun θ y p z‖ ≤ (((L1 + 1) ^ 4 : ℕ) : ℝ) * Pmax * Real.exp (L1 * Y * Rm) := by
  have hterm : ∀ μ : Fin 4 → Fin (L1 + 1),
      ‖aeval θ (p μ) * Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)‖ ≤
        Pmax * Real.exp (L1 * Y * Rm) := by
    intro μ
    rw [norm_mul]
    have h2 : ‖Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)‖ ≤ Real.exp (L1 * Y * Rm) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      have hω := norm_gmFreq_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
      exact mul_le_mul hω hz (norm_nonneg _) ((norm_nonneg _).trans hω)
    exact mul_le_mul (hp μ) h2 (norm_nonneg _) ((norm_nonneg _).trans (hp μ))
  unfold gmAuxFun
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ : Fin 4 → Fin (L1 + 1),
        ‖aeval θ (p μ) * Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)‖
      ≤ ∑ _μ : Fin 4 → Fin (L1 + 1), Pmax * Real.exp (L1 * Y * Rm) :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = (((L1 + 1) ^ 4 : ℕ) : ℝ) * Pmax * Real.exp (L1 * Y * Rm) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

private theorem gmAuxFun_ne_zero {θ : ℂ} (hθ : Transcendental ℚ θ) {y : Fin 4 → ℂ}
    (hy : LinearIndependent ℚ y) {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ μ, p μ ≠ 0) :
    ∃ z : ℂ, (∑ μ : Fin 4 → Fin (L1 + 1),
      (Polynomial.C (aeval θ (p μ)) : ℂ[X]).eval z *
        Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨μ0, hμ0⟩ := hp
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))),
      gmFreq y (fun j => (a j : ℕ)) = gmFreq y (fun j => (b j : ℕ)) → a = b := by
    intro a _ b _ hab
    have h1 := gmFreq_injective hy hab
    funext j
    exact Fin.ext (congrFun h1 j)
  have hzero := PiTower.TijdemanZeroEstimate.expPoly_eq_zero_forall_imp
    (Finset.univ : Finset (Fin 4 → Fin (L1 + 1)))
    (fun μ => (Polynomial.C (aeval θ (p μ)) : ℂ[X]))
    (fun μ => gmFreq y (fun j => (μ j : ℕ))) hinj hall μ0 (Finset.mem_univ _)
  have hc0 := congrArg (fun q : ℂ[X] => q.coeff 0) hzero
  simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc0
  exact aeval_ne_zero_of_transcendental hθ hμ0 hc0

/-- Tijdeman zero-estimate step on `[0, S1)^5` (`L0 = 0`). -/
theorem gm_exists_grid_ne_zero {θ : ℂ} (hθ : Transcendental ℚ θ)
    {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ μ, p μ ≠ 0)
    {S1 : ℕ} {X Y : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) (hY : ∑ j, ‖y j‖ ≤ Y)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 4 : ℕ) : ℝ) + 9 * (S1 * X) * (L1 * Y) < (S1 : ℝ) ^ 5) :
    ∃ s : Fin 5 → Fin S1, gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ))) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hX0 : 0 ≤ X := (Finset.sum_nonneg fun i _ => norm_nonneg (x i)).trans hX
  have hY0 : 0 ≤ Y := (Finset.sum_nonneg fun j _ => norm_nonneg (y j)).trans hY
  have hinj : Function.Injective (fun s : Fin 5 → Fin S1 => gmGridPt x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gmGridPt_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 5 → Fin S1 => gmGridPt x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S1 ^ 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gmGridPt_le x _ (fun i => (s i).isLt.le) hX
  have hZzero : ∀ c ∈ Z, (∑ μ : Fin 4 → Fin (L1 + 1),
      (Polynomial.C (aeval θ (p μ)) : ℂ[X]).eval c *
        Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * c)) = 0 := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    simpa [gmAuxFun] using hall s
  have hω : ∀ μ : Fin 4 → Fin (L1 + 1), ‖gmFreq y (fun j => (μ j : ℕ))‖ ≤ (L1 : ℝ) * Y :=
    fun μ => norm_gmFreq_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
  have hr : (0 : ℝ) ≤ (S1 : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
  have hΩ : (0 : ℝ) ≤ (L1 : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) hY0
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_simple_zero_count_bound
    (fun μ : Fin 4 → Fin (L1 + 1) => (Polynomial.C (aeval θ (p μ)) : ℂ[X]))
    (fun μ : Fin 4 → Fin (L1 + 1) => gmFreq y (fun j => (μ j : ℕ)))
    (fun _ => 0) (fun _ => by simp) (gmAuxFun_ne_zero hθ hy hp) hr hω Z hZnorm hZzero
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound hr hΩ hbound
  have hsum : (∑ _μ : Fin 4 → Fin (L1 + 1), (0 + 1)) = (L1 + 1) ^ 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, zero_add, mul_one]
  rw [hsum, hZcard] at hrat
  push_cast at hrat htij
  linarith

/-- Schwarz interpolation bound on `[0, S0)^5 ⊆ [0, S1)^5`. -/
theorem gm_schwarz_grid_bound {θ : ℂ} {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]}
    {S0 S1 : ℕ} (hS : S0 ≤ S1) (hS1 : 1 ≤ S1) {X : ℝ} (hX0 : 0 < X) (hX : ∑ i, ‖x i‖ ≤ X)
    (hzero : ∀ s : Fin 5 → Fin S0, gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ))) = 0)
    {Bc : ℝ} (hBc : 0 ≤ Bc) (hcirc : ∀ w : ℂ, ‖w‖ = 5 * (S1 * X) → ‖gmAuxFun θ y p w‖ ≤ Bc)
    (s : Fin 5 → Fin S1) :
    ‖gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 5) ≤ Bc := by
  classical
  have hinj : Function.Injective (fun s : Fin 5 → Fin S0 => gmGridPt x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gmGridPt_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 5 → Fin S0 => gmGridPt x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S0 ^ 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hr0 : (0 : ℝ) < (S1 : ℝ) * X := mul_pos (by exact_mod_cast hS1) hX0
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gmGridPt_le x _ (fun i => ((t i).isLt.le).trans hS) hX
  have hZzero : ∀ c ∈ Z, gmAuxFun θ y p c = 0 := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact hzero t
  have hz0 : ‖gmGridPt x (fun i => (s i : ℕ))‖ ≤ (S1 : ℝ) * X :=
    norm_gmGridPt_le x _ (fun i => (s i).isLt.le) hX
  have hsch := PiTower.SchneiderEngine.schwarz_interpolation_bound
    (differentiable_gmAuxFun θ y p) Z hZzero hr0.le
    (by linarith : (S1 : ℝ) * X < 5 * ((S1 : ℝ) * X)) hBc hZnorm hz0 hcirc
  have hratio : (2 * ((S1 : ℝ) * X)) / (5 * ((S1 : ℝ) * X) - (S1 : ℝ) * X) = 1 / 2 := by
    field_simp; ring
  rw [hratio, hZcard] at hsch
  have h2pos : (0 : ℝ) < 2 ^ (S0 ^ 5) := by positivity
  calc ‖gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 5)
      ≤ Bc * (1 / 2) ^ (S0 ^ 5) * 2 ^ (S0 ^ 5) := mul_le_mul_of_nonneg_right hsch h2pos.le
    _ = Bc := by rw [mul_assoc, ← mul_pow]; norm_num

/-- Unknowns count for the `5 × 4` Siegel system. -/
def gmParamN (δ S L1 : ℕ) : ℕ := (L1 + 1) ^ 4 * (δ * gmParamT S L1 + 1)

/-- Explicit natural-number bound for `‖P(θ)‖ * 2 ^ (S0 ^ 5)` produced by one pure `5 × 4` step. -/
def gmFinalNat (D δ h Θn Xn Yn ρn S L1 : ℕ) : ℕ :=
  (h * Θn ^ δ) ^ gmParamT S L1 *
    (gmParamN δ S L1 ^ 2 * gmWordLen D h S L1 * Θn ^ (δ * gmParamT S L1) *
      3 ^ (5 * S * Xn * L1 * Yn)) *
    (D.factorial * (gmParamN δ S L1 ^ 2 * gmWordLen D h S L1 ^ 2) ^ D *
      Θn ^ (2 * D * δ * gmParamT S L1) * ρn)

private theorem gmParamT_mono {S0 S1 : ℕ} (hS : S0 ≤ S1) (L1 : ℕ) :
    gmParamT S0 L1 ≤ gmParamT S1 L1 :=
  Nat.mul_le_mul_right L1 (Nat.mul_le_mul_left 20 hS)

private theorem gmParamN_mono (δ : ℕ) {S0 S1 : ℕ} (hS : S0 ≤ S1) (L1 : ℕ) :
    gmParamN δ S0 L1 ≤ gmParamN δ S1 L1 :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (gmParamT_mono hS L1)) _)

private theorem gmWordLen_mono {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) {S0 S1 : ℕ} (hS : S0 ≤ S1)
    (L1 : ℕ) : gmWordLen D h S0 L1 ≤ gmWordLen D h S1 L1 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hD hh) (gmParamT_mono hS L1))

private theorem one_le_gmWordLen {D h : ℕ} (_hD : 1 ≤ D) (_hh : 1 ≤ h) (S L1 : ℕ) :
    1 ≤ gmWordLen D h S L1 := by
  unfold gmWordLen
  exact Nat.succ_le_of_lt (by positivity)

/-- One step of Gel'fond-Waldschmidt's pure-exponential `5 × 4` method (no `hgx` assumption). -/
theorem gm_core_step {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hh : 1 ≤ h)
    (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j)))
    {Θn Xn Yn ρn : ℕ} (hΘ1 : 1 ≤ Θn) (hΘ : ‖θ‖ ≤ Θn) (hX1 : 1 ≤ Xn)
    (hX : ∑ i, ‖x i‖ ≤ Xn) (hY : ∑ j, ‖y j‖ ≤ Yn) (k0 : Fin D)
    (hρ : ∑ j, ‖β j‖ ≤ ρn * ‖β k0‖)
    {S0 S1 L1 : ℕ} (hS0 : 1 ≤ S0) (hS01 : S0 ≤ S1)
    (hcount : 2 * (S0 ^ 5 * D ^ 2 * (2 * (δ * gmParamT S0 L1) + 1)) ≤
      (L1 + 1) ^ 4 * (δ * gmParamT S0 L1 + 1))
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 4 : ℕ) : ℝ) + 9 * (S1 * Xn) * (L1 * Yn) < (S1 : ℝ) ^ 5) :
    ∃ P : ℤ[X], P ≠ 0 ∧
      P.natDegree ≤ 2 * D * δ * gmParamT S1 L1 ∧
      polyLen P ≤ D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D ∧
      ‖aeval θ P‖ * 2 ^ (S0 ^ 5) ≤ (gmFinalNat D δ h Θn Xn Yn ρn S1 L1 : ℝ) := by
  classical
  have hS1 : 1 ≤ S1 := hS0.trans hS01
  have hT01 := gmParamT_mono hS01 L1
  have hN01 := gmParamN_mono δ hS01 L1
  have hB01 := gmWordLen_mono hD hh hS01 L1
  have hB0 := one_le_gmWordLen hD hh S0 L1
  have hB1 := one_le_gmWordLen hD hh S1 L1
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  have hbθ : aeval θ b ≠ 0 := aeval_ne_zero_of_transcendental hθ hb
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  have hw0 : ∀ (s : Fin 5 → Fin S0) (μ : Fin 4 → Fin (L1 + 1)),
      Rep θ β b (gmParamT S0 L1) (δ * gmParamT S0 L1) (gmWordLen D h S0 L1)
        (gmWord (fun i j => Complex.exp (x i * y j)) (fun i => (s i : ℕ))
          (fun j => (μ j : ℕ))) :=
    fun s μ => rep_gmWord hgE hbδ hbh hD hh _ _ (fun i => (s i).isLt.le)
      (fun j => Nat.lt_succ_iff.mp (μ j).isLt)
  obtain ⟨p, hpne, hpdeg, hplen, hpzero⟩ := gm_siegel_step hw0 hS0 hD hB0 hcount
  have hzero : ∀ s : Fin 5 → Fin S0, gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ))) = 0 := by
    intro s
    rw [gmAuxFun_gridPt]
    have h1 := hpzero s k0
    have h2 := (mul_eq_zero.mp h1).resolve_right hβk
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hbθ)
  obtain ⟨s1, hs1⟩ := gm_exists_grid_ne_zero hθ hx hy hpne (S1 := S1) hX hY htij
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℕ, Lp = (δ * gmParamT S0 L1 + 1) *
      ((L1 + 1) ^ 4 * (δ * gmParamT S0 L1 + 1) * gmWordLen D h S0 L1) := ⟨_, rfl⟩
  rw [← hLp] at hplen
  have hpnorm : ∀ μ, ‖aeval θ (p μ)‖ ≤ (Lp : ℝ) * (Θn : ℝ) ^ (δ * gmParamT S0 L1) := by
    intro μ
    refine (norm_aeval_le_polyLen θ (p μ) hΘ1' hΘ (hpdeg μ)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hplen μ) (by positivity)
  have hX1' : (1 : ℝ) ≤ (Xn : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (Xn : ℝ) := by linarith
  have hRm0 : (0 : ℝ) ≤ 5 * ((S1 : ℝ) * (Xn : ℝ)) := by positivity
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (((L1 + 1) ^ 4 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (δ * gmParamT S0 L1)) *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hcirc : ∀ w : ℂ, ‖w‖ = 5 * ((S1 : ℝ) * (Xn : ℝ)) → ‖gmAuxFun θ y p w‖ ≤ Bc := by
    intro w hw
    rw [hBc]
    exact norm_gmAuxFun_le hpnorm hRm0 hY (le_of_eq hw)
  have hsch := gm_schwarz_grid_bound hx hS01 hS1 hXpos hX hzero hBc0 hcirc s1
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ, ξ = gmAuxFun θ y p (gmGridPt x (fun i => (s1 i : ℕ))) := ⟨_, rfl⟩
  rw [← hξdef] at hsch hs1
  have hξrep : Rep θ β b (gmParamT S1 L1) (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)
      ((L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1)) ξ := by
    rw [hξdef, gmAuxFun_gridPt]
    have h1 := rep_sum (θ := θ) (β := β) (b := b)
      (Finset.univ : Finset (Fin 4 → Fin (L1 + 1)))
      (fun μ => aeval θ (p μ) * gmWord (fun i j => Complex.exp (x i * y j))
        (fun i => (s1 i : ℕ)) (fun j => (μ j : ℕ)))
      (T := gmParamT S1 L1) (d := δ * gmParamT S0 L1 + δ * gmParamT S1 L1)
      (h := Lp * gmWordLen D h S1 L1)
      (fun μ _ => ((rep_gmWord hgE hbδ hbh hD hh _ _ (fun i => (s1 i).isLt.le)
          (fun j => Nat.lt_succ_iff.mp (μ j).isLt)).poly_mul (p μ)).mono
          (Nat.add_le_add_right (hpdeg μ) _) (Nat.mul_le_mul_right _ (hplen μ)))
    have hcard : (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))).card = (L1 + 1) ^ 4 := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at h1
    exact h1
  have hLp1 : 1 ≤ Lp := by
    rw [hLp]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ :=
    norm_step hθ hb hβ hhF hs1 hξrep hΘ1' hΘ k0
  have hF_le : (L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1) ≤
      gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2 := by
    have e : (L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1) =
        gmParamN δ S0 L1 ^ 2 * (gmWordLen D h S0 L1 * gmWordLen D h S1 L1) := by
      rw [hLp]; unfold gmParamN; ring
    rw [e]
    calc gmParamN δ S0 L1 ^ 2 * (gmWordLen D h S0 L1 * gmWordLen D h S1 L1)
        ≤ gmParamN δ S1 L1 ^ 2 * (gmWordLen D h S1 L1 * gmWordLen D h S1 L1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) (Nat.mul_le_mul_right _ hB01)
      _ = gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2 := by ring
  have hdM_le : D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1) ≤ 2 * D * δ * gmParamT S1 L1 := by
    calc D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)
        ≤ D * (δ * gmParamT S1 L1 + δ * gmParamT S1 L1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT01) _)
      _ = 2 * D * δ * gmParamT S1 L1 := by ring
  refine ⟨P, hPne, hPdeg.trans hdM_le,
    hPlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D)), ?_⟩
  have hβpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = D.factorial *
      ((L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1)) ^ D := ⟨_, rfl⟩
  rw [← hG] at hPnorm
  have h1 : ‖aeval θ P‖ * ‖β k0‖ ≤
      (‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
        (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ))) * ‖β k0‖ := by
    calc ‖aeval θ P‖ * ‖β k0‖
        ≤ ‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * ∑ j, ‖β j‖) := hPnorm
      _ ≤ ‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) *
            ((ρn : ℝ) * ‖β k0‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity)) (by positivity)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_right h1 hβpos
  have hbnorm : ‖aeval θ b‖ ≤ ((h * Θn ^ δ : ℕ) : ℝ) := by
    refine (norm_aeval_le_polyLen θ b hΘ1' hΘ hbδ).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbh) (by positivity)
  have hexp : Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) ≤
      ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he : (L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))) =
        ((5 * S1 * Xn * L1 * Yn : ℕ) : ℝ) * 1 := by push_cast; ring
    rw [he, Real.exp_nat_mul]
    push_cast
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have hBc_le : Bc ≤ ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 *
      Θn ^ (δ * gmParamT S1 L1) * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have hnat : (L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) ≤
        gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 * Θn ^ (δ * gmParamT S1 L1) := by
      have e : (L1 + 1) ^ 4 * Lp = gmParamN δ S0 L1 ^ 2 * gmWordLen D h S0 L1 := by
        rw [hLp]; unfold gmParamN; ring
      rw [e]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) hB01)
        (Nat.pow_le_pow_right hΘ1 (Nat.mul_le_mul_left _ hT01))
    have hcast : (((L1 + 1) ^ 4 : ℕ) : ℝ) * ((Lp : ℝ) * (Θn : ℝ) ^ (δ * gmParamT S0 L1)) =
        (((L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hBc, hcast]
    have hnat' : (((L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) : ℕ) : ℝ) ≤
        ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 * Θn ^ (δ * gmParamT S1 L1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (((L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) : ℕ) : ℝ) *
          Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))))
        ≤ ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 * Θn ^ (δ * gmParamT S1 L1) : ℕ) : ℝ) *
          ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) :=
          mul_le_mul hnat' hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hG_le : (G : ℝ) * (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ) ≤
      ((D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D *
        Θn ^ (2 * D * δ * gmParamT S1 L1) * ρn : ℕ) : ℝ) := by
    have hnat : G * Θn ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * ρn ≤
        D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D *
          Θn ^ (2 * D * δ * gmParamT S1 L1) * ρn := by
      rw [hG]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D))
        (Nat.pow_le_pow_right hΘ1 hdM_le))
    exact_mod_cast hnat
  calc ‖aeval θ P‖ * 2 ^ (S0 ^ 5)
      ≤ (‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ))) *
          2 ^ (S0 ^ 5) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ‖aeval θ b‖ ^ gmParamT S1 L1 * (‖ξ‖ * 2 ^ (S0 ^ 5)) * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ)) := by ring
    _ ≤ ((h * Θn ^ δ : ℕ) : ℝ) ^ gmParamT S1 L1 *
          ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 *
            Θn ^ (δ * gmParamT S1 L1) * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) *
          ((D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D *
            Θn ^ (2 * D * δ * gmParamT S1 L1) * ρn : ℕ) : ℝ) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbnorm _)
          (hsch.trans hBc_le) (by positivity) (by positivity)) hG_le (by positivity) (by positivity)
    _ = (gmFinalNat D δ h Θn Xn Yn ρn S1 L1 : ℝ) := by
        unfold gmFinalNat; push_cast; ring

private theorem gmParamT_le (D M0 : ℕ) {m : ℕ} (_hm : 1 ≤ m) :
    gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) ≤ (40 * D * M0) * m ^ 9 := by
  unfold gmParamT
  exact le_of_eq (by ring)

private theorem gmParamN_le {D : ℕ} (_hD : 1 ≤ D) (δ M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    gmParamN δ (M0 * m ^ 4) (2 * D * m ^ 5) ≤
      (81 * D ^ 4 * (δ * (40 * D * M0) + 1)) * m ^ 29 := by
  unfold gmParamN
  have h5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
  have h9 : 1 ≤ m ^ 9 := Nat.one_le_pow _ _ hm
  have hT := gmParamT_le D M0 hm
  have a1 : (2 * D * m ^ 5 + 1) ^ 4 ≤ 81 * D ^ 4 * m ^ 20 := by
    have h1 : 2 * D * m ^ 5 + 1 ≤ 3 * D * m ^ 5 := by nlinarith
    calc (2 * D * m ^ 5 + 1) ^ 4 ≤ (3 * D * m ^ 5) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 81 * D ^ 4 * m ^ 20 := by ring
  have a2 : δ * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) + 1 ≤ (δ * (40 * D * M0) + 1) * m ^ 9 := by
    calc δ * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) + 1
        ≤ δ * ((40 * D * M0) * m ^ 9) + m ^ 9 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hT) h9
      _ = (δ * (40 * D * M0) + 1) * m ^ 9 := by ring
  calc (2 * D * m ^ 5 + 1) ^ 4 * (δ * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) + 1)
      ≤ (81 * D ^ 4 * m ^ 20) * ((δ * (40 * D * M0) + 1) * m ^ 9) := Nat.mul_le_mul a1 a2
    _ = (81 * D ^ 4 * (δ * (40 * D * M0) + 1)) * m ^ 29 := by ring

private theorem ebn_gmParamN {D : ℕ} (hD : 1 ≤ D) (δ M0 : ℕ) :
    EBN (fun m => gmParamN δ (M0 * m ^ 4) (2 * D * m ^ 5)) :=
  ebn_poly _ 29 fun _ hm => gmParamN_le hD δ M0 hm

private theorem ebn_gmWordLen (D h M0 : ℕ) :
    EBN (fun m => gmWordLen D h (M0 * m ^ 4) (2 * D * m ^ 5)) :=
  ebn_mul (ebn_const (D ^ 20))
    (ebn_const_pow (D * h) (40 * D * M0) fun _ hm => gmParamT_le D M0 hm)

private theorem ebn_gmTheta_pow (D M0 Θn k : ℕ) :
    EBN (fun m => Θn ^ (k * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5))) := by
  refine ebn_const_pow Θn (k * (40 * D * M0)) fun m hm => ?_
  calc k * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5)
      ≤ k * ((40 * D * M0) * m ^ 9) := Nat.mul_le_mul_left _ (gmParamT_le D M0 hm)
    _ = k * (40 * D * M0) * m ^ 9 := by ring

private theorem ebn_gmLenBound {D : ℕ} (hD : 1 ≤ D) (δ h M0 : ℕ) :
    EBN (fun m => D.factorial *
      (gmParamN δ (M0 * m ^ 4) (2 * D * m ^ 5) ^ 2 *
        gmWordLen D h (M0 * m ^ 4) (2 * D * m ^ 5) ^ 2) ^ D) :=
  ebn_mul (ebn_const _)
    (ebn_pow (ebn_mul (ebn_pow (ebn_gmParamN hD δ M0) 2) (ebn_pow (ebn_gmWordLen D h M0) 2)) D)

private theorem ebn_gmFinalNat {D : ℕ} (hD : 1 ≤ D) (δ h Θn Xn Yn ρn M0 : ℕ) :
    EBN (fun m => gmFinalNat D δ h Θn Xn Yn ρn (M0 * m ^ 4) (2 * D * m ^ 5)) := by
  unfold gmFinalNat
  refine ebn_mul (ebn_mul ?_ ?_) ?_
  · exact ebn_const_pow (h * Θn ^ δ) (40 * D * M0) fun _ hm => gmParamT_le D M0 hm
  · refine ebn_mul (ebn_mul (ebn_mul (ebn_pow (ebn_gmParamN hD δ M0) 2)
      (ebn_gmWordLen D h M0)) (ebn_gmTheta_pow D M0 Θn δ)) ?_
    exact ebn_const_pow 3 (10 * D * M0 * Xn * Yn) fun _ _ => le_of_eq (by ring)
  · exact ebn_mul (ebn_mul (ebn_gmLenBound hD δ h M0) (ebn_gmTheta_pow D M0 Θn (2 * D * δ)))
      (ebn_const ρn)

private theorem gm_count_ok {D : ℕ} (hD : 1 ≤ D) (m t : ℕ) :
    2 * ((m ^ 4) ^ 5 * D ^ 2 * (2 * t + 1)) ≤
      (2 * D * m ^ 5 + 1) ^ 4 * (t + 1) := by
  have h1 : 2 * ((m ^ 4) ^ 5 * D ^ 2 * (2 * t + 1)) + 2 * ((m ^ 4) ^ 5 * D ^ 2) =
      4 * D ^ 2 * m ^ 20 * (t + 1) := by ring
  have hD24 : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right hD (by norm_num)
  have h4_16 : 4 * D ^ 2 ≤ 16 * D ^ 4 := by nlinarith
  calc 2 * ((m ^ 4) ^ 5 * D ^ 2 * (2 * t + 1))
      ≤ 4 * D ^ 2 * m ^ 20 * (t + 1) := Nat.le.intro h1
    _ ≤ 16 * D ^ 4 * m ^ 20 * (t + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4_16)
    _ = (2 * D * m ^ 5) ^ 4 * (t + 1) := by ring
    _ ≤ (2 * D * m ^ 5 + 1) ^ 4 * (t + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) 4)

private theorem gm_tijdeman_ok {D : ℕ} (_hD : 1 ≤ D) (Xn Yn : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (5 / 2 : ℝ) * (((2 * D * m ^ 5 + 1) ^ 4 : ℕ) : ℝ) +
        9 * (((405 * D ^ 4 + 18 * D * Xn * Yn + 2) * m ^ 4 : ℕ) * (Xn : ℝ)) *
          (((2 * D * m ^ 5 : ℕ) : ℝ) * (Yn : ℝ)) <
      (((405 * D ^ 4 + 18 * D * Xn * Yn + 2) * m ^ 4 : ℕ) : ℝ) ^ 5 := by
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 405 * D ^ 4 + 18 * D * Xn * Yn + 2 := ⟨_, rfl⟩
  rw [← hM0]
  have hM1 : 1 ≤ M0 := by omega
  have hconst : 405 * D ^ 4 + 36 * D * M0 * Xn * Yn < 2 * M0 ^ 5 := by
    have h25 : M0 ^ 2 ≤ M0 ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h3 : 405 * D ^ 4 ≤ M0 * (405 * D ^ 4) := Nat.le_mul_of_pos_left _ hM1
    have h4 : M0 ^ 2 = M0 * (405 * D ^ 4) + M0 * (18 * D * Xn * Yn) + 2 * M0 := by
      rw [sq]
      nth_rewrite 2 [hM0]
      ring
    have h5 : 36 * D * M0 * Xn * Yn = 2 * (M0 * (18 * D * Xn * Yn)) := by ring
    omega
  have h5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
  have h920 : m ^ 9 ≤ m ^ 20 := Nat.pow_le_pow_right hm (by norm_num)
  have a1 : (2 * D * m ^ 5 + 1) ^ 4 ≤ 81 * D ^ 4 * m ^ 20 := by
    have h1 : 2 * D * m ^ 5 + 1 ≤ 3 * D * m ^ 5 := by nlinarith
    calc (2 * D * m ^ 5 + 1) ^ 4 ≤ (3 * D * m ^ 5) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 81 * D ^ 4 * m ^ 20 := by ring
  have hnat : 5 * (2 * D * m ^ 5 + 1) ^ 4 +
      18 * (M0 * m ^ 4 * Xn) * (2 * D * m ^ 5 * Yn) < 2 * (M0 * m ^ 4) ^ 5 := by
    have e : 18 * (M0 * m ^ 4 * Xn) * (2 * D * m ^ 5 * Yn) =
        36 * D * M0 * Xn * Yn * m ^ 9 := by ring
    rw [e]
    calc 5 * (2 * D * m ^ 5 + 1) ^ 4 + 36 * D * M0 * Xn * Yn * m ^ 9
        ≤ 5 * (81 * D ^ 4 * m ^ 20) + 36 * D * M0 * Xn * Yn * m ^ 20 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ h920)
      _ = (405 * D ^ 4 + 36 * D * M0 * Xn * Yn) * m ^ 20 := by ring
      _ < 2 * M0 ^ 5 * m ^ 20 := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 * (M0 * m ^ 4) ^ 5 := by ring
  have hreal : (5 : ℝ) * (((2 * D * m ^ 5 + 1) ^ 4 : ℕ) : ℝ) +
      18 * (((M0 * m ^ 4 : ℕ) : ℝ) * (Xn : ℝ)) * (((2 * D * m ^ 5 : ℕ) : ℝ) * (Yn : ℝ)) <
      2 * (((M0 * m ^ 4 : ℕ) : ℝ)) ^ 5 := by
    exact_mod_cast hnat
  linarith

/-- Sequence of small polynomial values at `θ` produced by the pure `5 × 4` grid. -/
theorem gm_core_seq {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j))) :
    ∃ c W W' : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ c * m ^ 9 ∧
      polyLen P ≤ W ^ (m ^ 9) ∧ ‖aeval θ P‖ * 2 ^ (m ^ 20) ≤ (W' : ℝ) ^ (m ^ 9) := by
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℕ, δ' = max δ b.natDegree := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℕ, h' = max (max h (polyLen b)) 1 := ⟨_, rfl⟩
  have hbδ : b.natDegree ≤ δ' := by rw [hδ']; exact le_max_right _ _
  have hbh : polyLen b ≤ h' := by rw [hh']; exact (le_max_right _ _).trans (le_max_left _ _)
  have hh1 : 1 ≤ h' := by rw [hh']; exact le_max_right _ _
  have hδδ : δ ≤ δ' := by rw [hδ']; exact le_max_left _ _
  have hhh : h ≤ h' := by rw [hh']; exact (le_max_left _ _).trans (le_max_left _ _)
  have hgE' : ∀ i j, Rep θ β b 1 δ' h' (Complex.exp (x i * y j)) :=
    fun i j => (hgE i j).mono hδδ hhh
  obtain ⟨k0, -⟩ : ∃ k0 : Fin D, True := ⟨⟨0, hD⟩, trivial⟩
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  obtain ⟨Θn, hΘn⟩ : ∃ Θn : ℕ, Θn = ⌈‖θ‖⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Xn, hXn⟩ : ∃ Xn : ℕ, Xn = ⌈∑ i, ‖x i‖⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Yn, hYn⟩ : ∃ Yn : ℕ, Yn = ⌈∑ j, ‖y j‖⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρn, hρn⟩ : ∃ ρn : ℕ, ρn = ⌈(∑ j, ‖β j‖) / ‖β k0‖⌉₊ := ⟨_, rfl⟩
  have hΘ1 : 1 ≤ Θn := by omega
  have hΘ : ‖θ‖ ≤ (Θn : ℝ) := by rw [hΘn]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hX1 : 1 ≤ Xn := by omega
  have hX : ∑ i, ‖x i‖ ≤ (Xn : ℝ) := by
    rw [hXn]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hY : ∑ j, ‖y j‖ ≤ (Yn : ℝ) := by rw [hYn]; exact Nat.le_ceil _
  have hρ : ∑ j, ‖β j‖ ≤ (ρn : ℝ) * ‖β k0‖ := by
    have hpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
    exact (div_le_iff₀ hpos).mp (by rw [hρn]; exact Nat.le_ceil _)
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 405 * D ^ 4 + 18 * D * Xn * Yn + 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M0 := by omega
  obtain ⟨W, hW⟩ := ebn_gmLenBound hD δ' h' M0
  obtain ⟨W', hW'⟩ := ebn_gmFinalNat hD δ' h' Θn Xn Yn ρn M0
  refine ⟨2 * D * δ' * (40 * D * M0), W, W', fun m hm => ?_⟩
  have hS0 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm
  have hS01 : m ^ 4 ≤ M0 * m ^ 4 := Nat.le_mul_of_pos_left _ hM1
  have htij := gm_tijdeman_ok hD Xn Yn hm
  rw [← hM0] at htij
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := gm_core_step hθ hx hy hD hb hβ hbδ hbh hh1 hgE'
    hΘ1 hΘ hX1 hX hY k0 hρ hS0 hS01 (gm_count_ok hD m _) htij
  refine ⟨P, hPne, ?_, hPlen.trans (hW m hm), ?_⟩
  · calc P.natDegree ≤ 2 * D * δ' * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) := hPdeg
      _ ≤ 2 * D * δ' * ((40 * D * M0) * m ^ 9) :=
          Nat.mul_le_mul_left _ (gmParamT_le D M0 hm)
      _ = 2 * D * δ' * (40 * D * M0) * m ^ 9 := by ring
  · have hm20 : (m ^ 4) ^ 5 = m ^ 20 := by ring
    rw [hm20] at hPnorm
    exact hPnorm.trans (by exact_mod_cast hW' m hm)

/-- Waldschmidt's pure-exponential `𝔾_m⁴` (`5 × 4`, `20 > 18`, `L₀ = 0`) small-transcendence-degree
engine: if `x : Fin 5 → ℂ` and `y : Fin 4 → ℂ` are each `ℚ`-linearly independent, then for no
`α : ℂ` are the twenty pure exponentials `Complex.exp (x i * y j)` all algebraic over `ℚ⟮α⟯`. -/
theorem gm_trdeg_two_five_four {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) (α : ℂ) :
    ¬ ∀ (i : Fin 5) (j : Fin 4), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j)) := by
  intro hEa
  by_cases hα : Transcendental ℚ α
  · obtain ⟨D, β, b, δ, h, hD, hb, hβ, hrep⟩ :=
      exists_package hα (fun q : Fin 5 × Fin 4 => Complex.exp (x q.1 * y q.2))
        (fun q => hEa q.1 q.2)
    exact gelfond_contradiction hα
      (gm_core_seq hα hx hy hD hb hβ (fun i j => hrep (i, j)))
  · have hαalg : IsAlgebraic ℚ α := not_not.mp hα
    have _ : Algebra.IsAlgebraic ℚ ℚ⟮α⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hαalg.isIntegral
    have hx2 : LinearIndependent ℚ (fun i : Fin 2 => x (Fin.castLE (by decide) i)) :=
      hx.comp _ (Fin.castLE_injective _)
    have hy3 : LinearIndependent ℚ (fun j : Fin 3 => y (Fin.castLE (by decide) j)) :=
      hy.comp _ (Fin.castLE_injective _)
    obtain ⟨i, j, hij⟩ := PiTower.SixExponentials.t1_4a _ _ hx2 hy3
    exact hij ((hEa _ _).restrictScalars ℚ)

end PureGmFiveFourEngine

/-! ## Section 2: Unified `ℤ`-Sumset Master Combinator & Four Parametric Power-Family Engines -/

/-- Complex lift of real transcendence over `ℚ`. -/
theorem transcendental_complex_of_real {θ : ℝ} (hθ : Transcendental ℚ θ) :
    Transcendental ℚ ((θ : ℝ) : ℂ) :=
  (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr hθ

/-- Every rational `q : ℚ` is algebraic over every simple extension `ℚ⟮α⟯` (`α : ℂ`). -/
theorem isAlgebraic_ratCast_over_simple_adjoin (q : ℚ) (α : ℂ) :
    IsAlgebraic ℚ⟮α⟯ ((q : ℝ) : ℂ) := by
  have hq : ((q : ℝ) : ℂ) = algebraMap ℚ⟮α⟯ ℂ (algebraMap ℚ ℚ⟮α⟯ q) := by simp
  rw [hq]
  exact isAlgebraic_algebraMap _

/-- General `zpow` `ℚ`-linear independence in `ℂ`: for any `t : ℂ` transcendental over `ℚ`,
any nonzero scalar `c : ℂ`, and any injective integer exponent map `s : Fin n → ℤ`, the family
`i ↦ c * t ^ (s i)` is `ℚ`-linearly independent. -/
theorem linearIndependent_mul_zpow_of_transcendental {t c : ℂ} (ht : Transcendental ℚ t)
    (hc : c ≠ 0) {n : ℕ} {s : Fin n → ℤ} (hs : Function.Injective s) :
    LinearIndependent ℚ (fun i : Fin n => c * t ^ (s i)) := by
  have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ isAlgebraic_zero)
  let B : ℕ := ∑ i : Fin n, (s i).natAbs
  have hnonneg : ∀ i : Fin n, 0 ≤ s i + (B : ℤ) := by
    intro i
    have hle : (s i).natAbs ≤ B :=
      Finset.single_le_sum (f := fun j : Fin n => (s j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have habs : -((s i).natAbs : ℤ) ≤ s i := neg_le_of_abs_le (by exact_mod_cast le_rfl)
    omega
  have hlt : ∀ i : Fin n, (s i + (B : ℤ)).toNat < 2 * B + 1 := by
    intro i
    have hle : (s i).natAbs ≤ B :=
      Finset.single_le_sum (f := fun j : Fin n => (s j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have habs : s i ≤ ((s i).natAbs : ℤ) := le_of_abs_le (by exact_mod_cast le_rfl)
    omega
  let e : Fin n → Fin (2 * B + 1) := fun i => ⟨(s i + (B : ℤ)).toNat, hlt i⟩
  have he_cast : ∀ i : Fin n, ((e i : ℕ) : ℤ) = s i + (B : ℤ) := fun i =>
    Int.toNat_of_nonneg (hnonneg i)
  have he_inj : Function.Injective e := by
    intro i j hij
    have h1 : ((e i : ℕ) : ℤ) = ((e j : ℕ) : ℤ) := by
      exact_mod_cast congrArg Fin.val hij
    rw [he_cast i, he_cast j] at h1
    exact hs (add_right_cancel h1)
  have hpow : LinearIndependent ℚ (fun i : Fin n => t ^ (e i : ℕ)) :=
    (PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental ht (2 * B + 1)).comp e he_inj
  have hscale_ne : c * (t ^ (B : ℤ))⁻¹ ≠ 0 :=
    mul_ne_zero hc (inv_ne_zero (zpow_ne_zero B ht0))
  have hscaled := hpow.map' (LinearMap.mulLeft ℚ (c * (t ^ (B : ℤ))⁻¹))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hscale_ne))
  convert hscaled using 1
  funext i
  simp only [Function.comp_apply, LinearMap.mulLeft_apply]
  have hz : t ^ (e i : ℕ) = t ^ (s i) * t ^ (B : ℤ) := by
    rw [← zpow_natCast, he_cast i, zpow_add₀ ht0]
  rw [hz]
  have htb : t ^ (B : ℤ) ≠ 0 := zpow_ne_zero B ht0
  exact (calc c * (t ^ (B : ℤ))⁻¹ * (t ^ (s i) * t ^ (B : ℤ))
      = c * t ^ (s i) * (t ^ (B : ℤ))⁻¹ * t ^ (B : ℤ) := by ring
    _ = c * t ^ (s i) := inv_mul_cancel_right₀ htb _).symm

/-- Master `5 × 4` `ℤ`-sumset theorem: for any `θ : ℝ` transcendental over `ℚ`, any nonzero `c : ℝ`,
any injective `a : Fin 5 → ℤ` and `b : Fin 4 → ℤ`, and any `α : ℂ`, the twenty pure real
exponentials `Real.exp (c * θ ^ (a i + b j))` cannot all be algebraic over `ℚ⟮α⟯`. -/
theorem exp_zpow_sumset_five_four_not_all_algebraic_over
    {θ : ℝ} (hθ : Transcendental ℚ θ) {c : ℝ} (hc : c ≠ 0)
    {a : Fin 5 → ℤ} {b : Fin 4 → ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b) (α : ℂ) :
    ¬ ∀ (i : Fin 5) (j : Fin 4),
      IsAlgebraic ℚ⟮α⟯ ((Real.exp (c * θ ^ (a i + b j)) : ℝ) : ℂ) := by
  intro hAll
  have hθ0 : θ ≠ 0 := fun h0 => hθ (h0 ▸ isAlgebraic_zero)
  have hθC : Transcendental ℚ ((θ : ℝ) : ℂ) := transcendental_complex_of_real hθ
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let x : Fin 5 → ℂ := fun i => (1 : ℂ) * ((θ : ℝ) : ℂ) ^ (a i)
  let y : Fin 4 → ℂ := fun j => ((c : ℝ) : ℂ) * ((θ : ℝ) : ℂ) ^ (b j)
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental hθC one_ne_zero ha
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental hθC hcC hb
  refine gm_trdeg_two_five_four hx hy α (fun i j => ?_)
  have hexp : Complex.exp (x i * y j) =
      ((Real.exp (c * θ ^ (a i + b j)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [x, y]
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, one_mul,
      zpow_add₀ hθ0 (a i) (b j)]
    push_cast
    ring
  rw [hexp]
  exact hAll i j

/-- Master rational-dropout combinator over `ℚ⟮α⟯`: if every grid entry `Real.exp (c * θ ^ (a i + b j))`
either lies in `f '' I` or is rational, then at least one `f k` (`k ∈ I`) is transcendental over
`ℚ⟮α⟯` for every `α : ℂ`. -/
theorem exists_transcendental_over_simple_adjoin_of_sumset {ι : Type*}
    {θ : ℝ} (hθ : Transcendental ℚ θ) {c : ℝ} (hc : c ≠ 0)
    {a : Fin 5 → ℤ} {b : Fin 4 → ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (f : ι → ℝ) (I : Finset ι)
    (hcover : ∀ (i : Fin 5) (j : Fin 4),
      (∃ k ∈ I, Real.exp (c * θ ^ (a i + b j)) = f k) ∨
      (∃ q : ℚ, Real.exp (c * θ ^ (a i + b j)) = (q : ℝ)))
    (α : ℂ) :
    ∃ k ∈ I, Transcendental ℚ⟮α⟯ ((f k : ℝ) : ℂ) := by
  by_contra hcon
  push Not at hcon
  refine exp_zpow_sumset_five_four_not_all_algebraic_over hθ hc ha hb α (fun i j => ?_)
  rcases hcover i j with ⟨k, hk, hfk⟩ | ⟨q, hq⟩
  · rw [hfk]
    exact not_not.mp (hcon k hk)
  · rw [hq]
    exact isAlgebraic_ratCast_over_simple_adjoin q α

private theorem real_pair_algIndep_and_ne_of_transcendental {a b : ℝ}
    (ha : Transcendental ℚ ((a : ℝ) : ℂ))
    (hb : Transcendental ℚ⟮((a : ℝ) : ℂ)⟯ ((b : ℝ) : ℂ)) :
    a ≠ b ∧ AlgebraicIndependent ℚ ![a, b] := by
  have hindC := PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental ha hb
  let ιR : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hinj : Function.Injective ιR := Complex.ofReal_injective
  have hindR : AlgebraicIndependent ℚ ![a, b] := by
    rw [← AlgHom.algebraicIndependent_iff ιR hinj]
    convert hindC using 1
    funext idx
    fin_cases idx <;> rfl
  refine ⟨?_, hindR⟩
  intro hab
  subst hab
  exact hb (isAlgebraic_algebraMap (R := ℚ⟮((a : ℝ) : ℂ)⟯) (A := ℂ)
    ⟨((a : ℝ) : ℂ), IntermediateField.mem_adjoin_simple_self ℚ _⟩)

/-- Master two-step combinator: if for every `α : ℂ` some `f k` (`k ∈ I`) is transcendental over
`ℚ⟮α⟯`, then `I` contains a distinct pair `i ≠ j` with `![f i, f j]` algebraically independent
over `ℚ`. -/
theorem exists_algIndep_pair_of_forall_simple_adjoin {ι : Type*}
    {f : ι → ℝ} {I : Finset ι}
    (htr : ∀ α : ℂ, ∃ k ∈ I, Transcendental ℚ⟮α⟯ ((f k : ℝ) : ℂ)) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ AlgebraicIndependent ℚ ![f i, f j] := by
  obtain ⟨i, hi, htr_i0⟩ := htr 0
  have htr_i : Transcendental ℚ ((f i : ℝ) : ℂ) :=
    Transcendental.of_tower_top ℚ htr_i0
  obtain ⟨j, hj, htr_j⟩ := htr ((f i : ℝ) : ℂ)
  obtain ⟨hne, hind⟩ := real_pair_algIndep_and_ne_of_transcendental htr_i htr_j
  exact ⟨i, hi, j, hj, fun hij => hne (hij ▸ rfl), hind⟩

/-- Master `trdeg ≥ 2` lift from an algebraically independent pair indexed by `I` into any ambient
generator set `T : Set ℝ` containing `f '' I`. -/
theorem two_le_trdeg_adjoin_of_exists_algIndep_pair {ι : Type*}
    {f : ι → ℝ} {I : Finset ι} {T : Set ℝ}
    (hpair : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ AlgebraicIndependent ℚ ![f i, f j])
    (hmem : ∀ k ∈ I, f k ∈ T) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) := by
  obtain ⟨i, hi, j, hj, _, hind⟩ := hpair
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (hmem i hi) (hmem j hj) hind

private theorem log_rat_ne_zero {q : ℚ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    Real.log (q : ℝ) ≠ 0 := by
  have hq0R : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq0
  have hq1R : (q : ℝ) ≠ 1 := by exact_mod_cast hq1
  rcases lt_or_gt_of_ne hq1R with hlt | hgt
  · exact (Real.log_neg hq0R hlt).ne
  · exact (Real.log_pos hgt).ne'

private def gridNat5 : Fin 5 → ℤ := ![0, 1, 2, 3, 4]
private def gridPos4 : Fin 4 → ℤ := ![1, 2, 3, 4]
private def gridNat4 : Fin 4 → ℤ := ![0, 1, 2, 3]

/-- Canonical centered 5-element exponent grid `![-2, -1, 0, 1, 2]`. -/
def centeredGridA : Fin 5 → ℤ := ![-2, -1, 0, 1, 2]

/-- Canonical centered 4-element exponent grid `![-1, 0, 1, 2]`. -/
def centeredGridB : Fin 4 → ℤ := ![-1, 0, 1, 2]

private theorem injective_gridNat5 : Function.Injective gridNat5 := by
  intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [gridNat5]

private theorem injective_gridPos4 : Function.Injective gridPos4 := by
  intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [gridPos4]

private theorem injective_gridNat4 : Function.Injective gridNat4 := by
  intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [gridNat4]

private theorem injective_centeredGridA : Function.Injective centeredGridA := by
  intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [centeredGridA]

private theorem injective_centeredGridB : Function.Injective centeredGridB := by
  intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [centeredGridB]

/-- **Parametric Engine 1 (`exists_algIndep_pair`):** For any `θ : ℝ` transcendental over `ℚ` and
any nonzero `c : ℝ`, at least two of `Real.exp (c * θ ^ k)` (`1 ≤ k ≤ 8`) are algebraically
independent over `ℚ`. -/
theorem pure_gm54_exp_powers_eight_exists_algIndep_pair
    {θ : ℝ} (hθ : Transcendental ℚ θ) {c : ℝ} (hc : c ≠ 0) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![Real.exp (c * θ ^ i), Real.exp (c * θ ^ j)] := by
  refine exists_algIndep_pair_of_forall_simple_adjoin
    (exists_transcendental_over_simple_adjoin_of_sumset hθ hc
      injective_gridNat5 injective_gridPos4
      (fun k : ℕ => Real.exp (c * θ ^ k)) ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) ?_)
  intro i j
  left
  have hsum : gridNat5 i + gridPos4 j ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ) := by
    revert i j; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsum
  rcases hsum with h | h | h | h | h | h | h | h
  · exact ⟨1, by simp, by rw [h]; norm_cast⟩
  · exact ⟨2, by simp, by rw [h]; norm_cast⟩
  · exact ⟨3, by simp, by rw [h]; norm_cast⟩
  · exact ⟨4, by simp, by rw [h]; norm_cast⟩
  · exact ⟨5, by simp, by rw [h]; norm_cast⟩
  · exact ⟨6, by simp, by rw [h]; norm_cast⟩
  · exact ⟨7, by simp, by rw [h]; norm_cast⟩
  · exact ⟨8, by simp, by rw [h]; norm_cast⟩

/-- **Parametric Engine 1 (`pure_gm54_exp_powers_eight`):** For any `θ : ℝ` transcendental over `ℚ`
and any `c : ℝ` (`c ≠ 0`), `2 ≤ trdeg_ℚ ℚ(exp(c * θ), exp(c * θ^2), ..., exp(c * θ^8))`. -/
theorem pure_gm54_exp_powers_eight
    {θ : ℝ} (hθ : Transcendental ℚ θ) {c : ℝ} (hc : c ≠ 0) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp (c * θ),
       Real.exp (c * θ ^ 2),
       Real.exp (c * θ ^ 3),
       Real.exp (c * θ ^ 4),
       Real.exp (c * θ ^ 5),
       Real.exp (c * θ ^ 6),
       Real.exp (c * θ ^ 7),
       Real.exp (c * θ ^ 8)}) := by
  refine two_le_trdeg_adjoin_of_exists_algIndep_pair
    (pure_gm54_exp_powers_eight_exists_algIndep_pair hθ hc) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Parametric Engine 2 (`exists_algIndep_pair`):** For any `θ : ℝ` transcendental over `ℚ` and
any rational `q : ℚ` (`0 < q`, `q ≠ 1`), at least two of the 7 pure powers `(q : ℝ) ^ (θ ^ k)`
(`1 ≤ k ≤ 7`) are algebraically independent over `ℚ` (`(q : ℝ) ^ (θ ^ 0) = q ∈ ℚ` drops out). -/
theorem pure_gm54_rat_base_powers_seven_exists_algIndep_pair
    {θ : ℝ} (hθ : Transcendental ℚ θ) {q : ℚ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![(q : ℝ) ^ (θ ^ i), (q : ℝ) ^ (θ ^ j)] := by
  have hq0R : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq0
  refine exists_algIndep_pair_of_forall_simple_adjoin
    (exists_transcendental_over_simple_adjoin_of_sumset hθ (log_rat_ne_zero hq0 hq1)
      injective_gridNat5 injective_gridNat4
      (fun k : ℕ => (q : ℝ) ^ (θ ^ k)) ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) ?_)
  intro i j
  have hsum : gridNat5 i + gridNat4 j ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
    revert i j; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsum
  rcases hsum with h | h | h | h | h | h | h | h
  · right
    exact ⟨q, by rw [h, zpow_zero, mul_one, Real.exp_log hq0R]⟩
  · left; exact ⟨1, by simp, by rw [h, zpow_one, pow_one, ← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨2, by simp, by rw [h]; norm_cast; rw [← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨3, by simp, by rw [h]; norm_cast; rw [← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨4, by simp, by rw [h]; norm_cast; rw [← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨5, by simp, by rw [h]; norm_cast; rw [← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨6, by simp, by rw [h]; norm_cast; rw [← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨7, by simp, by rw [h]; norm_cast; rw [← Real.rpow_def_of_pos hq0R]⟩

/-- **Parametric Engine 2 (`pure_gm54_rat_base_powers_seven`):** For any `θ : ℝ` transcendental
over `ℚ` and any rational `q : ℚ` (`0 < q`, `q ≠ 1`), only 7 values give
`2 ≤ trdeg_ℚ ℚ(q^θ, q^(θ^2), ..., q^(θ^7))`. -/
theorem pure_gm54_rat_base_powers_seven
    {θ : ℝ} (hθ : Transcendental ℚ θ) {q : ℚ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(q : ℝ) ^ θ,
       (q : ℝ) ^ (θ ^ 2),
       (q : ℝ) ^ (θ ^ 3),
       (q : ℝ) ^ (θ ^ 4),
       (q : ℝ) ^ (θ ^ 5),
       (q : ℝ) ^ (θ ^ 6),
       (q : ℝ) ^ (θ ^ 7)}) := by
  refine two_le_trdeg_adjoin_of_exists_algIndep_pair
    (pure_gm54_rat_base_powers_seven_exists_algIndep_pair hθ hq0 hq1) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Parametric Engine 3a (General Dual-Rational Exponential Form — `exists_algIndep_pair`):**
When both `Real.exp c ∈ ℚ` and `Real.exp (c * θ) ∈ ℚ` (`Transcendental ℚ θ`, `c ≠ 0`), both the
exponent-`0` and exponent-`1` entries drop out, so at least two of the 6 values
`Real.exp (c * θ ^ (k + 1))` (`1 ≤ k ≤ 6`) are algebraically independent over `ℚ`. -/
theorem pure_gm54_dual_rat_exp_powers_six_exists_algIndep_pair
    {θ c : ℝ} (hθ : Transcendental ℚ θ) (hc : c ≠ 0)
    (hc_rat : ∃ r : ℚ, Real.exp c = (r : ℝ))
    (hcθ_rat : ∃ N : ℚ, Real.exp (c * θ) = (N : ℝ)) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ
          ![Real.exp (c * θ ^ (i + 1)), Real.exp (c * θ ^ (j + 1))] := by
  refine exists_algIndep_pair_of_forall_simple_adjoin
    (exists_transcendental_over_simple_adjoin_of_sumset hθ hc
      injective_gridNat5 injective_gridNat4
      (fun k : ℕ => Real.exp (c * θ ^ (k + 1))) ({1, 2, 3, 4, 5, 6} : Finset ℕ) ?_)
  intro i j
  have hsum : gridNat5 i + gridNat4 j ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
    revert i j; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsum
  rcases hsum with h | h | h | h | h | h | h | h
  · right
    obtain ⟨r, hr⟩ := hc_rat
    exact ⟨r, by rw [h, zpow_zero, mul_one, hr]⟩
  · right
    obtain ⟨N, hN⟩ := hcθ_rat
    exact ⟨N, by rw [h, zpow_one, hN]⟩
  · left; exact ⟨1, by simp, by rw [h]; norm_cast⟩
  · left; exact ⟨2, by simp, by rw [h]; norm_cast⟩
  · left; exact ⟨3, by simp, by rw [h]; norm_cast⟩
  · left; exact ⟨4, by simp, by rw [h]; norm_cast⟩
  · left; exact ⟨5, by simp, by rw [h]; norm_cast⟩
  · left; exact ⟨6, by simp, by rw [h]; norm_cast⟩

/-- **Parametric Engine 3a (`pure_gm54_dual_rat_exp_powers_six`):** General exponential form of
the 6-value dual-rational drop-out theorem: `2 ≤ trdeg_ℚ ℚ(exp(c * θ^2), ..., exp(c * θ^7))`. -/
theorem pure_gm54_dual_rat_exp_powers_six
    {θ c : ℝ} (hθ : Transcendental ℚ θ) (hc : c ≠ 0)
    (hc_rat : ∃ r : ℚ, Real.exp c = (r : ℝ))
    (hcθ_rat : ∃ N : ℚ, Real.exp (c * θ) = (N : ℝ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp (c * θ ^ 2),
       Real.exp (c * θ ^ 3),
       Real.exp (c * θ ^ 4),
       Real.exp (c * θ ^ 5),
       Real.exp (c * θ ^ 6),
       Real.exp (c * θ ^ 7)}) := by
  refine two_le_trdeg_adjoin_of_exists_algIndep_pair
    (pure_gm54_dual_rat_exp_powers_six_exists_algIndep_pair hθ hc hc_rat hcθ_rat) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Parametric Engine 3b (`exists_algIndep_pair`):** When `c = log r` and `θ = log N / log r`
is transcendental over `ℚ` (`0 < r`, `r ≠ 1`, `0 < N` in `ℚ`), at least two of the 6 pure powers
`(N : ℝ) ^ (θ ^ k)` (`1 ≤ k ≤ 6`) are algebraically independent over `ℚ`. -/
theorem pure_gm54_dual_rat_powers_six_exists_algIndep_pair
    {r N : ℚ} (hr0 : 0 < r) (hr1 : r ≠ 1) (hN0 : 0 < N)
    {θ : ℝ} (hθ : Transcendental ℚ θ)
    (hθ_eq : θ = Real.log (N : ℝ) / Real.log (r : ℝ)) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![(N : ℝ) ^ (θ ^ i), (N : ℝ) ^ (θ ^ j)] := by
  have hr0R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr0
  have hN0R : (0 : ℝ) < (N : ℝ) := Rat.cast_pos.mpr hN0
  have hlogr : Real.log (r : ℝ) ≠ 0 := log_rat_ne_zero hr0 hr1
  have hcθ : Real.log (r : ℝ) * θ = Real.log (N : ℝ) := by
    rw [hθ_eq, mul_div_cancel₀ _ hlogr]
  obtain ⟨i, hi, j, hj, hij, hind⟩ :=
    pure_gm54_dual_rat_exp_powers_six_exists_algIndep_pair hθ hlogr
      ⟨r, Real.exp_log hr0R⟩ ⟨N, by rw [hcθ, Real.exp_log hN0R]⟩
  have hrew : ∀ k : ℕ, Real.exp (Real.log (r : ℝ) * θ ^ (k + 1)) = (N : ℝ) ^ (θ ^ k) := by
    intro k
    rw [Real.rpow_def_of_pos hN0R, ← hcθ]
    congr 1; ring
  refine ⟨i, hi, j, hj, hij, ?_⟩
  simpa only [hrew] using hind

/-- **Parametric Engine 3b (`pure_gm54_dual_rat_powers_six`):** When both `exp(c) = r ∈ ℚ` and
`exp(c * θ) = N ∈ ℚ` (`c = log r`, `θ = log N / log r` transcendental over `ℚ`), only 6 values
`{(N : ℝ)^θ, (N : ℝ)^(θ^2), ..., (N : ℝ)^(θ^6)}` give `2 ≤ trdeg_ℚ`. -/
theorem pure_gm54_dual_rat_powers_six
    {r N : ℚ} (hr0 : 0 < r) (hr1 : r ≠ 1) (hN0 : 0 < N)
    {θ : ℝ} (hθ : Transcendental ℚ θ)
    (hθ_eq : θ = Real.log (N : ℝ) / Real.log (r : ℝ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(N : ℝ) ^ θ,
       (N : ℝ) ^ (θ ^ 2),
       (N : ℝ) ^ (θ ^ 3),
       (N : ℝ) ^ (θ ^ 4),
       (N : ℝ) ^ (θ ^ 5),
       (N : ℝ) ^ (θ ^ 6)}) := by
  refine two_le_trdeg_adjoin_of_exists_algIndep_pair
    (pure_gm54_dual_rat_powers_six_exists_algIndep_pair hr0 hr1 hN0 hθ hθ_eq) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Parametric Engine 4 (`exists_algIndep_pair`):** Evaluating `gm_trdeg_two_five_four` on the
centered scaled grids `A_m = ![-2m, -m, 0, m, 2m]` and `B_m = ![-m, 0, m, 2m]` (`m ≠ 0`) for
`(q : ℝ) ^ (θ ^ n)` drops `0 ↦ q ∈ ℚ` and yields an algebraically independent pair inside the
7-element index set `{-3m, -2m, -m, m, 2m, 3m, 4m}`. -/
theorem pure_gm54_centered_rat_powers_seven_exists_algIndep_pair
    {θ : ℝ} (hθ : Transcendental ℚ θ) {q : ℚ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {m : ℤ} (hm : m ≠ 0) :
    ∃ i ∈ ({-3 * m, -2 * m, -m, m, 2 * m, 3 * m, 4 * m} : Finset ℤ),
      ∃ j ∈ ({-3 * m, -2 * m, -m, m, 2 * m, 3 * m, 4 * m} : Finset ℤ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![(q : ℝ) ^ (θ ^ i), (q : ℝ) ^ (θ ^ j)] := by
  have hq0R : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq0
  have ha : Function.Injective (fun i : Fin 5 => centeredGridA i * m) :=
    fun _ _ h => injective_centeredGridA (mul_right_cancel₀ hm h)
  have hb : Function.Injective (fun j : Fin 4 => centeredGridB j * m) :=
    fun _ _ h => injective_centeredGridB (mul_right_cancel₀ hm h)
  refine exists_algIndep_pair_of_forall_simple_adjoin
    (exists_transcendental_over_simple_adjoin_of_sumset hθ (log_rat_ne_zero hq0 hq1) ha hb
      (fun n : ℤ => (q : ℝ) ^ (θ ^ n))
      ({-3 * m, -2 * m, -m, m, 2 * m, 3 * m, 4 * m} : Finset ℤ) ?_)
  intro i j
  have hij : centeredGridA i + centeredGridB j ∈ ({0, -3, -2, -1, 1, 2, 3, 4} : Finset ℤ) := by
    revert i j; decide
  have hfac : centeredGridA i * m + centeredGridB j * m =
      (centeredGridA i + centeredGridB j) * m := by ring
  rw [hfac]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hij
  rcases hij with h | h | h | h | h | h | h | h
  · right
    exact ⟨q, by rw [h, zero_mul, zpow_zero, mul_one, Real.exp_log hq0R]⟩
  · left; exact ⟨-3 * m, by simp, by rw [h, ← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨-2 * m, by simp, by rw [h, ← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨-m, by simp, by rw [h, neg_one_mul, ← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨m, by simp, by rw [h, one_mul, ← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨2 * m, by simp, by rw [h, ← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨3 * m, by simp, by rw [h, ← Real.rpow_def_of_pos hq0R]⟩
  · left; exact ⟨4 * m, by simp, by rw [h, ← Real.rpow_def_of_pos hq0R]⟩

/-- **Parametric Engine 4 (`pure_gm54_centered_rat_powers_seven`):** Centered `A = ![-2,-1,0,1,2]`,
`B = ![-1,0,1,2]` scaled by `m ≠ 0` gives `2 ≤ trdeg_ℚ` on the 7 pure values
`{q^(θ^(-3m)), q^(θ^(-2m)), q^(θ^(-m)), q^(θ^m), q^(θ^(2m)), q^(θ^(3m)), q^(θ^(4m))}`. -/
theorem pure_gm54_centered_rat_powers_seven
    {θ : ℝ} (hθ : Transcendental ℚ θ) {q : ℚ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {m : ℤ} (hm : m ≠ 0) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(q : ℝ) ^ (θ ^ (-3 * m)),
       (q : ℝ) ^ (θ ^ (-2 * m)),
       (q : ℝ) ^ (θ ^ (-m)),
       (q : ℝ) ^ (θ ^ m),
       (q : ℝ) ^ (θ ^ (2 * m)),
       (q : ℝ) ^ (θ ^ (3 * m)),
       (q : ℝ) ^ (θ ^ (4 * m))}) := by
  refine two_le_trdeg_adjoin_of_exists_algIndep_pair
    (pure_gm54_centered_rat_powers_seven_exists_algIndep_pair hθ hq0 hq1 hm) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## Section 3: Uniform Corollaries Across All Ten Exponential-Power Families -/

private theorem trdeg_adjoin_congr {S₁ S₂ : Set ℝ}
    (h : 2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₁)) (hS : S₁ = S₂) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) :=
  hS ▸ h

/-- **Family 1 (`{π^π, π^(π^2), ..., π^(π^8)}` excluding `π`):** Unconditional `trdeg_ℚ ≥ 2`. -/
theorem two_le_trdeg_pure_pi_pow_pi_powers_eight :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi ^ Real.pi, Real.pi ^ (Real.pi ^ 2), Real.pi ^ (Real.pi ^ 3),
       Real.pi ^ (Real.pi ^ 4), Real.pi ^ (Real.pi ^ 5), Real.pi ^ (Real.pi ^ 6),
       Real.pi ^ (Real.pi ^ 7), Real.pi ^ (Real.pi ^ 8)}) := by
  refine trdeg_adjoin_congr (pure_gm54_exp_powers_eight
    PiTower.transcendental_pi PiTower.PiTowerTrdegTwo.log_pi_ne_zero) ?_
  simp only [← Real.rpow_def_of_pos Real.pi_pos]

/-- **Family 2 (`{e^π, e^(π^2), ..., e^(π^8)}` excluding `e, π`):** Unconditional `trdeg_ℚ ≥ 2`. -/
theorem two_le_trdeg_pure_exp_pi_powers_eight :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp Real.pi, Real.exp (Real.pi ^ 2), Real.exp (Real.pi ^ 3),
       Real.exp (Real.pi ^ 4), Real.exp (Real.pi ^ 5), Real.exp (Real.pi ^ 6),
       Real.exp (Real.pi ^ 7), Real.exp (Real.pi ^ 8)}) := by
  refine trdeg_adjoin_congr (pure_gm54_exp_powers_eight
    PiTower.transcendental_pi (one_ne_zero : (1 : ℝ) ≠ 0)) ?_
  simp only [one_mul]

/-- **Family 3 (`{e^e, e^(e^2), ..., e^(e^8)}` excluding `e`):** Unconditional `trdeg_ℚ ≥ 2`. -/
theorem two_le_trdeg_pure_exp_e_powers_eight :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp (Real.exp 1), Real.exp (Real.exp 1 ^ 2), Real.exp (Real.exp 1 ^ 3),
       Real.exp (Real.exp 1 ^ 4), Real.exp (Real.exp 1 ^ 5), Real.exp (Real.exp 1 ^ 6),
       Real.exp (Real.exp 1 ^ 7), Real.exp (Real.exp 1 ^ 8)}) := by
  refine trdeg_adjoin_congr (pure_gm54_exp_powers_eight
    PiTower.transcendental_exp_one (one_ne_zero : (1 : ℝ) ≠ 0)) ?_
  simp only [one_mul]

/-- **Family 4 (`{2^e, 2^(e^2), ..., 2^(e^7)}` — 7 values):** Unconditional `trdeg_ℚ ≥ 2`. -/
theorem two_le_trdeg_pure_two_pow_e_powers_seven :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.exp 1, (2 : ℝ) ^ (Real.exp 1 ^ 2), (2 : ℝ) ^ (Real.exp 1 ^ 3),
       (2 : ℝ) ^ (Real.exp 1 ^ 4), (2 : ℝ) ^ (Real.exp 1 ^ 5), (2 : ℝ) ^ (Real.exp 1 ^ 6),
       (2 : ℝ) ^ (Real.exp 1 ^ 7)}) := by
  refine trdeg_adjoin_congr (pure_gm54_rat_base_powers_seven
    PiTower.transcendental_exp_one (q := 2) (by norm_num) (by norm_num)) ?_
  simp only [Rat.cast_ofNat]

/-- **Family 5 (`{2^(e^π), 2^(e^(2π)), ..., 2^(e^(7π))}` — 7 values):** Unconditional `trdeg_ℚ ≥ 2`. -/
theorem two_le_trdeg_pure_two_pow_exp_mul_pi_seven :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.exp Real.pi, (2 : ℝ) ^ Real.exp (2 * Real.pi),
       (2 : ℝ) ^ Real.exp (3 * Real.pi), (2 : ℝ) ^ Real.exp (4 * Real.pi),
       (2 : ℝ) ^ Real.exp (5 * Real.pi), (2 : ℝ) ^ Real.exp (6 * Real.pi),
       (2 : ℝ) ^ Real.exp (7 * Real.pi)}) := by
  have hpow : ∀ k : ℕ, Real.exp Real.pi ^ k = Real.exp ((k : ℝ) * Real.pi) :=
    fun k => (Real.exp_nat_mul Real.pi k).symm
  refine trdeg_adjoin_congr (pure_gm54_rat_base_powers_seven
    PiTower.transcendental_exp_pi (q := 2) (by norm_num) (by norm_num)) ?_
  simp only [Rat.cast_ofNat, hpow, Nat.cast_ofNat]

/-- **Family 6 (`{e^(π e^π), e^(π e^(2π)), ..., e^(π e^(8π))}` excluding `e^π`):**
Unconditional `trdeg_ℚ ≥ 2`. -/
theorem two_le_trdeg_pure_exp_pi_mul_exp_mul_pi_eight :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp (Real.pi * Real.exp Real.pi), Real.exp (Real.pi * Real.exp (2 * Real.pi)),
       Real.exp (Real.pi * Real.exp (3 * Real.pi)), Real.exp (Real.pi * Real.exp (4 * Real.pi)),
       Real.exp (Real.pi * Real.exp (5 * Real.pi)), Real.exp (Real.pi * Real.exp (6 * Real.pi)),
       Real.exp (Real.pi * Real.exp (7 * Real.pi)), Real.exp (Real.pi * Real.exp (8 * Real.pi))}) := by
  have hpow : ∀ k : ℕ, Real.exp Real.pi ^ k = Real.exp ((k : ℝ) * Real.pi) :=
    fun k => (Real.exp_nat_mul Real.pi k).symm
  refine trdeg_adjoin_congr (pure_gm54_exp_powers_eight
    PiTower.transcendental_exp_pi Real.pi_ne_zero) ?_
  simp only [hpow, Nat.cast_ofNat]

private theorem two_sqrt2_zpow_eq_rpow (n : ℤ) :
    ((2 : ℝ) ^ Real.sqrt 2) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.sqrt 2) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

/-- **Family 7 (`{2^(2^(-3*m*√2)), ..., 2^(2^(4*m*√2))}` — 7 values, `∀ m ≠ 0`):**
Unconditional scale-uniform `trdeg_ℚ ≥ 2`. -/
theorem two_le_trdeg_pure_two_pow_two_sqrt2_scaled_seven (m : ℤ) (hm : m ≠ 0) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ ((2 : ℝ) ^ (-3 * (m : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-2 * (m : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-(m : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ ((m : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (3 * (m : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (4 * (m : ℝ) * Real.sqrt 2))}) := by
  refine trdeg_adjoin_congr (pure_gm54_centered_rat_powers_seven
    PiTower.transcendental_two_rpow_sqrt_two (q := 2) (by norm_num) (by norm_num) hm) ?_
  simp only [Rat.cast_ofNat, two_sqrt2_zpow_eq_rpow, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]

/-- Unconditional Gelfond-Schneider transcendence of `θ = log 2 / log r` for every non-integer
rational `r > 1` (`r.den ≠ 1`). -/
theorem transcendental_log_two_div_log_rat {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ (Real.log 2 / Real.log (r : ℝ)) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0R : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hrR
  have hrpow : (r : ℝ) ^ (Real.log 2 / Real.log (r : ℝ)) = 2 := by
    rw [Real.rpow_def_of_pos hr0R, mul_div_cancel₀ _ hlogr.ne',
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hirr : Irrational (Real.log 2 / Real.log (r : ℝ)) := by
    rintro ⟨q, hq⟩
    have hq_pos : 0 < q := by
      exact_mod_cast (hq ▸ div_pos (Real.log_pos (by norm_num)) hlogr : (0 : ℝ) < (q : ℝ))
    have hqnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hmul : (q.num.toNat : ℝ) * Real.log (r : ℝ) = (q.den : ℝ) * Real.log 2 := by
      have h1 : (q : ℝ) * Real.log (r : ℝ) = Real.log 2 := by
        rw [hq, div_mul_cancel₀ _ hlogr.ne']
      have h2 : (q.den : ℝ) * (q : ℝ) = (q.num.toNat : ℝ) := by
        have h3 : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num q
        rw [h3]; exact_mod_cast (Int.toNat_of_nonneg hqnum_pos.le).symm
      calc (q.num.toNat : ℝ) * Real.log (r : ℝ)
          = ((q.den : ℝ) * (q : ℝ)) * Real.log (r : ℝ) := by rw [h2]
        _ = (q.den : ℝ) * ((q : ℝ) * Real.log (r : ℝ)) := by ring
        _ = (q.den : ℝ) * Real.log 2 := by rw [h1]
    have hexp : (r : ℝ) ^ q.num.toNat = (2 : ℝ) ^ q.den := by
      have h := congrArg Real.exp hmul
      rwa [mul_comm, ← Real.rpow_def_of_pos hr0R, Real.rpow_natCast,
        mul_comm (q.den : ℝ), ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast] at h
    have hrat : r ^ q.num.toNat = (((2 ^ q.den : ℕ) : ℤ) : ℚ) := by
      have hR : ((r ^ q.num.toNat : ℚ) : ℝ) = ((((2 ^ q.den : ℕ) : ℤ) : ℚ) : ℝ) := by
        push_cast; exact hexp
      exact_mod_cast hR
    have hden1 : (r ^ q.num.toNat).den = 1 := by rw [hrat, Rat.den_intCast]
    rw [Rat.den_pow] at hden1
    have hge2 : 2 ≤ r.den := by have := r.pos; omega
    have hpow2 : 2 ≤ r.den ^ q.num.toNat := le_trans hge2 (Nat.le_self_pow (by omega) _)
    omega
  intro halg
  have hgs := PiTower.gelfond_schneider_real (r : ℝ) (Real.log 2 / Real.log (r : ℝ))
    hr0R hrR.ne' (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)) halg hirr
  rw [hrpow] at hgs
  exact hgs (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-- **Family 8 (`{2^θ, ..., 2^(θ^6)}` — 6 values, `θ = log 2 / log r` for non-integer rational `r > 1`):**
Unconditional `trdeg_ℚ ≥ 2`. -/
theorem two_le_trdeg_pure_two_pow_log_ratio_six {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    let θ : ℝ := Real.log 2 / Real.log (r : ℝ)
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ θ, (2 : ℝ) ^ (θ ^ 2), (2 : ℝ) ^ (θ ^ 3),
       (2 : ℝ) ^ (θ ^ 4), (2 : ℝ) ^ (θ ^ 5), (2 : ℝ) ^ (θ ^ 6)}) := by
  dsimp only
  refine trdeg_adjoin_congr (pure_gm54_dual_rat_powers_six (zero_lt_one.trans hr) hr.ne'
    (by norm_num : (0 : ℚ) < 2) (transcendental_log_two_div_log_rat hr hden) (by norm_num)) ?_
  simp only [Rat.cast_ofNat]

/-- **Family 9 (`{N^π, ..., N^(π^7)}` under `^4 π = N` — 7 values):** Conditional `trdeg_ℚ ≥ 2`. -/
theorem tet4_int_two_le_trdeg_pure_N_pow_pi_seven {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(N : ℝ) ^ Real.pi, (N : ℝ) ^ (Real.pi ^ 2), (N : ℝ) ^ (Real.pi ^ 3),
       (N : ℝ) ^ (Real.pi ^ 4), (N : ℝ) ^ (Real.pi ^ 5), (N : ℝ) ^ (Real.pi ^ 6),
       (N : ℝ) ^ (Real.pi ^ 7)}) := by
  have hN1 : (1 : ℚ) < (N : ℚ) := by
    exact_mod_cast (hN ▸ PiTower.one_lt_tetration_pi (by decide : 1 ≤ 4) : (1 : ℝ) < (N : ℝ))
  refine trdeg_adjoin_congr (pure_gm54_rat_base_powers_seven PiTower.transcendental_pi
    (zero_lt_one.trans hN1) hN1.ne') ?_
  simp only [Rat.cast_intCast]

/-- **Family 10a (Unconditional Height-3 Dichotomy for `^3 π`):**
`IsAlgebraic ℚ (π^π) ∨ 2 ≤ trdeg_ℚ ℚ(^3 π, π^((π^π)^2), ..., π^((π^π)^8))`. -/
theorem isAlgebraic_pi_pow_pi_or_two_le_trdeg_pure_tet3_pi_eight :
    IsAlgebraic ℚ (Real.pi ^ Real.pi) ∨
      2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        {PiTower.tetration Real.pi 3, Real.pi ^ ((Real.pi ^ Real.pi) ^ 2),
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 3), Real.pi ^ ((Real.pi ^ Real.pi) ^ 4),
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 5), Real.pi ^ ((Real.pi ^ Real.pi) ^ 6),
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 7), Real.pi ^ ((Real.pi ^ Real.pi) ^ 8)}) := by
  by_cases halg : IsAlgebraic ℚ (Real.pi ^ Real.pi)
  · exact Or.inl halg
  · refine Or.inr (trdeg_adjoin_congr
      (pure_gm54_exp_powers_eight halg PiTower.PiTowerTrdegTwo.log_pi_ne_zero) ?_)
    simp only [← Real.rpow_def_of_pos Real.pi_pos, ← PiTower.tetration_three Real.pi]

/-- **Family 10b (Unconditional Height-3 Dichotomy for `^3 e`):**
`IsAlgebraic ℚ (e^e) ∨ 2 ≤ trdeg_ℚ ℚ(^3 e, e^((e^e)^2), ..., e^((e^e)^8))`. -/
theorem isAlgebraic_e_rpow_e_or_two_le_trdeg_pure_tet3_e_eight :
    IsAlgebraic ℚ ((Real.exp 1) ^ (Real.exp 1)) ∨
      2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        {PiTower.tetration (Real.exp 1) 3,
         (Real.exp 1) ^ (((Real.exp 1) ^ (Real.exp 1)) ^ 2),
         (Real.exp 1) ^ (((Real.exp 1) ^ (Real.exp 1)) ^ 3),
         (Real.exp 1) ^ (((Real.exp 1) ^ (Real.exp 1)) ^ 4),
         (Real.exp 1) ^ (((Real.exp 1) ^ (Real.exp 1)) ^ 5),
         (Real.exp 1) ^ (((Real.exp 1) ^ (Real.exp 1)) ^ 6),
         (Real.exp 1) ^ (((Real.exp 1) ^ (Real.exp 1)) ^ 7),
         (Real.exp 1) ^ (((Real.exp 1) ^ (Real.exp 1)) ^ 8)}) := by
  by_cases halg : IsAlgebraic ℚ ((Real.exp 1) ^ (Real.exp 1))
  · exact Or.inl halg
  · refine Or.inr (trdeg_adjoin_congr
      (pure_gm54_exp_powers_eight halg (one_ne_zero : (1 : ℝ) ≠ 0)) ?_)
    have he : ∀ t : ℝ, Real.exp (1 * t) = (Real.exp 1) ^ t := fun t => by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
    simp only [he, ← PiTower.tetration_three (Real.exp 1)]

/-! ## Section 4: O3 Hypothesis-Necessity Controls (`θ = 2` Decoy Collapse) -/

/-- **O3 Control 1 (Hypothesis Failure at `θ = 2`):** `θ = 2` is algebraic over `ℚ` (not
transcendental), and `![1, 2, 2^2, 2^3, 2^4]` fails `ℚ`-linear independence in `ℝ`. -/
theorem o3_theta_eq_two_not_transcendental_and_not_linIndep :
    IsAlgebraic ℚ (2 : ℝ) ∧
    ¬ Transcendental ℚ (2 : ℝ) ∧
    ¬ LinearIndependent ℚ ![(1 : ℝ), (2 : ℝ), (2 : ℝ) ^ 2, (2 : ℝ) ^ 3, (2 : ℝ) ^ 4] := by
  have halg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  refine ⟨halg, fun htr => htr halg, fun hlin => ?_⟩
  rw [Fintype.linearIndependent_iff] at hlin
  let c : Fin 5 → ℚ := ![-2, 1, 0, 0, 0]
  have hsum : ∑ i : Fin 5,
      c i • ![(1 : ℝ), (2 : ℝ), (2 : ℝ) ^ 2, (2 : ℝ) ^ 3, (2 : ℝ) ^ 4] i = 0 := by
    simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, c, Rat.smul_def]
    norm_num
  have hc1 : c 1 = 0 := hlin c hsum 1
  simp [c] at hc1

/-- Reusable O3 helper: if every element of `S : Set ℝ` is rational, then
`IntermediateField.adjoin ℚ S = ⊥` and `Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 0`. -/
theorem adjoin_eq_bot_and_trdeg_zero_of_forall_ratCast {S : Set ℝ}
    (hS : ∀ x ∈ S, ∃ q : ℚ, x = (q : ℝ)) :
    IntermediateField.adjoin ℚ S = ⊥ ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 0 ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)) := by
  have hbot : IntermediateField.adjoin ℚ S = ⊥ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      obtain ⟨q, rfl⟩ := hS x hx
      exact (⊥ : IntermediateField ℚ ℝ).algebraMap_mem q
    · exact bot_le
  have hInt : ∀ x ∈ S, IsIntegral ℚ x := by
    intro x hx
    obtain ⟨q, rfl⟩ := hS x hx
    exact isIntegral_algebraMap
  have _ : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.isAlgebraic_adjoin hInt
  have htr0 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 0 := trdeg_eq_zero
  refine ⟨hbot, htr0, ?_⟩
  rw [htr0]
  norm_num

/-- **O3 Control 2 (Collapse of `pure_gm54_exp_powers_eight` at `θ = 2, c = log 2`):**
At `θ = 2` and `c = Real.log 2 ≠ 0`, `IntermediateField.adjoin ℚ` on `{exp(c*2), ..., exp(c*2^8)}`
collapses to `⊥` with `trdeg = 0`. -/
theorem o3_theta_eq_two_exp_powers_eight_adjoin_eq_bot :
    IntermediateField.adjoin ℚ
      {Real.exp (Real.log 2 * (2 : ℝ)),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 2),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 3),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 4),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 5),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 6),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 7),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 8)} = ⊥ ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp (Real.log 2 * (2 : ℝ)),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 2),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 3),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 4),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 5),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 6),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 7),
       Real.exp (Real.log 2 * (2 : ℝ) ^ 8)})) := by
  have hval : ∀ k : ℕ,
      Real.exp (Real.log 2 * (2 : ℝ) ^ k) = (((2 ^ (2 ^ k) : ℕ) : ℚ) : ℝ) := by
    intro k
    have hexp : ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hexp, Real.rpow_natCast]
    push_cast; rfl
  obtain ⟨hbot, _, hnot2⟩ := adjoin_eq_bot_and_trdeg_zero_of_forall_ratCast
    (S := {Real.exp (Real.log 2 * (2 : ℝ)), Real.exp (Real.log 2 * (2 : ℝ) ^ 2),
           Real.exp (Real.log 2 * (2 : ℝ) ^ 3), Real.exp (Real.log 2 * (2 : ℝ) ^ 4),
           Real.exp (Real.log 2 * (2 : ℝ) ^ 5), Real.exp (Real.log 2 * (2 : ℝ) ^ 6),
           Real.exp (Real.log 2 * (2 : ℝ) ^ 7), Real.exp (Real.log 2 * (2 : ℝ) ^ 8)}) (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(2 ^ (2 ^ 1) : ℕ), by simpa using hval 1⟩
      · exact ⟨(2 ^ (2 ^ 2) : ℕ), hval 2⟩
      · exact ⟨(2 ^ (2 ^ 3) : ℕ), hval 3⟩
      · exact ⟨(2 ^ (2 ^ 4) : ℕ), hval 4⟩
      · exact ⟨(2 ^ (2 ^ 5) : ℕ), hval 5⟩
      · exact ⟨(2 ^ (2 ^ 6) : ℕ), hval 6⟩
      · exact ⟨(2 ^ (2 ^ 7) : ℕ), hval 7⟩
      · exact ⟨(2 ^ (2 ^ 8) : ℕ), hval 8⟩)
  exact ⟨hbot, hnot2⟩

/-- **O3 Control 3 (Uniform Collapse of `pure_gm54_rat_base_powers_seven` at `θ = 2`):**
For every rational `q : ℚ` and `θ = 2`, `IntermediateField.adjoin ℚ` on
`{(q:ℝ)^2, (q:ℝ)^(2^2), ..., (q:ℝ)^(2^7)}` collapses to `⊥` with `trdeg = 0`. -/
theorem o3_theta_eq_two_rat_base_powers_seven_adjoin_eq_bot (q : ℚ) :
    IntermediateField.adjoin ℚ
      {(q : ℝ) ^ (2 : ℝ),
       (q : ℝ) ^ ((2 : ℝ) ^ 2),
       (q : ℝ) ^ ((2 : ℝ) ^ 3),
       (q : ℝ) ^ ((2 : ℝ) ^ 4),
       (q : ℝ) ^ ((2 : ℝ) ^ 5),
       (q : ℝ) ^ ((2 : ℝ) ^ 6),
       (q : ℝ) ^ ((2 : ℝ) ^ 7)} = ⊥ ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(q : ℝ) ^ (2 : ℝ),
       (q : ℝ) ^ ((2 : ℝ) ^ 2),
       (q : ℝ) ^ ((2 : ℝ) ^ 3),
       (q : ℝ) ^ ((2 : ℝ) ^ 4),
       (q : ℝ) ^ ((2 : ℝ) ^ 5),
       (q : ℝ) ^ ((2 : ℝ) ^ 6),
       (q : ℝ) ^ ((2 : ℝ) ^ 7)})) := by
  have hval : ∀ k : ℕ, (q : ℝ) ^ ((2 : ℝ) ^ k) = ((q ^ (2 ^ k) : ℚ) : ℝ) := by
    intro k
    have hexp : ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
    rw [hexp, Real.rpow_natCast, Rat.cast_pow]
  obtain ⟨hbot, _, hnot2⟩ := adjoin_eq_bot_and_trdeg_zero_of_forall_ratCast
    (S := {(q : ℝ) ^ (2 : ℝ), (q : ℝ) ^ ((2 : ℝ) ^ 2), (q : ℝ) ^ ((2 : ℝ) ^ 3),
           (q : ℝ) ^ ((2 : ℝ) ^ 4), (q : ℝ) ^ ((2 : ℝ) ^ 5), (q : ℝ) ^ ((2 : ℝ) ^ 6),
           (q : ℝ) ^ ((2 : ℝ) ^ 7)}) (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨q ^ (2 ^ 1), by simpa using hval 1⟩
      · exact ⟨q ^ (2 ^ 2), hval 2⟩
      · exact ⟨q ^ (2 ^ 3), hval 3⟩
      · exact ⟨q ^ (2 ^ 4), hval 4⟩
      · exact ⟨q ^ (2 ^ 5), hval 5⟩
      · exact ⟨q ^ (2 ^ 6), hval 6⟩
      · exact ⟨q ^ (2 ^ 7), hval 7⟩)
  exact ⟨hbot, hnot2⟩

/-- **O3 Control 4 (Collapse of `pure_gm54_dual_rat_powers_six` at `r = 2, N = 4, θ = 2`):**
At `r = 2` and `N = 4`, `θ = log 4 / log 2 = 2` satisfies all hypotheses of
`pure_gm54_dual_rat_powers_six` except `Transcendental ℚ θ`, and `adjoin ℚ` collapses to `⊥`. -/
theorem o3_theta_eq_two_dual_rat_powers_six_adjoin_eq_bot :
    Real.log (4 : ℝ) / Real.log (2 : ℝ) = 2 ∧
    IntermediateField.adjoin ℚ
      {(4 : ℝ) ^ (2 : ℝ),
       (4 : ℝ) ^ ((2 : ℝ) ^ 2),
       (4 : ℝ) ^ ((2 : ℝ) ^ 3),
       (4 : ℝ) ^ ((2 : ℝ) ^ 4),
       (4 : ℝ) ^ ((2 : ℝ) ^ 5),
       (4 : ℝ) ^ ((2 : ℝ) ^ 6)} = ⊥ ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(4 : ℝ) ^ (2 : ℝ),
       (4 : ℝ) ^ ((2 : ℝ) ^ 2),
       (4 : ℝ) ^ ((2 : ℝ) ^ 3),
       (4 : ℝ) ^ ((2 : ℝ) ^ 4),
       (4 : ℝ) ^ ((2 : ℝ) ^ 5),
       (4 : ℝ) ^ ((2 : ℝ) ^ 6)})) := by
  have hlog : Real.log (4 : ℝ) / Real.log (2 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hval : ∀ k : ℕ, (4 : ℝ) ^ ((2 : ℝ) ^ k) = (((4 ^ (2 ^ k) : ℕ) : ℚ) : ℝ) := by
    intro k
    have hexp : ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
    rw [hexp, Real.rpow_natCast]
    push_cast; rfl
  obtain ⟨hbot, _, hnot2⟩ := adjoin_eq_bot_and_trdeg_zero_of_forall_ratCast
    (S := {(4 : ℝ) ^ (2 : ℝ), (4 : ℝ) ^ ((2 : ℝ) ^ 2), (4 : ℝ) ^ ((2 : ℝ) ^ 3),
           (4 : ℝ) ^ ((2 : ℝ) ^ 4), (4 : ℝ) ^ ((2 : ℝ) ^ 5), (4 : ℝ) ^ ((2 : ℝ) ^ 6)}) (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(4 ^ (2 ^ 1) : ℕ), by simpa using hval 1⟩
      · exact ⟨(4 ^ (2 ^ 2) : ℕ), hval 2⟩
      · exact ⟨(4 ^ (2 ^ 3) : ℕ), hval 3⟩
      · exact ⟨(4 ^ (2 ^ 4) : ℕ), hval 4⟩
      · exact ⟨(4 ^ (2 ^ 5) : ℕ), hval 5⟩
      · exact ⟨(4 ^ (2 ^ 6) : ℕ), hval 6⟩)
  exact ⟨hlog, hbot, hnot2⟩

/-- **O3 Control 5 (Collapse of `pure_gm54_centered_rat_powers_seven` at `θ = 2, q = 256, m = 1`):**
At `θ = 2`, `q = 256 = 2^8`, and `m = 1`, all 7 centered values `256^(2^n)` (`n ∈ {-3,-2,-1,1,2,3,4}`)
are rational integers, so `adjoin ℚ` collapses to `⊥` with `trdeg = 0`. -/
theorem o3_theta_eq_two_centered_rat_powers_seven_adjoin_eq_bot :
    IntermediateField.adjoin ℚ
      {(256 : ℝ) ^ ((2 : ℝ) ^ (-3 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (-2 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (-1 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (1 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (2 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (3 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (4 : ℤ))} = ⊥ ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(256 : ℝ) ^ ((2 : ℝ) ^ (-3 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (-2 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (-1 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (1 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (2 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (3 : ℤ)),
       (256 : ℝ) ^ ((2 : ℝ) ^ (4 : ℤ))})) := by
  have h256 : ∀ t : ℝ, (256 : ℝ) ^ t = (2 : ℝ) ^ (8 * t) := fun t => by
    have h8 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
    rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hbot, _, hnot2⟩ := adjoin_eq_bot_and_trdeg_zero_of_forall_ratCast
    (S := {(256 : ℝ) ^ ((2 : ℝ) ^ (-3 : ℤ)), (256 : ℝ) ^ ((2 : ℝ) ^ (-2 : ℤ)),
           (256 : ℝ) ^ ((2 : ℝ) ^ (-1 : ℤ)), (256 : ℝ) ^ ((2 : ℝ) ^ (1 : ℤ)),
           (256 : ℝ) ^ ((2 : ℝ) ^ (2 : ℤ)), (256 : ℝ) ^ ((2 : ℝ) ^ (3 : ℤ)),
           (256 : ℝ) ^ ((2 : ℝ) ^ (4 : ℤ))}) (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, by rw [h256]; norm_num⟩
      · exact ⟨4, by rw [h256]; norm_num⟩
      · exact ⟨16, by rw [h256]; norm_num⟩
      · exact ⟨65536, by rw [h256]; norm_num⟩
      · exact ⟨2 ^ 32, by rw [h256]; norm_num⟩
      · exact ⟨2 ^ 64, by rw [h256]; norm_num⟩
      · exact ⟨2 ^ 128, by rw [h256]; norm_num⟩)
  exact ⟨hbot, hnot2⟩

end PiTower.Staging.W5A2UnifiedGm54
