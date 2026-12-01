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
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 4 (`w4_a1_pure_gm54_tet4_tower`): Pure-Exponential `𝔾_m⁴` (`5 × 4`) `trdeg ≥ 2` on `N^(π^k)`, `N^((^3 π)^k)`, `e^(π^k)`, and `π^((π^π)^k)`

Track A (`tet4_pi`), Niche `N6_recombination`.

## Summary of Formalized Results (`PiTower.Staging.W4A1PureGm54Tet4`)

1. **Pure-Exponential `𝔾_m⁴` (`5 × 4`, `20 > 18`, `L₀ = 0`) Engine & Parametric Real Wrappers (`Section 1`):**
   - Formalizes Waldschmidt's pure-exponential `5 × 4` small-transcendence-degree engine
     `gm_trdeg_two_five_four` inside `PiTower.Staging.W4A1PureGm54Tet4`, reusing
     `PiTower.PiTowerTrdegTwo` (`Rep`, `exists_package`, `norm_step`, `EBN`,
     `gelfond_contradiction`) and `PiTower.TijdemanZeroEstimate` at polynomial degree `L₀ = 0`.
   - Proves two general parametric real consequences with **zero** base or logarithm adjoined:
     * `int_rpow_pure_seven_exists_algIndep_pair` & `int_rpow_pure_seven_two_le_trdeg`:
       for any `α : ℝ` transcendental over `ℚ` and any `N : ℤ` with `1 < (N : ℝ)`, evaluating
       `gm_trdeg_two_five_four` on `x_i = α^i` (`0 ≤ i ≤ 4`) and `y_j = α^j * log N` (`0 ≤ j ≤ 3`)
       drops `(0, 0) ↦ exp(log N) = N ∈ ℤ` out of `IntermediateField.adjoin ℚ`, yielding
       `2 ≤ trdeg_ℚ ℚ(N^α, N^(α^2), …, N^(α^7))` and an algebraically independent pair.
     * `exp_mul_pow_pure_eight_exists_algIndep_pair` & `exp_mul_pow_pure_eight_two_le_trdeg`:
       for any `α : ℝ` transcendental over `ℚ` and any nonzero `c : ℝ`, evaluating
       `gm_trdeg_two_five_four` on `x_i = α^i` (`0 ≤ i ≤ 4`) and `y_j = α^(j+1) * c` (`0 ≤ j ≤ 3`)
       yields `2 ≤ trdeg_ℚ ℚ(exp(α c), exp(α^2 c), …, exp(α^8 c))` and an algebraically
       independent pair.

2. **Goal 1 — Unconditional Pure-Exponential `trdeg ≥ 2` on `{N^π, …, N^(π^7)}` Under `^4 π = N` (`Section 2`):**
   - Under `hN : PiTower.tetration Real.pi 4 = (N : ℝ)` (`N : ℤ`), proves `(N : ℝ) ^ t = π ^ (t * ^3 π)`
     (`tet4_int_rpow_eq_pi_rpow_mul_tet3`, `tet4_int_N_pow_pi_pow_eq_pi_rpow`),
     `tet4_int_exists_algIndep_pair_N_pow_pi_seven`, and
     `tet4_int_two_le_trdeg_pure_N_pow_pi_seven` (plus pure `π`-tower rewrites
     `π^(π^k * ^3 π)` for `1 ≤ k ≤ 7`, with zero `π` and zero `log N` adjoined).

3. **Goal 2 — Unconditional Pure-Exponential `trdeg ≥ 2` Dichotomy on `N^((^3 π)^k)` Under `^4 π = N` (`Section 3`):**
   - Proves `tet4_int_isAlgebraic_tet3_or_two_le_trdeg_pure_N_pow_tet3_seven` and
     `tet4_int_exists_algIndep_pair_N_pow_tet3_seven_of_transcendental_tet3` (plus base-`π`
     rewrites `N^((^3 π)^k) = π^((^3 π)^(k+1))` for `1 ≤ k ≤ 7`).

4. **Goal 3 — 100% Unconditional (No `hN`) Pure-Exponential `trdeg ≥ 2` on `e^(π^k)` and `^3 π` (`Section 4`):**
   - Proves `two_le_trdeg_pure_exp_pi_powers_eight` and `exists_algIndep_pair_pure_exp_pi_powers_eight`
     on `{e^π, e^(π^2), …, e^(π^8)}` (avoiding both `e` and `π` completely).
   - Proves `isAlgebraic_tet2_or_two_le_trdeg_pure_tet3_powers_eight` and
     `exists_algIndep_pair_pure_tet3_powers_eight_of_transcendental_tet2` on
     `{^3 π, π^((π^π)^2), …, π^((π^π)^8)}`.

5. **Goal 4 — `O3` Hypothesis-Necessity & Decoy Controls at `b = 2, N = 65536` (`Section 5`):**
   - Verifies `PiTower.tetration (2 : ℝ) 4 = 65536`, failure of `ℚ`-linear independence of
     `![1, b, b^2, b^3, b^4]` at `b = 2`, and total collapse of all three pure-exponential sets
     (`65536^(2^k)`, `65536^((^3 2)^k)`, and `2^((2^2)^k)`) into `ℚ` (`IntermediateField.adjoin ℚ … = ⊥`
     and `trdeg = 0`).
-/

namespace PiTower.Staging.W4A1PureGm54Tet4

open scoped Cardinal Polynomial
open IntermediateField

/-! ## Section 1: Pure-Exponential `𝔾_m⁴` (`5 × 4`) Engine & Parametric Real Wrappers -/

section PureGmFiveFourEngine

open Polynomial PiTower.PiTowerTrdegTwo

/-- Grid point `∑ i : Fin 5, s i * x i`. -/
def gmGridPt (x : Fin 5 → ℂ) (s : Fin 5 → ℕ) : ℂ :=
  ∑ i : Fin 5, (s i : ℂ) * x i

/-- Frequency `∑ j : Fin 4, μ j * y j`. -/
def gmFreq (y : Fin 4 → ℂ) (μ : Fin 4 → ℕ) : ℂ :=
  ∑ j : Fin 4, (μ j : ℂ) * y j

/-- Pure exponential generator monomial `∏_{q : Fin 5 × Fin 4} E_{q.1, q.2}^{s_{q.1} μ_{q.2}}`
(no additive `x_i` factor). -/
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

/-- One step of Gel'fond–Waldschmidt's pure-exponential `5 × 4` method (no `hgx` assumption). -/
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

private theorem gmParamN_le {D : ℕ} (hD : 1 ≤ D) (δ M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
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
`θ : ℂ` are the twenty pure exponentials `Complex.exp (x i * y j)` all algebraic over `ℚ⟮θ⟯`. -/
theorem gm_trdeg_two_five_four {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) (θ : ℂ) :
    ¬ ∀ (i : Fin 5) (j : Fin 4), IsAlgebraic ℚ⟮θ⟯ (Complex.exp (x i * y j)) := by
  intro hEa
  by_cases hθ : Transcendental ℚ θ
  · obtain ⟨D, β, b, δ, h, hD, hb, hβ, hrep⟩ :=
      exists_package hθ (fun q : Fin 5 × Fin 4 => Complex.exp (x q.1 * y q.2))
        (fun q => hEa q.1 q.2)
    exact gelfond_contradiction hθ
      (gm_core_seq hθ hx hy hD hb hβ (fun i j => hrep (i, j)))
  · have hθalg : IsAlgebraic ℚ θ := not_not.mp hθ
    have _ : Algebra.IsAlgebraic ℚ ℚ⟮θ⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hθalg.isIntegral
    have hx2 : LinearIndependent ℚ (fun i : Fin 2 => x (Fin.castLE (by decide) i)) :=
      hx.comp _ (Fin.castLE_injective _)
    have hy3 : LinearIndependent ℚ (fun j : Fin 3 => y (Fin.castLE (by decide) j)) :=
      hy.comp _ (Fin.castLE_injective _)
    obtain ⟨i, j, hij⟩ := PiTower.SixExponentials.t1_4a _ _ hx2 hy3
    exact hij ((hEa _ _).restrictScalars ℚ)

end PureGmFiveFourEngine

/-- Complex lift of real transcendence over `ℚ`. -/
theorem transcendental_complex_of_real {α : ℝ} (hα : Transcendental ℚ α) :
    Transcendental ℚ ((α : ℝ) : ℂ) :=
  (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr hα

/-- For any `t : ℂ` transcendental over `ℚ`, any nonzero scalar `c : ℂ`, and any injective
exponent map `s : Fin n → ℕ`, the family `i ↦ t ^ (s i) * c` is `ℚ`-linearly independent. -/
theorem linearIndependent_pow_mul_of_transcendental {t c : ℂ} (ht : Transcendental ℚ t)
    (hc : c ≠ 0) {n : ℕ} {s : Fin n → ℕ} (hs : Function.Injective s) :
    LinearIndependent ℚ (fun i : Fin n => t ^ (s i) * c) := by
  let B : ℕ := (∑ i : Fin n, s i) + 1
  have hlt : ∀ i : Fin n, s i < B := by
    intro i
    have hle : s i ≤ ∑ j : Fin n, s j :=
      Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let e : Fin n → Fin B := fun i => ⟨s i, hlt i⟩
  have he_inj : Function.Injective e := fun i j hij => hs (congrArg Fin.val hij)
  have hpow : LinearIndependent ℚ (fun i : Fin n => t ^ (s i)) :=
    (PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental ht B).comp e he_inj
  have hscaled := hpow.map' (LinearMap.mulRight ℚ c)
    (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hc))
  convert hscaled using 1
  funext i
  rfl

/-- Pullback of `AlgebraicIndependent ℚ ![((a : ℝ) : ℂ), ((b : ℝ) : ℂ)]` to `ℝ` with `a ≠ b`. -/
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

/-- Every integer `N : ℤ` is algebraic over every simple extension `ℚ⟮θ⟯` (`θ : ℂ`). -/
theorem isAlgebraic_intCast_over_simple_adjoin (N : ℤ) (θ : ℂ) :
    IsAlgebraic ℚ⟮θ⟯ ((N : ℝ) : ℂ) := by
  rw [Complex.ofReal_intCast]
  exact isAlgebraic_algebraMap (R := ℚ⟮θ⟯) (A := ℂ) ⟨(N : ℂ), (ℚ⟮θ⟯).intCast_mem N⟩

/-- Parametric pure `5 × 4` integer-base collapse over `ℚ⟮θ⟯`: if `α : ℝ` is transcendental over `ℚ`
and `N : ℤ` satisfies `1 < (N : ℝ)`, then on `x_i = α^i` (`0 ≤ i ≤ 4`) × `y_j = α^j * log N`
(`0 ≤ j ≤ 3`), the `(0, 0)` entry `exp(log N) = N ∈ ℤ` is algebraic over `ℚ⟮θ⟯`, so at least one
of the **7** pure values `(N : ℝ) ^ (α ^ k)` (`1 ≤ k ≤ 7`) is transcendental over `ℚ⟮θ⟯`. -/
theorem exists_transcendental_over_simple_adjoin_int_rpow_seven
    {α : ℝ} (hα : Transcendental ℚ α) {N : ℤ} (hN1 : (1 : ℝ) < (N : ℝ)) (θ : ℂ) :
    ∃ k ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      Transcendental ℚ⟮θ⟯ (((N : ℝ) ^ (α ^ k) : ℝ) : ℂ) := by
  by_contra hcon
  push Not at hcon
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ne : ((Real.log (N : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hN1).ne'
  have hαC : Transcendental ℚ ((α : ℝ) : ℂ) := transcendental_complex_of_real hα
  let x : Fin 5 → ℂ := fun i => ((α : ℝ) : ℂ) ^ (i : ℕ)
  let y : Fin 4 → ℂ := fun j => ((α : ℝ) : ℂ) ^ (j : ℕ) * ((Real.log (N : ℝ) : ℝ) : ℂ)
  have hx : LinearIndependent ℚ x :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental hαC 5
  have hy : LinearIndependent ℚ y :=
    linearIndependent_pow_mul_of_transcendental hαC hlogN_ne Fin.val_injective
  refine gm_trdeg_two_five_four hx hy θ (fun i j => ?_)
  have hexp : Complex.exp (x i * y j) = (((N : ℝ) ^ (α ^ ((i : ℕ) + (j : ℕ))) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hNpos, Complex.ofReal_exp]
    congr 1
    dsimp only [x, y]
    push_cast
    ring
  rw [hexp]
  by_cases hij0 : (i : ℕ) + (j : ℕ) = 0
  · rw [hij0, pow_zero, Real.rpow_one]
    exact isAlgebraic_intCast_over_simple_adjoin N θ
  · have hmem : (i : ℕ) + (j : ℕ) ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
      have hi := i.isLt
      have hj := j.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact not_not.mp (hcon _ hmem)

/-- Parametric pure algebraic-independence pair theorem on `{N^α, N^(α^2), …, N^(α^7)}`. -/
theorem int_rpow_pure_seven_exists_algIndep_pair
    {α : ℝ} (hα : Transcendental ℚ α) {N : ℤ} (hN1 : (1 : ℝ) < (N : ℝ)) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![(N : ℝ) ^ (α ^ i), (N : ℝ) ^ (α ^ j)] := by
  obtain ⟨i, hi, htr_i0⟩ :=
    exists_transcendental_over_simple_adjoin_int_rpow_seven hα hN1 0
  have htr_i : Transcendental ℚ (((N : ℝ) ^ (α ^ i) : ℝ) : ℂ) :=
    Transcendental.of_tower_top ℚ htr_i0
  obtain ⟨j, hj, htr_j⟩ :=
    exists_transcendental_over_simple_adjoin_int_rpow_seven hα hN1 (((N : ℝ) ^ (α ^ i) : ℝ) : ℂ)
  obtain ⟨hne, hind⟩ := real_pair_algIndep_and_ne_of_transcendental htr_i htr_j
  exact ⟨i, hi, j, hj, fun hij => hne (hij ▸ rfl), hind⟩

/-- Parametric pure `trdeg ≥ 2` theorem on the 7-element set `{N^α, N^(α^2), …, N^(α^7)}`
(zero `α` and zero `log N` adjoined). -/
theorem int_rpow_pure_seven_two_le_trdeg
    {α : ℝ} (hα : Transcendental ℚ α) {N : ℤ} (hN1 : (1 : ℝ) < (N : ℝ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(N : ℝ) ^ α,
       (N : ℝ) ^ (α ^ 2),
       (N : ℝ) ^ (α ^ 3),
       (N : ℝ) ^ (α ^ 4),
       (N : ℝ) ^ (α ^ 5),
       (N : ℝ) ^ (α ^ 6),
       (N : ℝ) ^ (α ^ 7)}) := by
  obtain ⟨i, hi, j, hj, _, hind⟩ := int_rpow_pure_seven_exists_algIndep_pair hα hN1
  have hi_mem : (N : ℝ) ^ (α ^ i) ∈
      ({(N : ℝ) ^ α, (N : ℝ) ^ (α ^ 2), (N : ℝ) ^ (α ^ 3), (N : ℝ) ^ (α ^ 4),
        (N : ℝ) ^ (α ^ 5), (N : ℝ) ^ (α ^ 6), (N : ℝ) ^ (α ^ 7)} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hj_mem : (N : ℝ) ^ (α ^ j) ∈
      ({(N : ℝ) ^ α, (N : ℝ) ^ (α ^ 2), (N : ℝ) ^ (α ^ 3), (N : ℝ) ^ (α ^ 4),
        (N : ℝ) ^ (α ^ 5), (N : ℝ) ^ (α ^ 6), (N : ℝ) ^ (α ^ 7)} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hi_mem hj_mem hind

/-- Parametric positive-shift pure `5 × 4` theorem over `ℚ⟮θ⟯`: for any `α : ℝ` transcendental
over `ℚ` and any `c : ℝ` (`c ≠ 0`), evaluating `gm_trdeg_two_five_four` on `x_i = α^i` (`0 ≤ i ≤ 4`)
and `y_j = α^(j+1) * c` (`0 ≤ j ≤ 3`) proves that at least one of the 8 pure exponentials
`Real.exp (α ^ k * c)` (`1 ≤ k ≤ 8`) is transcendental over `ℚ⟮θ⟯`. -/
theorem exists_transcendental_over_simple_adjoin_exp_mul_pow_eight
    {α : ℝ} (hα : Transcendental ℚ α) {c : ℝ} (hc : c ≠ 0) (θ : ℂ) :
    ∃ k ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
      Transcendental ℚ⟮θ⟯ ((Real.exp (α ^ k * c) : ℝ) : ℂ) := by
  by_contra hcon
  push Not at hcon
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hαC : Transcendental ℚ ((α : ℝ) : ℂ) := transcendental_complex_of_real hα
  let x : Fin 5 → ℂ := fun i => ((α : ℝ) : ℂ) ^ (i : ℕ)
  let y : Fin 4 → ℂ := fun j => ((α : ℝ) : ℂ) ^ ((j : ℕ) + 1) * ((c : ℝ) : ℂ)
  have hx : LinearIndependent ℚ x :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental hαC 5
  have hs_inj : Function.Injective (fun j : Fin 4 => (j : ℕ) + 1) := by
    intro j₁ j₂ h
    exact Fin.ext (Nat.add_right_cancel h)
  have hy : LinearIndependent ℚ y :=
    linearIndependent_pow_mul_of_transcendental hαC hcC hs_inj
  refine gm_trdeg_two_five_four hx hy θ (fun i j => ?_)
  have hexp : Complex.exp (x i * y j) =
      ((Real.exp (α ^ ((i : ℕ) + (j : ℕ) + 1) * c) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [x, y]
    push_cast
    ring
  rw [hexp]
  have hmem : (i : ℕ) + (j : ℕ) + 1 ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by
    have hi := i.isLt
    have hj := j.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact not_not.mp (hcon _ hmem)

/-- Parametric pure algebraic-independence pair theorem on `{exp(α c), exp(α^2 c), …, exp(α^8 c)}`. -/
theorem exp_mul_pow_pure_eight_exists_algIndep_pair
    {α : ℝ} (hα : Transcendental ℚ α) {c : ℝ} (hc : c ≠ 0) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![Real.exp (α ^ i * c), Real.exp (α ^ j * c)] := by
  obtain ⟨i, hi, htr_i0⟩ :=
    exists_transcendental_over_simple_adjoin_exp_mul_pow_eight hα hc 0
  have htr_i : Transcendental ℚ ((Real.exp (α ^ i * c) : ℝ) : ℂ) :=
    Transcendental.of_tower_top ℚ htr_i0
  obtain ⟨j, hj, htr_j⟩ :=
    exists_transcendental_over_simple_adjoin_exp_mul_pow_eight hα hc
      ((Real.exp (α ^ i * c) : ℝ) : ℂ)
  obtain ⟨hne, hind⟩ := real_pair_algIndep_and_ne_of_transcendental htr_i htr_j
  exact ⟨i, hi, j, hj, fun hij => hne (hij ▸ rfl), hind⟩

/-- Parametric pure `trdeg ≥ 2` theorem on `{exp(α c), exp(α^2 c), …, exp(α^8 c)}`. -/
theorem exp_mul_pow_pure_eight_two_le_trdeg
    {α : ℝ} (hα : Transcendental ℚ α) {c : ℝ} (hc : c ≠ 0) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp (α * c),
       Real.exp (α ^ 2 * c),
       Real.exp (α ^ 3 * c),
       Real.exp (α ^ 4 * c),
       Real.exp (α ^ 5 * c),
       Real.exp (α ^ 6 * c),
       Real.exp (α ^ 7 * c),
       Real.exp (α ^ 8 * c)}) := by
  obtain ⟨i, hi, j, hj, _, hind⟩ := exp_mul_pow_pure_eight_exists_algIndep_pair hα hc
  have hi_mem : Real.exp (α ^ i * c) ∈
      ({Real.exp (α * c), Real.exp (α ^ 2 * c), Real.exp (α ^ 3 * c), Real.exp (α ^ 4 * c),
        Real.exp (α ^ 5 * c), Real.exp (α ^ 6 * c), Real.exp (α ^ 7 * c),
        Real.exp (α ^ 8 * c)} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hj_mem : Real.exp (α ^ j * c) ∈
      ({Real.exp (α * c), Real.exp (α ^ 2 * c), Real.exp (α ^ 3 * c), Real.exp (α ^ 4 * c),
        Real.exp (α ^ 5 * c), Real.exp (α ^ 6 * c), Real.exp (α ^ 7 * c),
        Real.exp (α ^ 8 * c)} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hi_mem hj_mem hind

/-! ## Section 2 (Goal 1): Pure `trdeg ≥ 2` on `{N^π, …, N^(π^7)}` Under `^4 π = N` -/

/-- Under `hN : PiTower.tetration Real.pi 4 = (N : ℝ)`, we have `1 < (N : ℝ)`. -/
theorem tet4_int_gt_one {N : ℤ} (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (1 : ℝ) < (N : ℝ) := by
  rw [← hN]
  exact PiTower.one_lt_tetration_pi (by decide : 1 ≤ 4)

/-- Base-`N` to base-`π` tower identity: under `hN : PiTower.tetration Real.pi 4 = (N : ℝ)`,
`(N : ℝ) ^ t = Real.pi ^ (t * PiTower.tetration Real.pi 3)` for every `t : ℝ`. -/
theorem tet4_int_rpow_eq_pi_rpow_mul_tet3 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) (t : ℝ) :
    (N : ℝ) ^ t = Real.pi ^ (t * PiTower.tetration Real.pi 3) := by
  rw [← hN, PiTower.tetration_succ Real.pi 3, ← Real.rpow_mul Real.pi_pos.le, mul_comm]

/-- Specialization of `tet4_int_rpow_eq_pi_rpow_mul_tet3` to `t = Real.pi ^ k` (`k : ℕ`):
`(N : ℝ) ^ (Real.pi ^ k) = Real.pi ^ (Real.pi ^ k * PiTower.tetration Real.pi 3)`. -/
theorem tet4_int_N_pow_pi_pow_eq_pi_rpow {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) (k : ℕ) :
    (N : ℝ) ^ (Real.pi ^ k) = Real.pi ^ (Real.pi ^ k * PiTower.tetration Real.pi 3) :=
  tet4_int_rpow_eq_pi_rpow_mul_tet3 hN (Real.pi ^ k)

/-- Specialization at `k = 1`: `(N : ℝ) ^ Real.pi = Real.pi ^ (Real.pi * ^3 π)`. -/
theorem tet4_int_N_pow_pi_eq_pi_rpow_mul_tet3 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (N : ℝ) ^ Real.pi = Real.pi ^ (Real.pi * PiTower.tetration Real.pi 3) :=
  tet4_int_rpow_eq_pi_rpow_mul_tet3 hN Real.pi

/-- Integer drop-out from `IntermediateField.adjoin ℚ`: adjoining `(N : ℝ)` (`N : ℤ`) leaves
`IntermediateField.adjoin ℚ S` unchanged for every `S : Set ℝ`. -/
theorem adjoin_insert_intCast_eq (N : ℤ) (S : Set ℝ) :
    IntermediateField.adjoin ℚ (insert (N : ℝ) S) = IntermediateField.adjoin ℚ S := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | hxS
    · exact (IntermediateField.adjoin ℚ S).intCast_mem N
    · exact IntermediateField.subset_adjoin ℚ S hxS
  · exact IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert _ _)

/-- **Goal 1 (Algebraic-Independence Pair):** Under `hN : PiTower.tetration Real.pi 4 = (N : ℝ)`,
there exist distinct indices `i ≠ j` in `{1, 2, 3, 4, 5, 6, 7}` such that `(N : ℝ) ^ (Real.pi ^ i)`
and `(N : ℝ) ^ (Real.pi ^ j)` are algebraically independent over `ℚ` (zero `π` or `log N` adjoined). -/
theorem tet4_int_exists_algIndep_pair_N_pow_pi_seven {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![(N : ℝ) ^ (Real.pi ^ i), (N : ℝ) ^ (Real.pi ^ j)] :=
  int_rpow_pure_seven_exists_algIndep_pair PiTower.transcendental_pi (tet4_int_gt_one hN)

/-- Pure `π`-tower rewritten companion to `tet4_int_exists_algIndep_pair_N_pow_pi_seven`:
under `hN`, at least two of `π^(π^k * ^3 π)` (`1 ≤ k ≤ 7`) are algebraically independent over `ℚ`. -/
theorem tet4_int_exists_algIndep_pair_pi_rpow_pi_mul_tet3_seven {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ
          ![Real.pi ^ (Real.pi ^ i * PiTower.tetration Real.pi 3),
            Real.pi ^ (Real.pi ^ j * PiTower.tetration Real.pi 3)] := by
  obtain ⟨i, hi, j, hj, hij, hind⟩ := tet4_int_exists_algIndep_pair_N_pow_pi_seven hN
  refine ⟨i, hi, j, hj, hij, ?_⟩
  simpa only [← tet4_int_N_pow_pi_pow_eq_pi_rpow hN] using hind

/-- **Goal 1 (`trdeg ≥ 2` on 7 pure `N^(π^k)` values):** Under
`hN : PiTower.tetration Real.pi 4 = (N : ℝ)`, with **zero** `π` and **zero** `log N` adjoined,
`2 ≤ Algebra.trdeg ℚ ℚ(N^π, N^(π^2), N^(π^3), N^(π^4), N^(π^5), N^(π^6), N^(π^7))`. -/
theorem tet4_int_two_le_trdeg_pure_N_pow_pi_seven {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(N : ℝ) ^ Real.pi,
       (N : ℝ) ^ (Real.pi ^ 2),
       (N : ℝ) ^ (Real.pi ^ 3),
       (N : ℝ) ^ (Real.pi ^ 4),
       (N : ℝ) ^ (Real.pi ^ 5),
       (N : ℝ) ^ (Real.pi ^ 6),
       (N : ℝ) ^ (Real.pi ^ 7)}) :=
  int_rpow_pure_seven_two_le_trdeg PiTower.transcendental_pi (tet4_int_gt_one hN)

/-- Exact set equality rewriting `{N^π, …, N^(π^7)}` as `{π^(π * ^3 π), …, π^(π^7 * ^3 π)}`. -/
theorem tet4_int_pure_N_pow_pi_seven_eq_pi_rpow_set {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    ({(N : ℝ) ^ Real.pi,
      (N : ℝ) ^ (Real.pi ^ 2),
      (N : ℝ) ^ (Real.pi ^ 3),
      (N : ℝ) ^ (Real.pi ^ 4),
      (N : ℝ) ^ (Real.pi ^ 5),
      (N : ℝ) ^ (Real.pi ^ 6),
      (N : ℝ) ^ (Real.pi ^ 7)} : Set ℝ) =
    ({Real.pi ^ (Real.pi * PiTower.tetration Real.pi 3),
      Real.pi ^ (Real.pi ^ 2 * PiTower.tetration Real.pi 3),
      Real.pi ^ (Real.pi ^ 3 * PiTower.tetration Real.pi 3),
      Real.pi ^ (Real.pi ^ 4 * PiTower.tetration Real.pi 3),
      Real.pi ^ (Real.pi ^ 5 * PiTower.tetration Real.pi 3),
      Real.pi ^ (Real.pi ^ 6 * PiTower.tetration Real.pi 3),
      Real.pi ^ (Real.pi ^ 7 * PiTower.tetration Real.pi 3)} : Set ℝ) := by
  simp only [tet4_int_N_pow_pi_eq_pi_rpow_mul_tet3 hN, tet4_int_N_pow_pi_pow_eq_pi_rpow hN]

/-- Pure `π`-tower form of `tet4_int_two_le_trdeg_pure_N_pow_pi_seven`: under `hN`,
`2 ≤ Algebra.trdeg ℚ ℚ(π^(π * ^3 π), π^(π^2 * ^3 π), …, π^(π^7 * ^3 π))`. -/
theorem tet4_int_two_le_trdeg_pure_pi_rpow_pi_mul_tet3_seven {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi ^ (Real.pi * PiTower.tetration Real.pi 3),
       Real.pi ^ (Real.pi ^ 2 * PiTower.tetration Real.pi 3),
       Real.pi ^ (Real.pi ^ 3 * PiTower.tetration Real.pi 3),
       Real.pi ^ (Real.pi ^ 4 * PiTower.tetration Real.pi 3),
       Real.pi ^ (Real.pi ^ 5 * PiTower.tetration Real.pi 3),
       Real.pi ^ (Real.pi ^ 6 * PiTower.tetration Real.pi 3),
       Real.pi ^ (Real.pi ^ 7 * PiTower.tetration Real.pi 3)}) := by
  rw [← tet4_int_pure_N_pow_pi_seven_eq_pi_rpow_set hN]
  exact tet4_int_two_le_trdeg_pure_N_pow_pi_seven hN

/-! ## Section 3 (Goal 2): Pure `trdeg ≥ 2` Dichotomy on `N^((^3 π)^k)` Under `^4 π = N` -/

/-- Under `hN : PiTower.tetration Real.pi 4 = (N : ℝ)`,
`(N : ℝ) ^ ((^3 π)^k) = π ^ ((^3 π)^(k + 1))` for every `k : ℕ`. -/
theorem tet4_int_N_pow_tet3_pow_eq_pi_rpow_succ {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) (k : ℕ) :
    (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ k) =
      Real.pi ^ (PiTower.tetration Real.pi 3 ^ (k + 1)) := by
  rw [tet4_int_rpow_eq_pi_rpow_mul_tet3 hN, pow_succ]

/-- **Goal 2 (Transcendental Branch — Algebraic-Independence Pair):** Under `hN` and
`Transcendental ℚ (^3 π)`, there exist distinct indices `i ≠ j` in `{1, …, 7}` such that
`(N : ℝ) ^ ((^3 π)^i)` and `(N : ℝ) ^ ((^3 π)^j)` are algebraically independent over `ℚ`. -/
theorem tet4_int_exists_algIndep_pair_N_pow_tet3_seven_of_transcendental_tet3 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (htet3 : Transcendental ℚ (PiTower.tetration Real.pi 3)) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ
          ![(N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ i),
            (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ j)] :=
  int_rpow_pure_seven_exists_algIndep_pair htet3 (tet4_int_gt_one hN)

/-- **Goal 2 (Transcendental Branch — `trdeg ≥ 2`):** Under `hN` and `Transcendental ℚ (^3 π)`,
`2 ≤ Algebra.trdeg ℚ ℚ(N^(^3 π), N^((^3 π)^2), …, N^((^3 π)^7))`. -/
theorem tet4_int_two_le_trdeg_pure_N_pow_tet3_seven_of_transcendental_tet3 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (htet3 : Transcendental ℚ (PiTower.tetration Real.pi 3)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(N : ℝ) ^ (PiTower.tetration Real.pi 3),
       (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 2),
       (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 3),
       (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 4),
       (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 5),
       (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 6),
       (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 7)}) :=
  int_rpow_pure_seven_two_le_trdeg htet3 (tet4_int_gt_one hN)

/-- **Goal 2 (Unconditional Dichotomy Under `hN`):** Under `hN : PiTower.tetration Real.pi 4 = (N : ℝ)`,
either `IsAlgebraic ℚ (^3 π)` or `2 ≤ Algebra.trdeg ℚ ℚ(N^(^3 π), N^((^3 π)^2), …, N^((^3 π)^7))`. -/
theorem tet4_int_isAlgebraic_tet3_or_two_le_trdeg_pure_N_pow_tet3_seven {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    IsAlgebraic ℚ (PiTower.tetration Real.pi 3) ∨
      2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        {(N : ℝ) ^ (PiTower.tetration Real.pi 3),
         (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 2),
         (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 3),
         (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 4),
         (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 5),
         (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 6),
         (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 7)}) := by
  by_cases halg : IsAlgebraic ℚ (PiTower.tetration Real.pi 3)
  · exact Or.inl halg
  · exact Or.inr (tet4_int_two_le_trdeg_pure_N_pow_tet3_seven_of_transcendental_tet3 hN halg)

/-- Disjunctive `exists_algIndep_pair` companion to
`tet4_int_isAlgebraic_tet3_or_two_le_trdeg_pure_N_pow_tet3_seven`. -/
theorem tet4_int_isAlgebraic_tet3_or_exists_algIndep_pair_N_pow_tet3_seven {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    IsAlgebraic ℚ (PiTower.tetration Real.pi 3) ∨
      ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
          i ≠ j ∧ AlgebraicIndependent ℚ
            ![(N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ i),
              (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ j)] := by
  by_cases halg : IsAlgebraic ℚ (PiTower.tetration Real.pi 3)
  · exact Or.inl halg
  · exact Or.inr (tet4_int_exists_algIndep_pair_N_pow_tet3_seven_of_transcendental_tet3 hN halg)

/-- Pure `π`-tower form of `tet4_int_isAlgebraic_tet3_or_two_le_trdeg_pure_N_pow_tet3_seven`:
under `hN`, either `IsAlgebraic ℚ (^3 π)` or
`2 ≤ Algebra.trdeg ℚ ℚ(π^((^3 π)^2), π^((^3 π)^3), …, π^((^3 π)^8))`. -/
theorem tet4_int_isAlgebraic_tet3_or_two_le_trdeg_pure_pi_rpow_tet3_two_to_eight {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    IsAlgebraic ℚ (PiTower.tetration Real.pi 3) ∨
      2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        {Real.pi ^ (PiTower.tetration Real.pi 3 ^ 2),
         Real.pi ^ (PiTower.tetration Real.pi 3 ^ 3),
         Real.pi ^ (PiTower.tetration Real.pi 3 ^ 4),
         Real.pi ^ (PiTower.tetration Real.pi 3 ^ 5),
         Real.pi ^ (PiTower.tetration Real.pi 3 ^ 6),
         Real.pi ^ (PiTower.tetration Real.pi 3 ^ 7),
         Real.pi ^ (PiTower.tetration Real.pi 3 ^ 8)}) := by
  rcases tet4_int_isAlgebraic_tet3_or_two_le_trdeg_pure_N_pow_tet3_seven hN with halg | htrdeg
  · exact Or.inl halg
  · refine Or.inr ?_
    have hset :
        ({(N : ℝ) ^ (PiTower.tetration Real.pi 3),
          (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 2),
          (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 3),
          (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 4),
          (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 5),
          (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 6),
          (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 7)} : Set ℝ) =
        ({Real.pi ^ (PiTower.tetration Real.pi 3 ^ 2),
          Real.pi ^ (PiTower.tetration Real.pi 3 ^ 3),
          Real.pi ^ (PiTower.tetration Real.pi 3 ^ 4),
          Real.pi ^ (PiTower.tetration Real.pi 3 ^ 5),
          Real.pi ^ (PiTower.tetration Real.pi 3 ^ 6),
          Real.pi ^ (PiTower.tetration Real.pi 3 ^ 7),
          Real.pi ^ (PiTower.tetration Real.pi 3 ^ 8)} : Set ℝ) := by
      have h1 : (N : ℝ) ^ (PiTower.tetration Real.pi 3) =
          Real.pi ^ (PiTower.tetration Real.pi 3 ^ 2) := by
        simpa [sq] using tet4_int_N_pow_tet3_pow_eq_pi_rpow_succ hN 1
      simp only [h1, tet4_int_N_pow_tet3_pow_eq_pi_rpow_succ hN]
    rwa [← hset]

/-! ## Section 4 (Goal 3): 100% Unconditional Pure `trdeg ≥ 2` on `e^(π^k)` and `^3 π` -/

/-- **Goal 3a (Algebraic-Independence Pair on `{e^π, …, e^(π^8)}`):** Unconditionally (zero `hN`),
there exist distinct indices `i ≠ j` in `{1, 2, 3, 4, 5, 6, 7, 8}` such that `Real.exp (Real.pi ^ i)`
and `Real.exp (Real.pi ^ j)` are algebraically independent over `ℚ` (avoiding `e` and `π`). -/
theorem exists_algIndep_pair_pure_exp_pi_powers_eight :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![Real.exp (Real.pi ^ i), Real.exp (Real.pi ^ j)] := by
  obtain ⟨i, hi, j, hj, hij, hind⟩ :=
    exp_mul_pow_pure_eight_exists_algIndep_pair PiTower.transcendental_pi (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨i, hi, j, hj, hij, ?_⟩
  simpa only [mul_one] using hind

/-- **Goal 3a (`trdeg ≥ 2` on `{e^π, …, e^(π^8)}`):** Unconditionally (zero `hN`, zero `e`, zero `π`),
`2 ≤ Algebra.trdeg ℚ ℚ(e^π, e^(π^2), e^(π^3), e^(π^4), e^(π^5), e^(π^6), e^(π^7), e^(π^8))`. -/
theorem two_le_trdeg_pure_exp_pi_powers_eight :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp Real.pi,
       Real.exp (Real.pi ^ 2),
       Real.exp (Real.pi ^ 3),
       Real.exp (Real.pi ^ 4),
       Real.exp (Real.pi ^ 5),
       Real.exp (Real.pi ^ 6),
       Real.exp (Real.pi ^ 7),
       Real.exp (Real.pi ^ 8)}) := by
  have h := exp_mul_pow_pure_eight_two_le_trdeg PiTower.transcendental_pi (one_ne_zero : (1 : ℝ) ≠ 0)
  have hset :
      ({Real.exp (Real.pi * 1),
        Real.exp (Real.pi ^ 2 * 1),
        Real.exp (Real.pi ^ 3 * 1),
        Real.exp (Real.pi ^ 4 * 1),
        Real.exp (Real.pi ^ 5 * 1),
        Real.exp (Real.pi ^ 6 * 1),
        Real.exp (Real.pi ^ 7 * 1),
        Real.exp (Real.pi ^ 8 * 1)} : Set ℝ) =
      ({Real.exp Real.pi,
        Real.exp (Real.pi ^ 2),
        Real.exp (Real.pi ^ 3),
        Real.exp (Real.pi ^ 4),
        Real.exp (Real.pi ^ 5),
        Real.exp (Real.pi ^ 6),
        Real.exp (Real.pi ^ 7),
        Real.exp (Real.pi ^ 8)} : Set ℝ) := by
    simp only [mul_one]
  rwa [← hset]

/-- Power-of-`e` identity `(Real.exp 1) ^ t = Real.exp t` for every `t : ℝ`. -/
theorem exp_one_rpow_eq_exp (t : ℝ) : (Real.exp 1) ^ t = Real.exp t := by
  rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]

/-- Companion to `two_le_trdeg_pure_exp_pi_powers_eight` written in `(Real.exp 1) ^ (Real.pi ^ k)` form. -/
theorem two_le_trdeg_pure_exp_one_rpow_pi_powers_eight :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(Real.exp 1) ^ Real.pi,
       (Real.exp 1) ^ (Real.pi ^ 2),
       (Real.exp 1) ^ (Real.pi ^ 3),
       (Real.exp 1) ^ (Real.pi ^ 4),
       (Real.exp 1) ^ (Real.pi ^ 5),
       (Real.exp 1) ^ (Real.pi ^ 6),
       (Real.exp 1) ^ (Real.pi ^ 7),
       (Real.exp 1) ^ (Real.pi ^ 8)}) := by
  have hset :
      ({(Real.exp 1) ^ Real.pi,
        (Real.exp 1) ^ (Real.pi ^ 2),
        (Real.exp 1) ^ (Real.pi ^ 3),
        (Real.exp 1) ^ (Real.pi ^ 4),
        (Real.exp 1) ^ (Real.pi ^ 5),
        (Real.exp 1) ^ (Real.pi ^ 6),
        (Real.exp 1) ^ (Real.pi ^ 7),
        (Real.exp 1) ^ (Real.pi ^ 8)} : Set ℝ) =
      ({Real.exp Real.pi,
        Real.exp (Real.pi ^ 2),
        Real.exp (Real.pi ^ 3),
        Real.exp (Real.pi ^ 4),
        Real.exp (Real.pi ^ 5),
        Real.exp (Real.pi ^ 6),
        Real.exp (Real.pi ^ 7),
        Real.exp (Real.pi ^ 8)} : Set ℝ) := by
    simp only [exp_one_rpow_eq_exp]
  rw [hset]
  exact two_le_trdeg_pure_exp_pi_powers_eight

/-- **Goal 3b (Transcendental `π^π` Branch — Algebraic-Independence Pair):** If
`Transcendental ℚ (Real.pi ^ Real.pi)`, then there exist distinct indices `i ≠ j` in
`{1, 2, 3, 4, 5, 6, 7, 8}` such that `Real.pi ^ ((Real.pi ^ Real.pi) ^ i)` and
`Real.pi ^ ((Real.pi ^ Real.pi) ^ j)` are algebraically independent over `ℚ`. -/
theorem exists_algIndep_pair_pure_tet3_powers_eight_of_transcendental_tet2
    (htet2 : Transcendental ℚ (Real.pi ^ Real.pi)) :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
        i ≠ j ∧ AlgebraicIndependent ℚ
          ![Real.pi ^ ((Real.pi ^ Real.pi) ^ i), Real.pi ^ ((Real.pi ^ Real.pi) ^ j)] := by
  obtain ⟨i, hi, j, hj, hij, hind⟩ :=
    exp_mul_pow_pure_eight_exists_algIndep_pair htet2 PiTower.PiTowerTrdegTwo.log_pi_ne_zero
  refine ⟨i, hi, j, hj, hij, ?_⟩
  have hpi : ∀ t : ℝ, Real.exp (t * Real.log Real.pi) = Real.pi ^ t := fun t => by
    rw [Real.rpow_def_of_pos Real.pi_pos, mul_comm]
  simpa only [hpi] using hind

/-- **Goal 3b (Transcendental `π^π` Branch — `trdeg ≥ 2`):** If `Transcendental ℚ (Real.pi ^ Real.pi)`,
then `2 ≤ Algebra.trdeg ℚ ℚ(^3 π, π^((π^π)^2), …, π^((π^π)^8))` (zero `π` and zero `π^π` adjoined). -/
theorem two_le_trdeg_pure_tet3_powers_eight_of_transcendental_tet2
    (htet2 : Transcendental ℚ (Real.pi ^ Real.pi)) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {PiTower.tetration Real.pi 3,
       Real.pi ^ ((Real.pi ^ Real.pi) ^ 2),
       Real.pi ^ ((Real.pi ^ Real.pi) ^ 3),
       Real.pi ^ ((Real.pi ^ Real.pi) ^ 4),
       Real.pi ^ ((Real.pi ^ Real.pi) ^ 5),
       Real.pi ^ ((Real.pi ^ Real.pi) ^ 6),
       Real.pi ^ ((Real.pi ^ Real.pi) ^ 7),
       Real.pi ^ ((Real.pi ^ Real.pi) ^ 8)}) := by
  have h := exp_mul_pow_pure_eight_two_le_trdeg htet2 PiTower.PiTowerTrdegTwo.log_pi_ne_zero
  have hpi : ∀ t : ℝ, Real.exp (t * Real.log Real.pi) = Real.pi ^ t := fun t => by
    rw [Real.rpow_def_of_pos Real.pi_pos, mul_comm]
  have htet3 : Real.pi ^ (Real.pi ^ Real.pi) = PiTower.tetration Real.pi 3 :=
    (PiTower.tetration_three Real.pi).symm
  have hset :
      ({Real.exp (Real.pi ^ Real.pi * Real.log Real.pi),
        Real.exp ((Real.pi ^ Real.pi) ^ 2 * Real.log Real.pi),
        Real.exp ((Real.pi ^ Real.pi) ^ 3 * Real.log Real.pi),
        Real.exp ((Real.pi ^ Real.pi) ^ 4 * Real.log Real.pi),
        Real.exp ((Real.pi ^ Real.pi) ^ 5 * Real.log Real.pi),
        Real.exp ((Real.pi ^ Real.pi) ^ 6 * Real.log Real.pi),
        Real.exp ((Real.pi ^ Real.pi) ^ 7 * Real.log Real.pi),
        Real.exp ((Real.pi ^ Real.pi) ^ 8 * Real.log Real.pi)} : Set ℝ) =
      ({PiTower.tetration Real.pi 3,
        Real.pi ^ ((Real.pi ^ Real.pi) ^ 2),
        Real.pi ^ ((Real.pi ^ Real.pi) ^ 3),
        Real.pi ^ ((Real.pi ^ Real.pi) ^ 4),
        Real.pi ^ ((Real.pi ^ Real.pi) ^ 5),
        Real.pi ^ ((Real.pi ^ Real.pi) ^ 6),
        Real.pi ^ ((Real.pi ^ Real.pi) ^ 7),
        Real.pi ^ ((Real.pi ^ Real.pi) ^ 8)} : Set ℝ) := by
    simp only [hpi, htet3]
  rwa [← hset]

/-- **Goal 3b (100% Unconditional Dichotomy on `π^π` and `^3 π` Powers):**
`IsAlgebraic ℚ (Real.pi ^ Real.pi) ∨ 2 ≤ Algebra.trdeg ℚ ℚ(^3 π, π^((π^π)^2), …, π^((π^π)^8))`. -/
theorem isAlgebraic_tet2_or_two_le_trdeg_pure_tet3_powers_eight :
    IsAlgebraic ℚ (Real.pi ^ Real.pi) ∨
      2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        {PiTower.tetration Real.pi 3,
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 2),
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 3),
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 4),
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 5),
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 6),
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 7),
         Real.pi ^ ((Real.pi ^ Real.pi) ^ 8)}) := by
  by_cases halg : IsAlgebraic ℚ (Real.pi ^ Real.pi)
  · exact Or.inl halg
  · exact Or.inr (two_le_trdeg_pure_tet3_powers_eight_of_transcendental_tet2 halg)

/-- Disjunctive `exists_algIndep_pair` companion to
`isAlgebraic_tet2_or_two_le_trdeg_pure_tet3_powers_eight`. -/
theorem isAlgebraic_tet2_or_exists_algIndep_pair_pure_tet3_powers_eight :
    IsAlgebraic ℚ (Real.pi ^ Real.pi) ∨
      ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
        ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ),
          i ≠ j ∧ AlgebraicIndependent ℚ
            ![Real.pi ^ ((Real.pi ^ Real.pi) ^ i), Real.pi ^ ((Real.pi ^ Real.pi) ^ j)] := by
  by_cases halg : IsAlgebraic ℚ (Real.pi ^ Real.pi)
  · exact Or.inl halg
  · exact Or.inr (exists_algIndep_pair_pure_tet3_powers_eight_of_transcendental_tet2 halg)

/-! ## Section 5 (Goal 4): `O3` Hypothesis-Necessity & Decoy Controls (`b = 2, N = 65536`) -/

/-- Exact height-2, height-3, and height-4 tetration values at the integer decoy `b = 2`:
`^2 2 = 4`, `^3 2 = 16`, and `^4 2 = 65536`. -/
theorem o3_decoy_tet_two_values :
    PiTower.tetration (2 : ℝ) 2 = 4 ∧
    PiTower.tetration (2 : ℝ) 3 = 16 ∧
    PiTower.tetration (2 : ℝ) 4 = ((65536 : ℤ) : ℝ) := by
  have h2 : PiTower.tetration (2 : ℝ) 2 = 4 := by
    rw [PiTower.tetration_two]
    norm_num
  have h3 : PiTower.tetration (2 : ℝ) 3 = 16 := by
    rw [PiTower.tetration_succ, h2]
    norm_num
  have h4 : PiTower.tetration (2 : ℝ) 4 = ((65536 : ℤ) : ℝ) := by
    rw [PiTower.tetration_succ, h3]
    norm_num
  exact ⟨h2, h3, h4⟩

/-- **O3 Control (Linear Independence Failure at `b = 2`):** `b = 2` is algebraic over `ℚ` and
`![1, b, b^2, b^3, b^4]` fails `ℚ`-linear independence in `ℝ`. -/
theorem o3_decoy_b_eq_two_not_linearIndependent :
    IsAlgebraic ℚ (2 : ℝ) ∧
    ¬ LinearIndependent ℚ ![(1 : ℝ), (2 : ℝ), (2 : ℝ) ^ 2, (2 : ℝ) ^ 3, (2 : ℝ) ^ 4] := by
  refine ⟨by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)), fun hlin => ?_⟩
  rw [Fintype.linearIndependent_iff] at hlin
  let c : Fin 5 → ℚ := ![-2, 1, 0, 0, 0]
  have hsum : ∑ i : Fin 5,
      c i • ![(1 : ℝ), (2 : ℝ), (2 : ℝ) ^ 2, (2 : ℝ) ^ 3, (2 : ℝ) ^ 4] i = 0 := by
    simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, c, Rat.smul_def]
    norm_num
  have hc1 : c 1 = 0 := hlin c hsum 1
  simp [c] at hc1

/-- **O3 Control (Column Tuple Failure at `b = 2, N = 65536`):** the column tuple
`![log 65536, 2 * log 65536, 2^2 * log 65536, 2^3 * log 65536]` also fails `ℚ`-linear independence. -/
theorem o3_decoy_b_eq_two_log_65536_not_linearIndependent :
    ¬ LinearIndependent ℚ
      ![(1 : ℝ) * Real.log 65536, (2 : ℝ) * Real.log 65536,
        (2 : ℝ) ^ 2 * Real.log 65536, (2 : ℝ) ^ 3 * Real.log 65536] := by
  intro hlin
  rw [Fintype.linearIndependent_iff] at hlin
  let c : Fin 4 → ℚ := ![-2, 1, 0, 0]
  have hsum : ∑ j : Fin 4,
      c j • ![(1 : ℝ) * Real.log 65536, (2 : ℝ) * Real.log 65536,
        (2 : ℝ) ^ 2 * Real.log 65536, (2 : ℝ) ^ 3 * Real.log 65536] j = 0 := by
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, c,
      Rat.smul_def]
    push_cast
    ring
  have hc1 : c 1 = 0 := hlin c hsum 1
  simp [c] at hc1

/-- Helper: if every element of `S : Set ℝ` is a natural number cast, then
`IntermediateField.adjoin ℚ S = ⊥` and its transcendence degree over `ℚ` is `0` (hence `< 2`). -/
private theorem adjoin_eq_bot_and_trdeg_zero_of_forall_natCast {S : Set ℝ}
    (hS : ∀ x ∈ S, ∃ n : ℕ, x = (n : ℝ)) :
    IntermediateField.adjoin ℚ S = ⊥ ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 0 ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)) := by
  have hbot : IntermediateField.adjoin ℚ S = ⊥ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      obtain ⟨n, rfl⟩ := hS x hx
      exact (⊥ : IntermediateField ℚ ℝ).natCast_mem n
    · exact bot_le
  have hInt : ∀ x ∈ S, IsIntegral ℚ x := by
    intro x hx
    obtain ⟨n, rfl⟩ := hS x hx
    have hmap : ((n : ℕ) : ℝ) = algebraMap ℚ ℝ (n : ℚ) := by simp
    rw [hmap]
    exact isIntegral_algebraMap
  have _ : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.isAlgebraic_adjoin hInt
  have htr0 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 0 :=
    trdeg_eq_zero
  refine ⟨hbot, htr0, ?_⟩
  rw [htr0]
  norm_num

/-- **O3 Control for Goal 1 (`b = 2, N = 65536`):** Despite `^4 2 = 65536`, every value
`65536 ^ (2 ^ k)` (`k : ℕ`) equals the natural number `65536 ^ (2 ^ k) ∈ ℚ`, so the 7-element
Goal 1 field collapses to `⊥` (`ℚ`) with `trdeg = 0` (`Transcendental ℚ π` cannot be dropped). -/
theorem o3_decoy_65536_pow_two_seven_collapses_to_rat :
    PiTower.tetration (2 : ℝ) 4 = ((65536 : ℤ) : ℝ) ∧
    (∀ k : ℕ, ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ k) = ((65536 ^ (2 ^ k) : ℕ) : ℝ)) ∧
    IntermediateField.adjoin ℚ
      {((65536 : ℤ) : ℝ) ^ (2 : ℝ),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 2),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 3),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 4),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 5),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 6),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 7)} = ⊥ ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {((65536 : ℤ) : ℝ) ^ (2 : ℝ),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 2),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 3),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 4),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 5),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 6),
       ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 7)})) := by
  have hval : ∀ k : ℕ, ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ k) = ((65536 ^ (2 ^ k) : ℕ) : ℝ) := by
    intro k
    have hexp : ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
    rw [hexp, Real.rpow_natCast]
    push_cast; rfl
  obtain ⟨hbot, _, hnot2⟩ := adjoin_eq_bot_and_trdeg_zero_of_forall_natCast
    (S := {((65536 : ℤ) : ℝ) ^ (2 : ℝ),
           ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 2),
           ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 3),
           ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 4),
           ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 5),
           ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 6),
           ((65536 : ℤ) : ℝ) ^ ((2 : ℝ) ^ 7)}) (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨65536 ^ (2 ^ 1), by simpa using hval 1⟩
      · exact ⟨65536 ^ (2 ^ 2), hval 2⟩
      · exact ⟨65536 ^ (2 ^ 3), hval 3⟩
      · exact ⟨65536 ^ (2 ^ 4), hval 4⟩
      · exact ⟨65536 ^ (2 ^ 5), hval 5⟩
      · exact ⟨65536 ^ (2 ^ 6), hval 6⟩
      · exact ⟨65536 ^ (2 ^ 7), hval 7⟩)
  exact ⟨o3_decoy_tet_two_values.2.2, hval, hbot, hnot2⟩

/-- **O3 Control for Goal 2 (`b = 2, ^3 2 = 16, N = 65536`):** At `b = 2`, `IsAlgebraic ℚ (^3 2)`
holds while the 7-element field `ℚ(N^(^3 2), …, N^((^3 2)^7))` collapses to `⊥` (`trdeg = 0`),
certifying necessity of the `IsAlgebraic ℚ (^3 π)` disjunct in Goal 2. -/
theorem o3_decoy_65536_pow_tet3_two_seven_collapses_to_rat :
    IsAlgebraic ℚ (PiTower.tetration (2 : ℝ) 3) ∧
    IntermediateField.adjoin ℚ
      {((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 2),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 3),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 4),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 5),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 6),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 7)} = ⊥ ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 2),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 3),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 4),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 5),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 6),
       ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 7)})) := by
  have htet3 : PiTower.tetration (2 : ℝ) 3 = 16 := o3_decoy_tet_two_values.2.1
  have halg : IsAlgebraic ℚ (PiTower.tetration (2 : ℝ) 3) := by
    rw [htet3]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (16 : ℚ))
  have hval : ∀ k : ℕ,
      ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ k) = ((65536 ^ (16 ^ k) : ℕ) : ℝ) := by
    intro k
    rw [htet3]
    have hexp : ((16 : ℝ) ^ k) = ((16 ^ k : ℕ) : ℝ) := by push_cast; rfl
    rw [hexp, Real.rpow_natCast]
    push_cast; rfl
  obtain ⟨hbot, _, hnot2⟩ := adjoin_eq_bot_and_trdeg_zero_of_forall_natCast
    (S := {((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3),
           ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 2),
           ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 3),
           ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 4),
           ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 5),
           ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 6),
           ((65536 : ℤ) : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 7)}) (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨65536 ^ (16 ^ 1), by simpa using hval 1⟩
      · exact ⟨65536 ^ (16 ^ 2), hval 2⟩
      · exact ⟨65536 ^ (16 ^ 3), hval 3⟩
      · exact ⟨65536 ^ (16 ^ 4), hval 4⟩
      · exact ⟨65536 ^ (16 ^ 5), hval 5⟩
      · exact ⟨65536 ^ (16 ^ 6), hval 6⟩
      · exact ⟨65536 ^ (16 ^ 7), hval 7⟩)
  exact ⟨halg, hbot, hnot2⟩

/-- **O3 Control for Goal 3b (`b = 2, b^b = 4, ^3 2 = 16`):** At `b = 2`, `IsAlgebraic ℚ (2^2)` holds
while `ℚ(^3 2, 2^((2^2)^2), …, 2^((2^2)^8))` collapses to `⊥` (`trdeg = 0`), certifying necessity of
the `IsAlgebraic ℚ (Real.pi ^ Real.pi)` disjunct in Goal 3b. -/
theorem o3_decoy_tet2_two_powers_eight_collapses_to_rat :
    IsAlgebraic ℚ ((2 : ℝ) ^ (2 : ℝ)) ∧
    IntermediateField.adjoin ℚ
      {PiTower.tetration (2 : ℝ) 3,
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 2),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 3),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 4),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 5),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 6),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 7),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 8)} = ⊥ ∧
    ¬ (2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {PiTower.tetration (2 : ℝ) 3,
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 2),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 3),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 4),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 5),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 6),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 7),
       (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 8)})) := by
  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  have halg : IsAlgebraic ℚ ((2 : ℝ) ^ (2 : ℝ)) := by
    rw [h22]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (4 : ℚ))
  have hval : ∀ k : ℕ,
      (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ k) = ((2 ^ (4 ^ k) : ℕ) : ℝ) := by
    intro k
    rw [h22]
    have hexp : ((4 : ℝ) ^ k) = ((4 ^ k : ℕ) : ℝ) := by push_cast; rfl
    rw [hexp, Real.rpow_natCast]
    push_cast; rfl
  obtain ⟨hbot, _, hnot2⟩ := adjoin_eq_bot_and_trdeg_zero_of_forall_natCast
    (S := {PiTower.tetration (2 : ℝ) 3,
           (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 2),
           (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 3),
           (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 4),
           (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 5),
           (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 6),
           (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 7),
           (2 : ℝ) ^ (((2 : ℝ) ^ (2 : ℝ)) ^ 8)}) (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨16, by simpa using o3_decoy_tet_two_values.2.1⟩
      · exact ⟨2 ^ (4 ^ 2), hval 2⟩
      · exact ⟨2 ^ (4 ^ 3), hval 3⟩
      · exact ⟨2 ^ (4 ^ 4), hval 4⟩
      · exact ⟨2 ^ (4 ^ 5), hval 5⟩
      · exact ⟨2 ^ (4 ^ 6), hval 6⟩
      · exact ⟨2 ^ (4 ^ 7), hval 7⟩
      · exact ⟨2 ^ (4 ^ 8), hval 8⟩)
  exact ⟨halg, hbot, hnot2⟩

end PiTower.Staging.W4A1PureGm54Tet4
