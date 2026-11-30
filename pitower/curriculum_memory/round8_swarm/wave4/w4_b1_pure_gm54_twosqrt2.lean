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
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 4 (`w4_b1_pure_gm54_twosqrt2`): Pure `𝔾_m⁴` (`5 × 4`) `trdeg ≥ 2` on Seven `yTower` Values and Symmetric Conjugate Invariants

Track B (`two_pow_two_sqrt2_irrational`), Niche `N6_recombination`.

## Summary of Formalized Results (`PiTower.Staging.W4B1PureGm54TwoSqrt2`)

1. **Pure-Exponential `𝔾_m⁴` (`5 × 4`, `20 > 18`, `L₀ = 0`) Engine (`Section 1`):**
   - Adapts Waldschmidt's pure-exponential `5 × 4` small-transcendence-degree engine
     `gm_trdeg_two_five_four` inside `PiTower.Staging.W4B1PureGm54TwoSqrt2`, reusing
     `PiTower.PiTowerTrdegTwo` (`Rep`, `exists_package`, `norm_step`, `EBN`,
     `gelfond_contradiction`) and `PiTower.TijdemanZeroEstimate` at degree `L₀ = 0`.
   - Applies `gm_trdeg_two_five_four` to general `5 × 4` integer sumsets in
     `yTower (k : ℤ) := (2 : ℝ) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ k)` via
     `yTower_sumset_five_four_not_all_algebraic_over`.

2. **Unconditional Pure `trdeg ≥ 2` on 7 `yTower` Values & Scale-Invariant Generalization (`Section 2`):**
   - Evaluates `gm_trdeg_two_five_four` on `A = ![-2, -1, 0, 1, 2]` (`x_i = α^{a_i}`) and
     `B = ![-1, 0, 1, 2]` (`y_j = α^{b_j} log 2`) with `α = 2^√2` unconditionally transcendental,
     and more generally on `A_m = ![-2m, -m, 0, m, 2m]` and `B_m = ![-m, 0, m, 2m]` for any
     nonzero `m : ℤ`.
   - All 20 pure exponentials collapse to `{yTower (-3m), yTower (-2m), yTower (-m), yTower 0,
     yTower m, yTower (2m), yTower (3m), yTower (4m)}`, and `yTower 0 = 2 ∈ ℚ` drops out over
     every `ℚ⟮θ⟯`.
   - Proves unconditionally, with zero `2^√2` and zero `log 2` adjoined:
     - `exists_algIndep_pair_pure_yTower_seven_scaled` and `two_le_trdeg_pure_yTower_seven_scaled`
       for every `m : ℤ` (`m ≠ 0`);
     - `exists_algIndep_pair_pure_yTower_seven` and `two_le_trdeg_pure_yTower_seven` for
       `{yTower (-3), yTower (-2), yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4}`;
     - `exists_algIndep_pair_pure_yTower_one_to_eight` and `two_le_trdeg_pure_yTower_one_to_eight`
       for the positive-only 8-element set `{yTower 1, …, yTower 8}`.

3. **Symmetric Conjugate Invariants `symSum k` & `symProd k` (`Section 3`):**
   - Defines `symSum k = yTower k + yTower (-k)` and `symProd k = yTower k * yTower (-k)`.
   - Proves `yTower k` and `yTower (-k)` satisfy the monic quadratic
     `X^2 - symSum k * X + symProd k = 0` and are integral and algebraic over
     `ℚ(symSum k, symProd k)`.
   - Deduces unconditionally:
     - `exists_transcendental_symSum_or_symProd_one_two` (and its `m ≠ 0` scaled generalization):
       `Transcendental ℚ (symSum 1) ∨ Transcendental ℚ (symProd 1) ∨ Transcendental ℚ (symSum 2) ∨ Transcendental ℚ (symProd 2)`;
     - `two_le_trdeg_symSum_symProd_one_to_four` (plus scaled generalization and exact `trdeg`
       equality with `{yTower (-4), …, yTower 4}`):
       `2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {symSum 1, symProd 1, symSum 2, symProd 2, symSum 3, symProd 3, symSum 4, symProd 4})`.

4. **O3 Hypothesis-Necessity Controls (`Section 4`):**
   - Verifies `yTower 0 = 2`, rational drop-out from `IntermediateField.adjoin ℚ`, failure of
     `ℚ`-linear independence of `![1, u, u^2, u^3, u^4]` at the algebraic decoy `u = 2`, and
     algebraicity of all `yTowerOf 2 k = 2^(2^k)` (`k : ℤ`) over `ℚ`.
-/

namespace PiTower.Staging.W4B1PureGm54TwoSqrt2

open scoped Cardinal Polynomial
open IntermediateField

/-! ## Section 1: Pure-Exponential `𝔾_m⁴` (`5 × 4`) Small-Transcendence-Degree Engine -/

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

/-! ## Section 2: Unconditional Pure `trdeg ≥ 2` on 7 `yTower` Values & Scale-Invariant Generalization -/

/-- Base exponent `α = 2 ^ √2`, unconditionally transcendental over `ℚ` by Gelfond–Schneider. -/
noncomputable def twoSqrt2 : ℝ :=
  (2 : ℝ) ^ Real.sqrt 2

/-- Full `ℤ`-indexed conjugate power-tower family `yTower k = 2 ^ ((2 ^ √2) ^ k)`. -/
noncomputable def yTower (k : ℤ) : ℝ :=
  (2 : ℝ) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ k)

/-- Positivity of `2 ^ √2`. -/
theorem twoSqrt2_pos : 0 < (2 : ℝ) ^ Real.sqrt 2 :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Strict lower bound `1 < 2 ^ √2`. -/
theorem one_lt_twoSqrt2 : 1 < (2 : ℝ) ^ Real.sqrt 2 :=
  Real.one_lt_rpow (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

/-- `yTower 0 = 2`. -/
theorem yTower_zero : yTower 0 = 2 := by
  unfold yTower
  rw [zpow_zero, Real.rpow_one]

/-- `yTower 1 = 2 ^ (2 ^ √2)`. -/
theorem yTower_one : yTower 1 = (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) := by
  unfold yTower
  rw [zpow_one]

/-- `yTower (-1) = 2 ^ (2 ^ (-√2))`. -/
theorem yTower_neg_one : yTower (-1) = (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) := by
  unfold yTower
  rw [zpow_neg_one, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Positivity of `yTower k` for every `k : ℤ`. -/
theorem yTower_pos (k : ℤ) : 0 < yTower k :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Strict monotonicity of `k ↦ yTower k` on `ℤ`. -/
theorem yTower_strictMono : StrictMono yTower := by
  intro k m hkm
  unfold yTower
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (zpow_right_strictMono₀ one_lt_twoSqrt2 hkm)

/-- Injectivity of `yTower : ℤ → ℝ`. -/
theorem yTower_injective : Function.Injective yTower :=
  yTower_strictMono.injective

/-- `yTower 0 = 2` is algebraic over `ℚ`. -/
theorem isAlgebraic_yTower_zero : IsAlgebraic ℚ (yTower 0) := by
  rw [yTower_zero]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))

/-- `yTower 0` is not transcendental over `ℚ`. -/
theorem not_transcendental_yTower_zero : ¬ Transcendental ℚ (yTower 0) :=
  fun h => h isAlgebraic_yTower_zero

/-- Over every simple extension `ℚ⟮θ⟯` (`θ : ℂ`), `yTower 0 = 2` is algebraic over `ℚ⟮θ⟯`. -/
theorem isAlgebraic_yTower_zero_over (θ : ℂ) :
    IsAlgebraic ℚ⟮θ⟯ ((yTower 0 : ℝ) : ℂ) := by
  rw [yTower_zero, Complex.ofReal_ofNat]
  exact isAlgebraic_algebraMap (R := ℚ⟮θ⟯) (A := ℂ) ⟨(2 : ℂ), by simpa using (ℚ⟮θ⟯).natCast_mem 2⟩

/-- Complex lift of `PiTower.transcendental_two_rpow_sqrt_two`. -/
theorem transcendental_twoSqrt2_C :
    Transcendental ℚ (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) :=
  PiTower.MoonshotFourExpAndTowerReductions.transcendental_two_rpow_sqrt_two_C

/-- General `zpow` `ℚ`-linear independence in `ℂ`: for any `t : ℂ` transcendental over `ℚ`,
any nonzero scalar `c : ℂ`, and any injective integer index map `s : Fin n → ℤ`, the family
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

/-- Complex exponential identity `exp ((2^√2)^a * ((2^√2)^b * log 2)) = yTower (a + b)` in `ℂ`. -/
theorem cexp_yTower_grid (a b : ℤ) :
    Complex.exp (((((2 : ℝ) ^ Real.sqrt 2) ^ a : ℝ) : ℂ) *
      ((((2 : ℝ) ^ Real.sqrt 2) ^ b * Real.log 2 : ℝ) : ℂ)) =
      ((yTower (a + b) : ℝ) : ℂ) := by
  unfold yTower
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (((2 : ℝ) ^ Real.sqrt 2) ^ (a + b)),
    zpow_add₀ twoSqrt2_pos.ne' a b]
  ring

/-- General pure `5 × 4` sumset theorem on `yTower`: for any injective `a : Fin 5 → ℤ`, any
injective `b : Fin 4 → ℤ`, and any `θ : ℂ`, the twenty pure tower values `yTower (a i + b j)`
cannot all be algebraic over `ℚ⟮θ⟯`. -/
theorem yTower_sumset_five_four_not_all_algebraic_over
    {a : Fin 5 → ℤ} {b : Fin 4 → ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b) (θ : ℂ) :
    ¬ ∀ (i : Fin 5) (j : Fin 4), IsAlgebraic ℚ⟮θ⟯ ((yTower (a i + b j) : ℝ) : ℂ) := by
  intro hY
  let x : Fin 5 → ℂ := fun i => (((((2 : ℝ) ^ Real.sqrt 2) ^ (a i) : ℝ)) : ℂ)
  let y : Fin 4 → ℂ := fun j => (((((2 : ℝ) ^ Real.sqrt 2) ^ (b j) * Real.log 2 : ℝ)) : ℂ)
  have hlog2_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hx : LinearIndependent ℚ x := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C one_ne_zero ha
    convert h1 using 1
    funext i
    simp only [x, Complex.ofReal_zpow, one_mul]
  have hy : LinearIndependent ℚ y := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C hlog2_ne hb
    convert h1 using 1
    funext j
    simp only [y, Complex.ofReal_mul, Complex.ofReal_zpow, mul_comm]
  refine gm_trdeg_two_five_four hx hy θ (fun i j => ?_)
  dsimp only [x, y]
  rw [cexp_yTower_grid (a i) (b j)]
  exact hY i j

/-- Canonical 5-element exponent grid `A = ![-2, -1, 0, 1, 2]`. -/
def gridA : Fin 5 → ℤ := ![-2, -1, 0, 1, 2]

/-- Canonical 4-element exponent grid `B = ![-1, 0, 1, 2]`. -/
def gridB : Fin 4 → ℤ := ![-1, 0, 1, 2]

/-- Scaled 5-element exponent grid `gridAScaled m = ![-2*m, -m, 0, m, 2*m]`. -/
def gridAScaled (m : ℤ) : Fin 5 → ℤ := fun i => gridA i * m

/-- Scaled 4-element exponent grid `gridBScaled m = ![-m, 0, m, 2*m]`. -/
def gridBScaled (m : ℤ) : Fin 4 → ℤ := fun j => gridB j * m

private theorem injective_gridA : Function.Injective gridA := by
  intro i₁ i₂ h
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [gridA]

private theorem injective_gridB : Function.Injective gridB := by
  intro j₁ j₂ h
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all [gridB]

private theorem injective_gridAScaled {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (gridAScaled m) := by
  intro i₁ i₂ h
  exact injective_gridA (mul_right_cancel₀ hm h)

private theorem injective_gridBScaled {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (gridBScaled m) := by
  intro j₁ j₂ h
  exact injective_gridB (mul_right_cancel₀ hm h)

/-- Over every `ℚ⟮θ⟯` (`θ : ℂ`) and every nonzero scale `m : ℤ`, at least one of the seven values
`{yTower (-3*m), yTower (-2*m), yTower (-m), yTower m, yTower (2*m), yTower (3*m), yTower (4*m)}`
is transcendental over `ℚ⟮θ⟯` (since `yTower 0 = 2 ∈ ℚ` is algebraic over `ℚ⟮θ⟯`). -/
theorem exists_transcendental_over_simple_adjoin_pure_yTower_seven_scaled
    (m : ℤ) (hm : m ≠ 0) (θ : ℂ) :
    ∃ k ∈ ({-3 * m, -2 * m, -m, m, 2 * m, 3 * m, 4 * m} : Finset ℤ),
      Transcendental ℚ⟮θ⟯ ((yTower k : ℝ) : ℂ) := by
  by_contra hcon
  push Not at hcon
  refine yTower_sumset_five_four_not_all_algebraic_over
    (injective_gridAScaled hm) (injective_gridBScaled hm) θ (fun i j => ?_)
  have halg : ∀ k ∈ ({-3 * m, -2 * m, -m, m, 2 * m, 3 * m, 4 * m} : Finset ℤ),
      IsAlgebraic ℚ⟮θ⟯ ((yTower k : ℝ) : ℂ) :=
    fun k hk => not_not.mp (hcon k hk)
  have hij : gridA i + gridB j ∈ ({0, -3, -2, -1, 1, 2, 3, 4} : Finset ℤ) := by
    revert i j; decide
  have hsum_eq : gridAScaled m i + gridBScaled m j = (gridA i + gridB j) * m := by
    dsimp only [gridAScaled, gridBScaled]; ring
  rw [hsum_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hij
  rcases hij with h | h | h | h | h | h | h | h
  · rw [h, zero_mul]
    exact isAlgebraic_yTower_zero_over θ
  · rw [h]
    exact halg (-3 * m) (by simp)
  · rw [h]
    exact halg (-2 * m) (by simp)
  · rw [h, neg_one_mul]
    exact halg (-m) (by simp)
  · rw [h, one_mul]
    exact halg m (by simp)
  · rw [h]
    exact halg (2 * m) (by simp)
  · rw [h]
    exact halg (3 * m) (by simp)
  · rw [h]
    exact halg (4 * m) (by simp)

/-- Helper pulling `AlgebraicIndependent ℚ ![((a : ℝ) : ℂ), ((b : ℝ) : ℂ)]` back to `ℝ` and
recording `a ≠ b`. -/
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

/-- Scale-invariant pure algebraic-independence pair theorem: for every nonzero `m : ℤ`, there
exist two distinct indices `i ≠ j` in `{-3*m, -2*m, -m, m, 2*m, 3*m, 4*m}` such that
`![yTower i, yTower j]` is algebraically independent over `ℚ`. -/
theorem exists_algIndep_pair_pure_yTower_seven_scaled (m : ℤ) (hm : m ≠ 0) :
    ∃ i ∈ ({-3 * m, -2 * m, -m, m, 2 * m, 3 * m, 4 * m} : Finset ℤ),
      ∃ j ∈ ({-3 * m, -2 * m, -m, m, 2 * m, 3 * m, 4 * m} : Finset ℤ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![yTower i, yTower j] := by
  obtain ⟨i, hi, htr_i0⟩ :=
    exists_transcendental_over_simple_adjoin_pure_yTower_seven_scaled m hm 0
  have htr_i : Transcendental ℚ ((yTower i : ℝ) : ℂ) :=
    Transcendental.of_tower_top ℚ htr_i0
  obtain ⟨j, hj, htr_j⟩ :=
    exists_transcendental_over_simple_adjoin_pure_yTower_seven_scaled m hm ((yTower i : ℝ) : ℂ)
  obtain ⟨hy_ne, hind⟩ := real_pair_algIndep_and_ne_of_transcendental htr_i htr_j
  exact ⟨i, hi, j, hj, fun hij => hy_ne (hij ▸ rfl), hind⟩

/-- Scale-invariant pure `trdeg ≥ 2` theorem on 7 `yTower` values (zero `2^√2` and zero `log 2`
adjoined): for every nonzero `m : ℤ`,
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {yTower (-3*m), yTower (-2*m), yTower (-m), yTower m, yTower (2*m), yTower (3*m), yTower (4*m)})`. -/
theorem two_le_trdeg_pure_yTower_seven_scaled (m : ℤ) (hm : m ≠ 0) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {yTower (-3 * m), yTower (-2 * m), yTower (-m),
        yTower m, yTower (2 * m), yTower (3 * m), yTower (4 * m)}) := by
  obtain ⟨i, hi, j, hj, _, hind⟩ := exists_algIndep_pair_pure_yTower_seven_scaled m hm
  have hi_mem : yTower i ∈ ({yTower (-3 * m), yTower (-2 * m), yTower (-m),
      yTower m, yTower (2 * m), yTower (3 * m), yTower (4 * m)} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hj_mem : yTower j ∈ ({yTower (-3 * m), yTower (-2 * m), yTower (-m),
      yTower m, yTower (2 * m), yTower (3 * m), yTower (4 * m)} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hi_mem hj_mem hind

/-- Unconditional pure algebraic-independence pair on 7 `yTower` values (`m = 1`): there exist
two distinct indices `i ≠ j` in `{-3, -2, -1, 1, 2, 3, 4}` such that `![yTower i, yTower j]` is
algebraically independent over `ℚ`. -/
theorem exists_algIndep_pair_pure_yTower_seven :
    ∃ i ∈ ({-3, -2, -1, 1, 2, 3, 4} : Finset ℤ),
      ∃ j ∈ ({-3, -2, -1, 1, 2, 3, 4} : Finset ℤ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![yTower i, yTower j] := by
  simpa using exists_algIndep_pair_pure_yTower_seven_scaled 1 one_ne_zero

/-- Unconditional pure `trdeg ≥ 2` on 7 `yTower` values (zero `2^√2` and zero `log 2` adjoined):
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {yTower (-3), yTower (-2), yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4})`. -/
theorem two_le_trdeg_pure_yTower_seven :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {yTower (-3), yTower (-2), yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4}) := by
  simpa using two_le_trdeg_pure_yTower_seven_scaled 1 one_ne_zero

/-- Subalgebra companion to `two_le_trdeg_pure_yTower_seven`. -/
theorem two_le_trdeg_subalgebra_pure_yTower_seven :
    2 ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ
      ({yTower (-3), yTower (-2), yTower (-1), yTower 1, yTower 2, yTower 3, yTower 4} : Set ℝ)) := by
  obtain ⟨i, hi, j, hj, _, hind⟩ := exists_algIndep_pair_pure_yTower_seven
  have hi_mem : yTower i ∈ ({yTower (-3), yTower (-2), yTower (-1),
      yTower 1, yTower 2, yTower 3, yTower 4} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hj_mem : yTower j ∈ ({yTower (-3), yTower (-2), yTower (-1),
      yTower 1, yTower 2, yTower 3, yTower 4} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_adjoin_of_pair hi_mem hj_mem hind

/-- Over every `ℚ⟮θ⟯` (`θ : ℂ`), at least one of the 8 positive-index values
`{yTower 1, …, yTower 8}` is transcendental over `ℚ⟮θ⟯` (from `A = ![0, 1, 2, 3, 4]` and
`B = ![1, 2, 3, 4]`). -/
theorem exists_transcendental_over_simple_adjoin_pure_yTower_one_to_eight (θ : ℂ) :
    ∃ k ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ),
      Transcendental ℚ⟮θ⟯ ((yTower k : ℝ) : ℂ) := by
  by_contra hcon
  push Not at hcon
  let aPos : Fin 5 → ℤ := ![0, 1, 2, 3, 4]
  let bPos : Fin 4 → ℤ := ![1, 2, 3, 4]
  have ha : Function.Injective aPos := by
    intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [aPos]
  have hb : Function.Injective bPos := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [bPos]
  refine yTower_sumset_five_four_not_all_algebraic_over ha hb θ (fun i j => ?_)
  have hij : aPos i + bPos j ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ) := by
    revert i j; decide
  exact not_not.mp (hcon (aPos i + bPos j) hij)

/-- Positive-only 8-element pure algebraic-independence pair theorem: there exist two distinct
indices `i ≠ j` in `{1, 2, 3, 4, 5, 6, 7, 8}` such that `![yTower i, yTower j]` is algebraically
independent over `ℚ`. -/
theorem exists_algIndep_pair_pure_yTower_one_to_eight :
    ∃ i ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ),
      ∃ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ),
        i ≠ j ∧ AlgebraicIndependent ℚ ![yTower i, yTower j] := by
  obtain ⟨i, hi, htr_i0⟩ := exists_transcendental_over_simple_adjoin_pure_yTower_one_to_eight 0
  have htr_i : Transcendental ℚ ((yTower i : ℝ) : ℂ) :=
    Transcendental.of_tower_top ℚ htr_i0
  obtain ⟨j, hj, htr_j⟩ :=
    exists_transcendental_over_simple_adjoin_pure_yTower_one_to_eight ((yTower i : ℝ) : ℂ)
  obtain ⟨hy_ne, hind⟩ := real_pair_algIndep_and_ne_of_transcendental htr_i htr_j
  exact ⟨i, hi, j, hj, fun hij => hy_ne (hij ▸ rfl), hind⟩

/-- Unconditional positive-only 8-element pure `trdeg ≥ 2` theorem:
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {yTower 1, yTower 2, yTower 3, yTower 4, yTower 5, yTower 6, yTower 7, yTower 8})`. -/
theorem two_le_trdeg_pure_yTower_one_to_eight :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {yTower 1, yTower 2, yTower 3, yTower 4, yTower 5, yTower 6, yTower 7, yTower 8}) := by
  obtain ⟨i, hi, j, hj, _, hind⟩ := exists_algIndep_pair_pure_yTower_one_to_eight
  have hi_mem : yTower i ∈ ({yTower 1, yTower 2, yTower 3, yTower 4,
      yTower 5, yTower 6, yTower 7, yTower 8} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hj_mem : yTower j ∈ ({yTower 1, yTower 2, yTower 3, yTower 4,
      yTower 5, yTower 6, yTower 7, yTower 8} : Set ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hi_mem hj_mem hind

/-! ## Section 3: Symmetric Conjugate Invariants (`symSum k`, `symProd k`) -/

/-- Symmetric conjugate sum `S_k = yTower k + yTower (-k)`. -/
noncomputable def symSum (k : ℕ) : ℝ :=
  yTower k + yTower (-k)

/-- Symmetric conjugate product `P_k = yTower k * yTower (-k)`. -/
noncomputable def symProd (k : ℕ) : ℝ :=
  yTower k * yTower (-k)

/-- At `k = 0`, `symSum 0 = 4` and `symProd 0 = 4`. -/
theorem symSum_zero_and_symProd_zero : symSum 0 = 4 ∧ symProd 0 = 4 := by
  unfold symSum symProd
  simp only [Nat.cast_zero, neg_zero, yTower_zero]
  norm_num

/-- Positive-index Vieta quadratic identity `(yTower k)^2 - symSum k * yTower k + symProd k = 0`. -/
theorem yTower_vieta_pos (k : ℕ) :
    (yTower k) ^ 2 - symSum k * yTower k + symProd k = 0 := by
  unfold symSum symProd
  ring

/-- Negative-index Vieta quadratic identity
`(yTower (-k))^2 - symSum k * yTower (-k) + symProd k = 0`. -/
theorem yTower_vieta_neg (k : ℕ) :
    (yTower (-k)) ^ 2 - symSum k * yTower (-k) + symProd k = 0 := by
  unfold symSum symProd
  ring

/-- Monic Vieta polynomial `X^2 - C s * X + C p` over any field `F`. -/
noncomputable def vietaPoly {F : Type*} [Field F] (s p : F) : F[X] :=
  Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p

/-- `vietaPoly s p = X^2 - C s * X + C p` is monic over any field `F`. -/
theorem monic_vietaPoly {F : Type*} [Field F] (s p : F) : (vietaPoly s p).Monic := by
  unfold vietaPoly
  have hdegX2 : (Polynomial.X ^ 2 : F[X]).degree = 2 := Polynomial.degree_X_pow 2
  have hd1 : (Polynomial.C s * Polynomial.X : F[X]).degree < (Polynomial.X ^ 2 : F[X]).degree := by
    calc (Polynomial.C s * Polynomial.X : F[X]).degree
        ≤ 1 := Polynomial.degree_C_mul_X_le s
      _ < 2 := by decide
      _ = (Polynomial.X ^ 2 : F[X]).degree := hdegX2.symm
  have hmon1 : (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X : F[X]).Monic :=
    (Polynomial.monic_X_pow 2).sub_of_left hd1
  have hdeg1 : (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X : F[X]).degree = 2 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hd1, hdegX2]
  have hd0 : (Polynomial.C p : F[X]).degree <
      (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X : F[X]).degree := by
    calc (Polynomial.C p : F[X]).degree
        ≤ 0 := Polynomial.degree_C_le
      _ < 2 := by decide
      _ = _ := hdeg1.symm
  exact hmon1.add_of_left hd0

/-- Over ANY intermediate field `F : IntermediateField ℚ ℝ` containing `symSum k` and `symProd k`,
both `yTower k` and `yTower (-k)` are integral over `F` via `X^2 - symSum k * X + symProd k = 0`. -/
theorem isIntegral_yTower_of_mem_sym {F : IntermediateField ℚ ℝ} (k : ℕ)
    (hs : symSum k ∈ F) (hp : symProd k ∈ F) :
    IsIntegral F (yTower k) ∧ IsIntegral F (yTower (-k)) := by
  let sF : F := ⟨symSum k, hs⟩
  let pF : F := ⟨symProd k, hp⟩
  have hmon : (vietaPoly sF pF).Monic := monic_vietaPoly sF pF
  refine ⟨⟨vietaPoly sF pF, hmon, ?_⟩, ⟨vietaPoly sF pF, hmon, ?_⟩⟩
  · rw [← Polynomial.aeval_def]
    simp only [vietaPoly, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C]
    exact yTower_vieta_pos k
  · rw [← Polynomial.aeval_def]
    simp only [vietaPoly, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C]
    exact yTower_vieta_neg k

/-- Both `yTower k` and `yTower (-k)` are integral over `ℚ(symSum k, symProd k)`. -/
theorem isIntegral_yTower_over_symField (k : ℕ) :
    IsIntegral (IntermediateField.adjoin ℚ ({symSum k, symProd k} : Set ℝ)) (yTower k) ∧
    IsIntegral (IntermediateField.adjoin ℚ ({symSum k, symProd k} : Set ℝ)) (yTower (-k)) :=
  isIntegral_yTower_of_mem_sym k
    (IntermediateField.subset_adjoin ℚ _ (by simp))
    (IntermediateField.subset_adjoin ℚ _ (by simp))

/-- Both `yTower k` and `yTower (-k)` are algebraic over `ℚ(symSum k, symProd k)`. -/
theorem isAlgebraic_yTower_over_symField (k : ℕ) :
    IsAlgebraic (IntermediateField.adjoin ℚ ({symSum k, symProd k} : Set ℝ)) (yTower k) ∧
    IsAlgebraic (IntermediateField.adjoin ℚ ({symSum k, symProd k} : Set ℝ)) (yTower (-k)) := by
  obtain ⟨hpos, hneg⟩ := isIntegral_yTower_over_symField k
  exact ⟨hpos.isAlgebraic, hneg.isAlgebraic⟩

/-- If `symSum k` and `symProd k` are both algebraic over `ℚ`, then both `yTower k` and
`yTower (-k)` are algebraic over `ℚ`. -/
theorem isAlgebraic_yTower_of_symSum_and_symProd {k : ℕ}
    (hs : IsAlgebraic ℚ (symSum k)) (hp : IsAlgebraic ℚ (symProd k)) :
    IsAlgebraic ℚ (yTower k) ∧ IsAlgebraic ℚ (yTower (-k)) := by
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({symSum k, symProd k} : Set ℝ)
  have _ : Algebra.IsAlgebraic ℚ F := by
    refine IntermediateField.isAlgebraic_adjoin (fun x hx => ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hs.isIntegral
    · exact hp.isIntegral
  obtain ⟨hpos, hneg⟩ := isAlgebraic_yTower_over_symField k
  exact ⟨hpos.restrictScalars ℚ, hneg.restrictScalars ℚ⟩

/-- Uniform Six-Exponentials triple on `yTower`: for every `m : ℤ` (`m ≠ 0`), at least one of
`yTower (-m)`, `yTower m`, `yTower (2 * m)` is unconditionally transcendental over `ℚ`. -/
theorem exists_transcendental_yTower_triple (m : ℤ) (hm : m ≠ 0) :
    Transcendental ℚ (yTower (-m)) ∨
    Transcendental ℚ (yTower m) ∨
    Transcendental ℚ (yTower (2 * m)) := by
  let a : Fin 2 → ℤ := ![0, -m]
  let b : Fin 3 → ℤ := ![0, m, 2 * m]
  have ha : Function.Injective a := by
    intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [a]
  have hb : Function.Injective b := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [b]
  let x : Fin 2 → ℂ := fun i => (((((2 : ℝ) ^ Real.sqrt 2) ^ (a i) : ℝ)) : ℂ)
  let y : Fin 3 → ℂ := fun j => (((((2 : ℝ) ^ Real.sqrt 2) ^ (b j) * Real.log 2 : ℝ)) : ℂ)
  have hlog2_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hx : LinearIndependent ℚ x := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C one_ne_zero ha
    convert h1 using 1; funext i; simp only [x, Complex.ofReal_zpow, one_mul]
  have hy : LinearIndependent ℚ y := by
    have h1 := linearIndependent_mul_zpow_of_transcendental transcendental_twoSqrt2_C hlog2_ne hb
    convert h1 using 1; funext j; simp only [y, Complex.ofReal_mul, Complex.ofReal_zpow, mul_comm]
  obtain ⟨i, j, htr⟩ := PiTower.SixExponentials.t1_4a x y hx hy
  change Transcendental ℚ (Complex.exp (x i * y j)) at htr
  dsimp only [x, y] at htr
  rw [cexp_yTower_grid (a i) (b j)] at htr
  have hreal := PiTower.transcendental_real_of_ofReal htr
  fin_cases i <;> fin_cases j
  · exfalso
    simp [a, b] at hreal
    exact not_transcendental_yTower_zero hreal
  · right; left
    simpa [a, b] using hreal
  · right; right
    simpa [a, b] using hreal
  · left
    simpa [a, b] using hreal
  · exfalso
    simp [a, b] at hreal
    exact not_transcendental_yTower_zero hreal
  · right; left
    simp [a, b] at hreal
    rwa [show -m + 2 * m = m by ring] at hreal

/-- Scale-uniform Six-Exponentials theorem on symmetric conjugate invariants: for every nonzero
natural number `m : ℕ` (`m ≠ 0`), at least one of `symSum m`, `symProd m`, `symSum (2 * m)`,
`symProd (2 * m)` is unconditionally transcendental over `ℚ`. -/
theorem exists_transcendental_symSum_or_symProd_scaled (m : ℕ) (hm : m ≠ 0) :
    Transcendental ℚ (symSum m) ∨
    Transcendental ℚ (symProd m) ∨
    Transcendental ℚ (symSum (2 * m)) ∨
    Transcendental ℚ (symProd (2 * m)) := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨hS1, hP1, hS2, hP2⟩
  have hm1 := isAlgebraic_yTower_of_symSum_and_symProd (not_not.mp hS1) (not_not.mp hP1)
  have hm2 := isAlgebraic_yTower_of_symSum_and_symProd (not_not.mp hS2) (not_not.mp hP2)
  have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rcases exists_transcendental_yTower_triple (m : ℤ) hmZ with htr | htr | htr
  · exact htr hm1.2
  · exact htr hm1.1
  · have hcast : (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [hcast] at htr
    exact htr hm2.1

/-- Unconditional Six-Exponentials theorem on symmetric conjugate invariants (`k = 1, 2`):
`Transcendental ℚ (symSum 1) ∨ Transcendental ℚ (symProd 1) ∨ Transcendental ℚ (symSum 2) ∨ Transcendental ℚ (symProd 2)`. -/
theorem exists_transcendental_symSum_or_symProd_one_two :
    Transcendental ℚ (symSum 1) ∨
    Transcendental ℚ (symProd 1) ∨
    Transcendental ℚ (symSum 2) ∨
    Transcendental ℚ (symProd 2) := by
  simpa using exists_transcendental_symSum_or_symProd_scaled 1 one_ne_zero

/-- General transcendence-degree comparison under integral extensions: if every element of `T : Set ℝ`
is integral over `IntermediateField.adjoin ℚ S`, then
`Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)`. -/
theorem trdeg_adjoin_le_of_forall_isIntegral {S T : Set ℝ}
    (hT : ∀ t ∈ T, IsIntegral (IntermediateField.adjoin ℚ S) t) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) := by
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  let L : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (S ∪ T)
  have hTL : IntermediateField.adjoin ℚ T ≤ L :=
    IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_right
  have hmono : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) ≤ Algebra.trdeg ℚ L :=
    trdeg_le_of_injective (IntermediateField.inclusion hTL)
      (IntermediateField.inclusion_injective hTL)
  have hKL : K ≤ L := IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left
  let ι : K →ₐ[ℚ] L := IntermediateField.inclusion hKL
  let _ : Algebra K L := ι.toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr
    (IntermediateField.inclusion_injective hKL)
  have htr_add := trdeg_add_eq (A := L) ℚ K
  let U : Set L := {z : L | (z : ℝ) ∈ S ∪ T}
  have hU_int : ∀ z ∈ U, IsIntegral K z := by
    intro z hz
    rcases hz with hzS | hzT
    · have hzK : (z : ℝ) ∈ K := IntermediateField.subset_adjoin ℚ S hzS
      have hzeq : z = algebraMap K L ⟨(z : ℝ), hzK⟩ := Subtype.ext rfl
      rw [hzeq]
      exact isIntegral_algebraMap
    · rcases hT (z : ℝ) hzT with ⟨p, hpmon, hpeval⟩
      rw [← Polynomial.aeval_def] at hpeval
      refine ⟨p, hpmon, ?_⟩
      rw [← Polynomial.aeval_def]
      let φ : L →ₐ[K] ℝ :=
        { toRingHom := L.val.toRingHom
          commutes' := fun _ => rfl }
      have hmap : φ (Polynomial.aeval z p) = Polynomial.aeval (z : ℝ) p :=
        (Polynomial.aeval_algHom_apply φ z p).symm
      apply Subtype.ext
      change φ (Polynomial.aeval z p) = 0
      rw [hmap, hpeval]
  have hsub : L ≤ ((IntermediateField.adjoin K U).restrictScalars ℚ).map L.val := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have hxL : x ∈ L := IntermediateField.subset_adjoin ℚ (S ∪ T) hx
    exact ⟨⟨x, hxL⟩, IntermediateField.subset_adjoin K U hx, rfl⟩
  have htop : IntermediateField.adjoin K U = ⊤ := by
    ext ⟨y, hy⟩
    simp only [IntermediateField.mem_top, iff_true]
    obtain ⟨z, hz, hzy⟩ := hsub hy
    have hzw : z = ⟨y, hy⟩ := Subtype.ext hzy
    rwa [← hzw]
  have halgU : Algebra.IsAlgebraic K (IntermediateField.adjoin K U) :=
    IntermediateField.isAlgebraic_adjoin hU_int
  have _ : Algebra.IsAlgebraic K L := by
    constructor
    intro x
    have hxU : x ∈ IntermediateField.adjoin K U := by rw [htop]; trivial
    rcases halgU.isAlgebraic ⟨x, hxU⟩ with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hmap := Polynomial.aeval_algHom_apply
      (IntermediateField.val (IntermediateField.adjoin K U)) ⟨x, hxU⟩ p
    simpa [hpeval] using hmap
  have htr_zero : Algebra.trdeg K L = 0 := trdeg_eq_zero
  rw [htr_zero, add_zero] at htr_add
  exact hmono.trans htr_add.symm.le

/-- Scale-uniform `trdeg ≥ 2` on 8 symmetric conjugate invariants: for every `m : ℕ` (`m ≠ 0`),
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {symSum m, symProd m, symSum (2*m), symProd (2*m), symSum (3*m), symProd (3*m), symSum (4*m), symProd (4*m)})`. -/
theorem two_le_trdeg_symSum_symProd_scaled (m : ℕ) (hm : m ≠ 0) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {symSum m, symProd m, symSum (2 * m), symProd (2 * m),
        symSum (3 * m), symProd (3 * m), symSum (4 * m), symProd (4 * m)}) := by
  let Ssym : Set ℝ :=
    {symSum m, symProd m, symSum (2 * m), symProd (2 * m),
      symSum (3 * m), symProd (3 * m), symSum (4 * m), symProd (4 * m)}
  let S7 : Set ℝ :=
    {yTower (-3 * (m : ℤ)), yTower (-2 * (m : ℤ)), yTower (-(m : ℤ)),
      yTower (m : ℤ), yTower (2 * (m : ℤ)), yTower (3 * (m : ℤ)), yTower (4 * (m : ℤ))}
  have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h2 : 2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S7) :=
    two_le_trdeg_pure_yTower_seven_scaled (m : ℤ) hmZ
  refine h2.trans (trdeg_adjoin_le_of_forall_isIntegral fun t ht => ?_)
  have hm1 := isIntegral_yTower_of_mem_sym (F := IntermediateField.adjoin ℚ Ssym) m
    (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
    (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
  have hm2 := isIntegral_yTower_of_mem_sym (F := IntermediateField.adjoin ℚ Ssym) (2 * m)
    (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
    (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
  have hm3 := isIntegral_yTower_of_mem_sym (F := IntermediateField.adjoin ℚ Ssym) (3 * m)
    (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
    (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
  have hm4 := isIntegral_yTower_of_mem_sym (F := IntermediateField.adjoin ℚ Ssym) (4 * m)
    (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
    (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
  simp only [S7, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : -3 * (m : ℤ) = -((3 * m : ℕ) : ℤ) := by push_cast; ring
    rw [heq]; exact hm3.2
  · have heq : -2 * (m : ℤ) = -((2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [heq]; exact hm2.2
  · exact hm1.2
  · exact hm1.1
  · have heq : 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [heq]; exact hm2.1
  · have heq : 3 * (m : ℤ) = ((3 * m : ℕ) : ℤ) := by push_cast; ring
    rw [heq]; exact hm3.1
  · have heq : 4 * (m : ℤ) = ((4 * m : ℕ) : ℤ) := by push_cast; ring
    rw [heq]; exact hm4.1

/-- Unconditional `trdeg ≥ 2` on the symmetric conjugate invariants (`k = 1, 2, 3, 4`):
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {symSum 1, symProd 1, symSum 2, symProd 2, symSum 3, symProd 3, symSum 4, symProd 4})`. -/
theorem two_le_trdeg_symSum_symProd_one_to_four :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {symSum 1, symProd 1, symSum 2, symProd 2, symSum 3, symProd 3, symSum 4, symProd 4}) := by
  simpa using two_le_trdeg_symSum_symProd_scaled 1 one_ne_zero

/-- Exact transcendence-degree identity between the 8 symmetric conjugate invariants `(S_k, P_k)`
(`1 ≤ k ≤ 4`) and the 8-element symmetric `yTower` set `{y_{-4}, …, y_{-1}, y_1, …, y_4}`. -/
theorem trdeg_symSum_symProd_one_to_four_eq :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {symSum 1, symProd 1, symSum 2, symProd 2, symSum 3, symProd 3, symSum 4, symProd 4}) =
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {yTower (-4), yTower (-3), yTower (-2), yTower (-1),
        yTower 1, yTower 2, yTower 3, yTower 4}) := by
  let Ssym : Set ℝ :=
    {symSum 1, symProd 1, symSum 2, symProd 2, symSum 3, symProd 3, symSum 4, symProd 4}
  let S8 : Set ℝ :=
    {yTower (-4), yTower (-3), yTower (-2), yTower (-1),
      yTower 1, yTower 2, yTower 3, yTower 4}
  apply le_antisymm
  · have hsub : IntermediateField.adjoin ℚ Ssym ≤ IntermediateField.adjoin ℚ S8 := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hm_n4 : yTower (-4) ∈ IntermediateField.adjoin ℚ S8 :=
        IntermediateField.subset_adjoin ℚ S8 (by simp [S8])
      have hm_n3 : yTower (-3) ∈ IntermediateField.adjoin ℚ S8 :=
        IntermediateField.subset_adjoin ℚ S8 (by simp [S8])
      have hm_n2 : yTower (-2) ∈ IntermediateField.adjoin ℚ S8 :=
        IntermediateField.subset_adjoin ℚ S8 (by simp [S8])
      have hm_n1 : yTower (-1) ∈ IntermediateField.adjoin ℚ S8 :=
        IntermediateField.subset_adjoin ℚ S8 (by simp [S8])
      have hm_1 : yTower 1 ∈ IntermediateField.adjoin ℚ S8 :=
        IntermediateField.subset_adjoin ℚ S8 (by simp [S8])
      have hm_2 : yTower 2 ∈ IntermediateField.adjoin ℚ S8 :=
        IntermediateField.subset_adjoin ℚ S8 (by simp [S8])
      have hm_3 : yTower 3 ∈ IntermediateField.adjoin ℚ S8 :=
        IntermediateField.subset_adjoin ℚ S8 (by simp [S8])
      have hm_4 : yTower 4 ∈ IntermediateField.adjoin ℚ S8 :=
        IntermediateField.subset_adjoin ℚ S8 (by simp [S8])
      simp only [Ssym, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [symSum] using add_mem hm_1 hm_n1
      · simpa [symProd] using mul_mem hm_1 hm_n1
      · simpa [symSum] using add_mem hm_2 hm_n2
      · simpa [symProd] using mul_mem hm_2 hm_n2
      · simpa [symSum] using add_mem hm_3 hm_n3
      · simpa [symProd] using mul_mem hm_3 hm_n3
      · simpa [symSum] using add_mem hm_4 hm_n4
      · simpa [symProd] using mul_mem hm_4 hm_n4
    exact trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub)
  · refine trdeg_adjoin_le_of_forall_isIntegral fun t ht => ?_
    have h1 := isIntegral_yTower_of_mem_sym (F := IntermediateField.adjoin ℚ Ssym) 1
      (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
      (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
    have h2 := isIntegral_yTower_of_mem_sym (F := IntermediateField.adjoin ℚ Ssym) 2
      (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
      (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
    have h3 := isIntegral_yTower_of_mem_sym (F := IntermediateField.adjoin ℚ Ssym) 3
      (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
      (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
    have h4 := isIntegral_yTower_of_mem_sym (F := IntermediateField.adjoin ℚ Ssym) 4
      (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
      (IntermediateField.subset_adjoin ℚ Ssym (by simp [Ssym]))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using h4.2
    · simpa using h3.2
    · simpa using h2.2
    · simpa using h1.2
    · simpa using h1.1
    · simpa using h2.1
    · simpa using h3.1
    · simpa using h4.1

/-! ## Section 4: O3 Hypothesis-Necessity & Decoy Controls -/

/-- Rational drop-out verification: adjoining `yTower 0 = 2 ∈ ℚ` does not change
`IntermediateField.adjoin ℚ S` for any `S : Set ℝ`. -/
theorem adjoin_insert_yTower_zero_eq (S : Set ℝ) :
    IntermediateField.adjoin ℚ (insert (yTower 0) S) = IntermediateField.adjoin ℚ S := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | hxS
    · rw [yTower_zero]
      exact (IntermediateField.adjoin ℚ S).natCast_mem 2
    · exact IntermediateField.subset_adjoin ℚ S hxS
  · exact IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert _ _)

/-- O3 Control: `u = 2` is algebraic over `ℚ` and fails `ℚ`-linear independence of
`![1, u, u^2, u^3, u^4]` in `ℝ`. -/
theorem o3_u_eq_two_not_linearIndependent :
    IsAlgebraic ℚ (2 : ℝ) ∧
    ¬ LinearIndependent ℚ ![(1 : ℝ), (2 : ℝ), (2 : ℝ) ^ 2, (2 : ℝ) ^ 3, (2 : ℝ) ^ 4] := by
  refine ⟨by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)), fun hlin => ?_⟩
  rw [Fintype.linearIndependent_iff] at hlin
  let c : Fin 5 → ℚ := ![-2, 1, 0, 0, 0]
  have hsum : ∑ i : Fin 5, c i • ![(1 : ℝ), (2 : ℝ), (2 : ℝ) ^ 2, (2 : ℝ) ^ 3, (2 : ℝ) ^ 4] i = 0 := by
    simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, c, Rat.smul_def]
    norm_num
  have hc1 : c 1 = 0 := hlin c hsum 1
  simp [c] at hc1

/-- O3 Control (centered `zpow` grid `![u^(-2), u^(-1), 1, u, u^2]` at `u = 2` in `ℂ`):
`u = 2` fails `ℚ`-linear independence on the shifted `A = ![-2, -1, 0, 1, 2]` power tuple too. -/
theorem o3_u_eq_two_zpow_gridA_not_linearIndependent :
    ¬ LinearIndependent ℚ (fun i : Fin 5 => (2 : ℂ) ^ (gridA i)) := by
  intro hlin
  rw [Fintype.linearIndependent_iff] at hlin
  let c : Fin 5 → ℚ := ![0, 0, -2, 1, 0]
  have hsum : ∑ i : Fin 5, c i • ((2 : ℂ) ^ (gridA i)) = 0 := by
    simp only [Fin.sum_univ_five, Fin.isValue, c, gridA, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Rat.smul_def]
    norm_num
  have hc3 : c 3 = 0 := hlin c hsum 3
  simp [c] at hc3

/-- Parametrized base-2 tower `yTowerOf u k = 2 ^ (u ^ k)` for general base exponent `u : ℝ`. -/
noncomputable def yTowerOf (u : ℝ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ (u ^ k)

/-- At `u = 2 ^ √2`, `yTowerOf` recovers `yTower`. -/
theorem yTowerOf_twoSqrt2 (k : ℤ) : yTowerOf ((2 : ℝ) ^ Real.sqrt 2) k = yTower k :=
  rfl

/-- O3 True-Negative Witness at `u = 2`: for EVERY integer `k : ℤ`, `yTowerOf 2 k = 2 ^ (2 ^ k)`
is algebraic over `ℚ` (`2^(2^n) ∈ ℕ` for `k ≥ 0`, and a `2^n`-th root of `2` for `k = -n`), so
`Transcendental ℚ α` (`α = 2^√2`) cannot be dropped from `two_le_trdeg_pure_yTower_seven`. -/
theorem o3_decoy_yTowerOf_two_all_algebraic (k : ℤ) :
    IsAlgebraic ℚ (yTowerOf 2 k) := by
  unfold yTowerOf
  have h2_alg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]
    have hcast : ((2 : ℝ) ^ n) = (((2 ^ n : ℕ) : ℝ)) := by push_cast; rfl
    rw [hcast, Real.rpow_natCast]
    exact h2_alg.pow (2 ^ n)
  · rw [zpow_neg, zpow_natCast]
    have hpow : ((2 : ℝ) ^ (((2 : ℝ) ^ n)⁻¹)) ^ (2 ^ n) = (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2n_ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      have hcast : (((2 ^ n : ℕ) : ℝ)) = (2 : ℝ) ^ n := by push_cast; rfl
      rw [hcast, inv_mul_cancel₀ h2n_ne, Real.rpow_one]
    exact IsAlgebraic.of_pow (Nat.two_pow_pos n) (by rwa [hpow])

end PiTower.Staging.W4B1PureGm54TwoSqrt2
