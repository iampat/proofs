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
# Round 8 Wave 6 (`w6_a2_ga_gm2_five_two_engine`): Unconditional `5 × 2` (`G_a × G_m^2`) Waldschmidt `trdeg ≥ 2` Engine & 2-Column Corollaries

Track A & Track B, Wave 6 W6-A2.

## Summary of Formalized Results (`PiTower.Staging.W6A2GaGm2FiveTwo`)

1. **Core `G_a × G_m^2` (`5 × 2`, `5 * 2 = 10 > 9`, ONLY 2 columns) Engine (`Section 1`):**
   - `ga_gm2_trdeg_two_five_two`: If `x : Fin 5 → ℂ` and `y : Fin 2 → ℂ` are each `ℚ`-linearly
     independent, then for NO `α : ℂ` can all `x i` (`i : Fin 5`) and all `exp (x i * y j)`
     (`i : Fin 5`, `j : Fin 2`) be algebraic over `ℚ⟮α⟯`.
   - `two_le_trdeg_ga_gm2_five_two`: `2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (fun p : Fin 5 × Fin 2 => Complex.exp (x p.1 * y p.2))))`.
   - Uses exact asymptotic parameter balance `S₀ = m^9`, `L₁ = m^{12}`, `L₀ = 4 D² m^{21}`,
     `S₁ = M₀ m^9`, giving unknowns `(L₀ + 1)(L₁ + 1)^2 ~ 4 D² m^{45}` vs `S₀^5 = m^{45}` points,
     degree/height scale `O(m^{22})` (`2 * 22 = 44 < 45`) for Gel'fond's criterion, and Tijdeman
     zero-count bound `O(m^{45})` beaten by `(M₀ m^9)^5`.

2. **Master 2-Column Combinators Over `ℚ(θ)` (`Section 2`):**
   - `exists_algIndep_with_base_of_powGrid5`, `two_le_trdeg_adjoin_with_base_of_powGrid5`, and
     their complex counterparts: for `x = ![1, θ, θ^2, θ^3, θ^4]` and `y : Fin 2 → ℂ`, any grid
     exponentials already in `ℚ⟮θ⟯` (e.g., `-1`, `2`, `r`, `π`, `N`) drop out automatically!

3. **High-Value 2-Column Unconditional Corollaries (`Section 3`):**
   - **Track B ($t_2$ — ONLY 4 exponentials over `ℚ(θ)`):** for rational `r > 1` with `r.den ≠ 1`
     and `θ = log 2 / log r`, `2 ≤ trdeg_ℚ ℚ(θ, 2^θ, 2^(θ^2), 2^(θ^3), 2^(θ^4))` (and
     specialization to `tetration r 4 = 2` where `θ = tetration r 3`).
   - **Track B ($\pi^\pi$ — ONLY 5 powers of $\pi$ over `ℚ(π)`):**
     `2 ≤ trdeg_ℚ ℚ(π, π^π, π^(π^2), π^(π^3), π^(π^4), π^(π^5))`.
   - **Track A/B Classical `(e, π)` 2-Column Corollaries:**
     pure real `2 ≤ trdeg_ℚ ℚ(π, e, e^π, e^(π^2), e^(π^3), e^(π^4), e^(π^5))` and complex
     `2 ≤ trdeg_ℚ ℚ(π, e, e^π, e^(π^2), e^(π^3), e^(π^4), e^(I π^2), e^(I π^3), e^(I π^4), e^(I π^5))`.
   - **Track A (`^4 π = N` 2-Column Hybrid Corollaries):**
     hybrid `{π, e^(I π^2), ..., e^(I π^5), N^π, ..., N^(π^4)}` (`2-col` with `y = ![I π, log N]`),
     unconditional `{π, e^(I π^2), ..., e^(I π^5), π^π, ..., π^(π^4)}`, and pure real
     `{π, N^π, N^(π^2), N^(π^3), N^(π^4), N^(π^5)}`.

4. **O3 Hypothesis-Necessity Controls (`Section 4`):**
   - `x`-independence necessity, `y`-independence necessity, rank-1 insufficiency (`x = ![1..5]`,
     `y = ![1, 2]`), and rational-`θ = 2` collapse of `two_le_trdeg_log_ratio_four_powers`.
-/

namespace PiTower.Staging.W6A2GaGm2FiveTwo

open scoped Cardinal Polynomial
open IntermediateField

/-! ## Section 1: Core `G_a × G_m^2` (`5 × 2`, `10 > 9`) Engine -/

section GaGm2FiveTwoEngine

open Polynomial PiTower.PiTowerTrdegTwo

/-- Grid point `∑ i : Fin 5, s i * x i`. -/
def gridPt5 (x : Fin 5 → ℂ) (s : Fin 5 → ℕ) : ℂ :=
  ∑ i : Fin 5, (s i : ℂ) * x i

/-- Frequency `∑ j : Fin 2, μ j * y j`. -/
def freq2 (y : Fin 2 → ℂ) (μ : Fin 2 → ℕ) : ℂ :=
  ∑ j : Fin 2, (μ j : ℂ) * y j

/-- Generator monomial `(∑ s_i x_i) ^ l * ∏_{q : Fin 5 × Fin 2} E_{q.1, q.2}^{s_{q.1} μ_{q.2}}`. -/
def word52 (x : Fin 5 → ℂ) (E : Fin 5 → Fin 2 → ℂ) (s : Fin 5 → ℕ) (l : ℕ) (μ : Fin 2 → ℕ) : ℂ :=
  gridPt5 x s ^ l * ∏ q : Fin 5 × Fin 2, E q.1 q.2 ^ (s q.1 * μ q.2)

/-- Common denominator exponent on `[0, S]^5 × [0, L0] × [0, L1]^2` (`5 * 2 = 10`). -/
def paramT52 (S L0 L1 : ℕ) : ℕ := L0 + 10 * S * L1

/-- Uniform `ℓ¹`-length bound for multiplication tables of `word52`. -/
def wordLen52 (D h S L0 L1 : ℕ) : ℕ :=
  D ^ 11 * (5 * D * S * h) ^ L0 * (D * h) ^ paramT52 S L0 L1

/-- Multiplication tables of the `5 × 2` generator monomials, uniform on the grid. -/
theorem rep_word52 {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h : ℕ}
    {x : Fin 5 → ℂ} {E : Fin 5 → Fin 2 → ℂ}
    (hgx : ∀ i, Rep θ β b 1 δ h (x i)) (hgE : ∀ i j, Rep θ β b 1 δ h (E i j))
    (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hD : 1 ≤ D) (hh : 1 ≤ h)
    {S L0 L1 : ℕ} (hS : 1 ≤ S) (s : Fin 5 → ℕ) (l : ℕ) (μ : Fin 2 → ℕ)
    (hs : ∀ i, s i ≤ S) (hl : l ≤ L0) (hμ : ∀ j, μ j ≤ L1) :
    Rep θ β b (paramT52 S L0 L1) (δ * paramT52 S L0 L1) (wordLen52 D h S L0 L1)
      (word52 x E s l μ) := by
  have hz : Rep θ β b 1 δ (5 * (S * h)) (gridPt5 x s) := by
    have h1 := rep_sum (θ := θ) (β := β) (b := b) (Finset.univ : Finset (Fin 5))
      (fun i => (s i : ℂ) * x i) (T := 1) (d := δ) (h := S * h)
      (fun i _ => ((hgx i).natCast_mul (s i)).mono le_rfl (Nat.mul_le_mul_right h (hs i)))
    simpa [gridPt5] using h1
  have hzl : Rep θ β b l (l * δ) ((5 * D * S * h) ^ l) (gridPt5 x s ^ l) := by
    have h1 := hz.pow l
    have e : D * (5 * (S * h)) = 5 * D * S * h := by ring
    rw [e, mul_one] at h1
    exact h1
  have hE : ∀ q ∈ (Finset.univ : Finset (Fin 5 × Fin 2)),
      Rep θ β b (s q.1 * μ q.2) (s q.1 * μ q.2 * δ) ((D * h) ^ (s q.1 * μ q.2))
        (E q.1 q.2 ^ (s q.1 * μ q.2)) := by
    intro q _
    have h1 := (hgE q.1 q.2).pow (s q.1 * μ q.2)
    rw [mul_one] at h1
    exact h1
  have hprod := rep_prod (Finset.univ : Finset (Fin 5 × Fin 2))
    (fun q => E q.1 q.2 ^ (s q.1 * μ q.2)) (fun q => s q.1 * μ q.2) hE
  have hcard : (Finset.univ : Finset (Fin 5 × Fin 2)).card = 10 := by simp
  rw [hcard] at hprod
  have he_le : ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2 ≤ 10 * S * L1 := by
    calc ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2 ≤ ∑ _q : Fin 5 × Fin 2, S * L1 :=
          Finset.sum_le_sum fun q _ => Nat.mul_le_mul (hs q.1) (hμ q.2)
      _ = 10 * S * L1 := by simp [mul_assoc]
  have hw := hzl.mul hprod
  have hk : l + ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2 ≤ L0 + 10 * S * L1 :=
    Nat.add_le_add hl he_le
  obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le hk
  have hpad := hw.pad k
  have hD0 : 0 < D * h := Nat.mul_pos hD hh
  have hbase : 0 < 5 * D * S * h := by positivity
  unfold wordLen52 paramT52 word52
  rw [hk']
  refine hpad.mono ?_ ?_
  · calc k * b.natDegree + (l * δ + (∑ q : Fin 5 × Fin 2, s q.1 * μ q.2) * δ)
        ≤ k * δ + (l * δ + (∑ q : Fin 5 × Fin 2, s q.1 * μ q.2) * δ) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left k hbδ) _
      _ = δ * (l + ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2 + k) := by ring
  · have h1 : polyLen b ^ k ≤ (D * h) ^ k :=
      Nat.pow_le_pow_left (hbh.trans (Nat.le_mul_of_pos_left h hD)) k
    have h2 : (5 * D * S * h) ^ l ≤ (5 * D * S * h) ^ L0 := Nat.pow_le_pow_right hbase hl
    have h3 : (D * h) ^ (k + ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2) ≤
        (D * h) ^ (l + ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2 + k) :=
      Nat.pow_le_pow_right hD0 (by omega)
    calc polyLen b ^ k * (D * ((5 * D * S * h) ^ l *
          (D ^ 10 * (D * h) ^ ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2)))
        ≤ (D * h) ^ k * (D * ((5 * D * S * h) ^ L0 *
          (D ^ 10 * (D * h) ^ ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2))) := by
          gcongr
      _ = D ^ 11 * (5 * D * S * h) ^ L0 *
          (D * h) ^ (k + ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2) := by ring
      _ ≤ D ^ 11 * (5 * D * S * h) ^ L0 *
          (D * h) ^ (l + ∑ q : Fin 5 × Fin 2, s q.1 * μ q.2 + k) :=
          Nat.mul_le_mul_left _ h3

/-- Siegel's lemma over `ℤ[θ]` for the `5 × 2` grid. -/
theorem siegel_step_52 {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]}
    {x : Fin 5 → ℂ} {E : Fin 5 → Fin 2 → ℂ} {S L0 L1 T d B : ℕ}
    (hw : ∀ (s : Fin 5 → Fin S) (l : Fin (L0 + 1)) (μ : Fin 2 → Fin (L1 + 1)),
      Rep θ β b T d B (word52 x E (fun i => (s i : ℕ)) l (fun j => (μ j : ℕ))))
    (hS : 1 ≤ S) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (S ^ 5 * D ^ 2 * (2 * d + 1)) ≤ (L0 + 1) * (L1 + 1) ^ 2 * (d + 1)) :
    ∃ p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X],
      (∃ lam, p lam ≠ 0) ∧ (∀ lam, (p lam).natDegree ≤ d) ∧
      (∀ lam, polyLen (p lam) ≤ (d + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (d + 1) * B)) ∧
      ∀ (s : Fin 5 → Fin S) (j : Fin D),
        (aeval θ b) ^ T * (∑ lam, aeval θ (p lam) *
          word52 x E (fun i => (s i : ℕ)) lam.1 (fun k => (lam.2 k : ℕ))) * β j = 0 := by
  classical
  choose Q hQd hQl hQ using hw
  let A : ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) →
      ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) → ℤ := fun r c =>
    if (c.2 : ℕ) ≤ (r.2.2.2 : ℕ) then
      (Q r.1 c.1.1 c.1.2 r.2.1 r.2.2.1).coeff ((r.2.2.2 : ℕ) - (c.2 : ℕ))
    else 0
  have hcardι : Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) =
      S ^ 5 * D ^ 2 * (2 * d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hcardκ : Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) =
      (L0 + 1) * (L1 + 1) ^ 2 * (d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hA : ∀ r c, |A r c| ≤ (B : ℤ) := by
    intro r c
    simp only [A]
    split_ifs with hle
    · have h1 := natAbs_coeff_le_polyLen (Q r.1 c.1.1 c.1.2 r.2.1 r.2.2.1)
        ((r.2.2.2 : ℕ) - (c.2 : ℕ))
      have h2 := hQl r.1 c.1.1 c.1.2 r.2.1 r.2.2.1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    · simp
  have hK1 : 1 ≤ Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) * B := by
    rw [hcardκ]
    exact Nat.mul_pos (by positivity) hB
  have hM0 : Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]
    have : 0 < S ^ 5 * D ^ 2 * (2 * d + 1) := by positivity
    omega
  have hMN2 : 2 * Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≤
      Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) := by
    rw [hcardι, hcardκ]
    exact hcount
  have hcard :
      (Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) * B *
          (Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) * B) + 1) ^
        Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) <
      (Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) * B + 1) ^
        Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) := by
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega) ?_
    calc (Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) * B) ^
          Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))
        < (Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) * B + 1) ^
          Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0
      _ ≤ (Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) * B + 1) ^
          (Fintype.card ((Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))) × Fin (d + 1)) -
            Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X] := fun lam =>
    ∑ k : Fin (d + 1), C (c (lam, k)) * X ^ (k : ℕ)
  have hpcoeff : ∀ lam (k : Fin (d + 1)), (p lam).coeff (k : ℕ) = c (lam, k) := by
    intro lam k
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
  · intro lam
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
  · intro lam
    refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin (d + 1), polyLen (C (c (lam, k)) * X ^ (k : ℕ))
        ≤ ∑ _k : Fin (d + 1), (L0 + 1) * (L1 + 1) ^ 2 * (d + 1) * B := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [polyLen_C_mul_X_pow]
          have h1 := hcH (lam, k)
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
      _ = (d + 1) * ((L0 + 1) * (L1 + 1) ^ 2 * (d + 1) * B) := by simp
  · intro s j
    have hpoly : ∀ i : Fin D, ∑ lam : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)),
        p lam * Q s lam.1 lam.2 i j = 0 := by
      intro i
      ext n
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      have hterm : ∀ lam : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)),
          (p lam * Q s lam.1 lam.2 i j).coeff n =
            ∑ k : Fin (d + 1), c (lam, k) *
              (if (k : ℕ) ≤ n then (Q s lam.1 lam.2 i j).coeff (n - (k : ℕ)) else 0) := by
        intro lam
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp only [hterm]
      by_cases hn : n < 2 * d + 1
      · have h1 := hcz (s, i, j, ⟨n, hn⟩)
        rw [Fintype.sum_prod_type] at h1
        refine Eq.trans
          (Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun k _ => ?_) h1
        show c (lam, k) * _ =
          (if (k : ℕ) ≤ n then (Q s lam.1 lam.2 i j).coeff (n - (k : ℕ)) else 0) * c (lam, k)
        exact mul_comm _ _
      · refine Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun k _ => ?_
        have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hdeg : (Q s lam.1 lam.2 i j).natDegree < n - (k : ℕ) :=
          lt_of_le_of_lt (hQd s lam.1 lam.2 i j) (by omega)
        have hle : (k : ℕ) ≤ n := by omega
        simp only [hle, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    calc (aeval θ b) ^ T * (∑ lam, aeval θ (p lam) *
          word52 x E (fun i => (s i : ℕ)) lam.1 (fun k => (lam.2 k : ℕ))) * β j
        = ∑ lam : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)), aeval θ (p lam) *
            ((aeval θ b) ^ T * word52 x E (fun i => (s i : ℕ)) lam.1 (fun k => (lam.2 k : ℕ)) *
              β j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun lam _ => by ring
      _ = ∑ lam : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)), aeval θ (p lam) *
            ∑ i, aeval θ (Q s lam.1 lam.2 i j) * β i := by
          exact Finset.sum_congr rfl fun lam _ => by rw [hQ s lam.1 lam.2 j]
      _ = ∑ i, aeval θ (∑ lam : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)),
            p lam * Q s lam.1 lam.2 i j) * β i := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun lam _ => by ring
      _ = 0 := by simp [hpoly]

/-- Coefficient polynomial (in `z`) attached to frequency `μ : Fin 2 → Fin (L1 + 1)`. -/
noncomputable def auxCoeff52 (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]) (μ : Fin 2 → Fin (L1 + 1)) : ℂ[X] :=
  ∑ l : Fin (L0 + 1), C (aeval θ (p (l, μ))) * X ^ (l : ℕ)

/-- Auxiliary exponential polynomial `F(z) = ∑_{l, μ} p_{l,μ}(θ) z^l exp((μ · y) z)`. -/
noncomputable def auxFun52 (θ : ℂ) (y : Fin 2 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]) : ℂ → ℂ :=
  fun z => ∑ μ : Fin 2 → Fin (L1 + 1),
    (auxCoeff52 θ p μ).eval z * Complex.exp (freq2 y (fun j => (μ j : ℕ)) * z)

private theorem eval_auxCoeff52 (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]) (μ : Fin 2 → Fin (L1 + 1)) (z : ℂ) :
    (auxCoeff52 θ p μ).eval z = ∑ l : Fin (L0 + 1), aeval θ (p (l, μ)) * z ^ (l : ℕ) := by
  simp [auxCoeff52, Polynomial.eval_finsetSum]

private theorem natDegree_auxCoeff52_le (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]) (μ : Fin 2 → Fin (L1 + 1)) :
    (auxCoeff52 θ p μ).natDegree ≤ L0 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp l.isLt)

private theorem coeff_auxCoeff52 (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]) (μ : Fin 2 → Fin (L1 + 1))
    (l : Fin (L0 + 1)) : (auxCoeff52 θ p μ).coeff (l : ℕ) = aeval θ (p (l, μ)) := by
  simp only [auxCoeff52, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    have hne : ¬ ((l : ℕ) = (l' : ℕ)) := fun h => hl' (Fin.ext h.symm)
    simp [hne]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

private theorem differentiable_auxFun52 (θ : ℂ) (y : Fin 2 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]) : Differentiable ℂ (auxFun52 θ y p) := by
  unfold auxFun52
  refine Differentiable.fun_sum fun μ _ => ?_
  exact (Polynomial.differentiable _).mul
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))

private theorem exp_freq2_mul_gridPt5 (x : Fin 5 → ℂ) (y : Fin 2 → ℂ) (s : Fin 5 → ℕ)
    (μ : Fin 2 → ℕ) :
    Complex.exp (freq2 y μ * gridPt5 x s) =
      ∏ q : Fin 5 × Fin 2, Complex.exp (x q.1 * y q.2) ^ (s q.1 * μ q.2) := by
  have hsum : freq2 y μ * gridPt5 x s =
      ∑ q : Fin 5 × Fin 2, ((s q.1 * μ q.2 : ℕ) : ℂ) * (x q.1 * y q.2) := by
    unfold freq2 gridPt5
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hsum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun q _ => Complex.exp_nat_mul _ _

private theorem auxFun52_gridPt5 (θ : ℂ) (x : Fin 5 → ℂ) (y : Fin 2 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]) (s : Fin 5 → ℕ) :
    auxFun52 θ y p (gridPt5 x s) = ∑ lam, aeval θ (p lam) *
      word52 x (fun i j => Complex.exp (x i * y j)) s lam.1 (fun j => (lam.2 j : ℕ)) := by
  unfold auxFun52
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [eval_auxCoeff52, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold word52
  rw [exp_freq2_mul_gridPt5]
  ring

private theorem norm_gridPt5_le (x : Fin 5 → ℂ) (s : Fin 5 → ℕ) {S : ℕ} (hs : ∀ i, s i ≤ S)
    {X : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) : ‖gridPt5 x s‖ ≤ S * X := by
  unfold gridPt5
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(s i : ℂ) * x i‖ ≤ ∑ i, (S : ℝ) * ‖x i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (norm_nonneg _)
    _ = S * ∑ i, ‖x i‖ := by rw [Finset.mul_sum]
    _ ≤ S * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)

private theorem norm_freq2_le (y : Fin 2 → ℂ) (μ : Fin 2 → ℕ) {L1 : ℕ} (hμ : ∀ j, μ j ≤ L1)
    {Y : ℝ} (hY : ∑ j, ‖y j‖ ≤ Y) : ‖freq2 y μ‖ ≤ L1 * Y := by
  unfold freq2
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(μ j : ℂ) * y j‖ ≤ ∑ j, (L1 : ℝ) * ‖y j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμ j) (norm_nonneg _)
    _ = L1 * ∑ j, ‖y j‖ := by rw [Finset.mul_sum]
    _ ≤ L1 * Y := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)

private theorem gridPt5_injective {x : Fin 5 → ℂ} (hx : LinearIndependent ℚ x) :
    Function.Injective (gridPt5 x) := by
  intro s s' hEq
  rw [Fintype.linearIndependent_iff] at hx
  have hg := hx (fun i => (s i : ℚ) - (s' i : ℚ)) (by
    simp only [gridPt5] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.mp (hg i)

private theorem freq2_injective {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y) :
    Function.Injective (freq2 y) := by
  intro μ μ' hEq
  rw [Fintype.linearIndependent_iff] at hy
  have hg := hy (fun j => (μ j : ℚ) - (μ' j : ℚ)) (by
    simp only [freq2] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext j
  exact_mod_cast sub_eq_zero.mp (hg j)

private theorem norm_auxFun52_le {θ : ℂ} {y : Fin 2 → ℂ} {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]} {Pmax : ℝ}
    (hp : ∀ lam, ‖aeval θ (p lam)‖ ≤ Pmax) {Rm Y : ℝ} (hRm : 1 ≤ Rm)
    (hY : ∑ j, ‖y j‖ ≤ Y) {z : ℂ} (hz : ‖z‖ ≤ Rm) :
    ‖auxFun52 θ y p z‖ ≤
      (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) := by
  have hterm : ∀ μ : Fin 2 → Fin (L1 + 1),
      ‖(auxCoeff52 θ p μ).eval z * Complex.exp (freq2 y (fun j => (μ j : ℕ)) * z)‖ ≤
        ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) := by
    intro μ
    rw [norm_mul]
    have h1 : ‖(auxCoeff52 θ p μ).eval z‖ ≤ ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 := by
      rw [eval_auxCoeff52]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ l : Fin (L0 + 1), ‖aeval θ (p (l, μ)) * z ^ (l : ℕ)‖
          ≤ ∑ _l : Fin (L0 + 1), Pmax * Rm ^ L0 := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [norm_mul, norm_pow]
            have hl : (l : ℕ) ≤ L0 := Nat.lt_succ_iff.mp l.isLt
            have hpow : ‖z‖ ^ (l : ℕ) ≤ Rm ^ L0 :=
              (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hRm hl)
            exact mul_le_mul (hp (l, μ)) hpow (by positivity)
              ((norm_nonneg _).trans (hp (l, μ)))
        _ = ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 := by
            simp [mul_assoc]
    have h2 : ‖Complex.exp (freq2 y (fun j => (μ j : ℕ)) * z)‖ ≤ Real.exp (L1 * Y * Rm) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      have hω : ‖freq2 y (fun j => (μ j : ℕ))‖ ≤ L1 * Y :=
        norm_freq2_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
      exact mul_le_mul hω hz (norm_nonneg _) ((norm_nonneg _).trans hω)
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  unfold auxFun52
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ : Fin 2 → Fin (L1 + 1),
        ‖(auxCoeff52 θ p μ).eval z * Complex.exp (freq2 y (fun j => (μ j : ℕ)) * z)‖
      ≤ ∑ _μ : Fin 2 → Fin (L1 + 1),
          ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

private theorem auxFun52_ne_zero {θ : ℂ} (hθ : Transcendental ℚ θ) {y : Fin 2 → ℂ}
    (hy : LinearIndependent ℚ y) {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ lam, p lam ≠ 0) :
    ∃ z : ℂ, (∑ μ : Fin 2 → Fin (L1 + 1),
      (auxCoeff52 θ p μ).eval z * Complex.exp (freq2 y (fun j => (μ j : ℕ)) * z)) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨lam, hlam⟩ := hp
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 2 → Fin (L1 + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin 2 → Fin (L1 + 1))),
      freq2 y (fun j => (a j : ℕ)) = freq2 y (fun j => (b j : ℕ)) → a = b := by
    intro a _ b _ hab
    have h1 := freq2_injective hy hab
    funext j
    exact Fin.ext (congrFun h1 j)
  have hzero := PiTower.TijdemanZeroEstimate.expPoly_eq_zero_forall_imp
    (Finset.univ : Finset (Fin 2 → Fin (L1 + 1))) (auxCoeff52 θ p)
    (fun μ => freq2 y (fun j => (μ j : ℕ))) hinj hall lam.2 (Finset.mem_univ _)
  have hcoeff := coeff_auxCoeff52 θ p lam.2 lam.1
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  exact aeval_ne_zero_of_transcendental hθ hlam hcoeff.symm

/-- Tijdeman zero estimate on `[0, S1)^5` for the `5 × 2` auxiliary function. -/
theorem exists_grid_ne_zero_52 {θ : ℂ} (hθ : Transcendental ℚ θ)
    {x : Fin 5 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ lam, p lam ≠ 0)
    {S1 : ℕ} {X Y : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) (hY : ∑ j, ‖y j‖ ≤ Y)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 2 * (L0 + 1) : ℕ) : ℝ) + 9 * (S1 * X) * (L1 * Y)
      < (S1 : ℝ) ^ 5) :
    ∃ s : Fin 5 → Fin S1, auxFun52 θ y p (gridPt5 x (fun i => (s i : ℕ))) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hX0 : 0 ≤ X := (Finset.sum_nonneg fun i _ => norm_nonneg (x i)).trans hX
  have hY0 : 0 ≤ Y := (Finset.sum_nonneg fun j _ => norm_nonneg (y j)).trans hY
  have hinj : Function.Injective (fun s : Fin 5 → Fin S1 => gridPt5 x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gridPt5_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 5 → Fin S1 => gridPt5 x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S1 ^ 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gridPt5_le x _ (fun i => (s i).isLt.le) hX
  have hZzero : ∀ c ∈ Z, (∑ μ : Fin 2 → Fin (L1 + 1),
      (auxCoeff52 θ p μ).eval c * Complex.exp (freq2 y (fun j => (μ j : ℕ)) * c)) = 0 := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact hall s
  have hω : ∀ μ : Fin 2 → Fin (L1 + 1), ‖freq2 y (fun j => (μ j : ℕ))‖ ≤ (L1 : ℝ) * Y :=
    fun μ => norm_freq2_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
  have hr : (0 : ℝ) ≤ (S1 : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
  have hΩ : (0 : ℝ) ≤ (L1 : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) hY0
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_simple_zero_count_bound
    (auxCoeff52 θ p) (fun μ : Fin 2 → Fin (L1 + 1) => freq2 y (fun j => (μ j : ℕ)))
    (fun _ => L0) (fun μ => natDegree_auxCoeff52_le θ p μ) (auxFun52_ne_zero hθ hy hp) hr hω
    Z hZnorm hZzero
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound hr hΩ hbound
  have hsum : (∑ _μ : Fin 2 → Fin (L1 + 1), (L0 + 1)) = (L1 + 1) ^ 2 * (L0 + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul]
  rw [hsum, hZcard] at hrat
  push_cast at hrat htij
  linarith

/-- Schwarz interpolation bound on `[0, S0)^5 ⊆ [0, S1)^5`. -/
theorem schwarz_grid_bound_52 {θ : ℂ} {x : Fin 5 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)) → ℤ[X]}
    {S0 S1 : ℕ} (hS : S0 ≤ S1) (hS1 : 1 ≤ S1) {X : ℝ} (hX0 : 0 < X) (hX : ∑ i, ‖x i‖ ≤ X)
    (hzero : ∀ s : Fin 5 → Fin S0, auxFun52 θ y p (gridPt5 x (fun i => (s i : ℕ))) = 0)
    {Bc : ℝ} (hBc : 0 ≤ Bc) (hcirc : ∀ w : ℂ, ‖w‖ = 5 * (S1 * X) → ‖auxFun52 θ y p w‖ ≤ Bc)
    (s : Fin 5 → Fin S1) :
    ‖auxFun52 θ y p (gridPt5 x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 5) ≤ Bc := by
  classical
  have hinj : Function.Injective (fun s : Fin 5 → Fin S0 => gridPt5 x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gridPt5_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 5 → Fin S0 => gridPt5 x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S0 ^ 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hr0 : (0 : ℝ) < (S1 : ℝ) * X := mul_pos (by exact_mod_cast hS1) hX0
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gridPt5_le x _ (fun i => ((t i).isLt.le).trans hS) hX
  have hZzero : ∀ c ∈ Z, auxFun52 θ y p c = 0 := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact hzero t
  have hz0 : ‖gridPt5 x (fun i => (s i : ℕ))‖ ≤ (S1 : ℝ) * X :=
    norm_gridPt5_le x _ (fun i => (s i).isLt.le) hX
  have hsch := PiTower.SchneiderEngine.schwarz_interpolation_bound
    (differentiable_auxFun52 θ y p) Z hZzero hr0.le
    (by linarith : (S1 : ℝ) * X < 5 * ((S1 : ℝ) * X)) hBc hZnorm hz0 hcirc
  have hratio : (2 * ((S1 : ℝ) * X)) / (5 * ((S1 : ℝ) * X) - (S1 : ℝ) * X) = 1 / 2 := by
    field_simp
    ring
  rw [hratio, hZcard] at hsch
  have h2pos : (0 : ℝ) < 2 ^ (S0 ^ 5) := by positivity
  calc ‖auxFun52 θ y p (gridPt5 x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 5)
      ≤ Bc * (1 / 2) ^ (S0 ^ 5) * 2 ^ (S0 ^ 5) := mul_le_mul_of_nonneg_right hsch h2pos.le
    _ = Bc := by rw [mul_assoc, ← mul_pow]; norm_num

/-- Bound for the number of integer unknowns of the `5 × 2` Siegel system. -/
def paramN52 (δ S L0 L1 : ℕ) : ℕ := (L0 + 1) * (L1 + 1) ^ 2 * (δ * paramT52 S L0 L1 + 1)

/-- Explicit natural-number bound for `‖P(θ)‖ * 2 ^ (S0 ^ 5)` produced by one `5 × 2` step. -/
def finalNat52 (D δ h Θn Xn Yn ρn S L0 L1 : ℕ) : ℕ :=
  (h * Θn ^ δ) ^ paramT52 S L0 L1 *
    (paramN52 δ S L0 L1 ^ 2 * wordLen52 D h S L0 L1 * Θn ^ (δ * paramT52 S L0 L1) *
      (5 * S * Xn) ^ L0 * 3 ^ (5 * S * Xn * L1 * Yn)) *
    (D.factorial * (paramN52 δ S L0 L1 ^ 2 * wordLen52 D h S L0 L1 ^ 2) ^ D *
      Θn ^ (2 * D * δ * paramT52 S L0 L1) * ρn)

private theorem paramT52_mono {S0 S1 : ℕ} (hS : S0 ≤ S1) (L0 L1 : ℕ) :
    paramT52 S0 L0 L1 ≤ paramT52 S1 L0 L1 := by
  unfold paramT52
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)) _

private theorem paramN52_mono (δ : ℕ) {S0 S1 : ℕ} (hS : S0 ≤ S1) (L0 L1 : ℕ) :
    paramN52 δ S0 L0 L1 ≤ paramN52 δ S1 L0 L1 := by
  unfold paramN52
  exact Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (paramT52_mono hS L0 L1)) _)

private theorem wordLen52_mono {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) {S0 S1 : ℕ} (hS : S0 ≤ S1)
    (L0 L1 : ℕ) : wordLen52 D h S0 L0 L1 ≤ wordLen52 D h S1 L0 L1 := by
  unfold wordLen52
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    (Nat.pow_le_pow_right (Nat.mul_pos hD hh) (paramT52_mono hS L0 L1))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)

private theorem one_le_wordLen52 {D h S : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) (hS : 1 ≤ S)
    (L0 L1 : ℕ) : 1 ≤ wordLen52 D h S L0 L1 := by
  unfold wordLen52
  exact Nat.succ_le_of_lt (by positivity)

/-- One step of Gel'fond-Waldschmidt's `5 × 2` (`G_a × G_m^2`) method. -/
theorem core_step_52 {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 5 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hh : 1 ≤ h)
    (hgx : ∀ i, Rep θ β b 1 δ h (x i))
    (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j)))
    {Θn Xn Yn ρn : ℕ} (hΘ1 : 1 ≤ Θn) (hΘ : ‖θ‖ ≤ Θn) (hX1 : 1 ≤ Xn)
    (hX : ∑ i, ‖x i‖ ≤ Xn) (hY : ∑ j, ‖y j‖ ≤ Yn) (k0 : Fin D)
    (hρ : ∑ j, ‖β j‖ ≤ ρn * ‖β k0‖)
    {S0 S1 L0 L1 : ℕ} (hS0 : 1 ≤ S0) (hS01 : S0 ≤ S1)
    (hcount : 2 * (S0 ^ 5 * D ^ 2 * (2 * (δ * paramT52 S0 L0 L1) + 1)) ≤
      (L0 + 1) * (L1 + 1) ^ 2 * (δ * paramT52 S0 L0 L1 + 1))
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 2 * (L0 + 1) : ℕ) : ℝ) + 9 * (S1 * Xn) * (L1 * Yn)
      < (S1 : ℝ) ^ 5) :
    ∃ P : ℤ[X], P ≠ 0 ∧
      P.natDegree ≤ 2 * D * δ * paramT52 S1 L0 L1 ∧
      polyLen P ≤ D.factorial * (paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 ^ 2) ^ D ∧
      ‖aeval θ P‖ * 2 ^ (S0 ^ 5) ≤ (finalNat52 D δ h Θn Xn Yn ρn S1 L0 L1 : ℝ) := by
  classical
  have hS1 : 1 ≤ S1 := hS0.trans hS01
  have hT01 := paramT52_mono hS01 L0 L1
  have hN01 := paramN52_mono δ hS01 L0 L1
  have hB01 := wordLen52_mono hD hh hS01 L0 L1
  have hB0 := one_le_wordLen52 hD hh hS0 L0 L1
  have hB1 := one_le_wordLen52 hD hh hS1 L0 L1
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  have hbθ : aeval θ b ≠ 0 := aeval_ne_zero_of_transcendental hθ hb
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  have hw0 : ∀ (s : Fin 5 → Fin S0) (l : Fin (L0 + 1)) (μ : Fin 2 → Fin (L1 + 1)),
      Rep θ β b (paramT52 S0 L0 L1) (δ * paramT52 S0 L0 L1) (wordLen52 D h S0 L0 L1)
        (word52 x (fun i j => Complex.exp (x i * y j)) (fun i => (s i : ℕ)) l
          (fun j => (μ j : ℕ))) :=
    fun s l μ => rep_word52 hgx hgE hbδ hbh hD hh hS0 _ _ _ (fun i => (s i).isLt.le)
      (Nat.lt_succ_iff.mp l.isLt) (fun j => Nat.lt_succ_iff.mp (μ j).isLt)
  obtain ⟨p, hpne, hpdeg, hplen, hpzero⟩ := siegel_step_52 hw0 hS0 hD hB0 hcount
  have hzero : ∀ s : Fin 5 → Fin S0, auxFun52 θ y p (gridPt5 x (fun i => (s i : ℕ))) = 0 := by
    intro s
    rw [auxFun52_gridPt5]
    have h1 := hpzero s k0
    have h2 := (mul_eq_zero.mp h1).resolve_right hβk
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hbθ)
  obtain ⟨s1, hs1⟩ := exists_grid_ne_zero_52 hθ hx hy hpne (S1 := S1) hX hY htij
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℕ, Lp = (δ * paramT52 S0 L0 L1 + 1) *
      ((L0 + 1) * (L1 + 1) ^ 2 * (δ * paramT52 S0 L0 L1 + 1) * wordLen52 D h S0 L0 L1) :=
    ⟨_, rfl⟩
  rw [← hLp] at hplen
  have hpnorm : ∀ lam, ‖aeval θ (p lam)‖ ≤ (Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT52 S0 L0 L1) := by
    intro lam
    refine (norm_aeval_le_polyLen θ (p lam) hΘ1' hΘ (hpdeg lam)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hplen lam) (by positivity)
  have hS1' : (1 : ℝ) ≤ (S1 : ℝ) := by exact_mod_cast hS1
  have hX1' : (1 : ℝ) ≤ (Xn : ℝ) := by exact_mod_cast hX1
  have hRm : (1 : ℝ) ≤ 5 * ((S1 : ℝ) * (Xn : ℝ)) := by nlinarith
  have hXpos : (0 : ℝ) < (Xn : ℝ) := by linarith
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT52 S0 L0 L1)) * (5 * ((S1 : ℝ) * (Xn : ℝ))) ^ L0 *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hcirc : ∀ w : ℂ, ‖w‖ = 5 * ((S1 : ℝ) * (Xn : ℝ)) → ‖auxFun52 θ y p w‖ ≤ Bc := by
    intro w hw
    rw [hBc]
    exact norm_auxFun52_le hpnorm hRm hY (le_of_eq hw)
  have hsch := schwarz_grid_bound_52 hx hS01 hS1 hXpos hX hzero hBc0 hcirc s1
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ, ξ = auxFun52 θ y p (gridPt5 x (fun i => (s1 i : ℕ))) := ⟨_, rfl⟩
  rw [← hξdef] at hsch hs1
  have hξrep : Rep θ β b (paramT52 S1 L0 L1) (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)
      ((L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLen52 D h S1 L0 L1)) ξ := by
    rw [hξdef, auxFun52_gridPt5]
    have h1 := rep_sum (θ := θ) (β := β) (b := b)
      (Finset.univ : Finset (Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1))))
      (fun lam => aeval θ (p lam) * word52 x (fun i j => Complex.exp (x i * y j))
        (fun i => (s1 i : ℕ)) lam.1 (fun j => (lam.2 j : ℕ)))
      (T := paramT52 S1 L0 L1) (d := δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)
      (h := Lp * wordLen52 D h S1 L0 L1)
      (fun lam _ => ((rep_word52 hgx hgE hbδ hbh hD hh hS1 _ _ _ (fun i => (s1 i).isLt.le)
          (Nat.lt_succ_iff.mp lam.1.isLt)
          (fun j => Nat.lt_succ_iff.mp (lam.2 j).isLt)).poly_mul (p lam)).mono
          (Nat.add_le_add_right (hpdeg lam) _) (Nat.mul_le_mul_right _ (hplen lam)))
    have hcard : (Finset.univ : Finset (Fin (L0 + 1) × (Fin 2 → Fin (L1 + 1)))).card =
        (L0 + 1) * (L1 + 1) ^ 2 := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at h1
    exact h1
  have hLp1 : 1 ≤ Lp := by
    rw [hLp]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLen52 D h S1 L0 L1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ :=
    norm_step hθ hb hβ hhF hs1 hξrep hΘ1' hΘ k0
  have hF_le : (L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLen52 D h S1 L0 L1) ≤
      paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 ^ 2 := by
    have e : (L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLen52 D h S1 L0 L1) =
        paramN52 δ S0 L0 L1 ^ 2 * (wordLen52 D h S0 L0 L1 * wordLen52 D h S1 L0 L1) := by
      rw [hLp]; unfold paramN52; ring
    rw [e]
    calc paramN52 δ S0 L0 L1 ^ 2 * (wordLen52 D h S0 L0 L1 * wordLen52 D h S1 L0 L1)
        ≤ paramN52 δ S1 L0 L1 ^ 2 * (wordLen52 D h S1 L0 L1 * wordLen52 D h S1 L0 L1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) (Nat.mul_le_mul_right _ hB01)
      _ = paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 ^ 2 := by ring
  have hdM_le : D * (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1) ≤
      2 * D * δ * paramT52 S1 L0 L1 := by
    calc D * (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)
        ≤ D * (δ * paramT52 S1 L0 L1 + δ * paramT52 S1 L0 L1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT01) _)
      _ = 2 * D * δ * paramT52 S1 L0 L1 := by ring
  refine ⟨P, hPne, hPdeg.trans hdM_le,
    hPlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D)), ?_⟩
  have hβpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = D.factorial *
      ((L0 + 1) * (L1 + 1) ^ 2 * (Lp * wordLen52 D h S1 L0 L1)) ^ D := ⟨_, rfl⟩
  rw [← hG] at hPnorm
  have h1 : ‖aeval θ P‖ * ‖β k0‖ ≤
      (‖aeval θ b‖ ^ paramT52 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
        (Θn : ℝ) ^ (D * (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)) * (ρn : ℝ))) * ‖β k0‖ := by
    calc ‖aeval θ P‖ * ‖β k0‖
        ≤ ‖aeval θ b‖ ^ paramT52 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)) * ∑ j, ‖β j‖) :=
          hPnorm
      _ ≤ ‖aeval θ b‖ ^ paramT52 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)) *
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
  have hBc_le : Bc ≤ ((paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 *
      Θn ^ (δ * paramT52 S1 L0 L1) * (5 * S1 * Xn) ^ L0 * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have hnat : (L0 + 1) * (L1 + 1) ^ 2 * Lp * Θn ^ (δ * paramT52 S0 L0 L1) *
        (5 * S1 * Xn) ^ L0 ≤ paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 *
          Θn ^ (δ * paramT52 S1 L0 L1) * (5 * S1 * Xn) ^ L0 := by
      have e : (L0 + 1) * (L1 + 1) ^ 2 * Lp =
          paramN52 δ S0 L0 L1 ^ 2 * wordLen52 D h S0 L0 L1 := by
        rw [hLp]; unfold paramN52; ring
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) hB01)
        (Nat.pow_le_pow_right hΘ1 (Nat.mul_le_mul_left _ hT01)))
    have hcast : (((L0 + 1) * (L1 + 1) ^ 2 : ℕ) : ℝ) *
        ((Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT52 S0 L0 L1)) * (5 * ((S1 : ℝ) * (Xn : ℝ))) ^ L0 =
        (((L0 + 1) * (L1 + 1) ^ 2 * Lp * Θn ^ (δ * paramT52 S0 L0 L1) *
          (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hBc, hcast]
    have hnat' : (((L0 + 1) * (L1 + 1) ^ 2 * Lp * Θn ^ (δ * paramT52 S0 L0 L1) *
        (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) ≤ ((paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 *
          Θn ^ (δ * paramT52 S1 L0 L1) * (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (((L0 + 1) * (L1 + 1) ^ 2 * Lp * Θn ^ (δ * paramT52 S0 L0 L1) *
            (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) *
          Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))))
        ≤ ((paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 *
            Θn ^ (δ * paramT52 S1 L0 L1) * (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) *
          ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) :=
          mul_le_mul hnat' hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hG_le : (G : ℝ) * (Θn : ℝ) ^ (D * (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)) *
      (ρn : ℝ) ≤ ((D.factorial * (paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 ^ 2) ^ D *
        Θn ^ (2 * D * δ * paramT52 S1 L0 L1) * ρn : ℕ) : ℝ) := by
    have hnat : G * Θn ^ (D * (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)) * ρn ≤
        D.factorial * (paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 ^ 2) ^ D *
          Θn ^ (2 * D * δ * paramT52 S1 L0 L1) * ρn := by
      rw [hG]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D))
        (Nat.pow_le_pow_right hΘ1 hdM_le))
    exact_mod_cast hnat
  calc ‖aeval θ P‖ * 2 ^ (S0 ^ 5)
      ≤ (‖aeval θ b‖ ^ paramT52 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)) * (ρn : ℝ))) *
          2 ^ (S0 ^ 5) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ‖aeval θ b‖ ^ paramT52 S1 L0 L1 * (‖ξ‖ * 2 ^ (S0 ^ 5)) * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * paramT52 S0 L0 L1 + δ * paramT52 S1 L0 L1)) * (ρn : ℝ)) := by ring
    _ ≤ ((h * Θn ^ δ : ℕ) : ℝ) ^ paramT52 S1 L0 L1 *
          ((paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 *
            Θn ^ (δ * paramT52 S1 L0 L1) * (5 * S1 * Xn) ^ L0 *
            3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) *
          ((D.factorial * (paramN52 δ S1 L0 L1 ^ 2 * wordLen52 D h S1 L0 L1 ^ 2) ^ D *
            Θn ^ (2 * D * δ * paramT52 S1 L0 L1) * ρn : ℕ) : ℝ) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbnorm _)
          (hsch.trans hBc_le) (by positivity) (by positivity)) hG_le (by positivity) (by positivity)
    _ = (finalNat52 D δ h Θn Xn Yn ρn S1 L0 L1 : ℝ) := by
        unfold finalNat52; push_cast; ring

/-! ### Exponential bookkeeping `EBN22` (`W ^ (m ^ 22)`) and parameters `S0 = m^9`, `L1 = m^12`, `L0 = 4 D^2 m^21` -/

/-- `EBN22 f`: there exists `W` with `f m ≤ W ^ (m ^ 22)` for all `m ≥ 1`. -/
def EBN22 (f : ℕ → ℕ) : Prop := ∃ W : ℕ, ∀ m : ℕ, 1 ≤ m → f m ≤ W ^ (m ^ 22)

private theorem ebn22_const (c : ℕ) : EBN22 (fun _ => c) := by
  refine ⟨c + 1, fun m hm => ?_⟩
  have h22 : m ^ 22 ≠ 0 := by positivity
  exact (Nat.le_succ c).trans (Nat.le_self_pow h22 (c + 1))

private theorem ebn22_mul {f g : ℕ → ℕ} (hf : EBN22 f) (hg : EBN22 g) :
    EBN22 (fun m => f m * g m) := by
  obtain ⟨W, hW⟩ := hf
  obtain ⟨V, hV⟩ := hg
  refine ⟨W * V, fun m hm => ?_⟩
  rw [mul_pow]
  exact Nat.mul_le_mul (hW m hm) (hV m hm)

private theorem ebn22_pow {f : ℕ → ℕ} (hf : EBN22 f) (k : ℕ) : EBN22 (fun m => f m ^ k) := by
  obtain ⟨W, hW⟩ := hf
  refine ⟨W ^ k, fun m hm => ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (hW m hm) k

private theorem ebn22_const_pow (c : ℕ) {e : ℕ → ℕ} (k : ℕ)
    (he : ∀ m, 1 ≤ m → e m ≤ k * m ^ 22) : EBN22 (fun m => c ^ e m) := by
  refine ⟨(c + 1) ^ k, fun m hm => ?_⟩
  rw [← pow_mul]
  calc c ^ e m ≤ (c + 1) ^ e m := Nat.pow_le_pow_left (Nat.le_succ c) _
    _ ≤ (c + 1) ^ (k * m ^ 22) := Nat.pow_le_pow_right (Nat.succ_pos c) (he m hm)

private theorem ebn22_poly {f : ℕ → ℕ} (c k : ℕ) (hf : ∀ m, 1 ≤ m → f m ≤ c * m ^ k) :
    EBN22 f := by
  refine ⟨(c + 1) * 2 ^ k, fun m hm => ?_⟩
  rw [mul_pow]
  have h22 : m ^ 22 ≠ 0 := by positivity
  have hm22 : m ≤ m ^ 22 := Nat.le_self_pow (by norm_num) m
  have h1 : m ^ k ≤ (2 ^ k) ^ (m ^ 22) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left
      ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) hm22)) k
  calc f m ≤ c * m ^ k := hf m hm
    _ ≤ (c + 1) ^ (m ^ 22) * (2 ^ k) ^ (m ^ 22) :=
        Nat.mul_le_mul ((Nat.le_succ c).trans (Nat.le_self_pow h22 (c + 1))) h1

private theorem ebn22_poly_pow {f e : ℕ → ℕ} (c k a : ℕ)
    (hf : ∀ m, 1 ≤ m → f m ≤ c * m ^ k) (he : ∀ m, 1 ≤ m → e m ≤ a * m ^ 21) :
    EBN22 (fun m => f m ^ e m) := by
  refine ⟨(c + 1) ^ a * 2 ^ (k * a), fun m hm => ?_⟩
  have hbase : f m ≤ (c + 1) * m ^ k :=
    (hf m hm).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
  have hbase1 : 0 < (c + 1) * m ^ k := by positivity
  have hm2122 : m ^ 21 ≤ m ^ 22 := Nat.pow_le_pow_right hm (by norm_num)
  have e1 : (c + 1) ^ (a * m ^ 22) = ((c + 1) ^ a) ^ (m ^ 22) := pow_mul _ _ _
  have e2 : (2 ^ m) ^ (k * (a * m ^ 21)) = (2 ^ (k * a)) ^ (m ^ 22) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  calc f m ^ e m ≤ ((c + 1) * m ^ k) ^ e m := Nat.pow_le_pow_left hbase _
    _ ≤ ((c + 1) * m ^ k) ^ (a * m ^ 21) := Nat.pow_le_pow_right hbase1 (he m hm)
    _ = (c + 1) ^ (a * m ^ 21) * m ^ (k * (a * m ^ 21)) := by rw [mul_pow, ← pow_mul]
    _ ≤ (c + 1) ^ (a * m ^ 22) * (2 ^ m) ^ (k * (a * m ^ 21)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos c) (Nat.mul_le_mul_left _ hm2122))
          (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = ((c + 1) ^ a * 2 ^ (k * a)) ^ (m ^ 22) := by rw [mul_pow, e1, e2]

private theorem paramT52_le (D M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    paramT52 (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12) ≤ (4 * D ^ 2 + 10 * M0) * m ^ 22 := by
  unfold paramT52
  have h2122 : m ^ 21 ≤ m ^ 22 := Nat.pow_le_pow_right hm (by norm_num)
  calc 4 * D ^ 2 * m ^ 21 + 10 * (M0 * m ^ 9) * m ^ 12
      = (4 * D ^ 2 + 10 * M0) * m ^ 21 := by ring
    _ ≤ (4 * D ^ 2 + 10 * M0) * m ^ 22 := Nat.mul_le_mul_left _ h2122

private theorem paramN52_le (D δ M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    paramN52 δ (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12) ≤
      (4 * (4 * D ^ 2 + 1) * (δ * (4 * D ^ 2 + 10 * M0) + 1)) * m ^ 67 := by
  unfold paramN52
  have h21 : 1 ≤ m ^ 21 := Nat.one_le_pow _ _ hm
  have h12 : 1 ≤ m ^ 12 := Nat.one_le_pow _ _ hm
  have h22 : 1 ≤ m ^ 22 := Nat.one_le_pow _ _ hm
  have hT := paramT52_le D M0 hm
  have a1 : 4 * D ^ 2 * m ^ 21 + 1 ≤ (4 * D ^ 2 + 1) * m ^ 21 := by nlinarith
  have a2 : (m ^ 12 + 1) ^ 2 ≤ 4 * m ^ 24 := by
    calc (m ^ 12 + 1) ^ 2 ≤ (2 * m ^ 12) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * m ^ 24 := by ring
  have a3 : δ * paramT52 (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12) + 1 ≤
      (δ * (4 * D ^ 2 + 10 * M0) + 1) * m ^ 22 := by
    calc δ * paramT52 (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12) + 1
        ≤ δ * ((4 * D ^ 2 + 10 * M0) * m ^ 22) + m ^ 22 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hT) h22
      _ = (δ * (4 * D ^ 2 + 10 * M0) + 1) * m ^ 22 := by ring
  calc (4 * D ^ 2 * m ^ 21 + 1) * (m ^ 12 + 1) ^ 2 *
        (δ * paramT52 (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12) + 1)
      ≤ ((4 * D ^ 2 + 1) * m ^ 21) * (4 * m ^ 24) *
          ((δ * (4 * D ^ 2 + 10 * M0) + 1) * m ^ 22) :=
        Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
    _ = (4 * (4 * D ^ 2 + 1) * (δ * (4 * D ^ 2 + 10 * M0) + 1)) * m ^ 67 := by ring

private theorem ebn22_paramN52 (D δ M0 : ℕ) :
    EBN22 (fun m => paramN52 δ (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12)) :=
  ebn22_poly _ 67 fun _ hm => paramN52_le D δ M0 hm

private theorem ebn22_wordLen52 (D h M0 : ℕ) :
    EBN22 (fun m => wordLen52 D h (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12)) := by
  unfold wordLen52
  refine ebn22_mul (ebn22_mul (ebn22_const (D ^ 11)) ?_) ?_
  · refine ebn22_poly_pow (5 * D * M0 * h) 9 (4 * D ^ 2)
      (fun _ _ => le_of_eq (by ring)) (fun _ _ => le_rfl)
  · exact ebn22_const_pow (D * h) (4 * D ^ 2 + 10 * M0) fun _ hm => paramT52_le D M0 hm

private theorem ebn22_theta_pow (D M0 Θn k : ℕ) :
    EBN22 (fun m => Θn ^ (k * paramT52 (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12))) := by
  refine ebn22_const_pow Θn (k * (4 * D ^ 2 + 10 * M0)) fun m hm => ?_
  calc k * paramT52 (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12)
      ≤ k * ((4 * D ^ 2 + 10 * M0) * m ^ 22) := Nat.mul_le_mul_left _ (paramT52_le D M0 hm)
    _ = k * (4 * D ^ 2 + 10 * M0) * m ^ 22 := by ring

private theorem ebn22_lenBound52 (D δ h M0 : ℕ) :
    EBN22 (fun m => D.factorial *
      (paramN52 δ (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12) ^ 2 *
        wordLen52 D h (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12) ^ 2) ^ D) :=
  ebn22_mul (ebn22_const _)
    (ebn22_pow (ebn22_mul (ebn22_pow (ebn22_paramN52 D δ M0) 2)
      (ebn22_pow (ebn22_wordLen52 D h M0) 2)) D)

private theorem ebn22_finalNat52 (D δ h Θn Xn Yn ρn M0 : ℕ) :
    EBN22 (fun m => finalNat52 D δ h Θn Xn Yn ρn (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12)) := by
  unfold finalNat52
  refine ebn22_mul (ebn22_mul ?_ ?_) ?_
  · exact ebn22_const_pow (h * Θn ^ δ) (4 * D ^ 2 + 10 * M0) fun _ hm => paramT52_le D M0 hm
  · refine ebn22_mul (ebn22_mul (ebn22_mul (ebn22_mul (ebn22_pow (ebn22_paramN52 D δ M0) 2)
      (ebn22_wordLen52 D h M0)) (ebn22_theta_pow D M0 Θn δ)) ?_) ?_
    · refine ebn22_poly_pow (5 * M0 * Xn) 9 (4 * D ^ 2)
        (fun _ _ => le_of_eq (by ring)) (fun _ _ => le_rfl)
    · refine ebn22_const_pow 3 (5 * M0 * Xn * Yn) fun m hm => ?_
      have h2122 : m ^ 21 ≤ m ^ 22 := Nat.pow_le_pow_right hm (by norm_num)
      calc 5 * (M0 * m ^ 9) * Xn * m ^ 12 * Yn = (5 * M0 * Xn * Yn) * m ^ 21 := by ring
        _ ≤ (5 * M0 * Xn * Yn) * m ^ 22 := Nat.mul_le_mul_left _ h2122
  · exact ebn22_mul (ebn22_mul (ebn22_lenBound52 D δ h M0) (ebn22_theta_pow D M0 Θn (2 * D * δ)))
      (ebn22_const ρn)

private theorem count_ok_52 (D m t : ℕ) :
    2 * ((m ^ 9) ^ 5 * D ^ 2 * (2 * t + 1)) ≤
      (4 * D ^ 2 * m ^ 21 + 1) * (m ^ 12 + 1) ^ 2 * (t + 1) := by
  have h1 : 2 * ((m ^ 9) ^ 5 * D ^ 2 * (2 * t + 1)) + 2 * ((m ^ 9) ^ 5 * D ^ 2) =
      4 * D ^ 2 * m ^ 21 * (m ^ 12) ^ 2 * (t + 1) := by ring
  calc 2 * ((m ^ 9) ^ 5 * D ^ 2 * (2 * t + 1))
      ≤ 4 * D ^ 2 * m ^ 21 * (m ^ 12) ^ 2 * (t + 1) := Nat.le.intro h1
    _ ≤ (4 * D ^ 2 * m ^ 21 + 1) * (m ^ 12 + 1) ^ 2 * (t + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _)
          (Nat.pow_le_pow_left (Nat.le_succ _) 2))

private theorem tijdeman_ok_52 (D Xn Yn : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (5 / 2 : ℝ) * (((m ^ 12 + 1) ^ 2 * (4 * D ^ 2 * m ^ 21 + 1) : ℕ) : ℝ) +
        9 * (((10 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2) * m ^ 9 : ℕ) * (Xn : ℝ)) *
          ((m ^ 12 : ℕ) * (Yn : ℝ)) <
      (((10 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2) * m ^ 9 : ℕ) : ℝ) ^ 5 := by
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 10 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2 := ⟨_, rfl⟩
  rw [← hM0]
  have hM1 : 1 ≤ M0 := by omega
  have hconst : 20 * (4 * D ^ 2 + 1) + 18 * M0 * Xn * Yn < 2 * M0 ^ 5 := by
    have h2 : M0 ^ 2 ≤ M0 ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h3 : 10 * (4 * D ^ 2 + 1) ≤ M0 * (10 * (4 * D ^ 2 + 1)) := Nat.le_mul_of_pos_left _ hM1
    have h4 : M0 ^ 2 = M0 * (10 * (4 * D ^ 2 + 1)) + M0 * (9 * Xn * Yn) + 2 * M0 := by
      rw [sq]
      nth_rewrite 2 [hM0]
      ring
    have h5 : 18 * M0 * Xn * Yn = 2 * (M0 * (9 * Xn * Yn)) := by ring
    omega
  have h21 : 1 ≤ m ^ 21 := Nat.one_le_pow _ _ hm
  have h12 : 1 ≤ m ^ 12 := Nat.one_le_pow _ _ hm
  have h2145 : m ^ 21 ≤ m ^ 45 := Nat.pow_le_pow_right hm (by norm_num)
  have a1 : 4 * D ^ 2 * m ^ 21 + 1 ≤ (4 * D ^ 2 + 1) * m ^ 21 := by nlinarith
  have a2 : (m ^ 12 + 1) ^ 2 ≤ 4 * m ^ 24 := by
    calc (m ^ 12 + 1) ^ 2 ≤ (2 * m ^ 12) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * m ^ 24 := by ring
  have hnat : 5 * ((m ^ 12 + 1) ^ 2 * (4 * D ^ 2 * m ^ 21 + 1)) +
      18 * (M0 * m ^ 9 * Xn) * (m ^ 12 * Yn) < 2 * (M0 * m ^ 9) ^ 5 := by
    have e : 18 * (M0 * m ^ 9 * Xn) * (m ^ 12 * Yn) = 18 * M0 * Xn * Yn * m ^ 21 := by ring
    rw [e]
    calc 5 * ((m ^ 12 + 1) ^ 2 * (4 * D ^ 2 * m ^ 21 + 1)) + 18 * M0 * Xn * Yn * m ^ 21
        ≤ 5 * (4 * m ^ 24 * ((4 * D ^ 2 + 1) * m ^ 21)) + 18 * M0 * Xn * Yn * m ^ 45 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul a2 a1))
            (Nat.mul_le_mul_left _ h2145)
      _ = (20 * (4 * D ^ 2 + 1) + 18 * M0 * Xn * Yn) * m ^ 45 := by ring
      _ < 2 * M0 ^ 5 * m ^ 45 := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 * (M0 * m ^ 9) ^ 5 := by ring
  have hreal : (5 : ℝ) * (((m ^ 12 + 1) ^ 2 * (4 * D ^ 2 * m ^ 21 + 1) : ℕ) : ℝ) +
      18 * (((M0 * m ^ 9 : ℕ) : ℝ) * (Xn : ℝ)) * (((m ^ 12 : ℕ) : ℝ) * (Yn : ℝ)) <
      2 * (((M0 * m ^ 9 : ℕ) : ℝ)) ^ 5 := by
    exact_mod_cast hnat
  linarith

section GelfondCriterionStep52

open Filter

/-- Sequence of small polynomial values at `θ` produced by the `5 × 2` (`G_a × G_m^2`) grid. -/
theorem core_seq_52 {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 5 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ}
    (hgx : ∀ i, Rep θ β b 1 δ h (x i))
    (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j))) :
    ∃ c W W' : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ c * m ^ 22 ∧
      polyLen P ≤ W ^ (m ^ 22) ∧ ‖aeval θ P‖ * 2 ^ (m ^ 45) ≤ (W' : ℝ) ^ (m ^ 22) := by
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℕ, δ' = max δ b.natDegree := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℕ, h' = max (max h (polyLen b)) 1 := ⟨_, rfl⟩
  have hbδ : b.natDegree ≤ δ' := by rw [hδ']; exact le_max_right _ _
  have hbh : polyLen b ≤ h' := by rw [hh']; exact (le_max_right _ _).trans (le_max_left _ _)
  have hh1 : 1 ≤ h' := by rw [hh']; exact le_max_right _ _
  have hδδ : δ ≤ δ' := by rw [hδ']; exact le_max_left _ _
  have hhh : h ≤ h' := by rw [hh']; exact (le_max_left _ _).trans (le_max_left _ _)
  have hgx' : ∀ i, Rep θ β b 1 δ' h' (x i) := fun i => (hgx i).mono hδδ hhh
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
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 10 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M0 := by omega
  obtain ⟨W, hW⟩ := ebn22_lenBound52 D δ' h' M0
  obtain ⟨W', hW'⟩ := ebn22_finalNat52 D δ' h' Θn Xn Yn ρn M0
  refine ⟨2 * D * δ' * (4 * D ^ 2 + 10 * M0), W, W', fun m hm => ?_⟩
  have hS0 : 1 ≤ m ^ 9 := Nat.one_le_pow _ _ hm
  have hS01 : m ^ 9 ≤ M0 * m ^ 9 := Nat.le_mul_of_pos_left _ hM1
  have htij := tijdeman_ok_52 D Xn Yn hm
  rw [← hM0] at htij
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := core_step_52 hθ hx hy hD hb hβ hbδ hbh hh1 hgx' hgE'
    hΘ1 hΘ hX1 hX hY k0 hρ hS0 hS01 (count_ok_52 D m _) htij
  refine ⟨P, hPne, ?_, hPlen.trans (hW m hm), ?_⟩
  · calc P.natDegree ≤ 2 * D * δ' * paramT52 (M0 * m ^ 9) (4 * D ^ 2 * m ^ 21) (m ^ 12) := hPdeg
      _ ≤ 2 * D * δ' * ((4 * D ^ 2 + 10 * M0) * m ^ 22) :=
          Nat.mul_le_mul_left _ (paramT52_le D M0 hm)
      _ = 2 * D * δ' * (4 * D ^ 2 + 10 * M0) * m ^ 22 := by ring
  · have e : (m ^ 9) ^ 5 = m ^ 45 := by ring
    rw [e] at hPnorm
    exact hPnorm.trans (by exact_mod_cast hW' m hm)

private theorem le_exp_neg_of_pow_bounds_52 {v t K A : ℝ} {W' e22 e45 : ℕ} (ht : 1 ≤ t)
    (hc22 : (e22 : ℝ) = t ^ 22) (hc45 : (e45 : ℝ) = t ^ 45)
    (hv : v * 2 ^ e45 ≤ (W' : ℝ) ^ e22)
    (hkey : Real.log ((W' : ℝ) + 1) + K * A ^ 2 ≤ t * Real.log 2) :
    v ≤ Real.exp (-K * (A * t ^ 22) ^ 2) := by
  have hW'0 : (0 : ℝ) ≤ (W' : ℝ) := Nat.cast_nonneg _
  have hW'pos : (0 : ℝ) < (W' : ℝ) + 1 := by linarith
  have hlogW' : 0 ≤ Real.log ((W' : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h2pos : (0 : ℝ) < 2 ^ e45 := by positivity
  have hle1 : v ≤ ((W' : ℝ) + 1) ^ e22 / 2 ^ e45 :=
    (le_div_iff₀ h2pos).mpr (hv.trans (pow_le_pow_left₀ hW'0 (by linarith) _))
  have hexp : ((W' : ℝ) + 1) ^ e22 / 2 ^ e45 =
      Real.exp ((e22 : ℝ) * Real.log ((W' : ℝ) + 1) - (e45 : ℝ) * Real.log 2) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hW'pos,
      Real.exp_log (by norm_num)]
  have h1 : t ^ 22 * Real.log ((W' : ℝ) + 1) ≤ t ^ 44 * Real.log ((W' : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by norm_num)) hlogW'
  have h2 : t ^ 44 * (Real.log ((W' : ℝ) + 1) + K * A ^ 2) ≤ t ^ 44 * (t * Real.log 2) :=
    mul_le_mul_of_nonneg_left hkey (by positivity)
  have e1 : t ^ 44 * (t * Real.log 2) = t ^ 45 * Real.log 2 := by ring
  have e2 : -K * (A * t ^ 22) ^ 2 = -(t ^ 44 * (K * A ^ 2)) := by ring
  rw [mul_add, e1] at h2
  have hfinal : (e22 : ℝ) * Real.log ((W' : ℝ) + 1) - (e45 : ℝ) * Real.log 2 ≤
      -K * (A * t ^ 22) ^ 2 := by
    rw [hc22, hc45, e2]
    linarith
  exact (hle1.trans (le_of_eq hexp)).trans (Real.exp_le_exp.mpr hfinal)

private theorem sigma_seq_facts_22 {A : ℝ} (hA1 : 1 ≤ A) :
    (∀ n : ℕ, A * ((n : ℝ) + 1) ^ 22 ≤ A * (((n + 1 : ℕ) : ℝ) + 1) ^ 22) ∧
    (∀ n : ℕ, A * (((n + 1 : ℕ) : ℝ) + 1) ^ 22 ≤ (2 : ℝ) ^ 22 * (A * ((n : ℝ) + 1) ^ 22)) ∧
    Tendsto (fun n : ℕ => A * ((n : ℝ) + 1) ^ 22) atTop atTop := by
  have hA0 : 0 ≤ A := by linarith
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 22) hA0
  · have h0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hle : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    calc A * (((n + 1 : ℕ) : ℝ) + 1) ^ 22 ≤ A * (2 * ((n : ℝ) + 1)) ^ 22 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 22) hA0
      _ = (2 : ℝ) ^ 22 * (A * ((n : ℝ) + 1) ^ 22) := by ring
  · refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have h0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 22 := le_self_pow₀ h0 (by norm_num)
    have h2 : (1 : ℝ) * ((n : ℝ) + 1) ^ 22 ≤ A * ((n : ℝ) + 1) ^ 22 :=
      mul_le_mul_of_nonneg_right hA1 (by positivity)
    linarith

/-- Gel'fond's criterion closes the `5 × 2` argument (`2 * 22 = 44 < 45`). -/
theorem gelfond_contradiction_52 {θ : ℂ} (hθ : Transcendental ℚ θ)
    (h : ∃ c W W' : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ c * m ^ 22 ∧
      polyLen P ≤ W ^ (m ^ 22) ∧ ‖aeval θ P‖ * 2 ^ (m ^ 45) ≤ (W' : ℝ) ^ (m ^ 22)) : False := by
  obtain ⟨c, W, W', hseq⟩ := h
  choose P hPne hPdeg hPlen hPnorm using hseq
  have hlogW : 0 ≤ Real.log ((W : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg W : (0 : ℝ) ≤ W)])
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (c : ℝ) + Real.log ((W : ℝ) + 1) + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (9 / 4 : ℝ) *
      PiTower.SylvesterResultantAndGelfond.gelfondConst θ * ((2 : ℝ) ^ 22 + 1 / 2) + 1 :=
    ⟨_, rfl⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((Real.log ((W' : ℝ) + 1) + K * A ^ 2) / Real.log 2)
  obtain ⟨hσ_mono, hσ_step, hσ_top⟩ := sigma_seq_facts_22 hA1
  have hC : (1 : ℝ) ≤ (2 : ℝ) ^ 22 := by norm_num
  have hKlt : (9 / 4 : ℝ) * PiTower.SylvesterResultantAndGelfond.gelfondConst θ *
      ((2 : ℝ) ^ 22 + 1 / 2) < K := by
    rw [hK]; linarith
  have hsize : ∀ n ≥ N₀, PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt
      (P (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) ≤ A * ((n : ℝ) + 1) ^ 22 := by
    intro n _
    have hm : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have h1 := polyNaiveSizeInt_le_of_bounds (hPne (n + 1) hm) (hPdeg (n + 1) hm)
      (hPlen (n + 1) hm)
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← hA] at h1
    exact h1
  have hsmall : ∀ n ≥ N₀, ‖aeval θ (P (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))‖ ≤
      Real.exp (-K * (A * ((n : ℝ) + 1) ^ 22) ^ 2) := by
    intro n hn
    have hm : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hnN : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have ht : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hkey : Real.log ((W' : ℝ) + 1) + K * A ^ 2 ≤ ((n : ℝ) + 1) * Real.log 2 := by
      have h1 : (Real.log ((W' : ℝ) + 1) + K * A ^ 2) / Real.log 2 ≤ (n : ℝ) + 1 := by linarith
      exact (div_le_iff₀ hlog2).mp h1
    exact le_exp_neg_of_pow_bounds_52 ht
      (by rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one])
      (by rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]) (hPnorm (n + 1) hm) hkey
  have hmain := PiTower.SylvesterResultantAndGelfond.gelfond_criterion_eventually (ω := θ)
    (P := fun n => P (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
    (σ := fun n => A * ((n : ℝ) + 1) ^ 22) (C := (2 : ℝ) ^ 22) (K := K) (N₀ := N₀)
    hC hKlt (fun n _ => hσ_mono n) (fun n _ => hσ_step n) hσ_top
    (fun n _ => hPne (n + 1) _) hsize hsmall
  exact hθ hmain.2

end GelfondCriterionStep52

/-- Transcendental-base `5 × 2` (`G_a × G_m^2`) engine. -/
theorem ga_gm2_trdeg_two_five_two_of_transcendental {x : Fin 5 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {α : ℂ}
    (hα : Transcendental ℚ α) :
    ¬ ((∀ i : Fin 5, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 5) (j : Fin 2), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j))) := by
  rintro ⟨hxa, hEa⟩
  obtain ⟨D, β, b, δ, h, hD, hb, hβ, hrep⟩ :=
    exists_package hα (Sum.elim x (fun q : Fin 5 × Fin 2 => Complex.exp (x q.1 * y q.2)))
      (by
        rintro (i | q)
        · exact hxa i
        · exact hEa q.1 q.2)
  exact gelfond_contradiction_52 hα
    (core_seq_52 hα hx hy hD hb hβ (fun i => hrep (Sum.inl i)) (fun i j => hrep (Sum.inr (i, j))))

/-- **Core `G_a × G_m^2` (`5 × 2`, `5 * 2 = 10 > 9`) Waldschmidt `trdeg ≥ 2` Engine:**
If `x : Fin 5 → ℂ` and `y : Fin 2 → ℂ` are each `ℚ`-linearly independent, then for no `α : ℂ`
can all `x i` and all `Complex.exp (x i * y j)` be algebraic over `ℚ⟮α⟯`. -/
theorem ga_gm2_trdeg_two_five_two {x : Fin 5 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) (α : ℂ) :
    ¬ ((∀ i : Fin 5, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 5) (j : Fin 2), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j))) := by
  by_cases hα : Transcendental ℚ α
  · exact ga_gm2_trdeg_two_five_two_of_transcendental hx hy hα
  · rintro ⟨-, hEa⟩
    have hαalg : IsAlgebraic ℚ α := not_not.mp hα
    have _ : Algebra.IsAlgebraic ℚ ℚ⟮α⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hαalg.isIntegral
    have hx3 : LinearIndependent ℚ (fun i : Fin 3 => x (Fin.castLE (by decide) i)) :=
      hx.comp _ (Fin.castLE_injective _)
    obtain ⟨j, i, hij⟩ := PiTower.SixExponentials.t1_4a y _ hy hx3
    rw [mul_comm] at hij
    exact hij ((hEa _ j).restrictScalars ℚ)

/-- The fifteen numbers `x i` (`i : Fin 5`) and `exp (x i * y j)` (`i : Fin 5`, `j : Fin 2`). -/
noncomputable def gaGm2Set (x : Fin 5 → ℂ) (y : Fin 2 → ℂ) : Set ℂ :=
  Set.range x ∪ Set.range (fun p : Fin 5 × Fin 2 => Complex.exp (x p.1 * y p.2))

/-- Over every `ℚ⟮α⟯`, at least one member of `gaGm2Set x y` is transcendental. -/
theorem exists_transcendental_over_simple_adjoin_ga_gm2_five_two {x : Fin 5 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) (α : ℂ) :
    ∃ v ∈ gaGm2Set x y, Transcendental ℚ⟮α⟯ v := by
  by_contra hcon
  push Not at hcon
  refine ga_gm2_trdeg_two_five_two hx hy α ⟨fun i => ?_, fun i j => ?_⟩
  · exact not_not.mp (hcon (x i) (Or.inl ⟨i, rfl⟩))
  · exact not_not.mp (hcon _ (Or.inr ⟨(i, j), rfl⟩))

/-- Every transcendental `α` forms an algebraically independent pair with some member of
`gaGm2Set x y`. -/
theorem exists_algebraicIndependent_pair_ga_gm2_five_two {x : Fin 5 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {α : ℂ}
    (hα : Transcendental ℚ α) :
    ∃ v ∈ gaGm2Set x y, AlgebraicIndependent ℚ ![α, v] := by
  obtain ⟨v, hvS, hv⟩ := exists_transcendental_over_simple_adjoin_ga_gm2_five_two hx hy α
  exact ⟨v, hvS, algebraicIndependent_pair_of_transcendental hα hv⟩

/-- **`IntermediateField` / `Algebra.trdeg` Wrapper for `5 × 2` (`G_a × G_m^2`):**
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (fun p : Fin 5 × Fin 2 => Complex.exp (x p.1 * y p.2))))`. -/
theorem two_le_trdeg_ga_gm2_five_two {x : Fin 5 → ℂ} {y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range x ∪ Set.range (fun p : Fin 5 × Fin 2 => Complex.exp (x p.1 * y p.2)))) := by
  obtain ⟨v0, hv0S, hv0⟩ := exists_transcendental_over_simple_adjoin_ga_gm2_five_two hx hy 0
  have hv0' : Transcendental ℚ v0 := Transcendental.of_tower_top ℚ hv0
  obtain ⟨v1, hv1S, hv1⟩ := exists_algebraicIndependent_pair_ga_gm2_five_two hx hy hv0'
  exact two_le_trdeg_field_adjoin_of_pair hv0S hv1S hv1

end GaGm2FiveTwoEngine

/-! ## Section 2: Master 2-Column Combinators Over `ℚ(θ)` (`x = ![1, θ, θ^2, θ^3, θ^4]`) -/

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

/-- The 5-element power grid `x i = θ ^ i` (`i : Fin 5`). -/
noncomputable def powGrid5 (θ : ℝ) : Fin 5 → ℂ := fun i => ((θ : ℝ) : ℂ) ^ (i : ℕ)

/-- For transcendental `θ : ℝ`, `![1, θ, θ^2, θ^3, θ^4]` is `ℚ`-linearly independent in `ℂ`. -/
theorem linearIndependent_powGrid5 {θ : ℝ} (hθ : Transcendental ℚ θ) :
    LinearIndependent ℚ (powGrid5 θ) :=
  PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (transcendental_complex_of_real hθ) 5

/-- Every `θ ^ i` (`i : Fin 5`) belongs to `ℚ⟮(θ : ℂ)⟯`, hence is algebraic over `ℚ⟮(θ : ℂ)⟯`. -/
theorem isAlgebraic_powGrid5 (θ : ℝ) (i : Fin 5) :
    IsAlgebraic ℚ⟮((θ : ℝ) : ℂ)⟯ (powGrid5 θ i) := by
  have h := isAlgebraic_algebraMap (R := ℚ⟮((θ : ℝ) : ℂ)⟯) (A := ℂ)
    ((⟨((θ : ℝ) : ℂ), IntermediateField.mem_adjoin_simple_self ℚ _⟩ :
      ℚ⟮((θ : ℝ) : ℂ)⟯) ^ (i : ℕ))
  simpa [powGrid5] using h

/-- `![c, c * θ]` is `ℚ`-linearly independent whenever `c ≠ 0` and `Transcendental ℚ θ`. -/
theorem linearIndependent_scale_one_theta {θ : ℝ} (hθ : Transcendental ℚ θ)
    {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℚ (![((c : ℝ) : ℂ), ((c * θ : ℝ) : ℂ)]) := by
  have h2 := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (transcendental_complex_of_real hθ) 2
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hscaled := h2.map' (LinearMap.mulLeft ℚ ((c : ℝ) : ℂ))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hcC))
  convert hscaled using 1
  funext j
  fin_cases j
  · simp
  · simp [LinearMap.mulLeft_apply]

/-- `![I * π, (c : ℂ)]` is `ℚ`-linearly independent for every nonzero `c : ℝ`. -/
theorem linearIndependent_I_mul_pi_and_real {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℚ (![Complex.I * (Real.pi : ℂ), ((c : ℝ) : ℂ)]) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hsum : (q 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) + (q 1 : ℂ) * (c : ℂ) = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hq
  have hre : (q 1 : ℝ) * c = 0 := by
    have hr := congrArg Complex.re hsum
    simpa [Complex.add_re, Complex.mul_re] using hr
  have him : (q 0 : ℝ) * Real.pi = 0 := by
    have hi := congrArg Complex.im hsum
    simpa [Complex.add_im, Complex.mul_im] using hi
  have hq0 : q 0 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
  have hq1 : q 1 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right hc)
  intro j
  fin_cases j <;> assumption

/-- `![(c : ℂ), I * π]` is `ℚ`-linearly independent for every nonzero `c : ℝ`. -/
theorem linearIndependent_real_and_I_mul_pi {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℚ (![((c : ℝ) : ℂ), Complex.I * (Real.pi : ℂ)]) := by
  have h := (linearIndependent_I_mul_pi_and_real hc).comp (Equiv.swap (0 : Fin 2) 1)
    (Equiv.injective _)
  convert h using 1
  funext j
  fin_cases j <;> rfl

/-- Helper: lift `Transcendental ℚ⟮(θ : ℝ) : ℂ⟯ ((v : ℝ) : ℂ)` to `AlgebraicIndependent ℚ ![θ, v]`. -/
theorem real_algIndep_with_base_of_transcendental {θ v : ℝ} (hθ : Transcendental ℚ θ)
    (hv : Transcendental ℚ⟮((θ : ℝ) : ℂ)⟯ ((v : ℝ) : ℂ)) :
    AlgebraicIndependent ℚ ![θ, v] := by
  have hC := PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental
    (transcendental_complex_of_real hθ) hv
  have hinj : Function.Injective (IsScalarTower.toAlgHom ℚ ℝ ℂ) := Complex.ofReal_injective
  rw [← AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) hinj]
  convert hC using 1
  funext idx
  fin_cases idx <;> rfl

/-- **Master 2-Column Real Dropout Combinator:**
Given transcendental `θ : ℝ`, `y : Fin 2 → ℂ` `ℚ`-linearly independent, and a finite family
`f : ι → ℝ` (`k ∈ I`) such that every `Complex.exp (powGrid5 θ i * y j)` is either `f k` (`k ∈ I`)
or algebraic over `ℚ⟮(θ : ℂ)⟯` (e.g., rational or in `ℚ(θ)`), there is `k ∈ I` with
`AlgebraicIndependent ℚ ![θ, f k]`. -/
theorem exists_algIndep_with_base_of_powGrid5 {ι : Type*}
    {θ : ℝ} (hθ : Transcendental ℚ θ) {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℝ) (I : Finset ι)
    (hcover : ∀ (i : Fin 5) (j : Fin 2),
      (∃ k ∈ I, Complex.exp (powGrid5 θ i * y j) = ((f k : ℝ) : ℂ)) ∨
      IsAlgebraic ℚ⟮((θ : ℝ) : ℂ)⟯ (Complex.exp (powGrid5 θ i * y j))) :
    ∃ k ∈ I, AlgebraicIndependent ℚ ![θ, f k] := by
  have htr : ∃ k ∈ I, Transcendental ℚ⟮((θ : ℝ) : ℂ)⟯ ((f k : ℝ) : ℂ) := by
    by_contra hcon
    push Not at hcon
    refine ga_gm2_trdeg_two_five_two (linearIndependent_powGrid5 hθ) hy ((θ : ℝ) : ℂ)
      ⟨isAlgebraic_powGrid5 θ, fun i j => ?_⟩
    rcases hcover i j with ⟨k, hk, hfk⟩ | halg
    · rw [hfk]
      exact not_not.mp (hcon k hk)
    · exact halg
  obtain ⟨k, hk, htrk⟩ := htr
  exact ⟨k, hk, real_algIndep_with_base_of_transcendental hθ htrk⟩

/-- **Master 2-Column Real `trdeg ≥ 2` Wrapper:** -/
theorem two_le_trdeg_adjoin_with_base_of_powGrid5 {ι : Type*}
    {θ : ℝ} (hθ : Transcendental ℚ θ) {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℝ) (I : Finset ι)
    (hcover : ∀ (i : Fin 5) (j : Fin 2),
      (∃ k ∈ I, Complex.exp (powGrid5 θ i * y j) = ((f k : ℝ) : ℂ)) ∨
      IsAlgebraic ℚ⟮((θ : ℝ) : ℂ)⟯ (Complex.exp (powGrid5 θ i * y j)))
    {T : Set ℝ} (hθT : θ ∈ T) (hmem : ∀ k ∈ I, f k ∈ T) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) := by
  obtain ⟨k, hk, hind⟩ := exists_algIndep_with_base_of_powGrid5 hθ hy f I hcover
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hθT (hmem k hk) hind

/-- **Master 2-Column Complex Dropout Combinator:**
Complex counterpart of `exists_algIndep_with_base_of_powGrid5` for hybrid grids involving `e^{I π^k}`. -/
theorem exists_algIndep_complex_with_base_of_powGrid5 {ι : Type*}
    {θ : ℝ} (hθ : Transcendental ℚ θ) {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℂ) (I : Finset ι)
    (hcover : ∀ (i : Fin 5) (j : Fin 2),
      (∃ k ∈ I, Complex.exp (powGrid5 θ i * y j) = f k) ∨
      IsAlgebraic ℚ⟮((θ : ℝ) : ℂ)⟯ (Complex.exp (powGrid5 θ i * y j))) :
    ∃ k ∈ I, AlgebraicIndependent ℚ ![((θ : ℝ) : ℂ), f k] := by
  have htr : ∃ k ∈ I, Transcendental ℚ⟮((θ : ℝ) : ℂ)⟯ (f k) := by
    by_contra hcon
    push Not at hcon
    refine ga_gm2_trdeg_two_five_two (linearIndependent_powGrid5 hθ) hy ((θ : ℝ) : ℂ)
      ⟨isAlgebraic_powGrid5 θ, fun i j => ?_⟩
    rcases hcover i j with ⟨k, hk, hfk⟩ | halg
    · rw [hfk]
      exact not_not.mp (hcon k hk)
    · exact halg
  obtain ⟨k, hk, htrk⟩ := htr
  exact ⟨k, hk, PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental
    (transcendental_complex_of_real hθ) htrk⟩

/-- **Master 2-Column Complex `trdeg ≥ 2` Wrapper:** -/
theorem two_le_trdeg_complex_adjoin_with_base_of_powGrid5 {ι : Type*}
    {θ : ℝ} (hθ : Transcendental ℚ θ) {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℂ) (I : Finset ι)
    (hcover : ∀ (i : Fin 5) (j : Fin 2),
      (∃ k ∈ I, Complex.exp (powGrid5 θ i * y j) = f k) ∨
      IsAlgebraic ℚ⟮((θ : ℝ) : ℂ)⟯ (Complex.exp (powGrid5 θ i * y j)))
    {T : Set ℂ} (hθT : ((θ : ℝ) : ℂ) ∈ T) (hmem : ∀ k ∈ I, f k ∈ T) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) := by
  obtain ⟨k, hk, hind⟩ := exists_algIndep_complex_with_base_of_powGrid5 hθ hy f I hcover
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hθT (hmem k hk) hind

/-! ## Section 3: High-Value 2-Column Unconditional Corollaries -/

private theorem trdeg_adjoin_congr_real {S₁ S₂ : Set ℝ}
    (h : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₁)) (hS : S₁ = S₂) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) :=
  hS ▸ h

private theorem trdeg_adjoin_congr_complex {S₁ S₂ : Set ℂ}
    (h : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₁)) (hS : S₁ = S₂) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) :=
  hS ▸ h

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

/-- `![log r, log 2]` is `ℚ`-linearly independent when `θ = log 2 / log r` is transcendental. -/
private theorem linearIndependent_log_rat_log_two {r : ℚ} (hr : 1 < r)
    (hθ : Transcendental ℚ (Real.log 2 / Real.log (r : ℝ))) :
    LinearIndependent ℚ (![((Real.log (r : ℝ) : ℝ) : ℂ), ((Real.log 2 : ℝ) : ℂ)]) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlogr : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hsum : (q 0 : ℝ) * Real.log (r : ℝ) + (q 1 : ℝ) * Real.log 2 = 0 := by
    have hre := congrArg Complex.re hq
    simp only [Fin.sum_univ_two, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  have hq0 : q 0 = 0 := by
    by_contra hne
    have hq0R : (q 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hθ_rat : Real.log 2 / Real.log (r : ℝ) = ((-(q 0 / q 1) : ℚ) : ℝ) := by
      have hq1_ne : q 1 ≠ 0 := by
        intro hq10
        rw [hq10, Rat.cast_zero, zero_mul, add_zero] at hsum
        exact absurd ((mul_eq_zero.mp hsum).resolve_right hlogr) hq0R
      have hq1R : (q 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq1_ne
      push_cast
      field_simp [hlogr, hq1R]
      linarith
    apply hθ
    rw [hθ_rat]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (-(q 0 / q 1)))
  have hq1 : q 1 = 0 := by
    rw [hq0, Rat.cast_zero, zero_mul, zero_add] at hsum
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hlog2)
  intro j
  fin_cases j
  · exact hq0
  · exact hq1

/-- **Track B (`t_2` — ONLY 4 exponentials over `ℚ(θ)`, `exists_algIndep`):**
For rational `r > 1` with `r.den ≠ 1` and `θ = log 2 / log r`, at least one of the FOUR powers
`2^θ, 2^(θ^2), 2^(θ^3), 2^(θ^4)` is algebraically independent of `θ` over `ℚ`! -/
theorem log_ratio_four_powers_exists_algIndep {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    let θ : ℝ := Real.log 2 / Real.log (r : ℝ)
    ∃ k ∈ ({1, 2, 3, 4} : Finset ℕ), AlgebraicIndependent ℚ ![θ, (2 : ℝ) ^ (θ ^ k)] := by
  dsimp only
  set θ : ℝ := Real.log 2 / Real.log (r : ℝ)
  have hθ : Transcendental ℚ θ := transcendental_log_two_div_log_rat hr hden
  have hy := linearIndependent_log_rat_log_two hr hθ
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlogr : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hθlogr : θ * Real.log (r : ℝ) = Real.log 2 := div_mul_cancel₀ _ hlogr
  have hθlogrC : ((θ : ℝ) : ℂ) * ((Real.log (r : ℝ) : ℝ) : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hθlogr]
  have hexp_r : ∀ k : ℕ,
      Complex.exp (((θ : ℝ) : ℂ) ^ (k + 1) * ((Real.log (r : ℝ) : ℝ) : ℂ)) =
        (((2 : ℝ) ^ (θ ^ k) : ℝ) : ℂ) := by
    intro k
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Complex.ofReal_exp]
    congr 1
    rw [pow_succ, mul_assoc, hθlogrC, ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
  have hexp_2 : ∀ k : ℕ,
      Complex.exp (((θ : ℝ) : ℂ) ^ k * ((Real.log 2 : ℝ) : ℂ)) =
        (((2 : ℝ) ^ (θ ^ k) : ℝ) : ℂ) := by
    intro k
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Complex.ofReal_exp]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
  refine exists_algIndep_with_base_of_powGrid5 hθ hy
    (fun k : ℕ => (2 : ℝ) ^ (θ ^ k)) ({1, 2, 3, 4} : Finset ℕ) ?_
  intro i j
  fin_cases j <;> fin_cases i <;> dsimp [powGrid5]
  · right
    rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (zero_lt_one.trans hrR)]
    exact isAlgebraic_ratCast_over_simple_adjoin r ((θ : ℝ) : ℂ)
  · right
    rw [pow_one, hθlogrC, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simpa using isAlgebraic_ratCast_over_simple_adjoin 2 ((θ : ℝ) : ℂ)
  · left; exact ⟨1, by simp, by simpa [pow_one] using hexp_r 1⟩
  · left; exact ⟨2, by simp, hexp_r 2⟩
  · left; exact ⟨3, by simp, hexp_r 3⟩
  · right
    rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simpa using isAlgebraic_ratCast_over_simple_adjoin 2 ((θ : ℝ) : ℂ)
  · left; exact ⟨1, by simp, by simpa [pow_one] using hexp_2 1⟩
  · left; exact ⟨2, by simp, hexp_2 2⟩
  · left; exact ⟨3, by simp, hexp_2 3⟩
  · left; exact ⟨4, by simp, hexp_2 4⟩

/-- **Track B (`t_2` — ONLY 4 exponentials over `ℚ(θ)`):**
For rational `r > 1` with `r.den ≠ 1` and `θ = log 2 / log r` (no `log 2` or `log r` in the field!),
`2 ≤ trdeg_ℚ ℚ(θ, 2^θ, 2^(θ^2), 2^(θ^3), 2^(θ^4))`. -/
theorem two_le_trdeg_log_ratio_four_powers {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    let θ : ℝ := Real.log 2 / Real.log (r : ℝ)
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, (2 : ℝ) ^ θ, (2 : ℝ) ^ (θ ^ 2), (2 : ℝ) ^ (θ ^ 3), (2 : ℝ) ^ (θ ^ 4)}) := by
  dsimp only
  obtain ⟨k, hk, hind⟩ := log_ratio_four_powers_exists_algIndep hr hden
  refine PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) ?_ hind
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp

/-- **Track B (`^4 r = 2` Specialization):**
If `^4 r = 2` for rational `r > 1` (`r.den ≠ 1`), then `θ = ^3 r = log 2 / log r` satisfies
`2 ≤ trdeg_ℚ ℚ(θ, 2^θ, 2^(θ^2), 2^(θ^3), 2^(θ^4))` (only 4 exponentials over `ℚ(θ)`!). -/
theorem tet4_rat_eq_two_two_le_trdeg_four_powers {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1)
    (htet : PiTower.tetration (r : ℝ) 4 = 2) :
    let θ : ℝ := PiTower.tetration (r : ℝ) 3
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, (2 : ℝ) ^ θ, (2 : ℝ) ^ (θ ^ 2), (2 : ℝ) ^ (θ ^ 3), (2 : ℝ) ^ (θ ^ 4)}) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0R : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hlogr : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hθ_eq : PiTower.tetration (r : ℝ) 3 = Real.log 2 / Real.log (r : ℝ) := by
    have h4 : Real.exp (PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ)) = 2 := by
      rw [← PiTower.tetration_exp_log hr0R 3]
      exact htet
    have hlog := congrArg Real.log h4
    rw [Real.log_exp] at hlog
    exact eq_div_of_mul_eq hlogr hlog
  dsimp only
  rw [hθ_eq]
  exact two_le_trdeg_log_ratio_four_powers hr hden

/-- **Track B (`π^π` 2-Column Corollary, `exists_algIndep`):**
With `x = ![1, π, π^2, π^3, π^4]` and `y = ![log π, π * log π]`, `exp(1 * log π) = π` drops out
and the remaining 9 exponentials collapse to ONLY 5 powers: at least one of
`π^π, π^(π^2), π^(π^3), π^(π^4), π^(π^5)` is algebraically independent of `π` over `ℚ`! -/
theorem pi_tower_five_powers_exists_algIndep :
    ∃ k ∈ Finset.Icc 1 5, AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ k)] := by
  have hy := linearIndependent_scale_one_theta PiTower.transcendental_pi
    PiTower.PiTowerTrdegTwo.log_pi_ne_zero
  have hexp : ∀ (k : ℕ),
      Complex.exp (((Real.pi : ℝ) : ℂ) ^ k * ((Real.log Real.pi : ℝ) : ℂ)) =
        ((Real.pi ^ (Real.pi ^ k) : ℝ) : ℂ) := by
    intro k
    rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
  have hexp_shift : ∀ k : ℕ,
      Complex.exp (((Real.pi : ℝ) : ℂ) ^ k * ((Real.log Real.pi * Real.pi : ℝ) : ℂ)) =
        ((Real.pi ^ (Real.pi ^ (k + 1)) : ℝ) : ℂ) := by
    intro k
    rw [← hexp (k + 1)]
    congr 1
    push_cast
    rw [pow_succ]
    ring
  refine exists_algIndep_with_base_of_powGrid5 PiTower.transcendental_pi hy
    (fun k : ℕ => Real.pi ^ (Real.pi ^ k)) (Finset.Icc 1 5) ?_
  intro i j
  fin_cases j <;> fin_cases i <;> dsimp [powGrid5]
  · right
    rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
    simpa [powGrid5] using isAlgebraic_powGrid5 Real.pi 1
  · left; exact ⟨1, by simp, by simpa [pow_one] using hexp 1⟩
  · left; exact ⟨2, by simp, hexp 2⟩
  · left; exact ⟨3, by simp, hexp 3⟩
  · left; exact ⟨4, by simp, hexp 4⟩
  · left; exact ⟨1, by simp, by simpa using hexp_shift 0⟩
  · left; exact ⟨2, by simp, by simpa [pow_one] using hexp_shift 1⟩
  · left; exact ⟨3, by simp, hexp_shift 2⟩
  · left; exact ⟨4, by simp, hexp_shift 3⟩
  · left; exact ⟨5, by simp, hexp_shift 4⟩

/-- **Track B (`π^π` 2-Column Corollary — ONLY 5 powers over `ℚ(π)`):**
`2 ≤ trdeg_ℚ ℚ(π, π^π, π^(π^2), π^(π^3), π^(π^4), π^(π^5))` (NO `log π` needed!). -/
theorem two_le_trdeg_pi_tower_five_powers :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, Real.pi ^ Real.pi, Real.pi ^ (Real.pi ^ 2), Real.pi ^ (Real.pi ^ 3),
       Real.pi ^ (Real.pi ^ 4), Real.pi ^ (Real.pi ^ 5)}) := by
  obtain ⟨k, hk, hind⟩ := pi_tower_five_powers_exists_algIndep
  refine PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) ?_ hind
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk5⟩ := hk
  interval_cases k <;> simp

/-- **Track A/B Classical `(e, π)` Real 2-Column Corollary (`exists_algIndep`):**
With `x = ![1, π, π^2, π^3, π^4]` and `y = ![1, π]`, at least one of the six real numbers
`e, e^π, e^(π^2), e^(π^3), e^(π^4), e^(π^5)` is algebraically independent of `π` over `ℚ`! -/
theorem e_pi_real_six_powers_exists_algIndep :
    ∃ k ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ),
      AlgebraicIndependent ℚ ![Real.pi, Real.exp (Real.pi ^ k)] := by
  have hy := linearIndependent_scale_one_theta PiTower.transcendental_pi (one_ne_zero : (1 : ℝ) ≠ 0)
  refine exists_algIndep_with_base_of_powGrid5 PiTower.transcendental_pi hy
    (fun k : ℕ => Real.exp (Real.pi ^ k)) ({0, 1, 2, 3, 4, 5} : Finset ℕ) ?_
  intro i j
  left
  fin_cases j
  · refine ⟨(i : ℕ), by have := i.isLt; fin_cases i <;> simp, ?_⟩
    simp only [powGrid5, ← Complex.ofReal_pow]
    push_cast
    ring_nf
  · refine ⟨(i : ℕ) + 1, by have := i.isLt; fin_cases i <;> simp, ?_⟩
    simp only [powGrid5, ← Complex.ofReal_pow]
    push_cast
    rw [pow_succ]
    ring_nf

/-- **Track A/B Classical `(e, π)` Real 2-Column Corollary:**
`2 ≤ trdeg_ℚ ℚ(π, e, e^π, e^(π^2), e^(π^3), e^(π^4), e^(π^5))` (ONLY `π` plus 6 real powers!). -/
theorem two_le_trdeg_e_pi_real_six_powers :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, Real.exp 1, Real.exp Real.pi, Real.exp (Real.pi ^ 2),
       Real.exp (Real.pi ^ 3), Real.exp (Real.pi ^ 4), Real.exp (Real.pi ^ 5)}) := by
  obtain ⟨k, hk, hind⟩ := e_pi_real_six_powers_exists_algIndep
  refine PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) ?_ hind
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Track A/B Classical `(e, π)` Complex 2-Column Corollary (`y = ![1, I * π]`):**
Since `exp(1 * (I * π)) = -1 ∈ ℚ` drops out,
`2 ≤ trdeg_ℚ ℚ(π, e, e^π, e^(π^2), e^(π^3), e^(π^4), e^(I π^2), e^(I π^3), e^(I π^4), e^(I π^5))`. -/
theorem two_le_trdeg_e_pi_complex_two_col :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ),
        Complex.exp 1, Complex.exp (Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 2),
        Complex.exp ((Real.pi : ℂ) ^ 3), Complex.exp ((Real.pi : ℂ) ^ 4),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5)} : Set ℂ)) := by
  have hy := linearIndependent_real_and_I_mul_pi (one_ne_zero : (1 : ℝ) ≠ 0)
  let Iset : Finset ℂ :=
    {Complex.exp 1, Complex.exp (Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 2),
     Complex.exp ((Real.pi : ℂ) ^ 3), Complex.exp ((Real.pi : ℂ) ^ 4),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5)}
  refine two_le_trdeg_complex_adjoin_with_base_of_powGrid5 PiTower.transcendental_pi hy id Iset ?_
    (by simp) (by intro z hz; exact Set.mem_insert_of_mem _ (by simpa [Iset] using hz))
  intro i j
  fin_cases j <;> fin_cases i <;> dsimp [powGrid5]
  · left; exact ⟨Complex.exp 1, by simp [Iset], by simp⟩
  · left; exact ⟨Complex.exp (Real.pi : ℂ), by simp [Iset], by simp⟩
  · left; exact ⟨Complex.exp ((Real.pi : ℂ) ^ 2), by simp [Iset], by simp⟩
  · left; exact ⟨Complex.exp ((Real.pi : ℂ) ^ 3), by simp [Iset], by simp⟩
  · left; exact ⟨Complex.exp ((Real.pi : ℂ) ^ 4), by simp [Iset], by simp⟩
  · right
    rw [pow_zero, one_mul, mul_comm, Complex.exp_pi_mul_I]
    simpa using isAlgebraic_ratCast_over_simple_adjoin (-1) ((Real.pi : ℝ) : ℂ)
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5), by simp [Iset], ?_⟩; congr 1; ring

/-- **Track A 2-Column Hybrid (`y = ![I * π, log N]`) for any integer `N > 1`:**
Since `exp(I * π) = -1` and `exp(log N) = N` drop out,
`2 ≤ trdeg_ℚ ℚ(π, e^(I π^2), e^(I π^3), e^(I π^4), e^(I π^5), N^π, N^(π^2), N^(π^3), N^(π^4))`. -/
theorem two_le_trdeg_int_hybrid_two_col {N : ℤ} (hN : 1 < N) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5),
        (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
        (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
        (((N : ℝ) ^ (Real.pi ^ 3) : ℝ) : ℂ),
        (((N : ℝ) ^ (Real.pi ^ 4) : ℝ) : ℂ)} : Set ℂ)) := by
  have hNR : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN0R : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hNR
  have hlogN : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hNR).ne'
  have hy := linearIndependent_I_mul_pi_and_real hlogN
  let Iset : Finset ℂ :=
    {Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5),
     (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
     (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
     (((N : ℝ) ^ (Real.pi ^ 3) : ℝ) : ℂ),
     (((N : ℝ) ^ (Real.pi ^ 4) : ℝ) : ℂ)}
  have hpowN : ∀ k : ℕ,
      Complex.exp (((Real.pi : ℝ) : ℂ) ^ k * ((Real.log (N : ℝ) : ℝ) : ℂ)) =
        (((N : ℝ) ^ (Real.pi ^ k) : ℝ) : ℂ) := by
    intro k
    rw [Real.rpow_def_of_pos hN0R, Complex.ofReal_exp]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
  refine two_le_trdeg_complex_adjoin_with_base_of_powGrid5 PiTower.transcendental_pi hy id Iset ?_
    (by simp) (by intro z hz; exact Set.mem_insert_of_mem _ (by simpa [Iset] using hz))
  intro i j
  fin_cases j <;> fin_cases i <;> dsimp [powGrid5]
  · right
    rw [pow_zero, one_mul, mul_comm, Complex.exp_pi_mul_I]
    simpa using isAlgebraic_ratCast_over_simple_adjoin (-1) ((Real.pi : ℝ) : ℂ)
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5), by simp [Iset], ?_⟩; congr 1; ring
  · right
    rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log hN0R]
    simpa using isAlgebraic_ratCast_over_simple_adjoin N ((Real.pi : ℝ) : ℂ)
  · left; exact ⟨(((N : ℝ) ^ Real.pi : ℝ) : ℂ), by simp [Iset], by simpa [pow_one] using hpowN 1⟩
  · left; exact ⟨(((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ), by simp [Iset], hpowN 2⟩
  · left; exact ⟨(((N : ℝ) ^ (Real.pi ^ 3) : ℝ) : ℂ), by simp [Iset], hpowN 3⟩
  · left; exact ⟨(((N : ℝ) ^ (Real.pi ^ 4) : ℝ) : ℂ), by simp [Iset], hpowN 4⟩

/-- **Track A (`^4 π = N` 2-Column Hybrid Corollary):**
If `PiTower.tetration Real.pi 4 = (N : ℝ)` (`N : ℤ`), then `1 < N` automatically and
`2 ≤ trdeg_ℚ ℚ(π, e^(I π^2), e^(I π^3), e^(I π^4), e^(I π^5), N^π, N^(π^2), N^(π^3), N^(π^4))`. -/
theorem two_le_trdeg_tet4_pi_int_hybrid_two_col {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5),
        (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
        (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
        (((N : ℝ) ^ (Real.pi ^ 3) : ℝ) : ℂ),
        (((N : ℝ) ^ (Real.pi ^ 4) : ℝ) : ℂ)} : Set ℂ)) := by
  have hN1 : (1 : ℤ) < N := by
    exact_mod_cast (hN ▸ PiTower.one_lt_tetration_pi (by decide : 1 ≤ 4) : (1 : ℝ) < (N : ℝ))
  exact two_le_trdeg_int_hybrid_two_col hN1

/-- **Track A Unconditional `(I π, log π)` 2-Column Hybrid Corollary:**
Both `exp(I π) = -1` and `exp(log π) = π` drop out, giving unconditionally
`2 ≤ trdeg_ℚ ℚ(π, e^(I π^2), e^(I π^3), e^(I π^4), e^(I π^5), π^π, π^(π^2), π^(π^3), π^(π^4))`. -/
theorem two_le_trdeg_pi_hybrid_two_col :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5),
        ((Real.pi ^ Real.pi : ℝ) : ℂ),
        ((Real.pi ^ (Real.pi ^ 2) : ℝ) : ℂ),
        ((Real.pi ^ (Real.pi ^ 3) : ℝ) : ℂ),
        ((Real.pi ^ (Real.pi ^ 4) : ℝ) : ℂ)} : Set ℂ)) := by
  have hy := linearIndependent_I_mul_pi_and_real PiTower.PiTowerTrdegTwo.log_pi_ne_zero
  let Iset : Finset ℂ :=
    {Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5),
     ((Real.pi ^ Real.pi : ℝ) : ℂ),
     ((Real.pi ^ (Real.pi ^ 2) : ℝ) : ℂ),
     ((Real.pi ^ (Real.pi ^ 3) : ℝ) : ℂ),
     ((Real.pi ^ (Real.pi ^ 4) : ℝ) : ℂ)}
  have hpowPi : ∀ k : ℕ,
      Complex.exp (((Real.pi : ℝ) : ℂ) ^ k * ((Real.log Real.pi : ℝ) : ℂ)) =
        ((Real.pi ^ (Real.pi ^ k) : ℝ) : ℂ) := by
    intro k
    rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
  refine two_le_trdeg_complex_adjoin_with_base_of_powGrid5 PiTower.transcendental_pi hy id Iset ?_
    (by simp) (by intro z hz; exact Set.mem_insert_of_mem _ (by simpa [Iset] using hz))
  intro i j
  fin_cases j <;> fin_cases i <;> dsimp [powGrid5]
  · right
    rw [pow_zero, one_mul, mul_comm, Complex.exp_pi_mul_I]
    simpa using isAlgebraic_ratCast_over_simple_adjoin (-1) ((Real.pi : ℝ) : ℂ)
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5), by simp [Iset], ?_⟩; congr 1; ring
  · right
    rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
    simpa [powGrid5] using isAlgebraic_powGrid5 Real.pi 1
  · left; exact ⟨((Real.pi ^ Real.pi : ℝ) : ℂ), by simp [Iset], by simpa [pow_one] using hpowPi 1⟩
  · left; exact ⟨((Real.pi ^ (Real.pi ^ 2) : ℝ) : ℂ), by simp [Iset], hpowPi 2⟩
  · left; exact ⟨((Real.pi ^ (Real.pi ^ 3) : ℝ) : ℂ), by simp [Iset], hpowPi 3⟩
  · left; exact ⟨((Real.pi ^ (Real.pi ^ 4) : ℝ) : ℂ), by simp [Iset], hpowPi 4⟩

/-- **Track A Pure-Real 2-Column (`y = ![log N, π * log N]`) Under `^4 π = N`:**
`2 ≤ trdeg_ℚ ℚ(π, N^π, N^(π^2), N^(π^3), N^(π^4), N^(π^5))` (ONLY `π` + 5 powers of `N`). -/
theorem tet4_pi_int_two_le_trdeg_N_pow_pi_five {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, (N : ℝ) ^ Real.pi, (N : ℝ) ^ (Real.pi ^ 2), (N : ℝ) ^ (Real.pi ^ 3),
       (N : ℝ) ^ (Real.pi ^ 4), (N : ℝ) ^ (Real.pi ^ 5)}) := by
  have hNR : (1 : ℝ) < (N : ℝ) :=
    hN ▸ PiTower.one_lt_tetration_pi (by decide : 1 ≤ 4)
  have hN0R : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hNR
  have hlogN : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hNR).ne'
  have hy := linearIndependent_scale_one_theta PiTower.transcendental_pi hlogN
  have hexp : ∀ k : ℕ,
      Complex.exp (((Real.pi : ℝ) : ℂ) ^ k * ((Real.log (N : ℝ) : ℝ) : ℂ)) =
        (((N : ℝ) ^ (Real.pi ^ k) : ℝ) : ℂ) := by
    intro k
    rw [Real.rpow_def_of_pos hN0R, Complex.ofReal_exp]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
  have hexp_shift : ∀ k : ℕ,
      Complex.exp (((Real.pi : ℝ) : ℂ) ^ k * ((Real.log (N : ℝ) * Real.pi : ℝ) : ℂ)) =
        (((N : ℝ) ^ (Real.pi ^ (k + 1)) : ℝ) : ℂ) := by
    intro k
    rw [← hexp (k + 1)]
    congr 1
    push_cast
    rw [pow_succ]
    ring
  obtain ⟨k, hk, hind⟩ := exists_algIndep_with_base_of_powGrid5 PiTower.transcendental_pi hy
    (fun k : ℕ => (N : ℝ) ^ (Real.pi ^ k)) (Finset.Icc 1 5) (by
      intro i j
      fin_cases j <;> fin_cases i <;> dsimp [powGrid5]
      · right
        rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log hN0R]
        simpa using isAlgebraic_ratCast_over_simple_adjoin N ((Real.pi : ℝ) : ℂ)
      · left; exact ⟨1, by simp, by simpa [pow_one] using hexp 1⟩
      · left; exact ⟨2, by simp, hexp 2⟩
      · left; exact ⟨3, by simp, hexp 3⟩
      · left; exact ⟨4, by simp, hexp 4⟩
      · left; exact ⟨1, by simp, by simpa using hexp_shift 0⟩
      · left; exact ⟨2, by simp, by simpa [pow_one] using hexp_shift 1⟩
      · left; exact ⟨3, by simp, hexp_shift 2⟩
      · left; exact ⟨4, by simp, hexp_shift 3⟩
      · left; exact ⟨5, by simp, hexp_shift 4⟩)
  refine PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) ?_ hind
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk5⟩ := hk
  interval_cases k <;> simp

/-! ## Section 4: O3 Hypothesis-Necessity Controls -/

/-- **O3 Control 1 (`x`-independence is necessary for `ga_gm2_trdeg_two_five_two`):**
With `x = 0` and `y = ![1, π]` `ℚ`-linearly independent, all 15 numbers are algebraic over `ℚ(π)`. -/
theorem o3_x_independence_necessary_52 :
    ∃ (x : Fin 5 → ℂ) (y : Fin 2 → ℂ) (α : ℂ), LinearIndependent ℚ y ∧ Transcendental ℚ α ∧
      (∀ i : Fin 5, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 5) (j : Fin 2), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j)) := by
  refine ⟨fun _ => 0, ![((1 : ℝ) : ℂ), ((1 * Real.pi : ℝ) : ℂ)], (Real.pi : ℂ),
    linearIndependent_scale_one_theta PiTower.transcendental_pi (one_ne_zero : (1 : ℝ) ≠ 0),
    transcendental_complex_of_real PiTower.transcendental_pi,
    fun _ => isAlgebraic_zero, fun _ _ => ?_⟩
  simp only [zero_mul, Complex.exp_zero]
  exact isAlgebraic_one

/-- **O3 Control 2 (`y`-independence is necessary for `ga_gm2_trdeg_two_five_two`):**
With `x = powGrid5 π` `ℚ`-linearly independent and `y = 0`, all 15 numbers are algebraic over `ℚ(π)`. -/
theorem o3_y_independence_necessary_52 :
    ∃ (x : Fin 5 → ℂ) (y : Fin 2 → ℂ) (α : ℂ), LinearIndependent ℚ x ∧ Transcendental ℚ α ∧
      (∀ i : Fin 5, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 5) (j : Fin 2), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j)) := by
  refine ⟨powGrid5 Real.pi, fun _ => 0, (Real.pi : ℂ),
    linearIndependent_powGrid5 PiTower.transcendental_pi,
    transcendental_complex_of_real PiTower.transcendental_pi,
    isAlgebraic_powGrid5 Real.pi, fun _ _ => ?_⟩
  simp only [mul_zero, Complex.exp_zero]
  exact isAlgebraic_one

/-- **O3 Control 3 (Rank-1 `5 × 2` Grid Insufficient):**
`x = ![1, 2, 3, 4, 5]` and `y = ![1, 2]` are injective and nowhere zero, yet all 15 numbers
`x i` and `exp(x i * y j)` lie in `ℚ(e)` (hence algebraic over `ℚ(e)`). -/
theorem o3_rank_one_grid_52_insufficient :
    ∃ (x : Fin 5 → ℂ) (y : Fin 2 → ℂ) (α : ℂ), Function.Injective x ∧ Function.Injective y ∧
      (∀ i, x i ≠ 0) ∧ (∀ j, y j ≠ 0) ∧ Transcendental ℚ α ∧
      (∀ i : Fin 5, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 5) (j : Fin 2), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j)) := by
  refine ⟨fun i => ((i : ℕ) : ℂ) + 1, fun j => ((j : ℕ) : ℂ) + 1, Complex.exp 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Fin.ext (by exact_mod_cast add_right_cancel hab)
  · intro a b hab
    exact Fin.ext (by exact_mod_cast add_right_cancel hab)
  · intro i
    exact Nat.cast_add_one_ne_zero (i : ℕ)
  · intro j
    exact Nat.cast_add_one_ne_zero (j : ℕ)
  · exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero isAlgebraic_one one_ne_zero
  · intro i
    have h := isAlgebraic_algebraMap (R := ℚ⟮Complex.exp 1⟯) (A := ℂ)
      ((((i : ℕ) + 1 : ℕ) : ℚ⟮Complex.exp 1⟯))
    simpa using h
  · intro i j
    have hexp : Complex.exp ((((i : ℕ) : ℂ) + 1) * (((j : ℕ) : ℂ) + 1)) =
        Complex.exp 1 ^ (((i : ℕ) + 1) * ((j : ℕ) + 1)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp]
    have h := isAlgebraic_algebraMap (R := ℚ⟮Complex.exp 1⟯) (A := ℂ)
      ((⟨Complex.exp 1, IntermediateField.mem_adjoin_simple_self ℚ _⟩ :
        ℚ⟮Complex.exp 1⟯) ^ (((i : ℕ) + 1) * ((j : ℕ) + 1)))
    simpa using h

/-- **O3 Control 4 (Rational `θ = 2` Collapse of Track B `t_2` 4-Power Theorem):**
When `b = 4` (`r = 2`, `θ = log 4 / log 2 = 2 ∈ ℚ`), `IntermediateField.adjoin ℚ` on
`{θ, 2^θ, 2^(θ^2), 2^(θ^3), 2^(θ^4)}` collapses to `⊥` with `trdeg = 0`. -/
theorem o3_rational_theta_eq_two_four_powers_collapse :
    let θ : ℝ := Real.log (4 : ℝ) / Real.log (2 : ℝ)
    θ = 2 ∧
    IntermediateField.adjoin ℚ
      {θ, (2 : ℝ) ^ θ, (2 : ℝ) ^ (θ ^ 2), (2 : ℝ) ^ (θ ^ 3), (2 : ℝ) ^ (θ ^ 4)} = ⊥ ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, (2 : ℝ) ^ θ, (2 : ℝ) ^ (θ ^ 2), (2 : ℝ) ^ (θ ^ 3), (2 : ℝ) ^ (θ ^ 4)}) = 0 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, (2 : ℝ) ^ θ, (2 : ℝ) ^ (θ ^ 2), (2 : ℝ) ^ (θ ^ 3), (2 : ℝ) ^ (θ ^ 4)})) := by
  dsimp only
  have hθ : Real.log (4 : ℝ) / Real.log (2 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hθ]
  let S : Set ℝ :=
    {(2 : ℝ), (2 : ℝ) ^ (2 : ℝ), (2 : ℝ) ^ ((2 : ℝ) ^ 2), (2 : ℝ) ^ ((2 : ℝ) ^ 3),
     (2 : ℝ) ^ ((2 : ℝ) ^ 4)}
  have hS : ∀ x ∈ S, ∃ q : ℚ, x = (q : ℝ) := by
    intro x hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨256, by norm_num⟩
    · exact ⟨65536, by norm_num⟩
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
  refine ⟨rfl, hbot, htr0, ?_⟩
  rw [htr0]
  norm_num

end PiTower.Staging.W6A2GaGm2FiveTwo
