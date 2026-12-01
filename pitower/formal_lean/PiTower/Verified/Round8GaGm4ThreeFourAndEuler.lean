import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.LogTranscendence
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 7 (`w7_a2_ga_gm4_three_four_and_euler4`): Unconditional `3 × 4` (`G_a × G_m^4`) Engine, 6-Number `2^(2^(k√2))` & Prime-Logarithm Corollaries, and 4-Number Euler-Collapse Theorems

Track A, Wave 7 W7-A2.

## Summary of Formalized Results (`PiTower.Round8GaGm4ThreeFourAndEuler`)

1. **Core `G_a × G_m^4` (`3 × 4`, `3 * 4 = 12 > 3 + 8 = 11`, ONLY 3 rows) Engine (`Section 1`):**
   - `ga_gm4_trdeg_two_three_four`: If `x : Fin 3 → ℂ` and `y : Fin 4 → ℂ` are each `ℚ`-linearly
     independent, then for NO `α : ℂ` can all `x i` (`i : Fin 3`) and all `Complex.exp (x i * y j)`
     (`i : Fin 3`, `j : Fin 4`) be algebraic over `ℚ⟮α⟯`.
   - `two_le_trdeg_ga_gm4_three_four`: `2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (fun p : Fin 3 × Fin 4 => Complex.exp (x p.1 * y p.2))))`.
   - Uses exact asymptotic parameter balance `S₀ = m^{15}`, `L₁ = m^6`, `L₀ = 4 D² m^{21}`,
     `S₁ = M₀ m^{15}` (`M₀ = 40 (4 D² + 1) + 9 X_n Y_n + 2`), giving unknowns
     `(L₀ + 1)(L₁ + 1)^4 ~ 4 D² m^{45}` vs `S₀^3 = m^{45}` points, degree/height scale `O(m^{22})`
     (`2 * 22 = 44 < 45`) for Gel'fond's criterion, and Tijdeman zero-count bound `O(m^{45})` beaten
     by `(M₀ m^{15})^3`.

2. **Sharp 3-Row (`x = ![1, α, α^2]`) Corollaries (`Section 2`):**
   - **6-number `2^(2^(k√2))` corollary (ZERO `log 2`):** With `α = 2^√2`, `x = ![1, α, α^2]`,
     and `y = ![α^{-2} log 2, α^{-1} log 2, log 2, α log 2]`, `exp(1 * log 2) = 2 ∈ ℚ` drops out
     and the sumset `{0,1,2} + {-2,-1,0,1} = {-2,-1,0,1,2,3}` yields unconditionally:
     `2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {(2:ℝ)^(Real.sqrt 2), (2:ℝ)^((2:ℝ)^(-2 * Real.sqrt 2)), (2:ℝ)^((2:ℝ)^(-Real.sqrt 2)), (2:ℝ)^((2:ℝ)^(Real.sqrt 2)), (2:ℝ)^((2:ℝ)^(2 * Real.sqrt 2)), (2:ℝ)^((2:ℝ)^(3 * Real.sqrt 2))})`.
   - **Prime-logarithm 3-row corollary:** Using `y = ![log 2, log 3, log 5, log 7]` (`ℚ`-LI via
     unique prime factorization), for ANY transcendental `α : ℝ`:
     `2 ≤ trdeg_ℚ ℚ(α, 2^α, 3^α, 5^α, 7^α, 2^(α^2), 3^(α^2), 5^(α^2), 7^(α^2))`,
     specialized to `π`, `e`, `2^√2`, and `log 2`.

3. **Razor-Sharp 4-Number Unconditional Euler-Collapse Theorems (`Section 3`):**
   - Via `PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two` at `x = ![1, I * π, (I * π)^2]`:
   - `two_le_trdeg_euler_four_numbers` (`y = ![1, I * π]`):
     `2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {(Real.pi : ℂ), Complex.exp 1, Complex.exp ((Real.pi : ℂ)^2), Complex.exp (Complex.I * (Real.pi : ℂ)^3)})`
     plus explicit 3-way disjunction `euler_four_numbers_algIndep_disjunction`.
   - `two_le_trdeg_euler_pure_pi_four_numbers` (`y = ![I * π, -π^2]`):
     `2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ)^2), Complex.exp (Complex.I * (Real.pi : ℂ)^3), Complex.exp ((Real.pi : ℂ)^4)})`
     plus explicit 3-way disjunction `euler_pure_pi_four_numbers_algIndep_disjunction`.

4. **O3 Hypothesis-Necessity Controls (`Section 4`):**
   - `x`-independence necessity, `y`-independence necessity, rank-1 insufficiency, and rational
     `α = 2` collapse of the prime-logarithm 3-row grid.
-/

namespace PiTower.Round8GaGm4ThreeFourAndEuler

open scoped Cardinal Polynomial
open IntermediateField

/-! ## Section 1: Core `G_a × G_m^4` (`3 × 4`, `12 > 11`) Engine -/

section GaGm4ThreeFourEngine

open Polynomial PiTower.PiTowerTrdegTwo

/-- Grid point `∑ i : Fin 3, s i * x i`. -/
def gridPt3 (x : Fin 3 → ℂ) (s : Fin 3 → ℕ) : ℂ :=
  ∑ i : Fin 3, (s i : ℂ) * x i

/-- Frequency `∑ j : Fin 4, μ j * y j`. -/
def freq4 (y : Fin 4 → ℂ) (μ : Fin 4 → ℕ) : ℂ :=
  ∑ j : Fin 4, (μ j : ℂ) * y j

/-- Generator monomial `(∑ s_i x_i) ^ l * ∏_{q : Fin 3 × Fin 4} E_{q.1, q.2}^{s_{q.1} μ_{q.2}}`. -/
def word34 (x : Fin 3 → ℂ) (E : Fin 3 → Fin 4 → ℂ) (s : Fin 3 → ℕ) (l : ℕ) (μ : Fin 4 → ℕ) : ℂ :=
  gridPt3 x s ^ l * ∏ q : Fin 3 × Fin 4, E q.1 q.2 ^ (s q.1 * μ q.2)

/-- Common denominator exponent on `[0, S]^3 × [0, L0] × [0, L1]^4` (`3 * 4 = 12`). -/
def paramT34 (S L0 L1 : ℕ) : ℕ := L0 + 12 * S * L1

/-- Uniform `ℓ¹`-length bound for multiplication tables of `word34`. -/
def wordLen34 (D h S L0 L1 : ℕ) : ℕ :=
  D ^ 13 * (3 * D * S * h) ^ L0 * (D * h) ^ paramT34 S L0 L1

/-- Multiplication tables of the `3 × 4` generator monomials, uniform on the grid. -/
theorem rep_word34 {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h : ℕ}
    {x : Fin 3 → ℂ} {E : Fin 3 → Fin 4 → ℂ}
    (hgx : ∀ i, Rep θ β b 1 δ h (x i)) (hgE : ∀ i j, Rep θ β b 1 δ h (E i j))
    (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hD : 1 ≤ D) (hh : 1 ≤ h)
    {S L0 L1 : ℕ} (hS : 1 ≤ S) (s : Fin 3 → ℕ) (l : ℕ) (μ : Fin 4 → ℕ)
    (hs : ∀ i, s i ≤ S) (hl : l ≤ L0) (hμ : ∀ j, μ j ≤ L1) :
    Rep θ β b (paramT34 S L0 L1) (δ * paramT34 S L0 L1) (wordLen34 D h S L0 L1)
      (word34 x E s l μ) := by
  have hz : Rep θ β b 1 δ (3 * (S * h)) (gridPt3 x s) := by
    have h1 := rep_sum (θ := θ) (β := β) (b := b) (Finset.univ : Finset (Fin 3))
      (fun i => (s i : ℂ) * x i) (T := 1) (d := δ) (h := S * h)
      (fun i _ => ((hgx i).natCast_mul (s i)).mono le_rfl (Nat.mul_le_mul_right h (hs i)))
    simpa [gridPt3] using h1
  have hzl : Rep θ β b l (l * δ) ((3 * D * S * h) ^ l) (gridPt3 x s ^ l) := by
    have h1 := hz.pow l
    have e : D * (3 * (S * h)) = 3 * D * S * h := by ring
    rw [e, mul_one] at h1
    exact h1
  have hE : ∀ q ∈ (Finset.univ : Finset (Fin 3 × Fin 4)),
      Rep θ β b (s q.1 * μ q.2) (s q.1 * μ q.2 * δ) ((D * h) ^ (s q.1 * μ q.2))
        (E q.1 q.2 ^ (s q.1 * μ q.2)) := by
    intro q _
    have h1 := (hgE q.1 q.2).pow (s q.1 * μ q.2)
    rw [mul_one] at h1
    exact h1
  have hprod := rep_prod (Finset.univ : Finset (Fin 3 × Fin 4))
    (fun q => E q.1 q.2 ^ (s q.1 * μ q.2)) (fun q => s q.1 * μ q.2) hE
  have hcard : (Finset.univ : Finset (Fin 3 × Fin 4)).card = 12 := by simp
  rw [hcard] at hprod
  have he_le : ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2 ≤ 12 * S * L1 := by
    calc ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2 ≤ ∑ _q : Fin 3 × Fin 4, S * L1 :=
          Finset.sum_le_sum fun q _ => Nat.mul_le_mul (hs q.1) (hμ q.2)
      _ = 12 * S * L1 := by simp [mul_assoc]
  have hw := hzl.mul hprod
  have hk : l + ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2 ≤ L0 + 12 * S * L1 :=
    Nat.add_le_add hl he_le
  obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le hk
  have hpad := hw.pad k
  have hD0 : 0 < D * h := Nat.mul_pos hD hh
  have hbase : 0 < 3 * D * S * h := by positivity
  unfold wordLen34 paramT34 word34
  rw [hk']
  refine hpad.mono ?_ ?_
  · calc k * b.natDegree + (l * δ + (∑ q : Fin 3 × Fin 4, s q.1 * μ q.2) * δ)
        ≤ k * δ + (l * δ + (∑ q : Fin 3 × Fin 4, s q.1 * μ q.2) * δ) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left k hbδ) _
      _ = δ * (l + ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2 + k) := by ring
  · have h1 : polyLen b ^ k ≤ (D * h) ^ k :=
      Nat.pow_le_pow_left (hbh.trans (Nat.le_mul_of_pos_left h hD)) k
    have h2 : (3 * D * S * h) ^ l ≤ (3 * D * S * h) ^ L0 := Nat.pow_le_pow_right hbase hl
    have h3 : (D * h) ^ (k + ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2) ≤
        (D * h) ^ (l + ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2 + k) :=
      Nat.pow_le_pow_right hD0 (by omega)
    calc polyLen b ^ k * (D * ((3 * D * S * h) ^ l *
          (D ^ 12 * (D * h) ^ ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2)))
        ≤ (D * h) ^ k * (D * ((3 * D * S * h) ^ L0 *
          (D ^ 12 * (D * h) ^ ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2))) := by
          gcongr
      _ = D ^ 13 * (3 * D * S * h) ^ L0 *
          (D * h) ^ (k + ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2) := by ring
      _ ≤ D ^ 13 * (3 * D * S * h) ^ L0 *
          (D * h) ^ (l + ∑ q : Fin 3 × Fin 4, s q.1 * μ q.2 + k) :=
          Nat.mul_le_mul_left _ h3

/-- Siegel's lemma over `ℤ[θ]` for the `3 × 4` grid. -/
theorem siegel_step_34 {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]}
    {x : Fin 3 → ℂ} {E : Fin 3 → Fin 4 → ℂ} {S L0 L1 T d B : ℕ}
    (hw : ∀ (s : Fin 3 → Fin S) (l : Fin (L0 + 1)) (μ : Fin 4 → Fin (L1 + 1)),
      Rep θ β b T d B (word34 x E (fun i => (s i : ℕ)) l (fun j => (μ j : ℕ))))
    (hS : 1 ≤ S) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (S ^ 3 * D ^ 2 * (2 * d + 1)) ≤ (L0 + 1) * (L1 + 1) ^ 4 * (d + 1)) :
    ∃ p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X],
      (∃ lam, p lam ≠ 0) ∧ (∀ lam, (p lam).natDegree ≤ d) ∧
      (∀ lam, polyLen (p lam) ≤ (d + 1) * ((L0 + 1) * (L1 + 1) ^ 4 * (d + 1) * B)) ∧
      ∀ (s : Fin 3 → Fin S) (j : Fin D),
        (aeval θ b) ^ T * (∑ lam, aeval θ (p lam) *
          word34 x E (fun i => (s i : ℕ)) lam.1 (fun k => (lam.2 k : ℕ))) * β j = 0 := by
  classical
  choose Q hQd hQl hQ using hw
  let A : ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) →
      ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) → ℤ := fun r c =>
    if (c.2 : ℕ) ≤ (r.2.2.2 : ℕ) then
      (Q r.1 c.1.1 c.1.2 r.2.1 r.2.2.1).coeff ((r.2.2.2 : ℕ) - (c.2 : ℕ))
    else 0
  have hcardι : Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) =
      S ^ 3 * D ^ 2 * (2 * d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hcardκ : Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) =
      (L0 + 1) * (L1 + 1) ^ 4 * (d + 1) := by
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
  have hK1 : 1 ≤ Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) * B := by
    rw [hcardκ]
    exact Nat.mul_pos (by positivity) hB
  have hM0 : Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]
    have : 0 < S ^ 3 * D ^ 2 * (2 * d + 1) := by positivity
    omega
  have hMN2 : 2 * Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≤
      Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) := by
    rw [hcardι, hcardκ]
    exact hcount
  have hcard :
      (Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) * B *
          (Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) * B) + 1) ^
        Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) <
      (Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) * B + 1) ^
        Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) := by
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega) ?_
    calc (Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) * B) ^
          Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))
        < (Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) * B + 1) ^
          Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0
      _ ≤ (Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) * B + 1) ^
          (Fintype.card ((Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))) × Fin (d + 1)) -
            Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X] := fun lam =>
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
        ≤ ∑ _k : Fin (d + 1), (L0 + 1) * (L1 + 1) ^ 4 * (d + 1) * B := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [polyLen_C_mul_X_pow]
          have h1 := hcH (lam, k)
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
      _ = (d + 1) * ((L0 + 1) * (L1 + 1) ^ 4 * (d + 1) * B) := by simp
  · intro s j
    have hpoly : ∀ i : Fin D, ∑ lam : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)),
        p lam * Q s lam.1 lam.2 i j = 0 := by
      intro i
      ext n
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      have hterm : ∀ lam : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)),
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
          word34 x E (fun i => (s i : ℕ)) lam.1 (fun k => (lam.2 k : ℕ))) * β j
        = ∑ lam : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)), aeval θ (p lam) *
            ((aeval θ b) ^ T * word34 x E (fun i => (s i : ℕ)) lam.1 (fun k => (lam.2 k : ℕ)) *
              β j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun lam _ => by ring
      _ = ∑ lam : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)), aeval θ (p lam) *
            ∑ i, aeval θ (Q s lam.1 lam.2 i j) * β i := by
          exact Finset.sum_congr rfl fun lam _ => by rw [hQ s lam.1 lam.2 j]
      _ = ∑ i, aeval θ (∑ lam : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)),
            p lam * Q s lam.1 lam.2 i j) * β i := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun lam _ => by ring
      _ = 0 := by simp [hpoly]

/-- Coefficient polynomial (in `z`) attached to frequency `μ : Fin 4 → Fin (L1 + 1)`. -/
noncomputable def auxCoeff34 (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]) (μ : Fin 4 → Fin (L1 + 1)) : ℂ[X] :=
  ∑ l : Fin (L0 + 1), C (aeval θ (p (l, μ))) * X ^ (l : ℕ)

/-- Auxiliary exponential polynomial `F(z) = ∑_{l, μ} p_{l,μ}(θ) z^l exp((μ · y) z)`. -/
noncomputable def auxFun34 (θ : ℂ) (y : Fin 4 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]) : ℂ → ℂ :=
  fun z => ∑ μ : Fin 4 → Fin (L1 + 1),
    (auxCoeff34 θ p μ).eval z * Complex.exp (freq4 y (fun j => (μ j : ℕ)) * z)

private theorem eval_auxCoeff34 (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]) (μ : Fin 4 → Fin (L1 + 1)) (z : ℂ) :
    (auxCoeff34 θ p μ).eval z = ∑ l : Fin (L0 + 1), aeval θ (p (l, μ)) * z ^ (l : ℕ) := by
  simp [auxCoeff34, Polynomial.eval_finsetSum]

private theorem natDegree_auxCoeff34_le (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]) (μ : Fin 4 → Fin (L1 + 1)) :
    (auxCoeff34 θ p μ).natDegree ≤ L0 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp l.isLt)

private theorem coeff_auxCoeff34 (θ : ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]) (μ : Fin 4 → Fin (L1 + 1))
    (l : Fin (L0 + 1)) : (auxCoeff34 θ p μ).coeff (l : ℕ) = aeval θ (p (l, μ)) := by
  simp only [auxCoeff34, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    have hne : ¬ ((l : ℕ) = (l' : ℕ)) := fun h => hl' (Fin.ext h.symm)
    simp [hne]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

private theorem differentiable_auxFun34 (θ : ℂ) (y : Fin 4 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]) : Differentiable ℂ (auxFun34 θ y p) := by
  unfold auxFun34
  refine Differentiable.fun_sum fun μ _ => ?_
  exact (Polynomial.differentiable _).mul
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))

private theorem exp_freq4_mul_gridPt3 (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) (s : Fin 3 → ℕ)
    (μ : Fin 4 → ℕ) :
    Complex.exp (freq4 y μ * gridPt3 x s) =
      ∏ q : Fin 3 × Fin 4, Complex.exp (x q.1 * y q.2) ^ (s q.1 * μ q.2) := by
  have hsum : freq4 y μ * gridPt3 x s =
      ∑ q : Fin 3 × Fin 4, ((s q.1 * μ q.2 : ℕ) : ℂ) * (x q.1 * y q.2) := by
    unfold freq4 gridPt3
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hsum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun q _ => Complex.exp_nat_mul _ _

private theorem auxFun34_gridPt3 (θ : ℂ) (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]) (s : Fin 3 → ℕ) :
    auxFun34 θ y p (gridPt3 x s) = ∑ lam, aeval θ (p lam) *
      word34 x (fun i j => Complex.exp (x i * y j)) s lam.1 (fun j => (lam.2 j : ℕ)) := by
  unfold auxFun34
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [eval_auxCoeff34, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold word34
  rw [exp_freq4_mul_gridPt3]
  ring

private theorem norm_gridPt3_le (x : Fin 3 → ℂ) (s : Fin 3 → ℕ) {S : ℕ} (hs : ∀ i, s i ≤ S)
    {X : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) : ‖gridPt3 x s‖ ≤ S * X := by
  unfold gridPt3
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(s i : ℂ) * x i‖ ≤ ∑ i, (S : ℝ) * ‖x i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (norm_nonneg _)
    _ = S * ∑ i, ‖x i‖ := by rw [Finset.mul_sum]
    _ ≤ S * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)

private theorem norm_freq4_le (y : Fin 4 → ℂ) (μ : Fin 4 → ℕ) {L1 : ℕ} (hμ : ∀ j, μ j ≤ L1)
    {Y : ℝ} (hY : ∑ j, ‖y j‖ ≤ Y) : ‖freq4 y μ‖ ≤ L1 * Y := by
  unfold freq4
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(μ j : ℂ) * y j‖ ≤ ∑ j, (L1 : ℝ) * ‖y j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμ j) (norm_nonneg _)
    _ = L1 * ∑ j, ‖y j‖ := by rw [Finset.mul_sum]
    _ ≤ L1 * Y := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)

private theorem gridPt3_injective {x : Fin 3 → ℂ} (hx : LinearIndependent ℚ x) :
    Function.Injective (gridPt3 x) := by
  intro s s' hEq
  rw [Fintype.linearIndependent_iff] at hx
  have hg := hx (fun i => (s i : ℚ) - (s' i : ℚ)) (by
    simp only [gridPt3] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.mp (hg i)

private theorem freq4_injective {y : Fin 4 → ℂ} (hy : LinearIndependent ℚ y) :
    Function.Injective (freq4 y) := by
  intro μ μ' hEq
  rw [Fintype.linearIndependent_iff] at hy
  have hg := hy (fun j => (μ j : ℚ) - (μ' j : ℚ)) (by
    simp only [freq4] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext j
  exact_mod_cast sub_eq_zero.mp (hg j)

private theorem norm_auxFun34_le {θ : ℂ} {y : Fin 4 → ℂ} {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]} {Pmax : ℝ}
    (hp : ∀ lam, ‖aeval θ (p lam)‖ ≤ Pmax) {Rm Y : ℝ} (hRm : 1 ≤ Rm)
    (hY : ∑ j, ‖y j‖ ≤ Y) {z : ℂ} (hz : ‖z‖ ≤ Rm) :
    ‖auxFun34 θ y p z‖ ≤
      (((L0 + 1) * (L1 + 1) ^ 4 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) := by
  have hterm : ∀ μ : Fin 4 → Fin (L1 + 1),
      ‖(auxCoeff34 θ p μ).eval z * Complex.exp (freq4 y (fun j => (μ j : ℕ)) * z)‖ ≤
        ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) := by
    intro μ
    rw [norm_mul]
    have h1 : ‖(auxCoeff34 θ p μ).eval z‖ ≤ ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 := by
      rw [eval_auxCoeff34]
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
    have h2 : ‖Complex.exp (freq4 y (fun j => (μ j : ℕ)) * z)‖ ≤ Real.exp (L1 * Y * Rm) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      have hω : ‖freq4 y (fun j => (μ j : ℕ))‖ ≤ L1 * Y :=
        norm_freq4_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
      exact mul_le_mul hω hz (norm_nonneg _) ((norm_nonneg _).trans hω)
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  unfold auxFun34
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ : Fin 4 → Fin (L1 + 1),
        ‖(auxCoeff34 θ p μ).eval z * Complex.exp (freq4 y (fun j => (μ j : ℕ)) * z)‖
      ≤ ∑ _μ : Fin 4 → Fin (L1 + 1),
          ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = (((L0 + 1) * (L1 + 1) ^ 4 : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

private theorem auxFun34_ne_zero {θ : ℂ} (hθ : Transcendental ℚ θ) {y : Fin 4 → ℂ}
    (hy : LinearIndependent ℚ y) {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ lam, p lam ≠ 0) :
    ∃ z : ℂ, (∑ μ : Fin 4 → Fin (L1 + 1),
      (auxCoeff34 θ p μ).eval z * Complex.exp (freq4 y (fun j => (μ j : ℕ)) * z)) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨lam, hlam⟩ := hp
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))),
      freq4 y (fun j => (a j : ℕ)) = freq4 y (fun j => (b j : ℕ)) → a = b := by
    intro a _ b _ hab
    have h1 := freq4_injective hy hab
    funext j
    exact Fin.ext (congrFun h1 j)
  have hzero := PiTower.TijdemanZeroEstimate.expPoly_eq_zero_forall_imp
    (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))) (auxCoeff34 θ p)
    (fun μ => freq4 y (fun j => (μ j : ℕ))) hinj hall lam.2 (Finset.mem_univ _)
  have hcoeff := coeff_auxCoeff34 θ p lam.2 lam.1
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  exact aeval_ne_zero_of_transcendental hθ hlam hcoeff.symm

/-- Tijdeman zero estimate on `[0, S1)^3` for the `3 × 4` auxiliary function. -/
theorem exists_grid_ne_zero_34 {θ : ℂ} (hθ : Transcendental ℚ θ)
    {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ lam, p lam ≠ 0)
    {S1 : ℕ} {X Y : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) (hY : ∑ j, ‖y j‖ ≤ Y)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 4 * (L0 + 1) : ℕ) : ℝ) + 9 * (S1 * X) * (L1 * Y)
      < (S1 : ℝ) ^ 3) :
    ∃ s : Fin 3 → Fin S1, auxFun34 θ y p (gridPt3 x (fun i => (s i : ℕ))) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hX0 : 0 ≤ X := (Finset.sum_nonneg fun i _ => norm_nonneg (x i)).trans hX
  have hY0 : 0 ≤ Y := (Finset.sum_nonneg fun j _ => norm_nonneg (y j)).trans hY
  have hinj : Function.Injective (fun s : Fin 3 → Fin S1 => gridPt3 x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gridPt3_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 3 → Fin S1 => gridPt3 x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S1 ^ 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gridPt3_le x _ (fun i => (s i).isLt.le) hX
  have hZzero : ∀ c ∈ Z, (∑ μ : Fin 4 → Fin (L1 + 1),
      (auxCoeff34 θ p μ).eval c * Complex.exp (freq4 y (fun j => (μ j : ℕ)) * c)) = 0 := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact hall s
  have hω : ∀ μ : Fin 4 → Fin (L1 + 1), ‖freq4 y (fun j => (μ j : ℕ))‖ ≤ (L1 : ℝ) * Y :=
    fun μ => norm_freq4_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
  have hr : (0 : ℝ) ≤ (S1 : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
  have hΩ : (0 : ℝ) ≤ (L1 : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) hY0
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_simple_zero_count_bound
    (auxCoeff34 θ p) (fun μ : Fin 4 → Fin (L1 + 1) => freq4 y (fun j => (μ j : ℕ)))
    (fun _ => L0) (fun μ => natDegree_auxCoeff34_le θ p μ) (auxFun34_ne_zero hθ hy hp) hr hω
    Z hZnorm hZzero
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound hr hΩ hbound
  have hsum : (∑ _μ : Fin 4 → Fin (L1 + 1), (L0 + 1)) = (L1 + 1) ^ 4 * (L0 + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul]
  rw [hsum, hZcard] at hrat
  push_cast at hrat htij
  linarith

/-- Schwarz interpolation bound on `[0, S0)^3 ⊆ [0, S1)^3`. -/
theorem schwarz_grid_bound_34 {θ : ℂ} {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)) → ℤ[X]}
    {S0 S1 : ℕ} (hS : S0 ≤ S1) (hS1 : 1 ≤ S1) {X : ℝ} (hX0 : 0 < X) (hX : ∑ i, ‖x i‖ ≤ X)
    (hzero : ∀ s : Fin 3 → Fin S0, auxFun34 θ y p (gridPt3 x (fun i => (s i : ℕ))) = 0)
    {Bc : ℝ} (hBc : 0 ≤ Bc) (hcirc : ∀ w : ℂ, ‖w‖ = 5 * (S1 * X) → ‖auxFun34 θ y p w‖ ≤ Bc)
    (s : Fin 3 → Fin S1) :
    ‖auxFun34 θ y p (gridPt3 x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 3) ≤ Bc := by
  classical
  have hinj : Function.Injective (fun s : Fin 3 → Fin S0 => gridPt3 x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gridPt3_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 3 → Fin S0 => gridPt3 x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S0 ^ 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hr0 : (0 : ℝ) < (S1 : ℝ) * X := mul_pos (by exact_mod_cast hS1) hX0
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gridPt3_le x _ (fun i => ((t i).isLt.le).trans hS) hX
  have hZzero : ∀ c ∈ Z, auxFun34 θ y p c = 0 := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact hzero t
  have hz0 : ‖gridPt3 x (fun i => (s i : ℕ))‖ ≤ (S1 : ℝ) * X :=
    norm_gridPt3_le x _ (fun i => (s i).isLt.le) hX
  have hsch := PiTower.SchneiderEngine.schwarz_interpolation_bound
    (differentiable_auxFun34 θ y p) Z hZzero hr0.le
    (by linarith : (S1 : ℝ) * X < 5 * ((S1 : ℝ) * X)) hBc hZnorm hz0 hcirc
  have hratio : (2 * ((S1 : ℝ) * X)) / (5 * ((S1 : ℝ) * X) - (S1 : ℝ) * X) = 1 / 2 := by
    field_simp
    ring
  rw [hratio, hZcard] at hsch
  have h2pos : (0 : ℝ) < 2 ^ (S0 ^ 3) := by positivity
  calc ‖auxFun34 θ y p (gridPt3 x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 3)
      ≤ Bc * (1 / 2) ^ (S0 ^ 3) * 2 ^ (S0 ^ 3) := mul_le_mul_of_nonneg_right hsch h2pos.le
    _ = Bc := by rw [mul_assoc, ← mul_pow]; norm_num

/-- Bound for the number of integer unknowns of the `3 × 4` Siegel system. -/
def paramN34 (δ S L0 L1 : ℕ) : ℕ := (L0 + 1) * (L1 + 1) ^ 4 * (δ * paramT34 S L0 L1 + 1)

/-- Explicit natural-number bound for `‖P(θ)‖ * 2 ^ (S0 ^ 3)` produced by one `3 × 4` step. -/
def finalNat34 (D δ h Θn Xn Yn ρn S L0 L1 : ℕ) : ℕ :=
  (h * Θn ^ δ) ^ paramT34 S L0 L1 *
    (paramN34 δ S L0 L1 ^ 2 * wordLen34 D h S L0 L1 * Θn ^ (δ * paramT34 S L0 L1) *
      (5 * S * Xn) ^ L0 * 3 ^ (5 * S * Xn * L1 * Yn)) *
    (D.factorial * (paramN34 δ S L0 L1 ^ 2 * wordLen34 D h S L0 L1 ^ 2) ^ D *
      Θn ^ (2 * D * δ * paramT34 S L0 L1) * ρn)

private theorem paramT34_mono {S0 S1 : ℕ} (hS : S0 ≤ S1) (L0 L1 : ℕ) :
    paramT34 S0 L0 L1 ≤ paramT34 S1 L0 L1 := by
  unfold paramT34
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)) _

private theorem paramN34_mono (δ : ℕ) {S0 S1 : ℕ} (hS : S0 ≤ S1) (L0 L1 : ℕ) :
    paramN34 δ S0 L0 L1 ≤ paramN34 δ S1 L0 L1 := by
  unfold paramN34
  exact Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (paramT34_mono hS L0 L1)) _)

private theorem wordLen34_mono {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) {S0 S1 : ℕ} (hS : S0 ≤ S1)
    (L0 L1 : ℕ) : wordLen34 D h S0 L0 L1 ≤ wordLen34 D h S1 L0 L1 := by
  unfold wordLen34
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    (Nat.pow_le_pow_right (Nat.mul_pos hD hh) (paramT34_mono hS L0 L1))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)

private theorem one_le_wordLen34 {D h S : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) (hS : 1 ≤ S)
    (L0 L1 : ℕ) : 1 ≤ wordLen34 D h S L0 L1 := by
  unfold wordLen34
  exact Nat.succ_le_of_lt (by positivity)

/-- One step of Gel'fond-Waldschmidt's `3 × 4` (`G_a × G_m^4`) method. -/
theorem core_step_34 {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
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
    (hcount : 2 * (S0 ^ 3 * D ^ 2 * (2 * (δ * paramT34 S0 L0 L1) + 1)) ≤
      (L0 + 1) * (L1 + 1) ^ 4 * (δ * paramT34 S0 L0 L1 + 1))
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 4 * (L0 + 1) : ℕ) : ℝ) + 9 * (S1 * Xn) * (L1 * Yn)
      < (S1 : ℝ) ^ 3) :
    ∃ P : ℤ[X], P ≠ 0 ∧
      P.natDegree ≤ 2 * D * δ * paramT34 S1 L0 L1 ∧
      polyLen P ≤ D.factorial * (paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 ^ 2) ^ D ∧
      ‖aeval θ P‖ * 2 ^ (S0 ^ 3) ≤ (finalNat34 D δ h Θn Xn Yn ρn S1 L0 L1 : ℝ) := by
  classical
  have hS1 : 1 ≤ S1 := hS0.trans hS01
  have hT01 := paramT34_mono hS01 L0 L1
  have hN01 := paramN34_mono δ hS01 L0 L1
  have hB01 := wordLen34_mono hD hh hS01 L0 L1
  have hB0 := one_le_wordLen34 hD hh hS0 L0 L1
  have hB1 := one_le_wordLen34 hD hh hS1 L0 L1
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  have hbθ : aeval θ b ≠ 0 := aeval_ne_zero_of_transcendental hθ hb
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  have hw0 : ∀ (s : Fin 3 → Fin S0) (l : Fin (L0 + 1)) (μ : Fin 4 → Fin (L1 + 1)),
      Rep θ β b (paramT34 S0 L0 L1) (δ * paramT34 S0 L0 L1) (wordLen34 D h S0 L0 L1)
        (word34 x (fun i j => Complex.exp (x i * y j)) (fun i => (s i : ℕ)) l
          (fun j => (μ j : ℕ))) :=
    fun s l μ => rep_word34 hgx hgE hbδ hbh hD hh hS0 _ _ _ (fun i => (s i).isLt.le)
      (Nat.lt_succ_iff.mp l.isLt) (fun j => Nat.lt_succ_iff.mp (μ j).isLt)
  obtain ⟨p, hpne, hpdeg, hplen, hpzero⟩ := siegel_step_34 hw0 hS0 hD hB0 hcount
  have hzero : ∀ s : Fin 3 → Fin S0, auxFun34 θ y p (gridPt3 x (fun i => (s i : ℕ))) = 0 := by
    intro s
    rw [auxFun34_gridPt3]
    have h1 := hpzero s k0
    have h2 := (mul_eq_zero.mp h1).resolve_right hβk
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hbθ)
  obtain ⟨s1, hs1⟩ := exists_grid_ne_zero_34 hθ hx hy hpne (S1 := S1) hX hY htij
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℕ, Lp = (δ * paramT34 S0 L0 L1 + 1) *
      ((L0 + 1) * (L1 + 1) ^ 4 * (δ * paramT34 S0 L0 L1 + 1) * wordLen34 D h S0 L0 L1) :=
    ⟨_, rfl⟩
  rw [← hLp] at hplen
  have hpnorm : ∀ lam, ‖aeval θ (p lam)‖ ≤ (Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT34 S0 L0 L1) := by
    intro lam
    refine (norm_aeval_le_polyLen θ (p lam) hΘ1' hΘ (hpdeg lam)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hplen lam) (by positivity)
  have hS1' : (1 : ℝ) ≤ (S1 : ℝ) := by exact_mod_cast hS1
  have hX1' : (1 : ℝ) ≤ (Xn : ℝ) := by exact_mod_cast hX1
  have hRm : (1 : ℝ) ≤ 5 * ((S1 : ℝ) * (Xn : ℝ)) := by nlinarith
  have hXpos : (0 : ℝ) < (Xn : ℝ) := by linarith
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (((L0 + 1) * (L1 + 1) ^ 4 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT34 S0 L0 L1)) * (5 * ((S1 : ℝ) * (Xn : ℝ))) ^ L0 *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hcirc : ∀ w : ℂ, ‖w‖ = 5 * ((S1 : ℝ) * (Xn : ℝ)) → ‖auxFun34 θ y p w‖ ≤ Bc := by
    intro w hw
    rw [hBc]
    exact norm_auxFun34_le hpnorm hRm hY (le_of_eq hw)
  have hsch := schwarz_grid_bound_34 hx hS01 hS1 hXpos hX hzero hBc0 hcirc s1
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ, ξ = auxFun34 θ y p (gridPt3 x (fun i => (s1 i : ℕ))) := ⟨_, rfl⟩
  rw [← hξdef] at hsch hs1
  have hξrep : Rep θ β b (paramT34 S1 L0 L1) (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)
      ((L0 + 1) * (L1 + 1) ^ 4 * (Lp * wordLen34 D h S1 L0 L1)) ξ := by
    rw [hξdef, auxFun34_gridPt3]
    have h1 := rep_sum (θ := θ) (β := β) (b := b)
      (Finset.univ : Finset (Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1))))
      (fun lam => aeval θ (p lam) * word34 x (fun i j => Complex.exp (x i * y j))
        (fun i => (s1 i : ℕ)) lam.1 (fun j => (lam.2 j : ℕ)))
      (T := paramT34 S1 L0 L1) (d := δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)
      (h := Lp * wordLen34 D h S1 L0 L1)
      (fun lam _ => ((rep_word34 hgx hgE hbδ hbh hD hh hS1 _ _ _ (fun i => (s1 i).isLt.le)
          (Nat.lt_succ_iff.mp lam.1.isLt)
          (fun j => Nat.lt_succ_iff.mp (lam.2 j).isLt)).poly_mul (p lam)).mono
          (Nat.add_le_add_right (hpdeg lam) _) (Nat.mul_le_mul_right _ (hplen lam)))
    have hcard : (Finset.univ : Finset (Fin (L0 + 1) × (Fin 4 → Fin (L1 + 1)))).card =
        (L0 + 1) * (L1 + 1) ^ 4 := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at h1
    exact h1
  have hLp1 : 1 ≤ Lp := by
    rw [hLp]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L0 + 1) * (L1 + 1) ^ 4 * (Lp * wordLen34 D h S1 L0 L1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ :=
    norm_step hθ hb hβ hhF hs1 hξrep hΘ1' hΘ k0
  have hF_le : (L0 + 1) * (L1 + 1) ^ 4 * (Lp * wordLen34 D h S1 L0 L1) ≤
      paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 ^ 2 := by
    have e : (L0 + 1) * (L1 + 1) ^ 4 * (Lp * wordLen34 D h S1 L0 L1) =
        paramN34 δ S0 L0 L1 ^ 2 * (wordLen34 D h S0 L0 L1 * wordLen34 D h S1 L0 L1) := by
      rw [hLp]; unfold paramN34; ring
    rw [e]
    calc paramN34 δ S0 L0 L1 ^ 2 * (wordLen34 D h S0 L0 L1 * wordLen34 D h S1 L0 L1)
        ≤ paramN34 δ S1 L0 L1 ^ 2 * (wordLen34 D h S1 L0 L1 * wordLen34 D h S1 L0 L1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) (Nat.mul_le_mul_right _ hB01)
      _ = paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 ^ 2 := by ring
  have hdM_le : D * (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1) ≤
      2 * D * δ * paramT34 S1 L0 L1 := by
    calc D * (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)
        ≤ D * (δ * paramT34 S1 L0 L1 + δ * paramT34 S1 L0 L1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT01) _)
      _ = 2 * D * δ * paramT34 S1 L0 L1 := by ring
  refine ⟨P, hPne, hPdeg.trans hdM_le,
    hPlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D)), ?_⟩
  have hβpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = D.factorial *
      ((L0 + 1) * (L1 + 1) ^ 4 * (Lp * wordLen34 D h S1 L0 L1)) ^ D := ⟨_, rfl⟩
  rw [← hG] at hPnorm
  have h1 : ‖aeval θ P‖ * ‖β k0‖ ≤
      (‖aeval θ b‖ ^ paramT34 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
        (Θn : ℝ) ^ (D * (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)) * (ρn : ℝ))) * ‖β k0‖ := by
    calc ‖aeval θ P‖ * ‖β k0‖
        ≤ ‖aeval θ b‖ ^ paramT34 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)) * ∑ j, ‖β j‖) :=
          hPnorm
      _ ≤ ‖aeval θ b‖ ^ paramT34 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)) *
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
  have hBc_le : Bc ≤ ((paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 *
      Θn ^ (δ * paramT34 S1 L0 L1) * (5 * S1 * Xn) ^ L0 * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have hnat : (L0 + 1) * (L1 + 1) ^ 4 * Lp * Θn ^ (δ * paramT34 S0 L0 L1) *
        (5 * S1 * Xn) ^ L0 ≤ paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 *
          Θn ^ (δ * paramT34 S1 L0 L1) * (5 * S1 * Xn) ^ L0 := by
      have e : (L0 + 1) * (L1 + 1) ^ 4 * Lp =
          paramN34 δ S0 L0 L1 ^ 2 * wordLen34 D h S0 L0 L1 := by
        rw [hLp]; unfold paramN34; ring
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) hB01)
        (Nat.pow_le_pow_right hΘ1 (Nat.mul_le_mul_left _ hT01)))
    have hcast : (((L0 + 1) * (L1 + 1) ^ 4 : ℕ) : ℝ) *
        ((Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT34 S0 L0 L1)) * (5 * ((S1 : ℝ) * (Xn : ℝ))) ^ L0 =
        (((L0 + 1) * (L1 + 1) ^ 4 * Lp * Θn ^ (δ * paramT34 S0 L0 L1) *
          (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hBc, hcast]
    have hnat' : (((L0 + 1) * (L1 + 1) ^ 4 * Lp * Θn ^ (δ * paramT34 S0 L0 L1) *
        (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) ≤ ((paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 *
          Θn ^ (δ * paramT34 S1 L0 L1) * (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (((L0 + 1) * (L1 + 1) ^ 4 * Lp * Θn ^ (δ * paramT34 S0 L0 L1) *
            (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) *
          Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))))
        ≤ ((paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 *
            Θn ^ (δ * paramT34 S1 L0 L1) * (5 * S1 * Xn) ^ L0 : ℕ) : ℝ) *
          ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) :=
          mul_le_mul hnat' hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hG_le : (G : ℝ) * (Θn : ℝ) ^ (D * (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)) *
      (ρn : ℝ) ≤ ((D.factorial * (paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 ^ 2) ^ D *
        Θn ^ (2 * D * δ * paramT34 S1 L0 L1) * ρn : ℕ) : ℝ) := by
    have hnat : G * Θn ^ (D * (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)) * ρn ≤
        D.factorial * (paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 ^ 2) ^ D *
          Θn ^ (2 * D * δ * paramT34 S1 L0 L1) * ρn := by
      rw [hG]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D))
        (Nat.pow_le_pow_right hΘ1 hdM_le))
    exact_mod_cast hnat
  calc ‖aeval θ P‖ * 2 ^ (S0 ^ 3)
      ≤ (‖aeval θ b‖ ^ paramT34 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)) * (ρn : ℝ))) *
          2 ^ (S0 ^ 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ‖aeval θ b‖ ^ paramT34 S1 L0 L1 * (‖ξ‖ * 2 ^ (S0 ^ 3)) * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * paramT34 S0 L0 L1 + δ * paramT34 S1 L0 L1)) * (ρn : ℝ)) := by ring
    _ ≤ ((h * Θn ^ δ : ℕ) : ℝ) ^ paramT34 S1 L0 L1 *
          ((paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 *
            Θn ^ (δ * paramT34 S1 L0 L1) * (5 * S1 * Xn) ^ L0 *
            3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) *
          ((D.factorial * (paramN34 δ S1 L0 L1 ^ 2 * wordLen34 D h S1 L0 L1 ^ 2) ^ D *
            Θn ^ (2 * D * δ * paramT34 S1 L0 L1) * ρn : ℕ) : ℝ) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbnorm _)
          (hsch.trans hBc_le) (by positivity) (by positivity)) hG_le (by positivity) (by positivity)
    _ = (finalNat34 D δ h Θn Xn Yn ρn S1 L0 L1 : ℝ) := by
        unfold finalNat34; push_cast; ring

/-! ### Exponential bookkeeping `EBN22` (`W ^ (m ^ 22)`) and parameters `S0 = m^15`, `L1 = m^6`, `L0 = 4 D^2 m^21` -/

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

private theorem paramT34_le (D M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    paramT34 (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6) ≤ (4 * D ^ 2 + 12 * M0) * m ^ 22 := by
  unfold paramT34
  have h2122 : m ^ 21 ≤ m ^ 22 := Nat.pow_le_pow_right hm (by norm_num)
  calc 4 * D ^ 2 * m ^ 21 + 12 * (M0 * m ^ 15) * m ^ 6
      = (4 * D ^ 2 + 12 * M0) * m ^ 21 := by ring
    _ ≤ (4 * D ^ 2 + 12 * M0) * m ^ 22 := Nat.mul_le_mul_left _ h2122

private theorem paramN34_le (D δ M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    paramN34 δ (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6) ≤
      (16 * (4 * D ^ 2 + 1) * (δ * (4 * D ^ 2 + 12 * M0) + 1)) * m ^ 67 := by
  unfold paramN34
  have h21 : 1 ≤ m ^ 21 := Nat.one_le_pow _ _ hm
  have h6 : 1 ≤ m ^ 6 := Nat.one_le_pow _ _ hm
  have h22 : 1 ≤ m ^ 22 := Nat.one_le_pow _ _ hm
  have hT := paramT34_le D M0 hm
  have a1 : 4 * D ^ 2 * m ^ 21 + 1 ≤ (4 * D ^ 2 + 1) * m ^ 21 := by nlinarith
  have a2 : (m ^ 6 + 1) ^ 4 ≤ 16 * m ^ 24 := by
    calc (m ^ 6 + 1) ^ 4 ≤ (2 * m ^ 6) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16 * m ^ 24 := by ring
  have a3 : δ * paramT34 (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6) + 1 ≤
      (δ * (4 * D ^ 2 + 12 * M0) + 1) * m ^ 22 := by
    calc δ * paramT34 (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6) + 1
        ≤ δ * ((4 * D ^ 2 + 12 * M0) * m ^ 22) + m ^ 22 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hT) h22
      _ = (δ * (4 * D ^ 2 + 12 * M0) + 1) * m ^ 22 := by ring
  calc (4 * D ^ 2 * m ^ 21 + 1) * (m ^ 6 + 1) ^ 4 *
        (δ * paramT34 (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6) + 1)
      ≤ ((4 * D ^ 2 + 1) * m ^ 21) * (16 * m ^ 24) *
          ((δ * (4 * D ^ 2 + 12 * M0) + 1) * m ^ 22) :=
        Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
    _ = (16 * (4 * D ^ 2 + 1) * (δ * (4 * D ^ 2 + 12 * M0) + 1)) * m ^ 67 := by ring

private theorem ebn22_paramN34 (D δ M0 : ℕ) :
    EBN22 (fun m => paramN34 δ (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6)) :=
  ebn22_poly _ 67 fun _ hm => paramN34_le D δ M0 hm

private theorem ebn22_wordLen34 (D h M0 : ℕ) :
    EBN22 (fun m => wordLen34 D h (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6)) := by
  unfold wordLen34
  refine ebn22_mul (ebn22_mul (ebn22_const (D ^ 13)) ?_) ?_
  · refine ebn22_poly_pow (3 * D * M0 * h) 15 (4 * D ^ 2)
      (fun _ _ => le_of_eq (by ring)) (fun _ _ => le_rfl)
  · exact ebn22_const_pow (D * h) (4 * D ^ 2 + 12 * M0) fun _ hm => paramT34_le D M0 hm

private theorem ebn22_theta_pow (D M0 Θn k : ℕ) :
    EBN22 (fun m => Θn ^ (k * paramT34 (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6))) := by
  refine ebn22_const_pow Θn (k * (4 * D ^ 2 + 12 * M0)) fun m hm => ?_
  calc k * paramT34 (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6)
      ≤ k * ((4 * D ^ 2 + 12 * M0) * m ^ 22) := Nat.mul_le_mul_left _ (paramT34_le D M0 hm)
    _ = k * (4 * D ^ 2 + 12 * M0) * m ^ 22 := by ring

private theorem ebn22_lenBound34 (D δ h M0 : ℕ) :
    EBN22 (fun m => D.factorial *
      (paramN34 δ (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6) ^ 2 *
        wordLen34 D h (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6) ^ 2) ^ D) :=
  ebn22_mul (ebn22_const _)
    (ebn22_pow (ebn22_mul (ebn22_pow (ebn22_paramN34 D δ M0) 2)
      (ebn22_pow (ebn22_wordLen34 D h M0) 2)) D)

private theorem ebn22_finalNat34 (D δ h Θn Xn Yn ρn M0 : ℕ) :
    EBN22 (fun m => finalNat34 D δ h Θn Xn Yn ρn (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6)) := by
  unfold finalNat34
  refine ebn22_mul (ebn22_mul ?_ ?_) ?_
  · exact ebn22_const_pow (h * Θn ^ δ) (4 * D ^ 2 + 12 * M0) fun _ hm => paramT34_le D M0 hm
  · refine ebn22_mul (ebn22_mul (ebn22_mul (ebn22_mul (ebn22_pow (ebn22_paramN34 D δ M0) 2)
      (ebn22_wordLen34 D h M0)) (ebn22_theta_pow D M0 Θn δ)) ?_) ?_
    · refine ebn22_poly_pow (5 * M0 * Xn) 15 (4 * D ^ 2)
        (fun _ _ => le_of_eq (by ring)) (fun _ _ => le_rfl)
    · refine ebn22_const_pow 3 (5 * M0 * Xn * Yn) fun m hm => ?_
      have h2122 : m ^ 21 ≤ m ^ 22 := Nat.pow_le_pow_right hm (by norm_num)
      calc 5 * (M0 * m ^ 15) * Xn * m ^ 6 * Yn = (5 * M0 * Xn * Yn) * m ^ 21 := by ring
        _ ≤ (5 * M0 * Xn * Yn) * m ^ 22 := Nat.mul_le_mul_left _ h2122
  · exact ebn22_mul (ebn22_mul (ebn22_lenBound34 D δ h M0) (ebn22_theta_pow D M0 Θn (2 * D * δ)))
      (ebn22_const ρn)

private theorem count_ok_34 (D m t : ℕ) :
    2 * ((m ^ 15) ^ 3 * D ^ 2 * (2 * t + 1)) ≤
      (4 * D ^ 2 * m ^ 21 + 1) * (m ^ 6 + 1) ^ 4 * (t + 1) := by
  have h1 : 2 * ((m ^ 15) ^ 3 * D ^ 2 * (2 * t + 1)) + 2 * ((m ^ 15) ^ 3 * D ^ 2) =
      4 * D ^ 2 * m ^ 21 * (m ^ 6) ^ 4 * (t + 1) := by ring
  calc 2 * ((m ^ 15) ^ 3 * D ^ 2 * (2 * t + 1))
      ≤ 4 * D ^ 2 * m ^ 21 * (m ^ 6) ^ 4 * (t + 1) := Nat.le.intro h1
    _ ≤ (4 * D ^ 2 * m ^ 21 + 1) * (m ^ 6 + 1) ^ 4 * (t + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _)
          (Nat.pow_le_pow_left (Nat.le_succ _) 4))

private theorem tijdeman_ok_34 (D Xn Yn : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (5 / 2 : ℝ) * (((m ^ 6 + 1) ^ 4 * (4 * D ^ 2 * m ^ 21 + 1) : ℕ) : ℝ) +
        9 * (((40 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2) * m ^ 15 : ℕ) * (Xn : ℝ)) *
          ((m ^ 6 : ℕ) * (Yn : ℝ)) <
      (((40 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2) * m ^ 15 : ℕ) : ℝ) ^ 3 := by
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 40 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2 := ⟨_, rfl⟩
  rw [← hM0]
  have hM1 : 1 ≤ M0 := by omega
  have hconst : 80 * (4 * D ^ 2 + 1) + 18 * M0 * Xn * Yn < 2 * M0 ^ 3 := by
    have h2 : M0 ^ 2 ≤ M0 ^ 3 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h3 : 40 * (4 * D ^ 2 + 1) ≤ M0 * (40 * (4 * D ^ 2 + 1)) := Nat.le_mul_of_pos_left _ hM1
    have h4 : M0 ^ 2 = M0 * (40 * (4 * D ^ 2 + 1)) + M0 * (9 * Xn * Yn) + 2 * M0 := by
      rw [sq]
      nth_rewrite 2 [hM0]
      ring
    have h5 : 18 * M0 * Xn * Yn = 2 * (M0 * (9 * Xn * Yn)) := by ring
    omega
  have h21 : 1 ≤ m ^ 21 := Nat.one_le_pow _ _ hm
  have h6 : 1 ≤ m ^ 6 := Nat.one_le_pow _ _ hm
  have h2145 : m ^ 21 ≤ m ^ 45 := Nat.pow_le_pow_right hm (by norm_num)
  have a1 : 4 * D ^ 2 * m ^ 21 + 1 ≤ (4 * D ^ 2 + 1) * m ^ 21 := by nlinarith
  have a2 : (m ^ 6 + 1) ^ 4 ≤ 16 * m ^ 24 := by
    calc (m ^ 6 + 1) ^ 4 ≤ (2 * m ^ 6) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16 * m ^ 24 := by ring
  have hnat : 5 * ((m ^ 6 + 1) ^ 4 * (4 * D ^ 2 * m ^ 21 + 1)) +
      18 * (M0 * m ^ 15 * Xn) * (m ^ 6 * Yn) < 2 * (M0 * m ^ 15) ^ 3 := by
    have e : 18 * (M0 * m ^ 15 * Xn) * (m ^ 6 * Yn) = 18 * M0 * Xn * Yn * m ^ 21 := by ring
    rw [e]
    calc 5 * ((m ^ 6 + 1) ^ 4 * (4 * D ^ 2 * m ^ 21 + 1)) + 18 * M0 * Xn * Yn * m ^ 21
        ≤ 5 * (16 * m ^ 24 * ((4 * D ^ 2 + 1) * m ^ 21)) + 18 * M0 * Xn * Yn * m ^ 45 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul a2 a1))
            (Nat.mul_le_mul_left _ h2145)
      _ = (80 * (4 * D ^ 2 + 1) + 18 * M0 * Xn * Yn) * m ^ 45 := by ring
      _ < 2 * M0 ^ 3 * m ^ 45 := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 * (M0 * m ^ 15) ^ 3 := by ring
  have hreal : (5 : ℝ) * (((m ^ 6 + 1) ^ 4 * (4 * D ^ 2 * m ^ 21 + 1) : ℕ) : ℝ) +
      18 * (((M0 * m ^ 15 : ℕ) : ℝ) * (Xn : ℝ)) * (((m ^ 6 : ℕ) : ℝ) * (Yn : ℝ)) <
      2 * (((M0 * m ^ 15 : ℕ) : ℝ)) ^ 3 := by
    exact_mod_cast hnat
  linarith

section GelfondCriterionStep34

open Filter

/-- Sequence of small polynomial values at `θ` produced by the `3 × 4` (`G_a × G_m^4`) grid. -/
theorem core_seq_34 {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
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
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 40 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M0 := by omega
  obtain ⟨W, hW⟩ := ebn22_lenBound34 D δ' h' M0
  obtain ⟨W', hW'⟩ := ebn22_finalNat34 D δ' h' Θn Xn Yn ρn M0
  refine ⟨2 * D * δ' * (4 * D ^ 2 + 12 * M0), W, W', fun m hm => ?_⟩
  have hS0 : 1 ≤ m ^ 15 := Nat.one_le_pow _ _ hm
  have hS01 : m ^ 15 ≤ M0 * m ^ 15 := Nat.le_mul_of_pos_left _ hM1
  have htij := tijdeman_ok_34 D Xn Yn hm
  rw [← hM0] at htij
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := core_step_34 hθ hx hy hD hb hβ hbδ hbh hh1 hgx' hgE'
    hΘ1 hΘ hX1 hX hY k0 hρ hS0 hS01 (count_ok_34 D m _) htij
  refine ⟨P, hPne, ?_, hPlen.trans (hW m hm), ?_⟩
  · calc P.natDegree ≤ 2 * D * δ' * paramT34 (M0 * m ^ 15) (4 * D ^ 2 * m ^ 21) (m ^ 6) := hPdeg
      _ ≤ 2 * D * δ' * ((4 * D ^ 2 + 12 * M0) * m ^ 22) :=
          Nat.mul_le_mul_left _ (paramT34_le D M0 hm)
      _ = 2 * D * δ' * (4 * D ^ 2 + 12 * M0) * m ^ 22 := by ring
  · have e : (m ^ 15) ^ 3 = m ^ 45 := by ring
    rw [e] at hPnorm
    exact hPnorm.trans (by exact_mod_cast hW' m hm)

private theorem le_exp_neg_of_pow_bounds_34 {v t K A : ℝ} {W' e22 e45 : ℕ} (ht : 1 ≤ t)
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

/-- Gel'fond's criterion closes the `3 × 4` argument (`2 * 22 = 44 < 45`). -/
theorem gelfond_contradiction_34 {θ : ℂ} (hθ : Transcendental ℚ θ)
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
    exact le_exp_neg_of_pow_bounds_34 ht
      (by rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one])
      (by rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]) (hPnorm (n + 1) hm) hkey
  have hmain := PiTower.SylvesterResultantAndGelfond.gelfond_criterion_eventually (ω := θ)
    (P := fun n => P (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
    (σ := fun n => A * ((n : ℝ) + 1) ^ 22) (C := (2 : ℝ) ^ 22) (K := K) (N₀ := N₀)
    hC hKlt (fun n _ => hσ_mono n) (fun n _ => hσ_step n) hσ_top
    (fun n _ => hPne (n + 1) _) hsize hsmall
  exact hθ hmain.2

end GelfondCriterionStep34

/-- Transcendental-base `3 × 4` (`G_a × G_m^4`) engine. -/
theorem ga_gm4_trdeg_two_three_four_of_transcendental {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {α : ℂ}
    (hα : Transcendental ℚ α) :
    ¬ ((∀ i : Fin 3, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 3) (j : Fin 4), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j))) := by
  rintro ⟨hxa, hEa⟩
  obtain ⟨D, β, b, δ, h, hD, hb, hβ, hrep⟩ :=
    exists_package hα (Sum.elim x (fun q : Fin 3 × Fin 4 => Complex.exp (x q.1 * y q.2)))
      (by
        rintro (i | q)
        · exact hxa i
        · exact hEa q.1 q.2)
  exact gelfond_contradiction_34 hα
    (core_seq_34 hα hx hy hD hb hβ (fun i => hrep (Sum.inl i)) (fun i j => hrep (Sum.inr (i, j))))

/-- **Core `G_a × G_m^4` (`3 × 4`, `3 * 4 = 12 > 11`) Waldschmidt `trdeg ≥ 2` Engine:**
If `x : Fin 3 → ℂ` and `y : Fin 4 → ℂ` are each `ℚ`-linearly independent, then for no `α : ℂ`
can all `x i` and all `Complex.exp (x i * y j)` be algebraic over `ℚ⟮α⟯`. -/
theorem ga_gm4_trdeg_two_three_four {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) (α : ℂ) :
    ¬ ((∀ i : Fin 3, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 3) (j : Fin 4), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j))) := by
  by_cases hα : Transcendental ℚ α
  · exact ga_gm4_trdeg_two_three_four_of_transcendental hx hy hα
  · rintro ⟨-, hEa⟩
    have hαalg : IsAlgebraic ℚ α := not_not.mp hα
    have _ : Algebra.IsAlgebraic ℚ ℚ⟮α⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hαalg.isIntegral
    have hx2 : LinearIndependent ℚ (fun i : Fin 2 => x (Fin.castLE (by decide) i)) :=
      hx.comp _ (Fin.castLE_injective _)
    have hy3 : LinearIndependent ℚ (fun j : Fin 3 => y (Fin.castLE (by decide) j)) :=
      hy.comp _ (Fin.castLE_injective _)
    obtain ⟨i, j, hij⟩ := PiTower.SixExponentials.t1_4a _ _ hx2 hy3
    exact hij ((hEa _ _).restrictScalars ℚ)

/-- The fifteen numbers `x i` (`i : Fin 3`) and `exp (x i * y j)` (`i : Fin 3`, `j : Fin 4`). -/
noncomputable def gaGm4Set (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) : Set ℂ :=
  Set.range x ∪ Set.range (fun p : Fin 3 × Fin 4 => Complex.exp (x p.1 * y p.2))

/-- Over every `ℚ⟮α⟯`, at least one member of `gaGm4Set x y` is transcendental. -/
theorem exists_transcendental_over_simple_adjoin_ga_gm4_three_four {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) (α : ℂ) :
    ∃ v ∈ gaGm4Set x y, Transcendental ℚ⟮α⟯ v := by
  by_contra hcon
  push Not at hcon
  refine ga_gm4_trdeg_two_three_four hx hy α ⟨fun i => ?_, fun i j => ?_⟩
  · exact not_not.mp (hcon (x i) (Or.inl ⟨i, rfl⟩))
  · exact not_not.mp (hcon _ (Or.inr ⟨(i, j), rfl⟩))

/-- Every transcendental `α` forms an algebraically independent pair with some member of
`gaGm4Set x y`. -/
theorem exists_algebraicIndependent_pair_ga_gm4_three_four {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {α : ℂ}
    (hα : Transcendental ℚ α) :
    ∃ v ∈ gaGm4Set x y, AlgebraicIndependent ℚ ![α, v] := by
  obtain ⟨v, hvS, hv⟩ := exists_transcendental_over_simple_adjoin_ga_gm4_three_four hx hy α
  exact ⟨v, hvS, algebraicIndependent_pair_of_transcendental hα hv⟩

/-- **`IntermediateField` / `Algebra.trdeg` Wrapper for `3 × 4` (`G_a × G_m^4`):**
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (fun p : Fin 3 × Fin 4 => Complex.exp (x p.1 * y p.2))))`. -/
theorem two_le_trdeg_ga_gm4_three_four {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range x ∪ Set.range (fun p : Fin 3 × Fin 4 => Complex.exp (x p.1 * y p.2)))) := by
  obtain ⟨v0, hv0S, hv0⟩ := exists_transcendental_over_simple_adjoin_ga_gm4_three_four hx hy 0
  have hv0' : Transcendental ℚ v0 := Transcendental.of_tower_top ℚ hv0
  obtain ⟨v1, hv1S, hv1⟩ := exists_algebraicIndependent_pair_ga_gm4_three_four hx hy hv0'
  exact two_le_trdeg_field_adjoin_of_pair hv0S hv1S hv1

end GaGm4ThreeFourEngine

/-! ## Section 2: Sharp 3-Row (`x = ![1, α, α^2]`) Corollaries -/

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

/-- The 3-element power grid `x i = α ^ i` (`i : Fin 3`). -/
noncomputable def powGrid3 (α : ℝ) : Fin 3 → ℂ := fun i => ((α : ℝ) : ℂ) ^ (i : ℕ)

/-- For transcendental `α : ℝ`, `![1, α, α^2]` is `ℚ`-linearly independent in `ℂ`. -/
theorem linearIndependent_powGrid3 {α : ℝ} (hα : Transcendental ℚ α) :
    LinearIndependent ℚ (powGrid3 α) :=
  PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (transcendental_complex_of_real hα) 3

/-- Every `α ^ i` (`i : Fin 3`) belongs to `ℚ⟮(α : ℂ)⟯`, hence is algebraic over `ℚ⟮(α : ℂ)⟯`. -/
theorem isAlgebraic_powGrid3 (α : ℝ) (i : Fin 3) :
    IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (powGrid3 α i) := by
  have h := isAlgebraic_algebraMap (R := ℚ⟮((α : ℝ) : ℂ)⟯) (A := ℂ)
    ((⟨((α : ℝ) : ℂ), IntermediateField.mem_adjoin_simple_self ℚ _⟩ :
      ℚ⟮((α : ℝ) : ℂ)⟯) ^ (i : ℕ))
  simpa [powGrid3] using h

/-- Helper: lift `Transcendental ℚ⟮(α : ℝ) : ℂ⟯ ((v : ℝ) : ℂ)` to `AlgebraicIndependent ℚ ![α, v]`. -/
theorem real_algIndep_with_base_of_transcendental {α v : ℝ} (hα : Transcendental ℚ α)
    (hv : Transcendental ℚ⟮((α : ℝ) : ℂ)⟯ ((v : ℝ) : ℂ)) :
    AlgebraicIndependent ℚ ![α, v] := by
  have hC := PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental
    (transcendental_complex_of_real hα) hv
  have hinj : Function.Injective (IsScalarTower.toAlgHom ℚ ℝ ℂ) := Complex.ofReal_injective
  rw [← AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) hinj]
  convert hC using 1
  funext idx
  fin_cases idx <;> rfl

/-- **Master 3-Row Real Dropout Combinator:**
Given transcendental `α : ℝ`, `y : Fin 4 → ℂ` `ℚ`-linearly independent, and a finite family
`f : ι → ℝ` (`k ∈ I`) such that every `Complex.exp (powGrid3 α i * y j)` is either `f k` (`k ∈ I`)
or algebraic over `ℚ⟮(α : ℂ)⟯`, there is `k ∈ I` with `AlgebraicIndependent ℚ ![α, f k]`. -/
theorem exists_algIndep_with_base_of_powGrid3 {ι : Type*}
    {α : ℝ} (hα : Transcendental ℚ α) {y : Fin 4 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℝ) (I : Finset ι)
    (hcover : ∀ (i : Fin 3) (j : Fin 4),
      (∃ k ∈ I, Complex.exp (powGrid3 α i * y j) = ((f k : ℝ) : ℂ)) ∨
      IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (Complex.exp (powGrid3 α i * y j))) :
    ∃ k ∈ I, AlgebraicIndependent ℚ ![α, f k] := by
  have htr : ∃ k ∈ I, Transcendental ℚ⟮((α : ℝ) : ℂ)⟯ ((f k : ℝ) : ℂ) := by
    by_contra hcon
    push Not at hcon
    refine ga_gm4_trdeg_two_three_four (linearIndependent_powGrid3 hα) hy ((α : ℝ) : ℂ)
      ⟨isAlgebraic_powGrid3 α, fun i j => ?_⟩
    rcases hcover i j with ⟨k, hk, hfk⟩ | halg
    · rw [hfk]
      exact not_not.mp (hcon k hk)
    · exact halg
  obtain ⟨k, hk, htrk⟩ := htr
  exact ⟨k, hk, real_algIndep_with_base_of_transcendental hα htrk⟩

/-- **Master 3-Row Real `trdeg ≥ 2` Wrapper:** -/
theorem two_le_trdeg_adjoin_with_base_of_powGrid3 {ι : Type*}
    {α : ℝ} (hα : Transcendental ℚ α) {y : Fin 4 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℝ) (I : Finset ι)
    (hcover : ∀ (i : Fin 3) (j : Fin 4),
      (∃ k ∈ I, Complex.exp (powGrid3 α i * y j) = ((f k : ℝ) : ℂ)) ∨
      IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (Complex.exp (powGrid3 α i * y j)))
    {T : Set ℝ} (hαT : α ∈ T) (hmem : ∀ k ∈ I, f k ∈ T) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) := by
  obtain ⟨k, hk, hind⟩ := exists_algIndep_with_base_of_powGrid3 hα hy f I hcover
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hαT (hmem k hk) hind

/-- General `zpow` `ℚ`-linear independence in `ℂ`: for any `t : ℂ` transcendental over `ℚ`,
any nonzero `c : ℂ`, and any injective integer index map `s : Fin n → ℤ`, `i ↦ c * t ^ (s i)`
is `ℚ`-linearly independent. -/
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

/-! ### Part 1a: 6-Number `2^(2^(k√2))` Corollary (ZERO `log 2`!) -/

private theorem twoSqrt2_zpow_eq (k : ℤ) :
    ((2 : ℝ) ^ Real.sqrt 2) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

private theorem two_rpow_twoSqrt2_zpow_exp (i : ℕ) (b : ℤ) :
    Complex.exp ((((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) ^ i *
      ((((((2 : ℝ) ^ Real.sqrt 2) ^ b * Real.log 2 : ℝ)) : ℂ))) =
      (((2 : ℝ) ^ ((2 : ℝ) ^ (((i : ℤ) + b : ℤ) * Real.sqrt 2)) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Real.sqrt 2 := Real.rpow_pos_of_pos (by norm_num) _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  rw [← zpow_natCast ((2 : ℝ) ^ Real.sqrt 2) i, ← mul_assoc, ← zpow_add₀ hpos.ne',
    twoSqrt2_zpow_eq, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **6-Number `2^(2^(k√2))` Algebraic-Independence Disjunction (ZERO `log 2`):**
At least one of the five powers `2^(2^(-2√2)), 2^(2^(-√2)), 2^(2^(√2)), 2^(2^(2√2)), 2^(2^(3√2))`
is algebraically independent of `2^√2` over `ℚ`. -/
theorem exists_algIndep_two_rpow_sqrt2_six_numbers :
    ∃ k ∈ ({-2, -1, 1, 2, 3} : Finset ℤ),
      AlgebraicIndependent ℚ
        ![(2 : ℝ) ^ Real.sqrt 2, (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2))] := by
  let α : ℝ := (2 : ℝ) ^ Real.sqrt 2
  have hα : Transcendental ℚ α :=
    PiTower.MoonshotFourExpAndTowerReductions.transcendental_two_rpow_sqrt_two
  have hαC : Transcendental ℚ ((α : ℝ) : ℂ) := transcendental_complex_of_real hα
  let b : Fin 4 → ℤ := ![-2, -1, 0, 1]
  have hb_inj : Function.Injective b := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [b]
  have hlog2_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  let y : Fin 4 → ℂ := fun j => ((((α ^ (b j) * Real.log 2 : ℝ)) : ℂ))
  have hy : LinearIndependent ℚ y := by
    have h1 := linearIndependent_mul_zpow_of_transcendental hαC hlog2_ne hb_inj
    convert h1 using 1
    funext j
    simp only [y, Complex.ofReal_mul, Complex.ofReal_zpow, mul_comm]
  refine exists_algIndep_with_base_of_powGrid3 hα hy
    (fun k : ℤ => (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2)))
    ({-2, -1, 1, 2, 3} : Finset ℤ) ?_
  intro i j
  by_cases h0 : (i : ℤ) + b j = 0
  · right
    have he := two_rpow_twoSqrt2_zpow_exp (i : ℕ) (b j)
    dsimp only [powGrid3, α, y]
    rw [he, h0]
    norm_num
    simpa using isAlgebraic_ratCast_over_simple_adjoin 2 ((α : ℝ) : ℂ)
  · left
    have hmem : (i : ℤ) + b j ∈ ({-2, -1, 1, 2, 3} : Finset ℤ) := by
      fin_cases i <;> fin_cases j <;> simp_all [b]
    refine ⟨(i : ℤ) + b j, hmem, ?_⟩
    dsimp only [powGrid3, α, y]
    exact two_rpow_twoSqrt2_zpow_exp (i : ℕ) (b j)

/-- **6-Number `2^(2^(k√2))` Unconditional `trdeg ≥ 2` Theorem (ZERO `log 2`!):**
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {(2:ℝ)^(Real.sqrt 2), (2:ℝ)^((2:ℝ)^(-2 * Real.sqrt 2)), (2:ℝ)^((2:ℝ)^(-Real.sqrt 2)), (2:ℝ)^((2:ℝ)^(Real.sqrt 2)), (2:ℝ)^((2:ℝ)^(2 * Real.sqrt 2)), (2:ℝ)^((2:ℝ)^(3 * Real.sqrt 2))})`. -/
theorem two_le_trdeg_two_rpow_sqrt2_six_numbers :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 2,
       (2 : ℝ) ^ ((2 : ℝ) ^ (-2 * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (3 * Real.sqrt 2))}) := by
  obtain ⟨k, hk, hind⟩ := exists_algIndep_two_rpow_sqrt2_six_numbers
  refine PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) ?_ hind
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-! ### Part 1b: Prime-Logarithm 3-Row Corollary (`y = ![log 2, log 3, log 5, log 7]`) -/

private theorem linearIndependent_primeLogY4 :
    LinearIndependent ℚ
      (![((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ),
         ((Real.log 5 : ℝ) : ℂ), ((Real.log 7 : ℝ) : ℂ)]) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hsum : (q 0 : ℝ) * Real.log 2 + (q 1 : ℝ) * Real.log 3 +
      (q 2 : ℝ) * Real.log 5 + (q 3 : ℝ) * Real.log 7 = 0 := by
    have hre := congrArg Complex.re hq
    simp only [Fin.sum_univ_four, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at hre
    linarith
  let D : ℤ := ((q 0).den * (q 1).den * (q 2).den * (q 3).den : ℕ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    dsimp only [D]
    have h0 := (q 0).pos
    have h1 := (q 1).pos
    have h2 := (q 2).pos
    have h3 := (q 3).pos
    positivity
  let c : Fin 4 → ℤ := fun j =>
    match j with
    | 0 => (q 0).num * ((q 1).den * (q 2).den * (q 3).den : ℕ)
    | 1 => (q 1).num * ((q 0).den * (q 2).den * (q 3).den : ℕ)
    | 2 => (q 2).num * ((q 0).den * (q 1).den * (q 3).den : ℕ)
    | 3 => (q 3).num * ((q 0).den * (q 1).den * (q 2).den : ℕ)
  have hc_cast : ∀ j : Fin 4, (c j : ℝ) = (D : ℝ) * (q j : ℝ) := by
    intro j
    have hd : ∀ r : ℚ, ((r.den : ℝ) * (r : ℝ)) = (r.num : ℝ) := by
      intro r
      exact_mod_cast Rat.den_mul_eq_num r
    fin_cases j
    · dsimp only [c, D]
      push_cast
      calc ((q 0).num : ℝ) * (((q 1).den : ℝ) * ((q 2).den : ℝ) * ((q 3).den : ℝ))
          = (((q 0).den : ℝ) * (q 0 : ℝ)) *
              (((q 1).den : ℝ) * ((q 2).den : ℝ) * ((q 3).den : ℝ)) := by rw [hd]
        _ = _ := by ring
    · dsimp only [c, D]
      push_cast
      calc ((q 1).num : ℝ) * (((q 0).den : ℝ) * ((q 2).den : ℝ) * ((q 3).den : ℝ))
          = (((q 1).den : ℝ) * (q 1 : ℝ)) *
              (((q 0).den : ℝ) * ((q 2).den : ℝ) * ((q 3).den : ℝ)) := by rw [hd]
        _ = _ := by ring
    · dsimp only [c, D]
      push_cast
      calc ((q 2).num : ℝ) * (((q 0).den : ℝ) * ((q 1).den : ℝ) * ((q 3).den : ℝ))
          = (((q 2).den : ℝ) * (q 2 : ℝ)) *
              (((q 0).den : ℝ) * ((q 1).den : ℝ) * ((q 3).den : ℝ)) := by rw [hd]
        _ = _ := by ring
    · dsimp only [c, D]
      push_cast
      calc ((q 3).num : ℝ) * (((q 0).den : ℝ) * ((q 1).den : ℝ) * ((q 2).den : ℝ))
          = (((q 3).den : ℝ) * (q 3 : ℝ)) *
              (((q 0).den : ℝ) * ((q 1).den : ℝ) * ((q 2).den : ℝ)) := by rw [hd]
        _ = _ := by ring
  have hcsum : (c 0 : ℝ) * Real.log 2 + (c 1 : ℝ) * Real.log 3 +
      (c 2 : ℝ) * Real.log 5 + (c 3 : ℝ) * Real.log 7 = 0 := by
    rw [hc_cast 0, hc_cast 1, hc_cast 2, hc_cast 3]
    linear_combination (D : ℝ) * hsum
  let a : Fin 4 → ℕ := fun j => (c j).toNat
  let b : Fin 4 → ℕ := fun j => (-c j).toNat
  have hsplit : ∀ j : Fin 4, (c j : ℝ) = (a j : ℝ) - (b j : ℝ) := by
    intro j
    have hZ : c j = (a j : ℤ) - (b j : ℤ) := by
      dsimp only [a, b]
      omega
    exact_mod_cast hZ
  have hlogeq : (a 0 : ℝ) * Real.log 2 + (a 1 : ℝ) * Real.log 3 +
      (a 2 : ℝ) * Real.log 5 + (a 3 : ℝ) * Real.log 7 =
      (b 0 : ℝ) * Real.log 2 + (b 1 : ℝ) * Real.log 3 +
      (b 2 : ℝ) * Real.log 5 + (b 3 : ℝ) * Real.log 7 := by
    rw [hsplit 0, hsplit 1, hsplit 2, hsplit 3] at hcsum
    linarith
  have hexpeq := congrArg Real.exp hlogeq
  have hexp_lhs : Real.exp ((a 0 : ℝ) * Real.log 2 + (a 1 : ℝ) * Real.log 3 +
      (a 2 : ℝ) * Real.log 5 + (a 3 : ℝ) * Real.log 7) =
      ((2 ^ a 0 * 3 ^ a 1 * 5 ^ a 2 * 7 ^ a 3 : ℕ) : ℝ) := by
    simp only [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log (by norm_num : (0 : ℝ) < 5),
      Real.exp_log (by norm_num : (0 : ℝ) < 7)]
    push_cast; ring
  have hexp_rhs : Real.exp ((b 0 : ℝ) * Real.log 2 + (b 1 : ℝ) * Real.log 3 +
      (b 2 : ℝ) * Real.log 5 + (b 3 : ℝ) * Real.log 7) =
      ((2 ^ b 0 * 3 ^ b 1 * 5 ^ b 2 * 7 ^ b 3 : ℕ) : ℝ) := by
    simp only [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log (by norm_num : (0 : ℝ) < 5),
      Real.exp_log (by norm_num : (0 : ℝ) < 7)]
    push_cast; ring
  rw [hexp_lhs, hexp_rhs] at hexpeq
  have hnat : 2 ^ a 0 * 3 ^ a 1 * 5 ^ a 2 * 7 ^ a 3 = 2 ^ b 0 * 3 ^ b 1 * 5 ^ b 2 * 7 ^ b 3 := by
    exact_mod_cast hexpeq
  have hfac : ∀ p : ℕ, p.Prime →
      (2 ^ a 0 * 3 ^ a 1 * 5 ^ a 2 * 7 ^ a 3).factorization p =
      (2 ^ b 0 * 3 ^ b 1 * 5 ^ b 2 * 7 ^ b 3).factorization p := by
    intro p _
    exact congrArg (fun n : ℕ => n.factorization p) hnat
  have h2 : (2 : ℕ).factorization = Finsupp.single 2 1 := (by decide : Nat.Prime 2).factorization
  have h3 : (3 : ℕ).factorization = Finsupp.single 3 1 := (by decide : Nat.Prime 3).factorization
  have h5 : (5 : ℕ).factorization = Finsupp.single 5 1 := (by decide : Nat.Prime 5).factorization
  have h7 : (7 : ℕ).factorization = Finsupp.single 7 1 := (by decide : Nat.Prime 7).factorization
  have ha0 : a 0 = b 0 := by
    have h := hfac 2 (by decide)
    simp [Nat.factorization_mul, Nat.factorization_pow, h2, h3, h5, h7] at h
    exact h
  have ha1 : a 1 = b 1 := by
    have h := hfac 3 (by decide)
    simp [Nat.factorization_mul, Nat.factorization_pow, h2, h3, h5, h7] at h
    exact h
  have ha2 : a 2 = b 2 := by
    have h := hfac 5 (by decide)
    simp [Nat.factorization_mul, Nat.factorization_pow, h2, h3, h5, h7] at h
    exact h
  have ha3 : a 3 = b 3 := by
    have h := hfac 7 (by decide)
    simp [Nat.factorization_mul, Nat.factorization_pow, h2, h3, h5, h7] at h
    exact h
  intro j
  have hcj0 : (c j : ℝ) = 0 := by
    rw [hsplit j]
    fin_cases j
    · rw [ha0]; ring
    · rw [ha1]; ring
    · rw [ha2]; ring
    · rw [ha3]; ring
  rw [hc_cast j] at hcj0
  exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hcj0).resolve_left hD_pos.ne')

private theorem exp_powGrid3_mul_log_nat {p : ℕ} (hp : 0 < p) (α : ℝ) (k : ℕ) :
    Complex.exp (((α : ℝ) : ℂ) ^ k * ((Real.log (p : ℝ) : ℝ) : ℂ)) =
      (((p : ℝ) ^ (α ^ k) : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hp), Complex.ofReal_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]

/-- **Prime-Logarithm 3-Row Algebraic-Independence Disjunction:**
For any transcendental `α : ℝ`, at least one of `{2^α, 3^α, 5^α, 7^α, 2^(α^2), 3^(α^2), 5^(α^2), 7^(α^2)}`
is algebraically independent of `α` over `ℚ`. -/
theorem exists_algIndep_prime_pow_grid3 {α : ℝ} (hα : Transcendental ℚ α) :
    ∃ v ∈ ({(2 : ℝ) ^ α, (3 : ℝ) ^ α, (5 : ℝ) ^ α, (7 : ℝ) ^ α,
            (2 : ℝ) ^ (α ^ 2), (3 : ℝ) ^ (α ^ 2), (5 : ℝ) ^ (α ^ 2), (7 : ℝ) ^ (α ^ 2)} : Set ℝ),
      AlgebraicIndependent ℚ ![α, v] := by
  let Iset : Finset ℝ :=
    {(2 : ℝ) ^ α, (3 : ℝ) ^ α, (5 : ℝ) ^ α, (7 : ℝ) ^ α,
     (2 : ℝ) ^ (α ^ 2), (3 : ℝ) ^ (α ^ 2), (5 : ℝ) ^ (α ^ 2), (7 : ℝ) ^ (α ^ 2)}
  obtain ⟨v, hv, hind⟩ := exists_algIndep_with_base_of_powGrid3 hα linearIndependent_primeLogY4
    id Iset (by
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp [powGrid3]
      · right
        rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        simpa using isAlgebraic_ratCast_over_simple_adjoin 2 ((α : ℝ) : ℂ)
      · right
        rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        simpa using isAlgebraic_ratCast_over_simple_adjoin 3 ((α : ℝ) : ℂ)
      · right
        rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
        simpa using isAlgebraic_ratCast_over_simple_adjoin 5 ((α : ℝ) : ℂ)
      · right
        rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 7)]
        simpa using isAlgebraic_ratCast_over_simple_adjoin 7 ((α : ℝ) : ℂ)
      · left; exact ⟨(2 : ℝ) ^ α, by simp [Iset], by simpa [pow_one] using exp_powGrid3_mul_log_nat (by norm_num : 0 < 2) α 1⟩
      · left; exact ⟨(3 : ℝ) ^ α, by simp [Iset], by simpa [pow_one] using exp_powGrid3_mul_log_nat (by norm_num : 0 < 3) α 1⟩
      · left; exact ⟨(5 : ℝ) ^ α, by simp [Iset], by simpa [pow_one] using exp_powGrid3_mul_log_nat (by norm_num : 0 < 5) α 1⟩
      · left; exact ⟨(7 : ℝ) ^ α, by simp [Iset], by simpa [pow_one] using exp_powGrid3_mul_log_nat (by norm_num : 0 < 7) α 1⟩
      · left; exact ⟨(2 : ℝ) ^ (α ^ 2), by simp [Iset], by simpa using exp_powGrid3_mul_log_nat (by norm_num : 0 < 2) α 2⟩
      · left; exact ⟨(3 : ℝ) ^ (α ^ 2), by simp [Iset], by simpa using exp_powGrid3_mul_log_nat (by norm_num : 0 < 3) α 2⟩
      · left; exact ⟨(5 : ℝ) ^ (α ^ 2), by simp [Iset], by simpa using exp_powGrid3_mul_log_nat (by norm_num : 0 < 5) α 2⟩
      · left; exact ⟨(7 : ℝ) ^ (α ^ 2), by simp [Iset], by simpa using exp_powGrid3_mul_log_nat (by norm_num : 0 < 7) α 2⟩)
  exact ⟨v, by simpa [Iset] using hv, hind⟩

/-- **Prime-Logarithm 3-Row General Theorem (`trdeg ≥ 2`):**
For ANY transcendental `α : ℝ`,
`2 ≤ trdeg_ℚ ℚ(α, 2^α, 3^α, 5^α, 7^α, 2^(α^2), 3^(α^2), 5^(α^2), 7^(α^2))`. -/
theorem two_le_trdeg_prime_pow_grid3 {α : ℝ} (hα : Transcendental ℚ α) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {α, (2 : ℝ) ^ α, (3 : ℝ) ^ α, (5 : ℝ) ^ α, (7 : ℝ) ^ α,
       (2 : ℝ) ^ (α ^ 2), (3 : ℝ) ^ (α ^ 2), (5 : ℝ) ^ (α ^ 2), (7 : ℝ) ^ (α ^ 2)}) := by
  obtain ⟨v, hv, hind⟩ := exists_algIndep_prime_pow_grid3 hα
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) (Set.mem_insert_of_mem _ hv) hind

/-- Prime-logarithm 3-row specialization at `α = π`. -/
theorem two_le_trdeg_prime_pow_pi :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, (2 : ℝ) ^ Real.pi, (3 : ℝ) ^ Real.pi, (5 : ℝ) ^ Real.pi, (7 : ℝ) ^ Real.pi,
       (2 : ℝ) ^ (Real.pi ^ 2), (3 : ℝ) ^ (Real.pi ^ 2), (5 : ℝ) ^ (Real.pi ^ 2), (7 : ℝ) ^ (Real.pi ^ 2)}) :=
  two_le_trdeg_prime_pow_grid3 PiTower.transcendental_pi

/-- Prime-logarithm 3-row specialization at `α = e`. -/
theorem two_le_trdeg_prime_pow_e :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp 1, (2 : ℝ) ^ (Real.exp 1), (3 : ℝ) ^ (Real.exp 1), (5 : ℝ) ^ (Real.exp 1), (7 : ℝ) ^ (Real.exp 1),
       (2 : ℝ) ^ ((Real.exp 1) ^ 2), (3 : ℝ) ^ ((Real.exp 1) ^ 2), (5 : ℝ) ^ ((Real.exp 1) ^ 2), (7 : ℝ) ^ ((Real.exp 1) ^ 2)}) :=
  two_le_trdeg_prime_pow_grid3 PiTower.transcendental_exp_one

/-- Prime-logarithm 3-row specialization at `α = 2^√2`. -/
theorem two_le_trdeg_prime_pow_two_sqrt2 :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 2,
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2), (3 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
       (5 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2), (7 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
       (2 : ℝ) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ 2), (3 : ℝ) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ 2),
       (5 : ℝ) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ 2), (7 : ℝ) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ 2)}) :=
  two_le_trdeg_prime_pow_grid3 PiTower.MoonshotFourExpAndTowerReductions.transcendental_two_rpow_sqrt_two

/-- Prime-logarithm 3-row specialization at `α = log 2`. -/
theorem two_le_trdeg_prime_pow_log2 :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.log 2,
       (2 : ℝ) ^ (Real.log 2), (3 : ℝ) ^ (Real.log 2), (5 : ℝ) ^ (Real.log 2), (7 : ℝ) ^ (Real.log 2),
       (2 : ℝ) ^ ((Real.log 2) ^ 2), (3 : ℝ) ^ ((Real.log 2) ^ 2),
       (5 : ℝ) ^ ((Real.log 2) ^ 2), (7 : ℝ) ^ ((Real.log 2) ^ 2)}) :=
  two_le_trdeg_prime_pow_grid3 (by simpa using PiTower.transcendental_log_nat (N := 2) le_rfl)

/-! ## Section 3: Razor-Sharp 4-Number Unconditional Euler-Collapse Theorems -/

private theorem isAlgebraic_I_over (θ : ℂ) : IsAlgebraic ℚ⟮θ⟯ Complex.I := by
  have hQ : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : ℚ[X] => p.coeff 2) h0
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at hc
      norm_num at hc
    · simp [Complex.I_sq]
  exact hQ.tower_top _

private theorem transcendental_I_mul_pi : Transcendental ℚ (Complex.I * (Real.pi : ℂ)) := by
  intro halg
  have hnegI : IsAlgebraic ℚ (-Complex.I) := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : ℚ[X] => p.coeff 2) h0
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at hc
      norm_num at hc
    · simp [Complex.I_sq]
  have hpi : (Real.pi : ℂ) = (-Complex.I) * (Complex.I * (Real.pi : ℂ)) := by
    rw [neg_mul, ← mul_assoc, Complex.I_mul_I]
    ring
  exact PiTower.PiTowerTrdegTwo.transcendental_pi_complex (hpi ▸ hnegI.mul halg)

/-- The 3-element Euler power row `x = ![1, I * π, (I * π)^2]`. -/
noncomputable def eulerX3 : Fin 3 → ℂ := fun i => (Complex.I * (Real.pi : ℂ)) ^ (i : ℕ)

/-- The 2-element Euler power column `y = ![1, I * π]`. -/
noncomputable def eulerY2 : Fin 2 → ℂ := fun j => (Complex.I * (Real.pi : ℂ)) ^ (j : ℕ)

/-- The 2-element pure-`π` Euler power column `y = ![I * π, (I * π)^2]`. -/
noncomputable def eulerPurePiY2 : Fin 2 → ℂ := fun j => (Complex.I * (Real.pi : ℂ)) ^ ((j : ℕ) + 1)

private theorem linearIndependent_eulerX3 : LinearIndependent ℚ eulerX3 :=
  PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental transcendental_I_mul_pi 3

private theorem linearIndependent_eulerY2 : LinearIndependent ℚ eulerY2 :=
  PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental transcendental_I_mul_pi 2

private theorem linearIndependent_eulerPurePiY2 : LinearIndependent ℚ eulerPurePiY2 := by
  have hne : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hscaled := linearIndependent_eulerY2.map' (LinearMap.mulLeft ℚ (Complex.I * (Real.pi : ℂ)))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hne))
  convert hscaled using 1
  funext j
  simp only [Function.comp_apply, LinearMap.mulLeft_apply, eulerPurePiY2, eulerY2, pow_succ']

private theorem isAlgebraic_I_mul_pi_pow_over {θ : ℂ} (hpi : IsAlgebraic ℚ⟮θ⟯ (Real.pi : ℂ))
    (k : ℕ) : IsAlgebraic ℚ⟮θ⟯ ((Complex.I * (Real.pi : ℂ)) ^ k) :=
  ((isAlgebraic_I_over θ).mul hpi).pow k

private theorem exp_I_mul_pi_pow_one :
    Complex.exp ((Complex.I * (Real.pi : ℂ)) ^ 1) = -1 := by
  rw [pow_one, mul_comm, Complex.exp_pi_mul_I]

private theorem exp_I_mul_pi_pow_two :
    Complex.exp ((Complex.I * (Real.pi : ℂ)) ^ 2) = (Complex.exp ((Real.pi : ℂ) ^ 2))⁻¹ := by
  have hsq : (Complex.I * (Real.pi : ℂ)) ^ 2 = -((Real.pi : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [hsq, Complex.exp_neg]

private theorem exp_I_mul_pi_pow_three :
    Complex.exp ((Complex.I * (Real.pi : ℂ)) ^ 3) =
      (Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3))⁻¹ := by
  have hcu : (Complex.I * (Real.pi : ℂ)) ^ 3 = -(Complex.I * (Real.pi : ℂ) ^ 3) := by
    calc (Complex.I * (Real.pi : ℂ)) ^ 3
        = Complex.I ^ 2 * Complex.I * (Real.pi : ℂ) ^ 3 := by ring
      _ = -(Complex.I * (Real.pi : ℂ) ^ 3) := by rw [Complex.I_sq]; ring
  rw [hcu, Complex.exp_neg]

private theorem exp_I_mul_pi_pow_four :
    Complex.exp ((Complex.I * (Real.pi : ℂ)) ^ 4) = Complex.exp ((Real.pi : ℂ) ^ 4) := by
  have hfo : (Complex.I * (Real.pi : ℂ)) ^ 4 = (Real.pi : ℂ) ^ 4 := by
    calc (Complex.I * (Real.pi : ℂ)) ^ 4
        = (Complex.I ^ 2) ^ 2 * (Real.pi : ℂ) ^ 4 := by ring
      _ = (Real.pi : ℂ) ^ 4 := by rw [Complex.I_sq]; ring
  rw [hfo]

/-- **4-Number Euler-Collapse Over Arbitrary `ℚ(θ)` (`x = ![1, I π, -π^2]`, `y = ![1, I π]`):**
For NO `θ : ℂ` are `{π, e, exp(π^2), exp(I π^3)}` all algebraic over `ℚ⟮θ⟯`. -/
theorem euler_four_numbers_not_all_algebraic_over (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (Real.pi : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp 1) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp ((Real.pi : ℂ) ^ 2)) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3))) := by
  rintro ⟨hpi, he1, he2, he3⟩
  refine PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two
    linearIndependent_eulerX3 linearIndependent_eulerY2 θ
    ⟨fun i => isAlgebraic_I_mul_pi_pow_over hpi (i : ℕ),
     fun j => isAlgebraic_I_mul_pi_pow_over hpi (j : ℕ),
     fun i j => ?_⟩
  have hmul : eulerX3 i * eulerY2 j = (Complex.I * (Real.pi : ℂ)) ^ ((i : ℕ) + (j : ℕ)) := by
    simp only [eulerX3, eulerY2, ← pow_add]
  rw [hmul]
  fin_cases i <;> fin_cases j <;> dsimp
  · simpa using he1
  · rw [exp_I_mul_pi_pow_one]; exact isAlgebraic_one.neg
  · rw [exp_I_mul_pi_pow_one]; exact isAlgebraic_one.neg
  · rw [exp_I_mul_pi_pow_two]; exact IsAlgebraic.inv_iff.mpr he2
  · rw [exp_I_mul_pi_pow_two]; exact IsAlgebraic.inv_iff.mpr he2
  · rw [exp_I_mul_pi_pow_three]; exact IsAlgebraic.inv_iff.mpr he3

/-- At least one of `{e, exp(π^2), exp(I π^3)}` is algebraically independent of `π` over `ℚ`. -/
theorem exists_algIndep_euler_four_numbers :
    ∃ z ∈ ({Complex.exp 1, Complex.exp ((Real.pi : ℂ) ^ 2),
            Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3)} : Set ℂ),
      AlgebraicIndependent ℚ ![(Real.pi : ℂ), z] := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ z ∈ ({Complex.exp 1, Complex.exp ((Real.pi : ℂ) ^ 2),
      Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3)} : Set ℂ),
      IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ z := by
    intro z hz
    by_contra htr
    exact hcon z hz (PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex htr)
  exact euler_four_numbers_not_all_algebraic_over (Real.pi : ℂ)
    ⟨PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen (Real.pi : ℂ),
     hall _ (by simp), hall _ (by simp), hall _ (by simp)⟩

/-- Explicit 3-way algebraic-independence disjunction for `{e, exp(π^2), exp(I π^3)}` over `π`. -/
theorem euler_four_numbers_algIndep_disjunction :
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp 1] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 2)] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3)] := by
  obtain ⟨z, hz, hind⟩ := exists_algIndep_euler_four_numbers
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact Or.inl hind
  · exact Or.inr (Or.inl hind)
  · exact Or.inr (Or.inr hind)

/-- **4-Number Unconditional Euler-Collapse Theorem (`two_le_trdeg_euler_four_numbers`):**
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {(Real.pi : ℂ), Complex.exp 1, Complex.exp ((Real.pi : ℂ)^2), Complex.exp (Complex.I * (Real.pi : ℂ)^3)})`
(ONLY 4 complex numbers total, ZERO `log`!). -/
theorem two_le_trdeg_euler_four_numbers :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(Real.pi : ℂ), Complex.exp 1, Complex.exp ((Real.pi : ℂ) ^ 2),
       Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3)}) := by
  obtain ⟨z, hz, hind⟩ := exists_algIndep_euler_four_numbers
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp)
    (Set.mem_insert_of_mem _ hz) hind

/-- **4-Number Pure-`π` Euler-Collapse Over Arbitrary `ℚ(θ)` (`x = ![1, I π, -π^2]`, `y = ![I π, -π^2]`):**
For NO `θ : ℂ` are `{π, exp(π^2), exp(I π^3), exp(π^4)}` all algebraic over `ℚ⟮θ⟯`. -/
theorem euler_pure_pi_four_numbers_not_all_algebraic_over (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (Real.pi : ℂ) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp ((Real.pi : ℂ) ^ 2)) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3)) ∧
       IsAlgebraic ℚ⟮θ⟯ (Complex.exp ((Real.pi : ℂ) ^ 4))) := by
  rintro ⟨hpi, he2, he3, he4⟩
  refine PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two
    linearIndependent_eulerX3 linearIndependent_eulerPurePiY2 θ
    ⟨fun i => isAlgebraic_I_mul_pi_pow_over hpi (i : ℕ),
     fun j => isAlgebraic_I_mul_pi_pow_over hpi ((j : ℕ) + 1),
     fun i j => ?_⟩
  have hmul : eulerX3 i * eulerPurePiY2 j = (Complex.I * (Real.pi : ℂ)) ^ ((i : ℕ) + (j : ℕ) + 1) := by
    simp only [eulerX3, eulerPurePiY2, ← pow_add, add_assoc]
  rw [hmul]
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [exp_I_mul_pi_pow_one]; exact isAlgebraic_one.neg
  · rw [exp_I_mul_pi_pow_two]; exact IsAlgebraic.inv_iff.mpr he2
  · rw [exp_I_mul_pi_pow_two]; exact IsAlgebraic.inv_iff.mpr he2
  · rw [exp_I_mul_pi_pow_three]; exact IsAlgebraic.inv_iff.mpr he3
  · rw [exp_I_mul_pi_pow_three]; exact IsAlgebraic.inv_iff.mpr he3
  · rw [exp_I_mul_pi_pow_four]; exact he4

/-- At least one of `{exp(π^2), exp(I π^3), exp(π^4)}` is algebraically independent of `π` over `ℚ`. -/
theorem exists_algIndep_euler_pure_pi_four_numbers :
    ∃ z ∈ ({Complex.exp ((Real.pi : ℂ) ^ 2),
            Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
            Complex.exp ((Real.pi : ℂ) ^ 4)} : Set ℂ),
      AlgebraicIndependent ℚ ![(Real.pi : ℂ), z] := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ z ∈ ({Complex.exp ((Real.pi : ℂ) ^ 2),
      Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
      Complex.exp ((Real.pi : ℂ) ^ 4)} : Set ℂ),
      IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ z := by
    intro z hz
    by_contra htr
    exact hcon z hz (PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex htr)
  exact euler_pure_pi_four_numbers_not_all_algebraic_over (Real.pi : ℂ)
    ⟨PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen (Real.pi : ℂ),
     hall _ (by simp), hall _ (by simp), hall _ (by simp)⟩

/-- Explicit 3-way algebraic-independence disjunction for `{exp(π^2), exp(I π^3), exp(π^4)}` over `π`. -/
theorem euler_pure_pi_four_numbers_algIndep_disjunction :
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 2)] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3)] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 4)] := by
  obtain ⟨z, hz, hind⟩ := exists_algIndep_euler_pure_pi_four_numbers
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact Or.inl hind
  · exact Or.inr (Or.inl hind)
  · exact Or.inr (Or.inr hind)

/-- **4-Number Pure-`π` Unconditional Euler-Collapse Theorem (`two_le_trdeg_euler_pure_pi_four_numbers`):**
`2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ {(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ)^2), Complex.exp (Complex.I * (Real.pi : ℂ)^3), Complex.exp ((Real.pi : ℂ)^4)})`
(NOT EVEN `e`!). -/
theorem two_le_trdeg_euler_pure_pi_four_numbers :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 2),
       Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3), Complex.exp ((Real.pi : ℂ) ^ 4)}) := by
  obtain ⟨z, hz, hind⟩ := exists_algIndep_euler_pure_pi_four_numbers
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp)
    (Set.mem_insert_of_mem _ hz) hind

/-! ## Section 4: O3 Hypothesis-Necessity Controls -/

/-- **O3 Control 1 (`x`-independence is necessary for `ga_gm4_trdeg_two_three_four`):**
With `x = 0` and `y = ![log 2, log 3, log 5, log 7]` `ℚ`-linearly independent, all 15 numbers are
algebraic over `ℚ(π)`. -/
theorem o3_x_independence_necessary_34 :
    ∃ (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) (α : ℂ), LinearIndependent ℚ y ∧ Transcendental ℚ α ∧
      (∀ i : Fin 3, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 3) (j : Fin 4), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j)) := by
  refine ⟨fun _ => 0, ![((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ),
      ((Real.log 5 : ℝ) : ℂ), ((Real.log 7 : ℝ) : ℂ)], (Real.pi : ℂ),
    linearIndependent_primeLogY4,
    transcendental_complex_of_real PiTower.transcendental_pi,
    fun _ => isAlgebraic_zero, fun _ _ => ?_⟩
  simp only [zero_mul, Complex.exp_zero]
  exact isAlgebraic_one

/-- **O3 Control 2 (`y`-independence is necessary for `ga_gm4_trdeg_two_three_four`):**
With `x = powGrid3 π` `ℚ`-linearly independent and `y = 0`, all 15 numbers are algebraic over `ℚ(π)`. -/
theorem o3_y_independence_necessary_34 :
    ∃ (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) (α : ℂ), LinearIndependent ℚ x ∧ Transcendental ℚ α ∧
      (∀ i : Fin 3, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 3) (j : Fin 4), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j)) := by
  refine ⟨powGrid3 Real.pi, fun _ => 0, (Real.pi : ℂ),
    linearIndependent_powGrid3 PiTower.transcendental_pi,
    transcendental_complex_of_real PiTower.transcendental_pi,
    isAlgebraic_powGrid3 Real.pi, fun _ _ => ?_⟩
  simp only [mul_zero, Complex.exp_zero]
  exact isAlgebraic_one

/-- **O3 Control 3 (Rank-1 `3 × 4` Grid Insufficient):**
`x = ![1, 2, 3]` and `y = ![1, 2, 3, 4]` are injective and nowhere zero, yet all 15 numbers
`x i` and `exp(x i * y j)` lie in `ℚ(e)` (hence algebraic over `ℚ(e)`). -/
theorem o3_rank_one_grid_34_insufficient :
    ∃ (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) (α : ℂ), Function.Injective x ∧ Function.Injective y ∧
      (∀ i, x i ≠ 0) ∧ (∀ j, y j ≠ 0) ∧ Transcendental ℚ α ∧
      (∀ i : Fin 3, IsAlgebraic ℚ⟮α⟯ (x i)) ∧
      ∀ (i : Fin 3) (j : Fin 4), IsAlgebraic ℚ⟮α⟯ (Complex.exp (x i * y j)) := by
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

/-- **O3 Control 4 (Rational `α = 2` Collapse of the Prime-Logarithm 3-Row Grid):**
When `α = 2 ∈ ℚ`, `IntermediateField.adjoin ℚ {α, 2^α, 3^α, 5^α, 7^α, 2^(α^2), 3^(α^2), 5^(α^2), 7^(α^2)}`
collapses to `⊥` with `trdeg = 0`. -/
theorem o3_rational_alpha_eq_two_prime_log_grid_collapse :
    let α : ℝ := 2
    IntermediateField.adjoin ℚ
      {α, (2 : ℝ) ^ α, (3 : ℝ) ^ α, (5 : ℝ) ^ α, (7 : ℝ) ^ α,
       (2 : ℝ) ^ (α ^ 2), (3 : ℝ) ^ (α ^ 2), (5 : ℝ) ^ (α ^ 2), (7 : ℝ) ^ (α ^ 2)} = ⊥ ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {α, (2 : ℝ) ^ α, (3 : ℝ) ^ α, (5 : ℝ) ^ α, (7 : ℝ) ^ α,
       (2 : ℝ) ^ (α ^ 2), (3 : ℝ) ^ (α ^ 2), (5 : ℝ) ^ (α ^ 2), (7 : ℝ) ^ (α ^ 2)}) = 0 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {α, (2 : ℝ) ^ α, (3 : ℝ) ^ α, (5 : ℝ) ^ α, (7 : ℝ) ^ α,
       (2 : ℝ) ^ (α ^ 2), (3 : ℝ) ^ (α ^ 2), (5 : ℝ) ^ (α ^ 2), (7 : ℝ) ^ (α ^ 2)})) := by
  dsimp only
  let S : Set ℝ :=
    {(2 : ℝ), (2 : ℝ) ^ (2 : ℝ), (3 : ℝ) ^ (2 : ℝ), (5 : ℝ) ^ (2 : ℝ), (7 : ℝ) ^ (2 : ℝ),
     (2 : ℝ) ^ ((2 : ℝ) ^ 2), (3 : ℝ) ^ ((2 : ℝ) ^ 2), (5 : ℝ) ^ ((2 : ℝ) ^ 2),
     (7 : ℝ) ^ ((2 : ℝ) ^ 2)}
  have hS : ∀ x ∈ S, ∃ q : ℚ, x = (q : ℝ) := by
    intro x hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨49, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨81, by norm_num⟩
    · exact ⟨625, by norm_num⟩
    · exact ⟨2401, by norm_num⟩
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

end PiTower.Round8GaGm4ThreeFourAndEuler
