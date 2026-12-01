import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.TijdemanZeroEstimate
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8BivarSiegelGmGeneral
import PiTower.Verified.Round8ScaleSteppingTrdegThree
import PiTower.Verified.Round8CijsouwSharpEMeasure
import PiTower.Verified.Round8EffectivePiAndLogTwoMeasures
import PiTower.Verified.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
import PiTower.Verified.Round8PureGmTrdegTwo
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.PiTranscendental

/-!
# Wave 12 Track A1 (`w12_a1`): Coupled Bivariate `G_a × G_m^{12}` (`11 × 12`) & `G_a^2 × G_m^{10}` (`11 × 10`) `trdeg ≥ 3` Engines

Formalizes the two optimal Chow-free coupled bivariate `ℤ[X][Y]` algebraic-independence engines from
the Wave 11 (`w11_b3`) exponent optimization:

1. **Section 0 — Shared Bivariate Siegel, Derivative, Analytic, and Asymptotic Infrastructure:**
   - `BivarRep.natCast_mul` and `bivarRep_dval` (lifting `CoupledPiTowerTrdegTwo.dval` multiplication
     tables to bivariate `ℤ[X][Y]` coordinates),
   - `ebn_poly_pow` (exponential-of-polynomial asymptotic envelope `EBN σ` for `(c₁ m^k₁)^(c₂ m^k₂)`),
   - `bivar_siegel_step_gen` (general `[Fintype ι] [Fintype κ]` bivariate Siegel lemma over `ℤ[α, β]`),
   - Parametric `(d₁, q)` analytic zero-estimate (`exists_deriv_bivar_grid_ne_zero`) and
     multiplicity Schwarz–Cauchy estimate (`deriv_bivar_grid_bound`),
   - `bivar_ebn_to_poly_seq` and `hasPolyTranscendenceMeasureGenExp_of_exp`.
2. **Section 1 — Model 1 (`G_a × G_m^{12}`, `11 × 12`, no derivatives, `σ = 9, E = 55`):**
   - `bivar_ga_gm_11_12_exists_small_poly_seq` (`s = 5, l₀ = 7, l₁ = 4, d_X = 9, σ = 9, E = 55`),
   - `three_le_trdeg_ga_gm_11_12_of_measure_deg3` (`6 * 9 = 54 < 55`, covering `e`, `π`, `log 2`, and `2^√2`).
3. **Section 2 — Model 2 (`G_a^2 × G_m^{10}`, `11 × 10`, with derivatives, `σ = 15, E = 91`):**
   - `bivar_ga2_gm_11_10_exists_small_poly_seq` (`s = 7, t = 14, l₀ = 11, l₁ = 8, d_X = 15, σ = 15, E = 91`),
   - `three_le_trdeg_ga2_gm_11_10_of_measure_deg3` (`6 * 15 = 90 < 91`).
4. **Section 3 — Record-Tight Unconditional `3 ≤ Algebra.trdeg ℚ K` Corollaries (19–21 Exponentials):**
   - `three_le_trdeg_exp_e_powers_nineteen` (`19` exponentials + `e`),
   - `three_le_trdeg_zero_e_euler_collapse_nineteen` (`19` exponentials + `π`, zero `e`, Euler collapse at `k = 1`),
   - `three_le_trdeg_zero_e_pi_pow_pi_powers_twenty_one` (`21` exponentials + `π`, zero `e`),
   - `tet4_int_three_le_trdeg_zero_e_N_pow_pi_twenty_one` (`^4 π = N`, `21` exponentials + `π`),
   - `three_le_trdeg_zero_e_zero_log2_two_pow_two_sqrt2_twenty_one` (`21` exponentials + `2^√2`, zero `e`, zero `log 2`),
   - `three_le_trdeg_zero_e_exp_pi_powers_twenty` (`20` exponentials + `π`, zero `e`),
   - `three_le_trdeg_zero_e_exp_pi_powers_twenty_one` (`21` exponentials + `π`, zero `e`),
   - `three_le_trdeg_e_pi_exp_pi_powers_nineteen` (`19` powers of `π` + `{π, e}`).
5. **Section 4 — O3 Controls:**
   - `o3_ga_gm_11_12_collapses_at_theta_two`,
   - `o3_ga2_gm_11_10_x_zero_collapses`,
   - `o3_model1_model2_exponent_margins`.
-/

namespace PiTower.Staging.W12A1BivarCoupledTrdegThree

open scoped Cardinal Polynomial BigOperators Real
open Polynomial Complex Finset
open PiTower.Round8BivariateGelfondResultant
open PiTower.Round8BivarSiegelGmGeneral
open PiTower.Round8ScaleSteppingTrdegThree
open PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
open PiTower.CoupledPiTowerTrdegTwo

noncomputable section

/-! ## Section 0: Shared Bivariate Infrastructure -/

section SharedInfrastructure

/-- Scalar multiplication of a bivariate `BivarRep` witness by a natural number `n`. -/
theorem bivarRep_natCast_mul {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)}
    {T d h : ℕ} {u : ℂ} (hu : BivarRep α β ω b T d h u) (n : ℕ) :
    BivarRep α β ω b T d (n * h) ((n : ℂ) * u) := by
  rcases hu with ⟨Q, hQdx, hQdy, hQn, hQeq⟩
  let c : Polynomial (Polynomial ℤ) := ((n : ℤ) : Polynomial (Polynomial ℤ))
  refine ⟨Matrix.of fun i j => c * Q i j, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun j => ?_⟩
  · rw [Matrix.of_apply]
    refine (degX_mul_le _ _).trans ?_
    rw [show c = ((n : ℤ) : Polynomial (Polynomial ℤ)) from rfl, degX_intCast, zero_add]
    exact hQdx i j
  · rw [Matrix.of_apply]
    refine (degY_mul_le _ _).trans ?_
    rw [show c = ((n : ℤ) : Polynomial (Polynomial ℤ)) from rfl, degY_intCast, zero_add]
    exact hQdy i j
  · rw [Matrix.of_apply]
    refine (bivarLen_mul_le _ _).trans ?_
    rw [show c = ((n : ℤ) : Polynomial (Polynomial ℤ)) from rfl, bivarLen_intCast]
    simpa [Int.natAbs_natCast] using Nat.mul_le_mul_left n (hQn i j)
  · calc bivarEval α β b ^ T * ((n : ℂ) * u) * ω j
        = (n : ℂ) * (bivarEval α β b ^ T * u * ω j) := by ring
      _ = (n : ℂ) * ∑ i, bivarEval α β (Q i j) * ω i := by rw [hQeq j]
      _ = ∑ i, bivarEval α β (c * Q i j) * ω i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [bivarEval_mul]
          have hc : bivarEval α β c = (n : ℂ) := by
            dsimp only [c]
            rw [bivarEval_intCast, Int.cast_natCast]
          rw [hc]
          ring

/-- Helper: bivariate multiplication table for derivative words `dval z ω t l`. -/
theorem bivarRep_dval {α β : ℂ} {D : ℕ} {γ : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)}
    {δ hz hω hb K : ℕ} {z ω : ℂ}
    (hrz : BivarRep α β γ b 1 δ hz z) (hrω : BivarRep α β γ b 1 δ hω ω)
    (hbdx : degX b ≤ δ) (hbdy : degY b ≤ δ) (hbh : bivarLen b ≤ hb) (hb1 : 1 ≤ hb)
    (hD : 1 ≤ D) (hz1 : 1 ≤ hz) :
    ∀ t l : ℕ, l ≤ K →
      BivarRep α β γ b (l + t) (δ * (l + t)) ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ l)
        (dval z ω t l) := by
  intro t
  induction t with
  | zero =>
    intro l _
    rw [dval_zero]
    have h1 := hrz.pow l
    rw [mul_one] at h1
    refine h1.mono (le_of_eq (by rw [Nat.add_zero]; ring)) (le_of_eq ?_)
    rw [pow_zero, one_mul, mul_pow]
  | succ t ih =>
    intro l hl
    rw [dval_succ]
    have hDz : 1 ≤ D * hz := Nat.mul_pos hD hz1
    have h2raw := hrω.mul (ih l hl)
    have e2 : 1 + (l + t) = l + (t + 1) := by ring
    rw [e2] at h2raw
    have h2 : BivarRep α β γ b (l + (t + 1)) (δ * (l + (t + 1)))
        (D * (hω * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ l))) (ω * dval z ω t l) :=
      h2raw.mono (le_of_eq (by ring)) le_rfl
    have hl1 : l - 1 ≤ K := (Nat.sub_le l 1).trans hl
    obtain ⟨pd, hpd⟩ := Nat.exists_eq_add_of_le (show l - 1 + t ≤ l + (t + 1) by omega)
    have hpd2 : pd ≤ 2 := by omega
    have h1 := bivarRep_natCast_mul ((ih (l - 1) hl1).pad pd) l
    rw [← hpd] at h1
    have hdeg1 : pd * max (degX b) (degY b) + δ * (l - 1 + t) ≤ δ * (l + (t + 1)) := by
      calc pd * max (degX b) (degY b) + δ * (l - 1 + t)
          ≤ pd * δ + δ * (l - 1 + t) := Nat.add_le_add_right (Nat.mul_le_mul_left pd (max_le hbdx hbdy)) _
        _ = δ * (l - 1 + t + pd) := by ring
        _ = δ * (l + (t + 1)) := by rw [← hpd]
    have h1' : BivarRep α β γ b (l + (t + 1)) (δ * (l + (t + 1)))
        (l * (bivarLen b ^ pd * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ (l - 1))))
        ((l : ℂ) * dval z ω t (l - 1)) := by
      rcases h1 with ⟨Q, hQdx, hQdy, hQn, hQeq⟩
      exact ⟨Q, fun i j => (hQdx i j).trans hdeg1, fun i j => (hQdy i j).trans hdeg1, hQn, hQeq⟩
    have hsum := h1'.add h2
    have hadd_n : l * (bivarLen b ^ pd * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ (l - 1))) +
        D * (hω * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ l)) ≤
        (D * hω + K * hb ^ 2) ^ (t + 1) * (D * hz) ^ l := by
      have hbpow : bivarLen b ^ pd ≤ hb ^ 2 :=
        (Nat.pow_le_pow_left hbh pd).trans (Nat.pow_le_pow_right hb1 hpd2)
      have hdzpow : (D * hz) ^ (l - 1) ≤ (D * hz) ^ l :=
        Nat.pow_le_pow_right hDz (Nat.sub_le l 1)
      have hterm1 : l * (bivarLen b ^ pd * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ (l - 1))) ≤
          K * hb ^ 2 * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ l) := by
        calc l * (bivarLen b ^ pd * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ (l - 1)))
            ≤ K * (hb ^ 2 * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ l)) :=
              Nat.mul_le_mul hl (Nat.mul_le_mul hbpow (Nat.mul_le_mul_left _ hdzpow))
          _ = K * hb ^ 2 * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ l) := by ring
      calc l * (bivarLen b ^ pd * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ (l - 1))) +
            D * (hω * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ l))
          ≤ K * hb ^ 2 * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ l) +
              D * (hω * ((D * hω + K * hb ^ 2) ^ t * (D * hz) ^ l)) :=
            Nat.add_le_add_right hterm1 _
        _ = (D * hω + K * hb ^ 2) ^ (t + 1) * (D * hz) ^ l := by
            rw [pow_succ']
            ring
    exact hsum.mono le_rfl hadd_n

/-- `EBN σ` envelope for a polynomial-base polynomial-exponent expression `f(m) ^ e(m)` when
`f m ≤ c₁ * m ^ k₁`, `e m ≤ c₂ * m ^ k₂`, and `k₂ + 1 ≤ σ`. -/
theorem ebn_poly_pow {σ : ℕ} (_hk : 1 ≤ σ) {f e : ℕ → ℕ} (c₁ k₁ c₂ k₂ : ℕ)
    (hk2 : k₂ + 1 ≤ σ) (hf : ∀ m, 1 ≤ m → f m ≤ c₁ * m ^ k₁)
    (he : ∀ m, 1 ≤ m → e m ≤ c₂ * m ^ k₂) :
    EBN σ (fun m => f m ^ e m) := by
  let U : ℕ := (c₁ + 1) * 2 ^ k₁
  refine ⟨U ^ c₂, fun m hm => ?_⟩
  have hU1 : 1 ≤ U := Nat.mul_pos (Nat.succ_pos c₁) (Nat.one_le_pow _ _ (by norm_num))
  have hm2 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hbase : f m ≤ U ^ m := by
    have hc1m : c₁ ≤ (c₁ + 1) ^ m := (Nat.le_succ c₁).trans (Nat.le_self_pow (by omega) (c₁ + 1))
    have hmk1 : m ^ k₁ ≤ (2 ^ k₁) ^ m := by
      rw [← pow_mul, mul_comm k₁ m, pow_mul]
      exact Nat.pow_le_pow_left hm2 k₁
    calc f m ≤ c₁ * m ^ k₁ := hf m hm
      _ ≤ (c₁ + 1) ^ m * (2 ^ k₁) ^ m := Nat.mul_le_mul hc1m hmk1
      _ = U ^ m := (mul_pow (c₁ + 1) (2 ^ k₁) m).symm
  have hexp : m * e m ≤ c₂ * m ^ σ := by
    calc m * e m ≤ m * (c₂ * m ^ k₂) := Nat.mul_le_mul_left m (he m hm)
      _ = c₂ * (m ^ k₂ * m) := by ring
      _ = c₂ * m ^ (k₂ + 1) := by rw [pow_succ]
      _ ≤ c₂ * m ^ σ := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hm hk2)
  calc f m ^ e m ≤ (U ^ m) ^ e m := Nat.pow_le_pow_left hbase (e m)
    _ = U ^ (m * e m) := by rw [← pow_mul]
    _ ≤ U ^ (c₂ * m ^ σ) := Nat.pow_le_pow_right hU1 hexp
    _ = (U ^ c₂) ^ (m ^ σ) := by rw [pow_mul]

/-- General finite-index bivariate Siegel lemma over `ℤ[α, β]`. -/
theorem bivar_siegel_step_gen {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)}
    (w : ι → κ → ℂ) {T d B : ℕ}
    (hw : ∀ r c, BivarRep α β ω b T d B (w r c))
    (hι : 1 ≤ Fintype.card ι) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (Fintype.card ι * D ^ 2 * (2 * d + 1) ^ 2) ≤ Fintype.card κ * (d + 1) ^ 2) :
    ∃ p : κ → Polynomial (Polynomial ℤ),
      (∃ c, p c ≠ 0) ∧
      (∀ c, degX (p c) ≤ d) ∧ (∀ c, degY (p c) ≤ d) ∧
      (∀ c, bivarLen (p c) ≤ (d + 1) ^ 2 * (Fintype.card κ * (d + 1) ^ 2 * B)) ∧
      ∀ (r : ι) (j : Fin D),
        (bivarEval α β b) ^ T * (∑ c, bivarEval α β (p c) * w r c) * ω j = 0 := by
  classical
  choose Q hQdx hQdy hQn hQ using hw
  let A : (ι × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) →
      (κ × Fin (d + 1) × Fin (d + 1)) → ℤ := fun row col =>
    if (col.2.1 : ℕ) ≤ (row.2.2.2.1 : ℕ) ∧ (col.2.2 : ℕ) ≤ (row.2.2.2.2 : ℕ) then
      ((Q row.1 col.1 row.2.1 row.2.2.1).coeff ((row.2.2.2.2 : ℕ) - (col.2.2 : ℕ))).coeff
        ((row.2.2.2.1 : ℕ) - (col.2.1 : ℕ))
    else 0
  have hcardι :
      Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) =
        Fintype.card ι * D ^ 2 * (2 * d + 1) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have hcardκ :
      Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) = Fintype.card κ * (d + 1) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have hA : ∀ row col, |A row col| ≤ (B : ℤ) := by
    intro row col
    simp only [A]
    split_ifs with hle
    · have h1 := natAbs_coeff_coeff_le_bivarLen (Q row.1 col.1 row.2.1 row.2.2.1)
        ((row.2.2.2.1 : ℕ) - (col.2.1 : ℕ)) ((row.2.2.2.2 : ℕ) - (col.2.2 : ℕ))
      have h2 := hQn row.1 col.1 row.2.1 row.2.2.1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    · simp
  have hK1 : 1 ≤ Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) * B := by
    rw [hcardκ]
    have hκ0 : 0 < Fintype.card κ := by
      by_contra h0
      have hk0 : Fintype.card κ = 0 := by omega
      rw [hk0, zero_mul] at hcount
      have hpos : 0 < Fintype.card ι * D ^ 2 * (2 * d + 1) ^ 2 := by positivity
      omega
    exact Nat.mul_pos (Nat.mul_pos hκ0 (by positivity)) hB
  have hM0 : Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]
    have : 0 < Fintype.card ι * D ^ 2 * (2 * d + 1) ^ 2 := by positivity
    omega
  have hMN2 :
      2 * Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) ≤
        Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) := by
    rw [hcardι, hcardκ]
    exact hcount
  have hcard :
      (Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) * B *
          (Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) * B) + 1) ^
        Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) <
      (Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) * B + 1) ^
        Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) := by
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega) ?_
    calc (Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) * B) ^
          Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1))
        < (Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) * B + 1) ^
          Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0
      _ ≤ (Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) * B + 1) ^
          (Fintype.card (κ × Fin (d + 1) × Fin (d + 1)) -
            Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1))) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : κ → Polynomial (Polynomial ℤ) := fun col =>
    ∑ uv : Fin (d + 1) × Fin (d + 1), bivarMonomial (c (col, uv)) (uv.1 : ℕ) (uv.2 : ℕ)
  have hpcoeff : ∀ col (uv : Fin (d + 1) × Fin (d + 1)),
      ((p col).coeff (uv.2 : ℕ)).coeff (uv.1 : ℕ) = c (col, uv) := fun col uv =>
    coeff_coeff_sum_bivarMonomial (fun x => c (col, x)) uv.1 uv.2
  refine ⟨p, ⟨c0.1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := hpcoeff c0.1 c0.2
    rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at h1
    exact hc0 h1.symm
  · intro col
    refine degX_sum_le_of_forall_le _ _ _ fun uv _ => ?_
    exact (degX_bivarMonomial_le _ _ _).trans (Nat.lt_succ_iff.mp uv.1.isLt)
  · intro col
    refine degY_sum_le_of_forall_le _ _ _ fun uv _ => ?_
    exact (degY_bivarMonomial_le _ _ _).trans (Nat.lt_succ_iff.mp uv.2.isLt)
  · intro col
    refine (bivarLen_sum_le _ _).trans ?_
    calc ∑ uv : Fin (d + 1) × Fin (d + 1), bivarLen (bivarMonomial (c (col, uv)) (uv.1 : ℕ) (uv.2 : ℕ))
        ≤ ∑ _uv : Fin (d + 1) × Fin (d + 1), Fintype.card κ * (d + 1) ^ 2 * B := by
          refine Finset.sum_le_sum fun uv _ => ?_
          rw [bivarLen_bivarMonomial]
          have h1 := hcH (col, uv)
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
      _ = (d + 1) ^ 2 * (Fintype.card κ * (d + 1) ^ 2 * B) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          ring
  · intro row j
    have hpoly : ∀ i : Fin D, ∑ col : κ, p col * Q row col i j = 0 := by
      intro i
      ext nY nX
      rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
        Polynomial.coeff_zero, Polynomial.coeff_zero]
      have hterm : ∀ col : κ,
          ((p col * Q row col i j).coeff nY).coeff nX =
            ∑ uv : Fin (d + 1) × Fin (d + 1), c (col, uv) *
              (if (uv.1 : ℕ) ≤ nX ∧ (uv.2 : ℕ) ≤ nY then
                ((Q row col i j).coeff (nY - (uv.2 : ℕ))).coeff (nX - (uv.1 : ℕ))
              else 0) := by
        intro col
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff,
          coeff_coeff_bivarMonomial_mul]
      simp only [hterm]
      by_cases hnX : nX < 2 * d + 1
      · by_cases hnY : nY < 2 * d + 1
        · have h1 := hcz (row, i, j, ⟨nX, hnX⟩, ⟨nY, hnY⟩)
          rw [Fintype.sum_prod_type] at h1
          refine Eq.trans
            (Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun uv _ => ?_) h1
          exact mul_comm _ _
        · refine Finset.sum_eq_zero fun col _ => Finset.sum_eq_zero fun uv _ => ?_
          have hv : (uv.2 : ℕ) ≤ d := Nat.lt_succ_iff.mp uv.2.isLt
          have hdegY : degY (Q row col i j) < nY - (uv.2 : ℕ) :=
            lt_of_le_of_lt (hQdy row col i j) (by omega)
          have hleY : (uv.2 : ℕ) ≤ nY := by omega
          by_cases hleX : (uv.1 : ℕ) ≤ nX
          · simp only [hleX, hleY, and_self, ↓reduceIte,
              Polynomial.coeff_eq_zero_of_natDegree_lt hdegY, Polynomial.coeff_zero, mul_zero]
          · simp [hleX]
      · refine Finset.sum_eq_zero fun col _ => Finset.sum_eq_zero fun uv _ => ?_
        have hu : (uv.1 : ℕ) ≤ d := Nat.lt_succ_iff.mp uv.1.isLt
        have hdegX : ((Q row col i j).coeff (nY - (uv.2 : ℕ))).natDegree < nX - (uv.1 : ℕ) :=
          lt_of_le_of_lt ((natDegree_coeff_le_degX _ _).trans (hQdx row col i j)) (by omega)
        have hleX : (uv.1 : ℕ) ≤ nX := by omega
        by_cases hleY : (uv.2 : ℕ) ≤ nY
        · simp only [hleX, hleY, and_self, ↓reduceIte,
            Polynomial.coeff_eq_zero_of_natDegree_lt hdegX, mul_zero]
        · simp [hleY]
    calc (bivarEval α β b) ^ T * (∑ col, bivarEval α β (p col) * w row col) * ω j
        = ∑ col : κ, bivarEval α β (p col) * ((bivarEval α β b) ^ T * w row col * ω j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun col _ => by ring
      _ = ∑ col : κ, bivarEval α β (p col) * ∑ i, bivarEval α β (Q row col i j) * ω i :=
          Finset.sum_congr rfl fun col _ => by rw [hQ row col j]
      _ = ∑ i, bivarEval α β (∑ col : κ, p col * Q row col i j) * ω i := by
          simp_rw [bivarEval_sum, bivarEval_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun col _ => by ring
      _ = 0 := by simp [hpoly]

/-- Shared linear-combination map `a ↦ ∑ i, a i * v i`. -/
def vecDot {n : ℕ} (v : Fin n → ℂ) (a : Fin n → ℕ) : ℂ :=
  ∑ i, (a i : ℂ) * v i

private theorem bivarRep_vecDot {n : ℕ} {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ}
    {b : Polynomial (Polynomial ℤ)} {δ h B : ℕ} {v : Fin n → ℂ} {a : Fin n → ℕ}
    (hv : ∀ i, BivarRep α β ω b 1 δ h (v i)) (ha : ∀ i, a i ≤ B) :
    BivarRep α β ω b 1 δ (n * B * h) (vecDot v a) := by
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      BivarRep α β ω b 1 δ (B * h) ((a i : ℂ) * v i) := fun i _ =>
    (bivarRep_natCast_mul (hv i) (a i)).mono le_rfl (Nat.mul_le_mul_right h (ha i))
  have hsum := bivarRep_sum (Finset.univ : Finset (Fin n)) (fun i => (a i : ℂ) * v i) hterms
  have hcard : (Finset.univ : Finset (Fin n)).card * (B * h) = n * B * h := by
    rw [Finset.card_univ, Fintype.card_fin, mul_assoc]
  rw [hcard] at hsum
  dsimp only [vecDot]
  exact hsum

private theorem bivarRep_exp_prod {d₁ q : ℕ} {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ}
    {b : Polynomial (Polynomial ℤ)} {δ h S L1 : ℕ} {E : Fin d₁ → Fin q → ℂ}
    (hgE : ∀ i j, BivarRep α β ω b 1 δ h (E i j))
    (hbdx : degX b ≤ δ) (hbdy : degY b ≤ δ) (hbh : bivarLen b ≤ h) (hD : 1 ≤ D)
    {s : Fin d₁ → ℕ} {μ : Fin q → ℕ} (hs : ∀ i, s i ≤ S) (hμ : ∀ j, μ j ≤ L1) :
    BivarRep α β ω b (d₁ * q * S * L1) (δ * (d₁ * q * S * L1))
      (D ^ (d₁ * q) * (D * h) ^ (d₁ * q * S * L1))
      (∏ t : Fin d₁ × Fin q, E t.1 t.2 ^ (s t.1 * μ t.2)) := by
  have hE : ∀ t ∈ (Finset.univ : Finset (Fin d₁ × Fin q)),
      BivarRep α β ω b (s t.1 * μ t.2) (s t.1 * μ t.2 * δ) ((D * h) ^ (s t.1 * μ t.2))
        (E t.1 t.2 ^ (s t.1 * μ t.2)) := by
    intro t _
    have h1 := (hgE t.1 t.2).pow (s t.1 * μ t.2)
    rw [mul_one] at h1
    exact h1
  have hprod := bivarRep_prod (Finset.univ : Finset (Fin d₁ × Fin q))
    (fun t => E t.1 t.2 ^ (s t.1 * μ t.2)) (fun t => s t.1 * μ t.2) hE
  have hcard : (Finset.univ : Finset (Fin d₁ × Fin q)).card = d₁ * q := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcard] at hprod
  have he_le : ∑ t : Fin d₁ × Fin q, s t.1 * μ t.2 ≤ d₁ * q * S * L1 := by
    calc ∑ t : Fin d₁ × Fin q, s t.1 * μ t.2
        ≤ ∑ _t : Fin d₁ × Fin q, S * L1 :=
          Finset.sum_le_sum fun t _ => Nat.mul_le_mul (hs t.1) (hμ t.2)
      _ = d₁ * q * S * L1 := by
          rw [Finset.sum_const, hcard, smul_eq_mul]
          ring
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he_le
  have hp := hprod.pad k
  rw [← hk] at hp
  refine hp.mono ?_ ?_
  · calc k * max (degX b) (degY b) + (∑ t : Fin d₁ × Fin q, s t.1 * μ t.2) * δ
        ≤ k * δ + (∑ t : Fin d₁ × Fin q, s t.1 * μ t.2) * δ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left k (max_le hbdx hbdy)) _
      _ = δ * ((∑ t : Fin d₁ × Fin q, s t.1 * μ t.2) + k) := by ring
      _ = δ * (d₁ * q * S * L1) := by rw [← hk]
  · have h1 : bivarLen b ^ k ≤ (D * h) ^ k :=
      Nat.pow_le_pow_left (hbh.trans (Nat.le_mul_of_pos_left h hD)) k
    calc bivarLen b ^ k * (D ^ (d₁ * q) * (D * h) ^ ∑ t : Fin d₁ × Fin q, s t.1 * μ t.2)
        ≤ (D * h) ^ k * (D ^ (d₁ * q) * (D * h) ^ ∑ t : Fin d₁ × Fin q, s t.1 * μ t.2) :=
          Nat.mul_le_mul_right _ h1
      _ = D ^ (d₁ * q) * (D * h) ^ ((∑ t : Fin d₁ × Fin q, s t.1 * μ t.2) + k) := by
          rw [mul_left_comm, ← pow_add, add_comm k]
      _ = D ^ (d₁ * q) * (D * h) ^ (d₁ * q * S * L1) := by rw [← hk]

theorem vecDot_injective {n : ℕ} {v : Fin n → ℂ} (hv : LinearIndependent ℚ v) :
    Function.Injective (vecDot v) := by
  intro a a' hEq
  rw [Fintype.linearIndependent_iff] at hv
  have hg := hv (fun i => (a i : ℚ) - (a' i : ℚ)) (by
    simp only [vecDot] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.mp (hg i)

theorem norm_vecDot_le {n : ℕ} (v : Fin n → ℂ) (a : Fin n → ℕ) {B : ℕ} (ha : ∀ i, a i ≤ B)
    {V : ℝ} (hV : ∑ i, ‖v i‖ ≤ V) : ‖vecDot v a‖ ≤ B * V := by
  unfold vecDot
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(a i : ℂ) * v i‖ ≤ ∑ i, (B : ℝ) * ‖v i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha i) (norm_nonneg _)
    _ = B * ∑ i, ‖v i‖ := by rw [Finset.mul_sum]
    _ ≤ B * V := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)

theorem exp_vecDot_mul_vecDot {d₁ q : ℕ} (x : Fin d₁ → ℂ) (y : Fin q → ℂ)
    (s : Fin d₁ → ℕ) (μ : Fin q → ℕ) :
    Complex.exp (vecDot y μ * vecDot x s) =
      ∏ t : Fin d₁ × Fin q, Complex.exp (x t.1 * y t.2) ^ (s t.1 * μ t.2) := by
  have hsum : vecDot y μ * vecDot x s =
      ∑ t : Fin d₁ × Fin q, ((s t.1 * μ t.2 : ℕ) : ℂ) * (x t.1 * y t.2) := by
    unfold vecDot
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hsum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun t _ => Complex.exp_nat_mul _ _

/-- Polynomial coefficient in `z` for `μ : Fin q → Fin (L1 + 1)` in the bivariate `G_a × G_m^q`
auxiliary function. -/
noncomputable def auxCoeffBiv {q L0 L1 : ℕ} (α β : ℂ)
    (p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ))
    (μ : Fin q → Fin (L1 + 1)) : ℂ[X] :=
  ∑ l : Fin (L0 + 1), Polynomial.C (bivarEval α β (p (l, μ))) * Polynomial.X ^ (l : ℕ)

theorem natDegree_auxCoeffBiv_le {q L0 L1 : ℕ} (α β : ℂ)
    (p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ))
    (μ : Fin q → Fin (L1 + 1)) :
    (auxCoeffBiv α β p μ).natDegree ≤ L0 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp l.isLt)

/-- Shared parametric `G_a × G_m^q` bivariate auxiliary function
`F(z) = ∑_{l ≤ L₀, μ ∈ [0, L₁]^q} p_{l, μ}(α, β) * z^l * exp((μ · y) z)`. -/
noncomputable def auxFunBiv {q L0 L1 : ℕ} (α β : ℂ) (y : Fin q → ℂ)
    (p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)) (z : ℂ) : ℂ :=
  ∑ μ : Fin q → Fin (L1 + 1),
    (auxCoeffBiv α β p μ).eval z * Complex.exp (vecDot y (fun j => (μ j : ℕ)) * z)

theorem differentiable_auxFunBiv {q L0 L1 : ℕ} (α β : ℂ) (y : Fin q → ℂ)
    (p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)) :
    Differentiable ℂ (auxFunBiv α β y p) := by
  unfold auxFunBiv
  refine Differentiable.fun_sum fun μ _ => ?_
  exact (auxCoeffBiv α β p μ).differentiable.mul
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))

theorem eval_shiftOp_pow_auxCoeffBiv {q L0 L1 : ℕ} (α β : ℂ)
    (p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ))
    (μ : Fin q → Fin (L1 + 1)) (ω z : ℂ) (t : ℕ) :
    (((shiftOp ω) ^ t) (auxCoeffBiv α β p μ)).eval z =
      ∑ l : Fin (L0 + 1), bivarEval α β (p (l, μ)) * dval z ω t l := by
  unfold auxCoeffBiv dval
  rw [map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.eval_smul, smul_eq_mul]

theorem iteratedDeriv_auxFunBiv {q L0 L1 : ℕ} (α β : ℂ) (y : Fin q → ℂ)
    (p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)) (t : ℕ) (z : ℂ) :
    iteratedDeriv t (auxFunBiv α β y p) z =
      ∑ lam : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)),
        bivarEval α β (p lam) * (dval z (vecDot y (fun j => (lam.2 j : ℕ))) t lam.1 *
          Complex.exp (vecDot y (fun j => (lam.2 j : ℕ)) * z)) := by
  have h := congrFun (iteratedDeriv_expPolySum Finset.univ (auxCoeffBiv α β p)
    (fun μ : Fin q → Fin (L1 + 1) => vecDot y (fun j => (μ j : ℕ))) t) z
  have hF : auxFunBiv α β y p = fun w => ∑ μ : Fin q → Fin (L1 + 1),
      (auxCoeffBiv α β p μ).eval w * Complex.exp (vecDot y (fun j => (μ j : ℕ)) * w) := rfl
  rw [hF, h, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [eval_shiftOp_pow_auxCoeffBiv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem norm_auxFunBiv_le {q L0 L1 : ℕ} {α β : ℂ} {y : Fin q → ℂ}
    {p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)} {Pmax Rm Y : ℝ}
    (hp : ∀ lam, ‖bivarEval α β (p lam)‖ ≤ Pmax) (hRm : 1 ≤ Rm) (hY : ∑ j, ‖y j‖ ≤ Y)
    {z : ℂ} (hz : ‖z‖ ≤ Rm) :
    ‖auxFunBiv α β y p z‖ ≤
      (((L0 + 1) * (L1 + 1) ^ q : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) := by
  have hRm0 : 0 ≤ Rm := by linarith
  have hp0 : 0 ≤ Pmax := (norm_nonneg _).trans (hp ⟨0, fun _ => 0⟩)
  have hcoeff : ∀ μ, ‖(auxCoeffBiv α β p μ).eval z‖ ≤ ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 := by
    intro μ
    unfold auxCoeffBiv
    rw [Polynomial.eval_finsetSum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l : Fin (L0 + 1),
          ‖(Polynomial.C (bivarEval α β (p (l, μ))) * Polynomial.X ^ (l : ℕ)).eval z‖
        ≤ ∑ _l : Fin (L0 + 1), Pmax * Rm ^ L0 := by
          refine Finset.sum_le_sum fun l _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, norm_mul, norm_pow]
          have h1 : ‖z‖ ^ (l : ℕ) ≤ Rm ^ L0 :=
            (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
              (pow_le_pow_right₀ hRm (Nat.lt_succ_iff.mp l.isLt))
          exact mul_le_mul (hp (l, μ)) h1 (by positivity) hp0
      _ = ((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  unfold auxFunBiv
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ : Fin q → Fin (L1 + 1),
        ‖(auxCoeffBiv α β p μ).eval z * Complex.exp (vecDot y (fun j => (μ j : ℕ)) * z)‖
      ≤ ∑ _μ : Fin q → Fin (L1 + 1),
          (((L0 + 1 : ℕ) : ℝ) * Pmax * Rm ^ L0) * Real.exp (L1 * Y * Rm) := by
        refine Finset.sum_le_sum fun μ _ => ?_
        rw [norm_mul]
        have hexp : ‖Complex.exp (vecDot y (fun j => (μ j : ℕ)) * z)‖ ≤ Real.exp (L1 * Y * Rm) := by
          refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
          rw [norm_mul]
          have hω := norm_vecDot_le y (fun j => (μ j : ℕ))
            (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
          exact mul_le_mul hω hz (norm_nonneg _) ((norm_nonneg _).trans hω)
        exact mul_le_mul (hcoeff μ) hexp (norm_nonneg _) (by positivity)
    _ = (((L0 + 1) * (L1 + 1) ^ q : ℕ) : ℝ) * Pmax * Rm ^ L0 * Real.exp (L1 * Y * Rm) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

private theorem auxFunBiv_ne_zero {q L0 L1 : ℕ} {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {y : Fin q → ℂ} (hy : LinearIndependent ℚ y)
    {p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)} (hp : ∃ lam, p lam ≠ 0) :
    ∃ z : ℂ, (∑ μ : Fin q → Fin (L1 + 1),
      (auxCoeffBiv α β p μ).eval z * Complex.exp (vecDot y (fun j => (μ j : ℕ)) * z)) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨⟨l0, μ0⟩, hlam0⟩ := hp
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin q → Fin (L1 + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin q → Fin (L1 + 1))),
      vecDot y (fun j => (a j : ℕ)) = vecDot y (fun j => (b j : ℕ)) → a = b := by
    intro a _ b _ hab
    have h1 := vecDot_injective hy hab
    funext j
    exact Fin.ext (congrFun h1 j)
  have hzero := PiTower.TijdemanZeroEstimate.expPoly_eq_zero_forall_imp
    (Finset.univ : Finset (Fin q → Fin (L1 + 1)))
    (auxCoeffBiv α β p) (fun μ => vecDot y (fun j => (μ j : ℕ))) hinj hall μ0 (Finset.mem_univ _)
  have hc0 : (auxCoeffBiv α β p μ0).coeff (l0 : ℕ) = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  have hcoeff_val : (auxCoeffBiv α β p μ0).coeff (l0 : ℕ) = bivarEval α β (p (l0, μ0)) := by
    unfold auxCoeffBiv
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single l0]
    · simp
    · intro l _ hl
      have hne : (l0 : ℕ) ≠ (l : ℕ) := fun h => hl (Fin.ext h.symm)
      simp [hne]
    · intro hl
      exact absurd (Finset.mem_univ l0) hl
  rw [hcoeff_val] at hc0
  exact PiTower.Round8BivarSiegelGmGeneral.bivarEval_ne_zero_of_algIndep hind hlam0 hc0

/-- **Shared Parametric Tijdeman Multiplicity Zero Estimate** on `[0, S1)^d₁ × [0, T0)`. -/
theorem exists_deriv_bivar_grid_ne_zero {d₁ q L0 L1 : ℕ} {α β : ℂ}
    (hind : AlgebraicIndependent ℚ ![α, β]) {x : Fin d₁ → ℂ} {y : Fin q → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)}
    (hp : ∃ lam, p lam ≠ 0) {S1 T0 : ℕ} {X Y : ℝ}
    (hX : ∑ i, ‖x i‖ ≤ X) (hY : ∑ j, ‖y j‖ ≤ Y)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ q * (L0 + 1) : ℕ) : ℝ) + 9 * (S1 * X) * (L1 * Y) <
      (T0 : ℝ) * (S1 : ℝ) ^ d₁) :
    ∃ (t : Fin T0) (s : Fin d₁ → Fin S1),
      iteratedDeriv (t : ℕ) (auxFunBiv α β y p) (vecDot x (fun i => (s i : ℕ))) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hX0 : 0 ≤ X := (Finset.sum_nonneg fun i _ => norm_nonneg (x i)).trans hX
  have hY0 : 0 ≤ Y := (Finset.sum_nonneg fun j _ => norm_nonneg (y j)).trans hY
  have hinj : Function.Injective (fun s : Fin d₁ → Fin S1 => vecDot x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := vecDot_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin d₁ → Fin S1 => vecDot x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S1 ^ d₁ := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_vecDot_le x _ (fun i => (s i).isLt.le) hX
  have hZzero : ∀ c ∈ Z, ∀ j < T0, iteratedDeriv j (fun z => ∑ μ : Fin q → Fin (L1 + 1),
      (auxCoeffBiv α β p μ).eval z * Complex.exp (vecDot y (fun j => (μ j : ℕ)) * z)) c = 0 := by
    intro c hc j hj
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact hall ⟨j, hj⟩ s
  have hω : ∀ μ : Fin q → Fin (L1 + 1), ‖vecDot y (fun j => (μ j : ℕ))‖ ≤ (L1 : ℝ) * Y :=
    fun μ => norm_vecDot_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
  have hr : (0 : ℝ) ≤ (S1 : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
  have hΩ : (0 : ℝ) ≤ (L1 : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) hY0
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_mult_zero_count_bound
    (auxCoeffBiv α β p) (fun μ : Fin q → Fin (L1 + 1) => vecDot y (fun j => (μ j : ℕ)))
    (fun _ => L0) (fun μ => natDegree_auxCoeffBiv_le α β p μ) (auxFunBiv_ne_zero hind hy hp)
    hr hω Z (fun _ => T0) hZnorm hZzero
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound hr hΩ hbound
  have hsum : (∑ _μ : Fin q → Fin (L1 + 1), (L0 + 1)) = (L1 + 1) ^ q * (L0 + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul]
  have hmult : (∑ _c ∈ Z, T0) = S1 ^ d₁ * T0 := by
    rw [Finset.sum_const, hZcard, smul_eq_mul]
  rw [hsum, hmult] at hrat
  push_cast at hrat htij
  linarith

/-- **Shared Parametric Schwarz–Cauchy Interpolation Bound** with multiplicities `T0` on `[0, S0)^d₁`. -/
theorem deriv_bivar_grid_bound {d₁ q L0 L1 : ℕ} {α β : ℂ} {x : Fin d₁ → ℂ} {y : Fin q → ℂ}
    (hx : LinearIndependent ℚ x)
    {p : Fin (L0 + 1) × (Fin q → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)}
    {S0 S1 T0 : ℕ} (hS : S0 ≤ S1) {X : ℝ} (hX : ∑ i, ‖x i‖ ≤ X)
    (hzero : ∀ (t : Fin T0) (s : Fin d₁ → Fin S0),
      iteratedDeriv (t : ℕ) (auxFunBiv α β y p) (vecDot x (fun i => (s i : ℕ))) = 0)
    {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hcirc : ∀ w : ℂ, ‖w‖ = 5 * (S1 * X + 1) → ‖auxFunBiv α β y p w‖ ≤ Bc)
    (t : ℕ) (s : Fin d₁ → Fin S1) :
    ‖iteratedDeriv t (auxFunBiv α β y p) (vecDot x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ d₁ * T0) ≤
      (t.factorial : ℝ) * Bc := by
  classical
  have hX0 : 0 ≤ X := (Finset.sum_nonneg fun i _ => norm_nonneg (x i)).trans hX
  have hinj : Function.Injective (fun s : Fin d₁ → Fin S0 => vecDot x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := vecDot_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin d₁ → Fin S0 => vecDot x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S0 ^ d₁ := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hSX : (0 : ℝ) ≤ (S1 : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
  have hr0 : (0 : ℝ) < (S1 : ℝ) * X + 1 := by linarith
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X + 1 := by
    intro c hc
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
    have h1 := norm_vecDot_le x (fun i => (u i : ℕ)) (fun i => ((u i).isLt.le).trans hS) hX
    linarith
  have hZzero : ∀ c ∈ Z, ∀ j < T0, iteratedDeriv j (auxFunBiv α β y p) c = 0 := by
    intro c hc j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
    exact hzero ⟨j, hj⟩ u
  have hmult : (∑ _c ∈ Z, T0) = S0 ^ d₁ * T0 := by
    rw [Finset.sum_const, hZcard, smul_eq_mul]
  have hratio : (2 * ((S1 : ℝ) * X + 1)) / (5 * ((S1 : ℝ) * X + 1) - ((S1 : ℝ) * X + 1)) =
      1 / 2 := by
    field_simp
    ring
  have hdisc : ∀ w : ℂ, ‖w‖ ≤ (S1 : ℝ) * X + 1 →
      ‖auxFunBiv α β y p w‖ ≤ Bc * (1 / 2) ^ (S0 ^ d₁ * T0) := by
    intro w hw
    have hsch := PiTower.TijdemanZeroEstimate.schwarz_interpolation_bound_mult
      (differentiable_auxFunBiv α β y p) Z (fun _ => T0) hZzero hr0.le
      (by linarith : (S1 : ℝ) * X + 1 < 5 * ((S1 : ℝ) * X + 1)) hBc hZnorm hw hcirc
    rw [hratio, hmult] at hsch
    exact hsch
  have hz0 : ‖vecDot x (fun i => (s i : ℕ))‖ ≤ (S1 : ℝ) * X :=
    norm_vecDot_le x _ (fun i => (s i).isLt.le) hX
  have hsphere : ∀ w ∈ Metric.sphere (vecDot x (fun i => (s i : ℕ))) (1 : ℝ),
      ‖auxFunBiv α β y p w‖ ≤ Bc * (1 / 2) ^ (S0 ^ d₁ * T0) := by
    intro w hw
    refine hdisc w ?_
    have h1 : ‖w - vecDot x (fun i => (s i : ℕ))‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have h2 : ‖w‖ ≤ ‖w - vecDot x (fun i => (s i : ℕ))‖ + ‖vecDot x (fun i => (s i : ℕ))‖ := by
      have := norm_add_le (w - vecDot x (fun i => (s i : ℕ))) (vecDot x (fun i => (s i : ℕ)))
      simpa using this
    linarith
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t
    (zero_lt_one' ℝ) (differentiable_auxFunBiv α β y p).diffContOnCl hsphere
  rw [one_pow, div_one] at hcauchy
  have h2pos : (0 : ℝ) < 2 ^ (S0 ^ d₁ * T0) := by positivity
  calc ‖iteratedDeriv t (auxFunBiv α β y p) (vecDot x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ d₁ * T0)
      ≤ (t.factorial * (Bc * (1 / 2) ^ (S0 ^ d₁ * T0))) * 2 ^ (S0 ^ d₁ * T0) :=
        mul_le_mul_of_nonneg_right hcauchy h2pos.le
    _ = (t.factorial : ℝ) * Bc * (((1 / 2 : ℝ) * 2) ^ (S0 ^ d₁ * T0)) := by
        rw [mul_pow]
        ring
    _ = (t.factorial : ℝ) * Bc := by norm_num

/-- Converts a single-step `EBN σ` bivariate polynomial estimate with `2 ^ (m ^ E)` decay (`σ < E`)
into the asymptotic sequence `(C₁, C₂, c₃, M_start)` consumed by `Round8ScaleSteppingTrdegThree`
and `Round8EffectiveTwoSqrt2MeasureAndTrdegThree`. -/
theorem bivar_ebn_to_poly_seq {α β : ℂ} {σ E : ℕ} (_hσ1 : 1 ≤ σ) (hσE : σ < E)
    {degB lenB finB : ℕ → ℕ} {M₀ : ℕ}
    (hstep : ∀ m : ℕ, M₀ ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        degX P ≤ degB m ∧ degY P ≤ degB m ∧ bivarLen P ≤ lenB m ∧
        ‖bivarEval α β P‖ * 2 ^ (m ^ E) ≤ (finB m : ℝ))
    (C₁ : ℕ) (hC₁pos : 1 ≤ C₁) (hdegB : ∀ m : ℕ, 1 ≤ m → degB m ≤ C₁ * m ^ σ)
    (hlenB : EBN σ lenB) (hfinB : EBN σ finB) :
    ∃ (C₁' C₂ c₃ : ℝ) (M_start : ℕ),
      0 < C₁' ∧ 0 < C₂ ∧ 0 < c₃ ∧
      ∀ m : ℕ, M_start ≤ m →
        ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
          (degX P : ℝ) ≤ C₁' * (m : ℝ) ^ σ ∧
          (degY P : ℝ) ≤ C₁' * (m : ℝ) ^ σ ∧
          Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
          ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E) := by
  obtain ⟨W₂, hW₂⟩ := hlenB
  obtain ⟨W₃, hW₃⟩ := hfinB
  let V₂ : ℕ := max W₂ 2
  let V₃ : ℕ := max W₃ 2
  have hV₂2 : (2 : ℝ) ≤ (V₂ : ℝ) := by exact_mod_cast le_max_right W₂ 2
  have hV₃2 : (2 : ℝ) ≤ (V₃ : ℝ) := by exact_mod_cast le_max_right W₃ 2
  have hlogV₂ : 0 < Real.log (V₂ : ℝ) := Real.log_pos (by linarith)
  have hlogV₃ : 0 < Real.log (V₃ : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (2 * Real.log (V₃ : ℝ) / Real.log 2)
  let M_start : ℕ := max (max M₀ 1) K₃
  refine ⟨(C₁ : ℝ), Real.log (V₂ : ℝ), Real.log 2 / 2, M_start,
    by exact_mod_cast hC₁pos, hlogV₂, by linarith, fun m hm => ?_⟩
  have hmM₀ : M₀ ≤ m := (le_max_left M₀ 1).trans (le_max_left _ K₃ |>.trans hm)
  have hm1 : 1 ≤ m := (le_max_right M₀ 1).trans (le_max_left _ K₃ |>.trans hm)
  have hmK₃ : K₃ ≤ m := (le_max_right _ K₃).trans hm
  obtain ⟨P, hPne, hPdx, hPdy, hPlen, hPval⟩ := hstep m hmM₀
  refine ⟨P, hPne, ?_, ?_, ?_, ?_⟩
  · have := hPdx.trans (hdegB m hm1)
    exact_mod_cast this
  · have := hPdy.trans (hdegB m hm1)
    exact_mod_cast this
  · have hP1 : (1 : ℝ) ≤ (bivarNorm P : ℝ) := by
      exact_mod_cast one_le_bivarNorm_of_ne_zero hPne
    have hnorm_le : (bivarNorm P : ℝ) ≤ ((V₂ : ℝ) ^ (m ^ σ)) := by
      have hnat : bivarNorm P ≤ V₂ ^ (m ^ σ) :=
        (bivarNorm_le_bivarLen P).trans ((hPlen.trans (hW₂ m hm1)).trans
          (Nat.pow_le_pow_left (le_max_left W₂ 2) _))
      exact_mod_cast hnat
    calc Real.log (bivarNorm P : ℝ)
        ≤ Real.log ((V₂ : ℝ) ^ (m ^ σ)) := Real.log_le_log (by linarith) hnorm_le
      _ = ((m ^ σ : ℕ) : ℝ) * Real.log (V₂ : ℝ) := Real.log_pow _ _
      _ = Real.log (V₂ : ℝ) * (m : ℝ) ^ σ := by push_cast; ring
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m ^ E) := by positivity
    have hfin_le : (finB m : ℝ) ≤ (V₃ : ℝ) ^ (m ^ σ) := by
      have hnat : finB m ≤ V₃ ^ (m ^ σ) :=
        (hW₃ m hm1).trans (Nat.pow_le_pow_left (le_max_left W₃ 2) _)
      exact_mod_cast hnat
    have hdiv : ‖bivarEval α β P‖ ≤ (V₃ : ℝ) ^ (m ^ σ) / (2 : ℝ) ^ (m ^ E) :=
      (le_div_iff₀ h2pos).mpr (hPval.trans hfin_le)
    have hV₃_pos : (0 : ℝ) < (V₃ : ℝ) ^ (m ^ σ) := by positivity
    have hexp_eq : (V₃ : ℝ) ^ (m ^ σ) / (2 : ℝ) ^ (m ^ E) =
        Real.exp (Real.log (V₃ : ℝ) * (m : ℝ) ^ σ - Real.log 2 * (m : ℝ) ^ E) := by
      rw [Real.exp_sub, ← Real.rpow_natCast (V₃ : ℝ) (m ^ σ),
        ← Real.rpow_natCast (2 : ℝ) (m ^ E),
        Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (V₃ : ℝ)),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast
      ring_nf
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hsub : 1 ≤ E - σ := by omega
    have hK₃_m : 2 * Real.log (V₃ : ℝ) / Real.log 2 ≤ (m : ℝ) :=
      hK₃.le.trans (by exact_mod_cast hmK₃)
    have hm_pow_diff : (m : ℝ) ≤ (m : ℝ) ^ (E - σ) := by
      calc (m : ℝ) = (m : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (m : ℝ) ^ (E - σ) := pow_le_pow_right₀ hm_real hsub
    have hlog_dom : Real.log (V₃ : ℝ) * (m : ℝ) ^ σ ≤ (Real.log 2 / 2) * (m : ℝ) ^ E := by
      have hEeq : E = σ + (E - σ) := by omega
      have hV_mul : Real.log (V₃ : ℝ) ≤ (Real.log 2 / 2) * (m : ℝ) := by
        have := (div_le_iff₀ hlog2).mp hK₃_m
        linarith
      calc Real.log (V₃ : ℝ) * (m : ℝ) ^ σ
          ≤ ((Real.log 2 / 2) * (m : ℝ)) * (m : ℝ) ^ σ :=
            mul_le_mul_of_nonneg_right hV_mul (by positivity)
        _ ≤ ((Real.log 2 / 2) * (m : ℝ) ^ (E - σ)) * (m : ℝ) ^ σ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_pow_diff (by positivity)) (by positivity)
        _ = (Real.log 2 / 2) * ((m : ℝ) ^ σ * (m : ℝ) ^ (E - σ)) := by ring
        _ = (Real.log 2 / 2) * (m : ℝ) ^ E := by
            rw [← pow_add, ← hEeq]
    calc ‖bivarEval α β P‖
        ≤ Real.exp (Real.log (V₃ : ℝ) * (m : ℝ) ^ σ - Real.log 2 * (m : ℝ) ^ E) := by
          rwa [← hexp_eq]
      _ ≤ Real.exp (-(Real.log 2 / 2) * (m : ℝ) ^ E) := by
          refine Real.exp_le_exp.mpr ?_
          linarith

/-- Bridge converting `HasPolyTranscendenceMeasureExp α A B` (from `Round8ScaleSteppingTrdegThree`)
to `HasPolyTranscendenceMeasureGenExp α A 1 B` (from `Round8EffectiveTwoSqrt2MeasureAndTrdegThree`). -/
theorem hasPolyTranscendenceMeasureGenExp_of_exp {α : ℂ} {A B : ℕ}
    (hmeas : HasPolyTranscendenceMeasureExp α A B) :
    HasPolyTranscendenceMeasureGenExp α A 1 B := by
  rcases hmeas with ⟨C, hC, h⟩
  refine ⟨C, hC, fun R hR hdeg => ?_⟩
  have h1 := h R hR hdeg
  dsimp only at h1 ⊢
  calc Real.exp (-C * (R.natDegree : ℝ) ^ A * (Real.log ((polyNorm R : ℝ) + 2) + (R.natDegree : ℝ)) ^ 1 *
          (Real.log ((R.natDegree : ℝ) * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ B)
      = Real.exp (-C * (R.natDegree : ℝ) ^ A *
          (Real.log ((R.natDegree : ℝ) * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ B *
          (Real.log ((polyNorm R : ℝ) + 2) + (R.natDegree : ℝ))) := by
        congr 1
        rw [pow_one]
        ring
    _ ≤ ‖Polynomial.aeval α R‖ := h1

end SharedInfrastructure

/-! ## Section 1: Model 1 — Bivariate `G_a × G_m^{12}` (`11 × 12`, `σ = 9, E = 55`) -/

section Model1GaGm12

/-- Combined word `(s · x)^l * ∏_{i, j} E_{i, j}^{s_i μ_j}` for the `11 × 12` `G_a × G_m^{12}` grid. -/
def word1 (x : Fin 11 → ℂ) (E : Fin 11 → Fin 12 → ℂ) (s : Fin 11 → ℕ) (l : ℕ)
    (μ : Fin 12 → ℕ) : ℂ :=
  vecDot x s ^ l * ∏ t : Fin 11 × Fin 12, E t.1 t.2 ^ (s t.1 * μ t.2)

theorem auxFunBiv_vecDot_word1 {α β : ℂ} (x : Fin 11 → ℂ) (y : Fin 12 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 12 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)) (s : Fin 11 → ℕ) :
    auxFunBiv α β y p (vecDot x s) =
      ∑ lam : Fin (L0 + 1) × (Fin 12 → Fin (L1 + 1)),
        bivarEval α β (p lam) *
          word1 x (fun i j => Complex.exp (x i * y j)) s lam.1 (fun j => (lam.2 j : ℕ)) := by
  have h := iteratedDeriv_auxFunBiv α β y p 0 (vecDot x s)
  rw [iteratedDeriv_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun lam _ => ?_
  unfold word1
  rw [dval_zero, exp_vecDot_mul_vecDot]

/-- Bivariate `T`-parameter `paramT1 = L0 + 132 * S * L1` (`σ = 9`). -/
def paramT1 (S L0 L1 : ℕ) : ℕ := L0 + 132 * S * L1

theorem paramT1_mono {S₀ S₁ : ℕ} (hS : S₀ ≤ S₁) (L0 L1 : ℕ) :
    paramT1 S₀ L0 L1 ≤ paramT1 S₁ L0 L1 := by
  unfold paramT1
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)) _

/-- Bivariate `wordLen` bound for `word1` (`L₀ = O(m^7)`, `S = O(m^5)`, `L₁ = m^4`). -/
def wordLen1 (D h S L0 L1 : ℕ) : ℕ :=
  D * (11 * D * S * h) ^ L0 * (D ^ 132 * (D * h) ^ (132 * S * L1))

theorem wordLen1_mono {D h S₀ S₁ : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) (hS : S₀ ≤ S₁) (L0 L1 : ℕ) :
    wordLen1 D h S₀ L0 L1 ≤ wordLen1 D h S₁ L0 L1 := by
  unfold wordLen1
  refine Nat.mul_le_mul (Nat.mul_le_mul_left D (Nat.pow_le_pow_left ?_ L0))
    (Nat.mul_le_mul_left (D ^ 132) (Nat.pow_le_pow_right (Nat.mul_pos hD hh) ?_))
  · exact Nat.mul_le_mul_right h (Nat.mul_le_mul_left (11 * D) hS)
  · exact Nat.mul_le_mul_right L1 (Nat.mul_le_mul_left 132 hS)

theorem one_le_wordLen1 {D h S : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) (hS : 1 ≤ S) (L0 L1 : ℕ) :
    1 ≤ wordLen1 D h S L0 L1 := by
  unfold wordLen1
  have h11 : 0 < 11 * D * S * h := by positivity
  have hDh : 0 < D * h := by positivity
  exact Nat.succ_le_of_lt (by positivity)

/-- **Bivariate Multiplication Table for `word1`** (`G_a × G_m^{12}`): uses ONLY `hx` and `hE`,
without assuming `y_j` algebraic over `ℚ(α, β)`. -/
theorem rep_word1 {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)}
    {δ h S L0 L1 : ℕ} {x : Fin 11 → ℂ} {E : Fin 11 → Fin 12 → ℂ}
    (hx : ∀ i, BivarRep α β ω b 1 δ h (x i))
    (hE : ∀ i j, BivarRep α β ω b 1 δ h (E i j))
    (hbdx : degX b ≤ δ) (hbdy : degY b ≤ δ) (hbh : bivarLen b ≤ h)
    (hD : 1 ≤ D) (hS : 1 ≤ S)
    {s : Fin 11 → ℕ} {l : ℕ} {μ : Fin 12 → ℕ}
    (hs : ∀ i, s i ≤ S) (hl : l ≤ L0) (hμ : ∀ j, μ j ≤ L1) :
    BivarRep α β ω b (paramT1 S L0 L1) (δ * paramT1 S L0 L1) (wordLen1 D h S L0 L1)
      (word1 x E s l μ) := by
  have hgpt : BivarRep α β ω b 1 δ (11 * S * h) (vecDot x s) := bivarRep_vecDot hx hs
  have hgpt_l : BivarRep α β ω b l (δ * l) ((11 * D * S * h) ^ l) (vecDot x s ^ l) := by
    have h1 := hgpt.pow l
    rw [mul_one] at h1
    exact h1.mono (le_of_eq (by ring)) (le_of_eq (by rw [show D * (11 * S * h) = 11 * D * S * h by ring]))
  have hgpt_L0 : BivarRep α β ω b L0 (δ * L0) ((11 * D * S * h) ^ L0) (vecDot x s ^ l) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
    have hpad := hgpt_l.pad k
    rw [← hk] at hpad
    have hlen_le : bivarLen b ≤ 11 * D * S * h := by
      have h1 : 1 ≤ 11 * D * S := Nat.mul_pos (Nat.mul_pos (by decide) hD) hS
      calc bivarLen b ≤ h := hbh
        _ ≤ (11 * D * S) * h := Nat.le_mul_of_pos_left h h1
        _ = 11 * D * S * h := by ring
    have hnorm : bivarLen b ^ k * ((11 * D * S * h) ^ l) ≤ (11 * D * S * h) ^ L0 := by
      calc bivarLen b ^ k * (11 * D * S * h) ^ l
          ≤ (11 * D * S * h) ^ k * (11 * D * S * h) ^ l :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlen_le k)
        _ = (11 * D * S * h) ^ (l + k) := by rw [← pow_add, add_comm k l]
        _ = (11 * D * S * h) ^ L0 := by rw [← hk]
    have hdeg_le : k * max (degX b) (degY b) + δ * l ≤ δ * L0 := by
      calc k * max (degX b) (degY b) + δ * l
          ≤ k * δ + δ * l := Nat.add_le_add_right (Nat.mul_le_mul_left k (max_le hbdx hbdy)) _
        _ = δ * (l + k) := by ring
        _ = δ * L0 := by rw [← hk]
    exact hpad.mono hdeg_le hnorm
  have hprod_pad := bivarRep_exp_prod hE hbdx hbdy hbh hD hs hμ
  have h132 : 11 * 12 = 132 := by decide
  rw [h132] at hprod_pad
  have hmul := hgpt_L0.mul hprod_pad
  have hd_eq : δ * L0 + δ * (132 * S * L1) = δ * paramT1 S L0 L1 := by
    unfold paramT1; ring
  have hT_eq : L0 + 132 * S * L1 = paramT1 S L0 L1 := rfl
  have hn_eq : D * ((11 * D * S * h) ^ L0 * (D ^ 132 * (D * h) ^ (132 * S * L1))) =
      wordLen1 D h S L0 L1 := by
    unfold wordLen1
    ring
  rw [hT_eq, hd_eq, hn_eq] at hmul
  exact hmul

/-- Combined parameter `paramN1` (`((L0 + 1) * (L1 + 1)^12) * (δ * paramT1 + 1)^2`). -/
def paramN1 (δ S L0 L1 : ℕ) : ℕ := (L0 + 1) * (L1 + 1) ^ 12 * (δ * paramT1 S L0 L1 + 1) ^ 2

theorem paramN1_mono {δ S₀ S₁ : ℕ} (hS : S₀ ≤ S₁) (L0 L1 : ℕ) :
    paramN1 δ S₀ L0 L1 ≤ paramN1 δ S₁ L0 L1 := by
  unfold paramN1
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)
  exact Nat.succ_le_succ (Nat.mul_le_mul_left δ (paramT1_mono hS L0 L1))

/-- Single-step polynomial bound `finalNat1` for Model 1 (`G_a × G_m^{12}`). -/
def finalNat1 (D δ h Θn Xn Yn ρn S L0 L1 : ℕ) : ℕ :=
  (h * Θn ^ (2 * δ)) ^ paramT1 S L0 L1 *
    ((paramN1 δ S L0 L1 ^ 2 * wordLen1 D h S L0 L1 *
        Θn ^ (2 * δ * paramT1 S L0 L1) * (5 * (S * Xn + 1)) ^ L0 *
        3 ^ (5 * (S * Xn + 1) * L1 * Yn)) *
      (D.factorial * (paramN1 δ S L0 L1 ^ 2 * wordLen1 D h S L0 L1 ^ 2) ^ D *
        Θn ^ (4 * D * δ * paramT1 S L0 L1) * ρn))

private theorem exp_mul_five_le (L1 Yn S1 Xn : ℕ) :
    Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ) + 1))) ≤
      ((3 ^ (5 * (S1 * Xn + 1) * L1 * Yn) : ℕ) : ℝ) := by
  have h3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have he : (L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ) + 1)) =
      ((5 * (S1 * Xn + 1) * L1 * Yn : ℕ) : ℝ) * 1 := by
    push_cast; ring
  rw [he, Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 _

private theorem model1_analytic_tail {D δ h Θn Xn Yn ρn S0 S1 L0 L1 Lp G : ℕ}
    {pNorm bNorm xiNorm Bc : ℝ}
    (hbNorm0 : 0 ≤ bNorm) (hxiNorm0 : 0 ≤ xiNorm) (hΘ1 : 1 ≤ Θn)
    (hT01 : paramT1 S0 L0 L1 ≤ paramT1 S1 L0 L1)
    (hN01 : paramN1 δ S0 L0 L1 ≤ paramN1 δ S1 L0 L1)
    (hB01 : wordLen1 D h S0 L0 L1 ≤ wordLen1 D h S1 L0 L1)
    (hLp : Lp = (δ * paramT1 S0 L0 L1 + 1) ^ 2 *
      ((L0 + 1) * (L1 + 1) ^ 12 * (δ * paramT1 S0 L0 L1 + 1) ^ 2 * wordLen1 D h S0 L0 L1))
    (hG : G = D.factorial * ((L0 + 1) * (L1 + 1) ^ 12 * (Lp * wordLen1 D h S1 L0 L1)) ^ D)
    (hF_le : (L0 + 1) * (L1 + 1) ^ 12 * (Lp * wordLen1 D h S1 L0 L1) ≤
      paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 ^ 2)
    (hdM_le : D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1) ≤ 2 * D * δ * paramT1 S1 L0 L1)
    (h2 : pNorm ≤ bNorm ^ paramT1 S1 L0 L1 * xiNorm * ((G : ℝ) *
      (Θn : ℝ) ^ (2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)) * (ρn : ℝ)))
    (hbnorm : bNorm ≤ ((h * Θn ^ (2 * δ) : ℕ) : ℝ))
    (hBc : Bc = (((L0 + 1) * (L1 + 1) ^ 12 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT1 S0 L0 L1))) *
      (5 * ((S1 : ℝ) * (Xn : ℝ) + 1)) ^ L0 *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ) + 1))))
    (hsch : xiNorm * 2 ^ (S0 ^ 11) ≤ Bc) :
    pNorm * 2 ^ (S0 ^ 11) ≤ (finalNat1 D δ h Θn Xn Yn ρn S1 L0 L1 : ℝ) := by
  have hexp := exp_mul_five_le L1 Yn S1 Xn
  have hBc_le : Bc ≤ ((paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 *
      Θn ^ (2 * δ * paramT1 S1 L0 L1) * (5 * (S1 * Xn + 1)) ^ L0 *
      3 ^ (5 * (S1 * Xn + 1) * L1 * Yn) : ℕ) : ℝ) := by
    have hnat : (L0 + 1) * (L1 + 1) ^ 12 * Lp * Θn ^ (2 * (δ * paramT1 S0 L0 L1)) *
        (5 * (S1 * Xn + 1)) ^ L0 ≤
        paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 * Θn ^ (2 * δ * paramT1 S1 L0 L1) *
          (5 * (S1 * Xn + 1)) ^ L0 := by
      have e : (L0 + 1) * (L1 + 1) ^ 12 * Lp = paramN1 δ S0 L0 L1 ^ 2 * wordLen1 D h S0 L0 L1 := by
        rw [hLp]; unfold paramN1; ring
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) hB01)
        (Nat.pow_le_pow_right hΘ1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left δ hT01))))
    have hcast : (((L0 + 1) * (L1 + 1) ^ 12 : ℕ) : ℝ) *
        ((Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT1 S0 L0 L1))) *
        (5 * ((S1 : ℝ) * (Xn : ℝ) + 1)) ^ L0 =
        (((L0 + 1) * (L1 + 1) ^ 12 * Lp * Θn ^ (2 * (δ * paramT1 S0 L0 L1)) *
          (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hBc, hcast]
    have hnat' : (((L0 + 1) * (L1 + 1) ^ 12 * Lp * Θn ^ (2 * (δ * paramT1 S0 L0 L1)) *
        (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) ≤
        ((paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 * Θn ^ (2 * δ * paramT1 S1 L0 L1) *
          (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (((L0 + 1) * (L1 + 1) ^ 12 * Lp * Θn ^ (2 * (δ * paramT1 S0 L0 L1)) *
            (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) *
          Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ) + 1)))
        ≤ ((paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 * Θn ^ (2 * δ * paramT1 S1 L0 L1) *
            (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) *
          ((3 ^ (5 * (S1 * Xn + 1) * L1 * Yn) : ℕ) : ℝ) :=
          mul_le_mul hnat' hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = ((paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 * Θn ^ (2 * δ * paramT1 S1 L0 L1) *
            (5 * (S1 * Xn + 1)) ^ L0 * 3 ^ (5 * (S1 * Xn + 1) * L1 * Yn) : ℕ) : ℝ) :=
          (Nat.cast_mul _ _).symm
  have hG_le : (G : ℝ) * (Θn : ℝ) ^ (2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)) *
        (ρn : ℝ) ≤
      ((D.factorial * (paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 ^ 2) ^ D *
        Θn ^ (4 * D * δ * paramT1 S1 L0 L1) * ρn : ℕ) : ℝ) := by
    have hdM2 : 2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1) ≤
        4 * D * δ * paramT1 S1 L0 L1 := by
      calc 2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)
          = 2 * (D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)) := by ring
        _ ≤ 2 * (2 * D * δ * paramT1 S1 L0 L1) := Nat.mul_le_mul_left 2 hdM_le
        _ = 4 * D * δ * paramT1 S1 L0 L1 := by ring
    have hnat : G * Θn ^ (2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)) * ρn ≤
        D.factorial * (paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 ^ 2) ^ D *
          Θn ^ (4 * D * δ * paramT1 S1 L0 L1) * ρn := by
      rw [hG]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D))
        (Nat.pow_le_pow_right hΘ1 hdM2))
    exact_mod_cast hnat
  have hbnorm_pow : bNorm ^ paramT1 S1 L0 L1 ≤
      (((h * Θn ^ (2 * δ)) ^ paramT1 S1 L0 L1 : ℕ) : ℝ) := by
    refine (pow_le_pow_left₀ hbNorm0 hbnorm _).trans_eq ?_
    rw [Nat.cast_pow]
  calc pNorm * 2 ^ (S0 ^ 11)
      ≤ (bNorm ^ paramT1 S1 L0 L1 * xiNorm * ((G : ℝ) *
          (Θn : ℝ) ^ (2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)) * (ρn : ℝ))) *
          2 ^ (S0 ^ 11) := mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) _)
    _ = bNorm ^ paramT1 S1 L0 L1 * (xiNorm * 2 ^ (S0 ^ 11)) * ((G : ℝ) *
          (Θn : ℝ) ^ (2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)) * (ρn : ℝ)) := by ring
    _ ≤ (((h * Θn ^ (2 * δ)) ^ paramT1 S1 L0 L1 : ℕ) : ℝ) *
          ((paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 * Θn ^ (2 * δ * paramT1 S1 L0 L1) *
            (5 * (S1 * Xn + 1)) ^ L0 * 3 ^ (5 * (S1 * Xn + 1) * L1 * Yn) : ℕ) : ℝ) *
          ((D.factorial * (paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 ^ 2) ^ D *
            Θn ^ (4 * D * δ * paramT1 S1 L0 L1) * ρn : ℕ) : ℝ) := by
        refine mul_le_mul (mul_le_mul hbnorm_pow
          (hsch.trans hBc_le) (mul_nonneg hxiNorm0 (pow_nonneg (by norm_num) _))
          (Nat.cast_nonneg _)) hG_le (by positivity) (by positivity)
    _ = (finalNat1 D δ h Θn Xn Yn ρn S1 L0 L1 : ℝ) := by
        rw [mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul]
        rfl

/-- **One step of Model 1 (`G_a × G_m^{12}`, `11 × 12`, no derivatives).** -/
theorem model1_core_step {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {x : Fin 11 → ℂ} {y : Fin 12 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)} (hb : b ≠ 0)
    (hω : ∀ q : Fin D → Polynomial (Polynomial ℤ), ∑ i, bivarEval α β (q i) * ω i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hbdx : degX b ≤ δ) (hbdy : degY b ≤ δ) (hbh : bivarLen b ≤ h) (hh : 1 ≤ h)
    (hgx : ∀ i, BivarRep α β ω b 1 δ h (x i))
    (hgE : ∀ i j, BivarRep α β ω b 1 δ h (Complex.exp (x i * y j)))
    {Θn Xn Yn ρn : ℕ} (hΘ1 : 1 ≤ Θn) (hα : ‖α‖ ≤ Θn) (hβ : ‖β‖ ≤ Θn)
    (hX : ∑ i, ‖x i‖ ≤ Xn) (hY : ∑ j, ‖y j‖ ≤ Yn) (k0 : Fin D)
    (hρ : ∑ j, ‖ω j‖ ≤ ρn * ‖ω k0‖)
    {S0 S1 L0 L1 : ℕ} (hS0 : 1 ≤ S0) (hS01 : S0 ≤ S1)
    (hcount : 2 * (S0 ^ 11 * D ^ 2 * (2 * (δ * paramT1 S0 L0 L1) + 1) ^ 2) ≤
      (L0 + 1) * (L1 + 1) ^ 12 * (δ * paramT1 S0 L0 L1 + 1) ^ 2)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 12 * (L0 + 1) : ℕ) : ℝ) +
      9 * (S1 * Xn) * (L1 * Yn) < (S1 : ℝ) ^ 11) :
    ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
      degX P ≤ 2 * D * δ * paramT1 S1 L0 L1 ∧
      degY P ≤ 2 * D * δ * paramT1 S1 L0 L1 ∧
      bivarLen P ≤ D.factorial * (paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 ^ 2) ^ D ∧
      ‖bivarEval α β P‖ * 2 ^ (S0 ^ 11) ≤ (finalNat1 D δ h Θn Xn Yn ρn S1 L0 L1 : ℝ) := by
  classical
  have hS1 : 1 ≤ S1 := hS0.trans hS01
  have hT01 := paramT1_mono hS01 L0 L1
  have hN01 := paramN1_mono (δ := δ) hS01 L0 L1
  have hB01 := wordLen1_mono hD hh hS01 L0 L1
  have hB0 := one_le_wordLen1 hD hh hS0 L0 L1
  have hB1 := one_le_wordLen1 hD hh hS1 L0 L1
  have hωk : ω k0 ≠ 0 := bivar_omega_ne_zero hω k0
  have hbEval : bivarEval α β b ≠ 0 := PiTower.Round8BivarSiegelGmGeneral.bivarEval_ne_zero_of_algIndep hind hb
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  -- Step 1: Bivariate Siegel step on `[0, S0)^11`
  have hw0 : ∀ (s : Fin 11 → Fin S0) (lam : Fin (L0 + 1) × (Fin 12 → Fin (L1 + 1))),
      BivarRep α β ω b (paramT1 S0 L0 L1) (δ * paramT1 S0 L0 L1) (wordLen1 D h S0 L0 L1)
        (word1 x (fun i j => Complex.exp (x i * y j)) (fun i => (s i : ℕ))
          lam.1 (fun j => (lam.2 j : ℕ))) :=
    fun s lam => rep_word1 hgx hgE hbdx hbdy hbh hD hS0 (fun i => (s i).isLt.le)
      (Nat.lt_succ_iff.mp lam.1.isLt) (fun j => Nat.lt_succ_iff.mp (lam.2 j).isLt)
  have hcardι : Fintype.card (Fin 11 → Fin S0) = S0 ^ 11 := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hcardκ : Fintype.card (Fin (L0 + 1) × (Fin 12 → Fin (L1 + 1))) =
      (L0 + 1) * (L1 + 1) ^ 12 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hι1 : 1 ≤ Fintype.card (Fin 11 → Fin S0) := by
    rw [hcardι]
    exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨p, hpne, hpdx, hpdy, hplen, hpzero⟩ := bivar_siegel_step_gen
    (fun (s : Fin 11 → Fin S0) (lam : Fin (L0 + 1) × (Fin 12 → Fin (L1 + 1))) =>
      word1 x (fun i j => Complex.exp (x i * y j)) (fun i => (s i : ℕ))
        lam.1 (fun j => (lam.2 j : ℕ)))
    hw0 hι1 hD hB0 (by rw [hcardι, hcardκ]; exact hcount)
  rw [hcardκ] at hplen
  -- Step 2: Vanishing on `[0, S0)^11`
  have hzero : ∀ (t : Fin 1) (s : Fin 11 → Fin S0),
      iteratedDeriv (t : ℕ) (auxFunBiv α β y p) (vecDot x (fun i => (s i : ℕ))) = 0 := by
    intro t s
    have ht0 : (t : ℕ) = 0 := by have := t.isLt; omega
    rw [ht0, iteratedDeriv_zero, auxFunBiv_vecDot_word1]
    have h1 := hpzero s k0
    have h2 := (mul_eq_zero.mp h1).resolve_right hωk
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hbEval)
  -- Step 3: Nonvanishing at some `s1 : Fin 11 → Fin S1`
  have htij' : (5 / 2 : ℝ) * (((L1 + 1) ^ 12 * (L0 + 1) : ℕ) : ℝ) +
      9 * (S1 * Xn) * (L1 * Yn) < ((1 : ℕ) : ℝ) * (S1 : ℝ) ^ 11 := by
    simpa only [Nat.cast_one, one_mul] using htij
  obtain ⟨t1, s1, hs1⟩ := exists_deriv_bivar_grid_ne_zero hind hx hy hpne hX hY htij'
  have ht1 : (t1 : ℕ) = 0 := by have := t1.isLt; omega
  rw [ht1, iteratedDeriv_zero] at hs1
  -- Step 4: Schwarz interpolation bound
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℕ, Lp = (δ * paramT1 S0 L0 L1 + 1) ^ 2 *
      ((L0 + 1) * (L1 + 1) ^ 12 * (δ * paramT1 S0 L0 L1 + 1) ^ 2 * wordLen1 D h S0 L0 L1) :=
    ⟨_, rfl⟩
  rw [← hLp] at hplen
  have hpnorm : ∀ lam, ‖bivarEval α β (p lam)‖ ≤
      (Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT1 S0 L0 L1)) := by
    intro lam
    have hsumdeg : (Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT1 S0 L0 L1 + δ * paramT1 S0 L0 L1) =
        (Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT1 S0 L0 L1)) := by
      congr 2; ring
    rw [← hsumdeg]
    exact (norm_bivarEval_le_bivarLen α β (p lam) hΘ1' hα hβ (hpdx lam) (hpdy lam)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hplen lam) (by positivity))
  have hRm : (1 : ℝ) ≤ 5 * ((S1 : ℝ) * (Xn : ℝ) + 1) := by
    have hSX : (0 : ℝ) ≤ (S1 : ℝ) * (Xn : ℝ) := by positivity
    linarith
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (((L0 + 1) * (L1 + 1) ^ 12 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT1 S0 L0 L1))) *
      (5 * ((S1 : ℝ) * (Xn : ℝ) + 1)) ^ L0 *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ) + 1))) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hcirc : ∀ w : ℂ, ‖w‖ = 5 * ((S1 : ℝ) * (Xn : ℝ) + 1) → ‖auxFunBiv α β y p w‖ ≤ Bc := by
    intro w hw
    rw [hBc]
    exact norm_auxFunBiv_le hpnorm hRm hY (le_of_eq hw)
  have hsch := deriv_bivar_grid_bound hx hS01 hX hzero hBc0 hcirc 0 s1
  rw [iteratedDeriv_zero, Nat.mul_one, Nat.factorial_zero, Nat.cast_one, one_mul] at hsch
  -- Step 5: `BivarRep` multiplication table of `ξ = auxFunBiv α β y p (vecDot x s1)`
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ, ξ = auxFunBiv α β y p (vecDot x (fun i => (s1 i : ℕ))) := ⟨_, rfl⟩
  rw [← hξdef] at hsch hs1
  have hξrep : BivarRep α β ω b (paramT1 S1 L0 L1)
      (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)
      ((L0 + 1) * (L1 + 1) ^ 12 * (Lp * wordLen1 D h S1 L0 L1)) ξ := by
    rw [hξdef, auxFunBiv_vecDot_word1]
    have h1 := bivarRep_sum (Finset.univ : Finset (Fin (L0 + 1) × (Fin 12 → Fin (L1 + 1))))
      (fun lam => bivarEval α β (p lam) *
        word1 x (fun i j => Complex.exp (x i * y j)) (fun i => (s1 i : ℕ))
          lam.1 (fun j => (lam.2 j : ℕ)))
      (T := paramT1 S1 L0 L1) (d := δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)
      (h := Lp * wordLen1 D h S1 L0 L1)
      (fun lam _ => ((rep_word1 hgx hgE hbdx hbdy hbh hD hS1 (fun i => (s1 i).isLt.le)
        (Nat.lt_succ_iff.mp lam.1.isLt) (fun j => Nat.lt_succ_iff.mp (lam.2 j).isLt)).poly_mul
        (p lam)).mono
        (Nat.add_le_add_right (max_le (hpdx lam) (hpdy lam)) _)
        (Nat.mul_le_mul_right _ (hplen lam)))
    have hcard : (Finset.univ : Finset (Fin (L0 + 1) × (Fin 12 → Fin (L1 + 1)))).card =
        (L0 + 1) * (L1 + 1) ^ 12 := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at h1
    exact h1
  -- Step 6: Bivariate norm step
  have hLp1 : 1 ≤ Lp := by
    rw [hLp]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L0 + 1) * (L1 + 1) ^ 12 * (Lp * wordLen1 D h S1 L0 L1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdx, hPdy, hPlen, hPnorm⟩ :=
    bivar_norm_step hind hb hω hhF hs1 hξrep hΘ1' hα hβ k0
  have hF_le : (L0 + 1) * (L1 + 1) ^ 12 * (Lp * wordLen1 D h S1 L0 L1) ≤
      paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 ^ 2 := by
    have e : (L0 + 1) * (L1 + 1) ^ 12 * (Lp * wordLen1 D h S1 L0 L1) =
        paramN1 δ S0 L0 L1 ^ 2 * (wordLen1 D h S0 L0 L1 * wordLen1 D h S1 L0 L1) := by
      rw [hLp]; unfold paramN1; ring
    rw [e]
    calc paramN1 δ S0 L0 L1 ^ 2 * (wordLen1 D h S0 L0 L1 * wordLen1 D h S1 L0 L1)
        ≤ paramN1 δ S1 L0 L1 ^ 2 * (wordLen1 D h S1 L0 L1 * wordLen1 D h S1 L0 L1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) (Nat.mul_le_mul_right _ hB01)
      _ = paramN1 δ S1 L0 L1 ^ 2 * wordLen1 D h S1 L0 L1 ^ 2 := by ring
  have hdM_le : D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1) ≤ 2 * D * δ * paramT1 S1 L0 L1 := by
    calc D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)
        ≤ D * (δ * paramT1 S1 L0 L1 + δ * paramT1 S1 L0 L1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT01) _)
      _ = 2 * D * δ * paramT1 S1 L0 L1 := by ring
  refine ⟨P, hPne, hPdx.trans hdM_le, hPdy.trans hdM_le,
    hPlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D)), ?_⟩
  have hωpos : 0 < ‖ω k0‖ := norm_pos_iff.mpr hωk
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = D.factorial *
      ((L0 + 1) * (L1 + 1) ^ 12 * (Lp * wordLen1 D h S1 L0 L1)) ^ D := ⟨_, rfl⟩
  rw [← hG] at hPnorm
  have h1 : ‖bivarEval α β P‖ * ‖ω k0‖ ≤
      (‖bivarEval α β b‖ ^ paramT1 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
        (Θn : ℝ) ^ (2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)) * (ρn : ℝ))) *
        ‖ω k0‖ := by
    calc ‖bivarEval α β P‖ * ‖ω k0‖
        ≤ ‖bivarEval α β b‖ ^ paramT1 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)) * ∑ j, ‖ω j‖) :=
          hPnorm
      _ ≤ ‖bivarEval α β b‖ ^ paramT1 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (2 * D * (δ * paramT1 S0 L0 L1 + δ * paramT1 S1 L0 L1)) *
            ((ρn : ℝ) * ‖ω k0‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity)) (by positivity)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_right h1 hωpos
  have hbnorm : ‖bivarEval α β b‖ ≤ ((h * Θn ^ (2 * δ) : ℕ) : ℝ) := by
    have h1 := norm_bivarEval_le_bivarLen α β b hΘ1' hα hβ hbdx hbdy
    have h2 : (bivarLen b : ℝ) * (Θn : ℝ) ^ (δ + δ) ≤ ((h * Θn ^ (2 * δ) : ℕ) : ℝ) := by
      push_cast
      rw [show δ + δ = 2 * δ by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbh) (by positivity)
    exact h1.trans h2
  exact model1_analytic_tail (norm_nonneg _) (norm_nonneg _) hΘ1 hT01 hN01 hB01
    hLp hG hF_le hdM_le h2 hbnorm hBc hsch

private theorem model1_count_ok {D : ℕ} (_hD : 1 ≤ D) (m t : ℕ) :
    2 * ((m ^ 5) ^ 11 * D ^ 2 * (2 * t + 1) ^ 2) ≤
      (8 * D ^ 2 * m ^ 7 + 1) * (m ^ 4 + 1) ^ 12 * (t + 1) ^ 2 := by
  have ht2 : (2 * t + 1) ^ 2 ≤ 4 * (t + 1) ^ 2 := by
    calc (2 * t + 1) ^ 2 ≤ (2 * t + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (t + 1) ^ 2 := by ring
  have hmpow : (m ^ 5) ^ 11 = m ^ 7 * (m ^ 4) ^ 12 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
  have hL0 : 8 * D ^ 2 * m ^ 7 ≤ 8 * D ^ 2 * m ^ 7 + 1 := Nat.le_succ _
  have hL1 : (m ^ 4) ^ 12 ≤ (m ^ 4 + 1) ^ 12 := Nat.pow_le_pow_left (Nat.le_succ _) 12
  calc 2 * ((m ^ 5) ^ 11 * D ^ 2 * (2 * t + 1) ^ 2)
      ≤ 2 * ((m ^ 5) ^ 11 * D ^ 2 * (4 * (t + 1) ^ 2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ ht2)
    _ = (8 * D ^ 2 * m ^ 7) * (m ^ 4) ^ 12 * (t + 1) ^ 2 := by rw [hmpow]; ring
    _ ≤ (8 * D ^ 2 * m ^ 7 + 1) * (m ^ 4 + 1) ^ 12 * (t + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hL0 hL1)

private theorem model1_tijdeman_ok {D : ℕ} (_hD : 1 ≤ D) (Xn Yn : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    let M0 := 5 * 4096 * (8 * D ^ 2 + 1) + 9 * Xn * Yn + 2
    (5 / 2 : ℝ) * ((((m ^ 4 + 1) ^ 12 * (8 * D ^ 2 * m ^ 7 + 1) : ℕ) : ℝ)) +
        9 * (((M0 * m ^ 5 : ℕ) : ℝ) * (Xn : ℝ)) * (((m ^ 4 : ℕ) : ℝ) * (Yn : ℝ)) <
      (((M0 * m ^ 5 : ℕ) : ℝ)) ^ 11 := by
  intro M0
  have hM1 : 1 ≤ M0 := by dsimp [M0]; omega
  have hconst : 5 * 4096 * (8 * D ^ 2 + 1) + 18 * M0 * Xn * Yn < 2 * M0 ^ 11 := by
    have h2_11 : M0 ^ 2 ≤ M0 ^ 11 := Nat.pow_le_pow_right hM1 (by decide)
    have h4 : M0 ^ 2 = M0 * (5 * 4096 * (8 * D ^ 2 + 1)) + M0 * (9 * Xn * Yn) + 2 * M0 := by
      rw [sq]
      nth_rewrite 2 [show M0 = 5 * 4096 * (8 * D ^ 2 + 1) + 9 * Xn * Yn + 2 from rfl]
      ring
    have hlt2 : 5 * 4096 * (8 * D ^ 2 + 1) + 18 * M0 * Xn * Yn < 2 * M0 ^ 2 := by
      have hle : 5 * 4096 * (8 * D ^ 2 + 1) ≤ M0 * (5 * 4096 * (8 * D ^ 2 + 1)) :=
        Nat.le_mul_of_pos_left _ hM1
      nlinarith
    exact lt_of_lt_of_le hlt2 (Nat.mul_le_mul_left 2 h2_11)
  have hm7 : 1 ≤ m ^ 7 := Nat.one_le_pow _ _ hm
  have hm4 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm
  have hm9_55 : m ^ 9 ≤ m ^ 55 := Nat.pow_le_pow_right hm (by decide)
  have ha1 : (m ^ 4 + 1) ^ 12 ≤ 4096 * m ^ 48 := by
    calc (m ^ 4 + 1) ^ 12 ≤ (2 * m ^ 4) ^ 12 := Nat.pow_le_pow_left (by nlinarith) 12
      _ = 4096 * m ^ 48 := by rw [mul_pow, ← pow_mul]; norm_num
  have ha2 : 8 * D ^ 2 * m ^ 7 + 1 ≤ (8 * D ^ 2 + 1) * m ^ 7 := by nlinarith
  have hprod : (m ^ 4 + 1) ^ 12 * (8 * D ^ 2 * m ^ 7 + 1) ≤ 4096 * (8 * D ^ 2 + 1) * m ^ 55 := by
    calc (m ^ 4 + 1) ^ 12 * (8 * D ^ 2 * m ^ 7 + 1)
        ≤ (4096 * m ^ 48) * ((8 * D ^ 2 + 1) * m ^ 7) := Nat.mul_le_mul ha1 ha2
      _ = 4096 * (8 * D ^ 2 + 1) * (m ^ 48 * m ^ 7) := by ring
      _ = 4096 * (8 * D ^ 2 + 1) * m ^ 55 := by rw [← pow_add]
  have hnat : 5 * ((m ^ 4 + 1) ^ 12 * (8 * D ^ 2 * m ^ 7 + 1)) +
      18 * (M0 * m ^ 5 * Xn) * (m ^ 4 * Yn) < 2 * (M0 * m ^ 5) ^ 11 := by
    have e : 18 * (M0 * m ^ 5 * Xn) * (m ^ 4 * Yn) = 18 * M0 * Xn * Yn * m ^ 9 := by
      have h54 : m ^ 5 * m ^ 4 = m ^ 9 := by rw [← pow_add]
      calc 18 * (M0 * m ^ 5 * Xn) * (m ^ 4 * Yn) = 18 * M0 * Xn * Yn * (m ^ 5 * m ^ 4) := by ring
        _ = 18 * M0 * Xn * Yn * m ^ 9 := by rw [h54]
    rw [e]
    calc 5 * ((m ^ 4 + 1) ^ 12 * (8 * D ^ 2 * m ^ 7 + 1)) + 18 * M0 * Xn * Yn * m ^ 9
        ≤ 5 * (4096 * (8 * D ^ 2 + 1) * m ^ 55) + 18 * M0 * Xn * Yn * m ^ 55 :=
          Nat.add_le_add (Nat.mul_le_mul_left 5 hprod) (Nat.mul_le_mul_left _ hm9_55)
      _ = (5 * 4096 * (8 * D ^ 2 + 1) + 18 * M0 * Xn * Yn) * m ^ 55 := by ring
      _ < (2 * M0 ^ 11) * m ^ 55 := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 * (M0 * m ^ 5) ^ 11 := by rw [mul_pow, ← pow_mul]; norm_num; ring
  have hreal : (5 : ℝ) * ((((m ^ 4 + 1) ^ 12 * (8 * D ^ 2 * m ^ 7 + 1) : ℕ) : ℝ)) +
      18 * (((M0 * m ^ 5 : ℕ) : ℝ) * (Xn : ℝ)) * (((m ^ 4 : ℕ) : ℝ) * (Yn : ℝ)) <
      2 * (((M0 * m ^ 5 : ℕ) : ℝ)) ^ 11 := by
    exact_mod_cast hnat
  linarith

private theorem paramT1_model1_le (D M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    paramT1 (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4) ≤ (8 * D ^ 2 + 132 * M0) * m ^ 9 := by
  unfold paramT1
  have hm79 : m ^ 7 ≤ m ^ 9 := Nat.pow_le_pow_right hm (by decide)
  have hm54 : m ^ 5 * m ^ 4 = m ^ 9 := by rw [← pow_add]
  calc 8 * D ^ 2 * m ^ 7 + 132 * (M0 * m ^ 5) * m ^ 4
      ≤ 8 * D ^ 2 * m ^ 9 + 132 * M0 * (m ^ 5 * m ^ 4) := by
        nlinarith [Nat.mul_le_mul_left (8 * D ^ 2) hm79]
    _ = (8 * D ^ 2 + 132 * M0) * m ^ 9 := by rw [hm54]; ring

private theorem paramN1_model1_le {D : ℕ} (_hD : 1 ≤ D) (δ M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    paramN1 δ (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4) ≤
      (8 * D ^ 2 + 1) * 4096 * (δ * (8 * D ^ 2 + 132 * M0) + 1) ^ 2 * m ^ 73 := by
  unfold paramN1
  have h1 : 8 * D ^ 2 * m ^ 7 + 1 ≤ (8 * D ^ 2 + 1) * m ^ 7 := by
    have : 1 ≤ m ^ 7 := Nat.one_le_pow _ _ hm; nlinarith
  have h2 : (m ^ 4 + 1) ^ 12 ≤ 4096 * m ^ 48 := by
    have : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm
    calc (m ^ 4 + 1) ^ 12 ≤ (2 * m ^ 4) ^ 12 := Nat.pow_le_pow_left (by nlinarith) 12
      _ = 4096 * m ^ 48 := by rw [mul_pow, ← pow_mul]; norm_num
  have h3 : (δ * paramT1 (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4) + 1) ^ 2 ≤
      (δ * (8 * D ^ 2 + 132 * M0) + 1) ^ 2 * m ^ 18 := by
    have hm9 : 1 ≤ m ^ 9 := Nat.one_le_pow _ _ hm
    have ha : δ * paramT1 (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4) + 1 ≤
        (δ * (8 * D ^ 2 + 132 * M0) + 1) * m ^ 9 := by
      have hT := paramT1_model1_le D M0 hm
      calc δ * paramT1 (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4) + 1
          ≤ δ * ((8 * D ^ 2 + 132 * M0) * m ^ 9) + m ^ 9 := Nat.add_le_add (Nat.mul_le_mul_left _ hT) hm9
        _ = (δ * (8 * D ^ 2 + 132 * M0) + 1) * m ^ 9 := by ring
    calc (δ * paramT1 (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4) + 1) ^ 2
        ≤ ((δ * (8 * D ^ 2 + 132 * M0) + 1) * m ^ 9) ^ 2 := Nat.pow_le_pow_left ha 2
      _ = (δ * (8 * D ^ 2 + 132 * M0) + 1) ^ 2 * m ^ 18 := by rw [mul_pow, ← pow_mul]
  calc (8 * D ^ 2 * m ^ 7 + 1) * (m ^ 4 + 1) ^ 12 *
        (δ * paramT1 (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4) + 1) ^ 2
      ≤ ((8 * D ^ 2 + 1) * m ^ 7) * (4096 * m ^ 48) *
          ((δ * (8 * D ^ 2 + 132 * M0) + 1) ^ 2 * m ^ 18) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = (8 * D ^ 2 + 1) * 4096 * (δ * (8 * D ^ 2 + 132 * M0) + 1) ^ 2 * (m ^ 7 * m ^ 48 * m ^ 18) := by
        ring
    _ = _ := by rw [← pow_add, ← pow_add]

private theorem ebn_model1_wordLen (D h M0 : ℕ) :
    EBN 9 (fun m => wordLen1 D h (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4)) := by
  unfold wordLen1
  refine ebn_mul (ebn_mul (ebn_const 9 D) ?_) (ebn_mul (ebn_const 9 (D ^ 132)) ?_)
  · exact ebn_poly_pow (by norm_num : 1 ≤ 9) (11 * D * M0 * h) 5 (8 * D ^ 2) 7 (by decide)
      (fun m _ => le_of_eq (by ring)) (fun _ _ => le_rfl)
  · refine ebn_const_pow 9 (D * h) (132 * M0) fun m _ => le_of_eq ?_
    have hpow : m ^ 5 * m ^ 4 = m ^ 9 := by rw [← pow_add]
    calc 132 * (M0 * m ^ 5) * m ^ 4 = (132 * M0) * (m ^ 5 * m ^ 4) := by ring
      _ = (132 * M0) * m ^ 9 := by rw [hpow]

private theorem ebn_model1_finalNat {D : ℕ} (hD : 1 ≤ D) (δ h Θn Xn Yn ρn M0 : ℕ) :
    EBN 9 (fun m => finalNat1 D δ h Θn Xn Yn ρn (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4)) := by
  unfold finalNat1
  have hparamN : EBN 9 (fun m => paramN1 δ (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4)) :=
    ebn_poly (by norm_num : 1 ≤ 9) _ 73 fun m hm => paramN1_model1_le hD δ M0 hm
  have hword : EBN 9 (fun m => wordLen1 D h (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4)) :=
    ebn_model1_wordLen D h M0
  have hTheta : ∀ k, EBN 9 (fun m => Θn ^ (k * paramT1 (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4))) :=
    fun k => ebn_const_pow 9 Θn (k * (8 * D ^ 2 + 132 * M0)) fun m hm => by
      calc k * paramT1 (M0 * m ^ 5) (8 * D ^ 2 * m ^ 7) (m ^ 4)
          ≤ k * ((8 * D ^ 2 + 132 * M0) * m ^ 9) := Nat.mul_le_mul_left k (paramT1_model1_le D M0 hm)
        _ = k * (8 * D ^ 2 + 132 * M0) * m ^ 9 := by ring
  refine ebn_mul (ebn_const_pow 9 (h * Θn ^ (2 * δ)) (8 * D ^ 2 + 132 * M0) fun _ hm =>
    paramT1_model1_le D M0 hm) (ebn_mul ?_ ?_)
  · refine ebn_mul (ebn_mul (ebn_mul (ebn_mul (ebn_pow hparamN 2) hword) (hTheta (2 * δ))) ?_) ?_
    · refine ebn_poly_pow (by norm_num : 1 ≤ 9) (5 * (M0 * Xn + 1)) 5 (8 * D ^ 2) 7 (by decide)
        (fun m hm => ?_) (fun _ _ => le_rfl)
      have hm5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
      nlinarith
    · refine ebn_const_pow 9 3 (5 * (M0 * Xn + 1) * Yn) fun m hm => ?_
      have hm5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
      have h54 : m ^ 5 * m ^ 4 = m ^ 9 := by rw [← pow_add]
      have hbase : M0 * m ^ 5 * Xn + 1 ≤ (M0 * Xn + 1) * m ^ 5 := by nlinarith
      calc 5 * (M0 * m ^ 5 * Xn + 1) * m ^ 4 * Yn
          ≤ 5 * ((M0 * Xn + 1) * m ^ 5) * m ^ 4 * Yn :=
            Nat.mul_le_mul_right Yn (Nat.mul_le_mul_right (m ^ 4) (Nat.mul_le_mul_left 5 hbase))
        _ = (5 * (M0 * Xn + 1) * Yn) * (m ^ 5 * m ^ 4) := by ring
        _ = (5 * (M0 * Xn + 1) * Yn) * m ^ 9 := by rw [h54]
  · exact ebn_mul (ebn_mul (ebn_mul (ebn_const 9 _) (ebn_pow (ebn_mul (ebn_pow hparamN 2)
      (ebn_pow hword 2)) D)) (hTheta (4 * D * δ))) (ebn_const 9 ρn)

/-- **Main Model 1 Sequence Engine (`G_a × G_m^{12}`, `11 × 12`, no derivatives, `σ = 9, E = 55`):**
given `AlgebraicIndependent ℚ ![α, β]`, `x : Fin 11 → ℂ` and `y : Fin 12 → ℂ` each `ℚ`-linearly
independent, with `x_i` and `exp(x_i y_j)` algebraic over `ℚ(α, β)`, produces nonzero bivariate
integer polynomials `P_m` with `degX, degY, log(bivarNorm) ≤ O(m^9)` and
`‖bivarEval α β P_m‖ ≤ exp(-c₃ * m^55)`. -/
theorem bivar_ga_gm_11_12_exists_small_poly_seq {α β : ℂ}
    (hind : AlgebraicIndependent ℚ ![α, β]) {x : Fin 11 → ℂ} {y : Fin 12 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hx_alg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (x i))
    (hE_alg : ∀ i j, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ))
      (Complex.exp (x i * y j))) :
    ∃ (C₁ C₂ c₃ : ℝ) (M_start : ℕ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧
      ∀ m : ℕ, M_start ≤ m →
        ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
          (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ 9 ∧
          (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ 9 ∧
          Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ 9 ∧
          ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ 55) := by
  let g : Fin 11 ⊕ (Fin 11 × Fin 12) → ℂ := Sum.elim x (fun t => Complex.exp (x t.1 * y t.2))
  have hg : ∀ a, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (g a) := by
    rintro (i | ⟨i, j⟩)
    · exact hx_alg i
    · exact hE_alg i j
  obtain ⟨D, ω, b, δ₀, h₀, hD, hb, hω, hrep⟩ := exists_bivar_package hind g hg
  let δ : ℕ := max δ₀ (max (degX b) (degY b))
  let h : ℕ := max (max h₀ (bivarLen b)) 1
  have hbdx : degX b ≤ δ := (le_max_left _ _).trans (le_max_right δ₀ _)
  have hbdy : degY b ≤ δ := (le_max_right _ _).trans (le_max_right δ₀ _)
  have hbh : bivarLen b ≤ h := (le_max_right h₀ _).trans (le_max_left _ 1)
  have hh : 1 ≤ h := le_max_right _ 1
  have hgx : ∀ i, BivarRep α β ω b 1 δ h (x i) := fun i =>
    (hrep (Sum.inl i)).mono (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ 1))
  have hgE : ∀ i j, BivarRep α β ω b 1 δ h (Complex.exp (x i * y j)) := fun i j =>
    (hrep (Sum.inr (i, j))).mono (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ 1))
  let k0 : Fin D := ⟨0, hD⟩
  have hωk0 : ω k0 ≠ 0 := bivar_omega_ne_zero hω k0
  obtain ⟨Θn, hΘn⟩ := exists_nat_ge (max 1 (max ‖α‖ ‖β‖))
  have hΘ1 : 1 ≤ Θn := by
    have : (1 : ℝ) ≤ (Θn : ℝ) := (le_max_left _ _).trans hΘn
    exact_mod_cast this
  have hα : ‖α‖ ≤ Θn := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hΘn
  have hβ : ‖β‖ ≤ Θn := (le_max_right _ _ |>.trans (le_max_right _ _)).trans hΘn
  obtain ⟨Xn, hXn⟩ := exists_nat_ge (∑ i, ‖x i‖)
  obtain ⟨Yn, hYn⟩ := exists_nat_ge (∑ j, ‖y j‖)
  obtain ⟨ρn, hρn⟩ := exists_nat_ge ((∑ j, ‖ω j‖) / ‖ω k0‖)
  have hρ : ∑ j, ‖ω j‖ ≤ ρn * ‖ω k0‖ := (div_le_iff₀ (norm_pos_iff.mpr hωk0)).mp hρn
  let M0 : ℕ := 5 * 4096 * (8 * D ^ 2 + 1) + 9 * Xn * Yn + 2
  have hM1 : 1 ≤ M0 := by dsimp [M0]; omega
  let S0 : ℕ → ℕ := fun m => m ^ 5
  let S1 : ℕ → ℕ := fun m => M0 * m ^ 5
  let L0 : ℕ → ℕ := fun m => 8 * D ^ 2 * m ^ 7
  let L1 : ℕ → ℕ := fun m => m ^ 4
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        degX P ≤ 2 * D * δ * paramT1 (S1 m) (L0 m) (L1 m) ∧
        degY P ≤ 2 * D * δ * paramT1 (S1 m) (L0 m) (L1 m) ∧
        bivarLen P ≤ D.factorial * (paramN1 δ (S1 m) (L0 m) (L1 m) ^ 2 *
          wordLen1 D h (S1 m) (L0 m) (L1 m) ^ 2) ^ D ∧
        ‖bivarEval α β P‖ * 2 ^ (m ^ 55) ≤ (finalNat1 D δ h Θn Xn Yn ρn (S1 m) (L0 m) (L1 m) : ℝ) := by
    intro m hm
    have hS0pos : 1 ≤ S0 m := Nat.one_le_pow _ _ hm
    have hS01 : S0 m ≤ S1 m := Nat.le_mul_of_pos_left _ hM1
    have hpow55 : S0 m ^ 11 = m ^ 55 := by dsimp [S0]; rw [← pow_mul]
    rw [← hpow55]
    exact model1_core_step hind hx hy hD hb hω hbdx hbdy hbh hh hgx hgE hΘ1 hα hβ
      hXn hYn k0 hρ hS0pos hS01 (model1_count_ok hD m (δ * paramT1 (S0 m) (L0 m) (L1 m)))
      (model1_tijdeman_ok hD Xn Yn hm)
  let C1 : ℕ := 2 * D * δ * (8 * D ^ 2 + 132 * M0) + 1
  have hC1pos : 1 ≤ C1 := by dsimp [C1]; omega
  have hdegB : ∀ m : ℕ, 1 ≤ m →
      2 * D * δ * paramT1 (S1 m) (L0 m) (L1 m) ≤ C1 * m ^ 9 := by
    intro m hm
    have hT := paramT1_model1_le D M0 hm
    calc 2 * D * δ * paramT1 (S1 m) (L0 m) (L1 m)
        ≤ 2 * D * δ * ((8 * D ^ 2 + 132 * M0) * m ^ 9) := Nat.mul_le_mul_left _ hT
      _ = 2 * D * δ * (8 * D ^ 2 + 132 * M0) * m ^ 9 := by ring
      _ ≤ C1 * m ^ 9 := Nat.mul_le_mul_right _ (by dsimp [C1]; omega)
  have hlenB : EBN 9 (fun m => D.factorial *
      (paramN1 δ (S1 m) (L0 m) (L1 m) ^ 2 * wordLen1 D h (S1 m) (L0 m) (L1 m) ^ 2) ^ D) :=
    ebn_mul (ebn_const 9 _) (ebn_pow (ebn_mul (ebn_pow
      (ebn_poly (by norm_num : 1 ≤ 9) _ 73 fun m hm => paramN1_model1_le hD δ M0 hm) 2)
      (ebn_pow (ebn_model1_wordLen D h M0) 2)) D)
  exact bivar_ebn_to_poly_seq (by norm_num : 1 ≤ 9) (by norm_num : 9 < 55) hstep
    C1 hC1pos hdegB hlenB (ebn_model1_finalNat hD δ h Θn Xn Yn ρn M0)

/-- **Unified Model 1 `3 ≤ Algebra.trdeg ℚ K` Theorem (`G_a × G_m^{12}`, `11 × 12`, `σ = 9, E = 55`):**
works for ANY `α ∈ K` with a degree-3 measure `HasPolyTranscendenceMeasureGenExp α A_d A_H B`
(`1 ≤ A_d + A_H ≤ 3`, since `2 * 3 * 9 = 54 < 55`), covering `e`, `π`, `log 2`, and `2^√2`. -/
theorem three_le_trdeg_ga_gm_11_12_of_measure_deg3 (K : IntermediateField ℚ ℂ)
    {α : ℂ} (hαK : α ∈ K) (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K)
    {A_d A_H B : ℕ} (hmeas : HasPolyTranscendenceMeasureGenExp α A_d A_H B)
    (hA_pos : 1 ≤ A_d + A_H) (hA_le : A_d + A_H ≤ 3)
    {x : Fin 11 → ℂ} {y : Fin 12 → ℂ} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hxK : ∀ i, x i ∈ K) (hgrid : ∀ i j, Complex.exp (x i * y j) ∈ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K := by
  refine three_le_trdeg_of_poly_measure_gen_exp_and_bivar_engine K hαK htr2 hmeas
    (σ := 9) (E := 55) (by norm_num) hA_pos (by nlinarith) ?_
  intro β _hβK hαβ halgK
  exact bivar_ga_gm_11_12_exists_small_poly_seq hαβ hx hy
    (fun i => halgK (x i) (hxK i)) (fun i j => halgK _ (hgrid i j))

/-- Variant of `three_le_trdeg_ga_gm_11_12_of_measure_deg3` taking `HasPolyTranscendenceMeasureExp α A B`
(`A ≤ 2`, e.g. Cijsouw `e` or effective `π` / `log 2`). -/
theorem three_le_trdeg_ga_gm_11_12_of_measure_exp_deg2 (K : IntermediateField ℚ ℂ)
    {α : ℂ} (hαK : α ∈ K) (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K)
    {A B : ℕ} (hmeas : HasPolyTranscendenceMeasureExp α A B) (hA : A ≤ 2)
    {x : Fin 11 → ℂ} {y : Fin 12 → ℂ} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hxK : ∀ i, x i ∈ K) (hgrid : ∀ i j, Complex.exp (x i * y j) ∈ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K :=
  three_le_trdeg_ga_gm_11_12_of_measure_deg3 K hαK htr2
    (hasPolyTranscendenceMeasureGenExp_of_exp hmeas) (by omega) (by omega) hx hy hxK hgrid

end Model1GaGm12

/-! ## Section 2: Model 2 — Bivariate `G_a^2 × G_m^{10}` (`11 × 10`, with derivatives, `σ = 15, E = 91`) -/

section Model2Ga2Gm10

/-- Derivative word `dval (s · x) (μ · y) t l * ∏_{i, j} E_{i, j}^{s_i μ_j}` for the
`11 × 10` `G_a^2 × G_m^{10}` grid with multiplicities `t < T0`. -/
noncomputable def dword2 (x : Fin 11 → ℂ) (y : Fin 10 → ℂ) (E : Fin 11 → Fin 10 → ℂ)
    (t : ℕ) (s : Fin 11 → ℕ) (l : ℕ) (μ : Fin 10 → ℕ) : ℂ :=
  dval (vecDot x s) (vecDot y μ) t l * ∏ q : Fin 11 × Fin 10, E q.1 q.2 ^ (s q.1 * μ q.2)

theorem iteratedDeriv_auxFunBiv_vecDot2 {α β : ℂ} (x : Fin 11 → ℂ) (y : Fin 10 → ℂ)
    {L0 L1 : ℕ} (p : Fin (L0 + 1) × (Fin 10 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ))
    (t : ℕ) (s : Fin 11 → ℕ) :
    iteratedDeriv t (auxFunBiv α β y p) (vecDot x s) =
      ∑ lam : Fin (L0 + 1) × (Fin 10 → Fin (L1 + 1)),
        bivarEval α β (p lam) * dword2 x y (fun i j => Complex.exp (x i * y j))
          t s lam.1 (fun j => (lam.2 j : ℕ)) := by
  rw [iteratedDeriv_auxFunBiv]
  refine Finset.sum_congr rfl fun lam _ => ?_
  unfold dword2
  rw [exp_vecDot_mul_vecDot]

/-- Bivariate `T`-parameter `paramT2 = L0 + T0 + 110 * S * L1` (`σ = 15`). -/
def paramT2 (S L0 L1 T0 : ℕ) : ℕ := L0 + T0 + 110 * S * L1

theorem paramT2_mono {S₀ S₁ : ℕ} (hS : S₀ ≤ S₁) (L0 L1 T0 : ℕ) :
    paramT2 S₀ L0 L1 T0 ≤ paramT2 S₁ L0 L1 T0 := by
  unfold paramT2
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)) _

/-- Bivariate `wordLen2` for `dword2`. -/
def wordLen2 (D h S L0 L1 T0 : ℕ) : ℕ :=
  D * ((h ^ (L0 + T0)) * ((10 * D * L1 * h + L0 * h ^ 2) ^ T0 * (11 * D * S * h) ^ L0)) *
    (D ^ 110 * (D * h) ^ (110 * S * L1))

theorem wordLen2_mono {D h S₀ S₁ : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) (hS : S₀ ≤ S₁) (L0 L1 T0 : ℕ) :
    wordLen2 D h S₀ L0 L1 T0 ≤ wordLen2 D h S₁ L0 L1 T0 := by
  unfold wordLen2
  refine Nat.mul_le_mul
    (Nat.mul_le_mul_left D (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right h (Nat.mul_le_mul_left (11 * D) hS)) L0))))
    (Nat.mul_le_mul_left (D ^ 110) (Nat.pow_le_pow_right (Nat.mul_pos hD hh)
      (Nat.mul_le_mul_right L1 (Nat.mul_le_mul_left 110 hS))))

theorem one_le_wordLen2 {D h S L1 : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) (hS : 1 ≤ S) (hL1 : 1 ≤ L1)
    (L0 T0 : ℕ) : 1 ≤ wordLen2 D h S L0 L1 T0 := by
  unfold wordLen2
  have h1 : 0 < 10 * D * L1 * h + L0 * h ^ 2 := by positivity
  have h2 : 0 < 11 * D * S * h := by positivity
  have h3 : 0 < D * h := by positivity
  exact Nat.succ_le_of_lt (by positivity)

/-- **Bivariate Multiplication Table for `dword2`** (`G_a^2 × G_m^{10}` with derivatives). -/
theorem rep_dword2 {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)}
    {δ h S L0 L1 T0 : ℕ} {x : Fin 11 → ℂ} {y : Fin 10 → ℂ} {E : Fin 11 → Fin 10 → ℂ}
    (hx : ∀ i, BivarRep α β ω b 1 δ h (x i))
    (hy : ∀ j, BivarRep α β ω b 1 δ h (y j))
    (hE : ∀ i j, BivarRep α β ω b 1 δ h (E i j))
    (hbdx : degX b ≤ δ) (hbdy : degY b ≤ δ) (hbh : bivarLen b ≤ h) (hh : 1 ≤ h)
    (hD : 1 ≤ D) (hS : 1 ≤ S) (hL1 : 1 ≤ L1)
    {t : ℕ} {s : Fin 11 → ℕ} {l : ℕ} {μ : Fin 10 → ℕ}
    (ht : t ≤ T0) (hs : ∀ i, s i ≤ S) (hl : l ≤ L0) (hμ : ∀ j, μ j ≤ L1) :
    BivarRep α β ω b (paramT2 S L0 L1 T0) (δ * paramT2 S L0 L1 T0) (wordLen2 D h S L0 L1 T0)
      (dword2 x y E t s l μ) := by
  have hgpt : BivarRep α β ω b 1 δ (11 * S * h) (vecDot x s) := bivarRep_vecDot hx hs
  have hfreq : BivarRep α β ω b 1 δ (10 * L1 * h) (vecDot y μ) := bivarRep_vecDot hy hμ
  have hz1 : 1 ≤ 11 * S * h := Nat.mul_pos (Nat.mul_pos (by decide) hS) hh
  have hdval := bivarRep_dval hgpt hfreq hbdx hbdy hbh hh hD hz1 t l hl
  obtain ⟨pd, hpd⟩ := Nat.exists_eq_add_of_le (show l + t ≤ L0 + T0 by omega)
  have hdval_pad : BivarRep α β ω b (L0 + T0) (δ * (L0 + T0))
      (h ^ (L0 + T0) * ((10 * D * L1 * h + L0 * h ^ 2) ^ T0 * (11 * D * S * h) ^ L0))
      (dval (vecDot x s) (vecDot y μ) t l) := by
    have hp := hdval.pad pd
    rw [← hpd] at hp
    refine hp.mono ?_ ?_
    · calc pd * max (degX b) (degY b) + δ * (l + t)
          ≤ pd * δ + δ * (l + t) := Nat.add_le_add_right (Nat.mul_le_mul_left pd (max_le hbdx hbdy)) _
        _ = δ * (l + t + pd) := by ring
        _ = δ * (L0 + T0) := by rw [← hpd]
    · have hbase1 : bivarLen b ^ pd ≤ h ^ (L0 + T0) :=
        (Nat.pow_le_pow_left hbh pd).trans (Nat.pow_le_pow_right hh (by omega))
      have hbase2 : D * (10 * L1 * h) + L0 * h ^ 2 ≤ 10 * D * L1 * h + L0 * h ^ 2 := by
        nlinarith
      have hDz : 1 ≤ D * (11 * S * h) := Nat.mul_pos hD hz1
      have hpow_t : (D * (10 * L1 * h) + L0 * h ^ 2) ^ t ≤
          (10 * D * L1 * h + L0 * h ^ 2) ^ T0 :=
        (Nat.pow_le_pow_left hbase2 t).trans
          (Nat.pow_le_pow_right (by positivity) ht)
      have hpow_l : (D * (11 * S * h)) ^ l ≤ (11 * D * S * h) ^ L0 := by
        calc (D * (11 * S * h)) ^ l ≤ (D * (11 * S * h)) ^ L0 := Nat.pow_le_pow_right hDz hl
          _ = (11 * D * S * h) ^ L0 := by congr 1; ring
      exact Nat.mul_le_mul hbase1 (Nat.mul_le_mul hpow_t hpow_l)
  have hprod_pad := bivarRep_exp_prod hE hbdx hbdy hbh hD hs hμ
  have h110 : 11 * 10 = 110 := by decide
  rw [h110] at hprod_pad
  have hmul := hdval_pad.mul hprod_pad
  have hd_eq : δ * (L0 + T0) + δ * (110 * S * L1) = δ * paramT2 S L0 L1 T0 := by
    unfold paramT2; ring
  have hT_eq : L0 + T0 + 110 * S * L1 = paramT2 S L0 L1 T0 := rfl
  have hn_eq : D * (h ^ (L0 + T0) * ((10 * D * L1 * h + L0 * h ^ 2) ^ T0 * (11 * D * S * h) ^ L0) *
      (D ^ 110 * (D * h) ^ (110 * S * L1))) = wordLen2 D h S L0 L1 T0 := by
    unfold wordLen2
    ring
  rw [hT_eq, hd_eq, hn_eq] at hmul
  exact hmul

/-- Combined parameter `paramN2`. -/
def paramN2 (δ S L0 L1 T0 : ℕ) : ℕ :=
  (L0 + 1) * (L1 + 1) ^ 10 * (δ * paramT2 S L0 L1 T0 + 1) ^ 2

theorem paramN2_mono {δ S₀ S₁ : ℕ} (hS : S₀ ≤ S₁) (L0 L1 T0 : ℕ) :
    paramN2 δ S₀ L0 L1 T0 ≤ paramN2 δ S₁ L0 L1 T0 := by
  unfold paramN2
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)
  exact Nat.succ_le_succ (Nat.mul_le_mul_left δ (paramT2_mono hS L0 L1 T0))

/-- Single-step polynomial bound `finalNat2` for Model 2 (`G_a^2 × G_m^{10}`). -/
def finalNat2 (D δ h Θn Xn Yn ρn S L0 L1 T0 : ℕ) : ℕ :=
  (h * Θn ^ (2 * δ)) ^ paramT2 S L0 L1 T0 *
    ((T0 ^ T0 * (paramN2 δ S L0 L1 T0 ^ 2 * wordLen2 D h S L0 L1 T0 *
        Θn ^ (2 * δ * paramT2 S L0 L1 T0) * (5 * (S * Xn + 1)) ^ L0 *
        3 ^ (5 * (S * Xn + 1) * L1 * Yn))) *
      (D.factorial * (paramN2 δ S L0 L1 T0 ^ 2 * wordLen2 D h S L0 L1 T0 ^ 2) ^ D *
        Θn ^ (4 * D * δ * paramT2 S L0 L1 T0) * ρn))

private theorem model2_analytic_tail {D δ h Θn Xn Yn ρn S0 S1 L0 L1 T0 t1 Lp G : ℕ}
    {pNorm bNorm xiNorm Bc : ℝ}
    (hbNorm0 : 0 ≤ bNorm) (hxiNorm0 : 0 ≤ xiNorm) (hΘ1 : 1 ≤ Θn) (hT0 : 1 ≤ T0) (ht1 : t1 < T0)
    (hT01 : paramT2 S0 L0 L1 T0 ≤ paramT2 S1 L0 L1 T0)
    (hN01 : paramN2 δ S0 L0 L1 T0 ≤ paramN2 δ S1 L0 L1 T0)
    (hB01 : wordLen2 D h S0 L0 L1 T0 ≤ wordLen2 D h S1 L0 L1 T0)
    (hLp : Lp = (δ * paramT2 S0 L0 L1 T0 + 1) ^ 2 *
      ((L0 + 1) * (L1 + 1) ^ 10 * (δ * paramT2 S0 L0 L1 T0 + 1) ^ 2 * wordLen2 D h S0 L0 L1 T0))
    (hG : G = D.factorial * ((L0 + 1) * (L1 + 1) ^ 10 * (Lp * wordLen2 D h S1 L0 L1 T0)) ^ D)
    (hF_le : (L0 + 1) * (L1 + 1) ^ 10 * (Lp * wordLen2 D h S1 L0 L1 T0) ≤
      paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 ^ 2)
    (hdM_le : D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0) ≤
      2 * D * δ * paramT2 S1 L0 L1 T0)
    (h2 : pNorm ≤ bNorm ^ paramT2 S1 L0 L1 T0 * xiNorm * ((G : ℝ) *
      (Θn : ℝ) ^ (2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)) * (ρn : ℝ)))
    (hbnorm : bNorm ≤ ((h * Θn ^ (2 * δ) : ℕ) : ℝ))
    (hBc0 : 0 ≤ Bc)
    (hBc : Bc = (((L0 + 1) * (L1 + 1) ^ 10 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT2 S0 L0 L1 T0))) *
      (5 * ((S1 : ℝ) * (Xn : ℝ) + 1)) ^ L0 *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ) + 1))))
    (hsch : xiNorm * 2 ^ (S0 ^ 11 * T0) ≤ (t1.factorial : ℝ) * Bc) :
    pNorm * 2 ^ (S0 ^ 11 * T0) ≤ (finalNat2 D δ h Θn Xn Yn ρn S1 L0 L1 T0 : ℝ) := by
  have hexp := exp_mul_five_le L1 Yn S1 Xn
  have hBc_le : Bc ≤ ((paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 *
      Θn ^ (2 * δ * paramT2 S1 L0 L1 T0) * (5 * (S1 * Xn + 1)) ^ L0 *
      3 ^ (5 * (S1 * Xn + 1) * L1 * Yn) : ℕ) : ℝ) := by
    have hnat : (L0 + 1) * (L1 + 1) ^ 10 * Lp * Θn ^ (2 * (δ * paramT2 S0 L0 L1 T0)) *
        (5 * (S1 * Xn + 1)) ^ L0 ≤
        paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 * Θn ^ (2 * δ * paramT2 S1 L0 L1 T0) *
          (5 * (S1 * Xn + 1)) ^ L0 := by
      have e : (L0 + 1) * (L1 + 1) ^ 10 * Lp =
          paramN2 δ S0 L0 L1 T0 ^ 2 * wordLen2 D h S0 L0 L1 T0 := by
        rw [hLp]; unfold paramN2; ring
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) hB01)
        (Nat.pow_le_pow_right hΘ1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left δ hT01))))
    have hcast : (((L0 + 1) * (L1 + 1) ^ 10 : ℕ) : ℝ) *
        ((Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT2 S0 L0 L1 T0))) *
        (5 * ((S1 : ℝ) * (Xn : ℝ) + 1)) ^ L0 =
        (((L0 + 1) * (L1 + 1) ^ 10 * Lp * Θn ^ (2 * (δ * paramT2 S0 L0 L1 T0)) *
          (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hBc, hcast]
    have hnat' : (((L0 + 1) * (L1 + 1) ^ 10 * Lp * Θn ^ (2 * (δ * paramT2 S0 L0 L1 T0)) *
        (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) ≤
        ((paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 * Θn ^ (2 * δ * paramT2 S1 L0 L1 T0) *
          (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (((L0 + 1) * (L1 + 1) ^ 10 * Lp * Θn ^ (2 * (δ * paramT2 S0 L0 L1 T0)) *
            (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) *
          Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ) + 1)))
        ≤ ((paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 * Θn ^ (2 * δ * paramT2 S1 L0 L1 T0) *
            (5 * (S1 * Xn + 1)) ^ L0 : ℕ) : ℝ) *
          ((3 ^ (5 * (S1 * Xn + 1) * L1 * Yn) : ℕ) : ℝ) :=
          mul_le_mul hnat' hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = ((paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 * Θn ^ (2 * δ * paramT2 S1 L0 L1 T0) *
            (5 * (S1 * Xn + 1)) ^ L0 * 3 ^ (5 * (S1 * Xn + 1) * L1 * Yn) : ℕ) : ℝ) :=
          (Nat.cast_mul _ _).symm
  have hfact : (t1.factorial : ℝ) ≤ ((T0 ^ T0 : ℕ) : ℝ) := by
    have h3 : t1.factorial ≤ T0 ^ T0 :=
      (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left ht1.le _).trans
        (Nat.pow_le_pow_right hT0 ht1.le))
    exact_mod_cast h3
  have hξ_le : xiNorm * 2 ^ (S0 ^ 11 * T0) ≤ ((T0 ^ T0 * (paramN2 δ S1 L0 L1 T0 ^ 2 *
      wordLen2 D h S1 L0 L1 T0 * Θn ^ (2 * δ * paramT2 S1 L0 L1 T0) * (5 * (S1 * Xn + 1)) ^ L0 *
      3 ^ (5 * (S1 * Xn + 1) * L1 * Yn)) : ℕ) : ℝ) :=
    (hsch.trans (mul_le_mul hfact hBc_le hBc0 (Nat.cast_nonneg _))).trans_eq
      (Nat.cast_mul _ _).symm
  have hG_le : (G : ℝ) * (Θn : ℝ) ^ (2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)) *
        (ρn : ℝ) ≤
      ((D.factorial * (paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 ^ 2) ^ D *
        Θn ^ (4 * D * δ * paramT2 S1 L0 L1 T0) * ρn : ℕ) : ℝ) := by
    have hdM2 : 2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0) ≤
        4 * D * δ * paramT2 S1 L0 L1 T0 := by
      calc 2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)
          = 2 * (D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)) := by ring
        _ ≤ 2 * (2 * D * δ * paramT2 S1 L0 L1 T0) := Nat.mul_le_mul_left 2 hdM_le
        _ = 4 * D * δ * paramT2 S1 L0 L1 T0 := by ring
    have hnat : G * Θn ^ (2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)) * ρn ≤
        D.factorial * (paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 ^ 2) ^ D *
          Θn ^ (4 * D * δ * paramT2 S1 L0 L1 T0) * ρn := by
      rw [hG]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D))
        (Nat.pow_le_pow_right hΘ1 hdM2))
    exact_mod_cast hnat
  have hbnorm_pow : bNorm ^ paramT2 S1 L0 L1 T0 ≤
      (((h * Θn ^ (2 * δ)) ^ paramT2 S1 L0 L1 T0 : ℕ) : ℝ) := by
    refine (pow_le_pow_left₀ hbNorm0 hbnorm _).trans_eq ?_
    rw [Nat.cast_pow]
  calc pNorm * 2 ^ (S0 ^ 11 * T0)
      ≤ (bNorm ^ paramT2 S1 L0 L1 T0 * xiNorm * ((G : ℝ) *
          (Θn : ℝ) ^ (2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)) * (ρn : ℝ))) *
          2 ^ (S0 ^ 11 * T0) := mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) _)
    _ = bNorm ^ paramT2 S1 L0 L1 T0 * (xiNorm * 2 ^ (S0 ^ 11 * T0)) * ((G : ℝ) *
          (Θn : ℝ) ^ (2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)) * (ρn : ℝ)) := by
        ring
    _ ≤ (((h * Θn ^ (2 * δ)) ^ paramT2 S1 L0 L1 T0 : ℕ) : ℝ) *
          ((T0 ^ T0 * (paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 *
            Θn ^ (2 * δ * paramT2 S1 L0 L1 T0) * (5 * (S1 * Xn + 1)) ^ L0 *
            3 ^ (5 * (S1 * Xn + 1) * L1 * Yn)) : ℕ) : ℝ) *
          ((D.factorial * (paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 ^ 2) ^ D *
            Θn ^ (4 * D * δ * paramT2 S1 L0 L1 T0) * ρn : ℕ) : ℝ) := by
        refine mul_le_mul (mul_le_mul hbnorm_pow
          hξ_le (mul_nonneg hxiNorm0 (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
          hG_le (by positivity) (by positivity)
    _ = (finalNat2 D δ h Θn Xn Yn ρn S1 L0 L1 T0 : ℝ) := by
        rw [mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul]
        rfl

/-- **One step of Model 2 (`G_a^2 × G_m^{10}`, `11 × 10`, with derivatives `t < T0`).** -/
theorem model2_core_step {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {x : Fin 11 → ℂ} {y : Fin 10 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)} (hb : b ≠ 0)
    (hω : ∀ q : Fin D → Polynomial (Polynomial ℤ), ∑ i, bivarEval α β (q i) * ω i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hbdx : degX b ≤ δ) (hbdy : degY b ≤ δ) (hbh : bivarLen b ≤ h) (hh : 1 ≤ h)
    (hgx : ∀ i, BivarRep α β ω b 1 δ h (x i))
    (hgy : ∀ j, BivarRep α β ω b 1 δ h (y j))
    (hgE : ∀ i j, BivarRep α β ω b 1 δ h (Complex.exp (x i * y j)))
    {Θn Xn Yn ρn : ℕ} (hΘ1 : 1 ≤ Θn) (hα : ‖α‖ ≤ Θn) (hβ : ‖β‖ ≤ Θn)
    (hX : ∑ i, ‖x i‖ ≤ Xn) (hY : ∑ j, ‖y j‖ ≤ Yn) (k0 : Fin D)
    (hρ : ∑ j, ‖ω j‖ ≤ ρn * ‖ω k0‖)
    {S0 S1 L0 L1 T0 : ℕ} (hS0 : 1 ≤ S0) (hS01 : S0 ≤ S1) (hL1 : 1 ≤ L1) (hT0 : 1 ≤ T0)
    (hcount : 2 * (T0 * S0 ^ 11 * D ^ 2 * (2 * (δ * paramT2 S0 L0 L1 T0) + 1) ^ 2) ≤
      (L0 + 1) * (L1 + 1) ^ 10 * (δ * paramT2 S0 L0 L1 T0 + 1) ^ 2)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 10 * (L0 + 1) : ℕ) : ℝ) +
      9 * (S1 * Xn) * (L1 * Yn) < (T0 : ℝ) * (S1 : ℝ) ^ 11) :
    ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
      degX P ≤ 2 * D * δ * paramT2 S1 L0 L1 T0 ∧
      degY P ≤ 2 * D * δ * paramT2 S1 L0 L1 T0 ∧
      bivarLen P ≤ D.factorial * (paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 ^ 2) ^ D ∧
      ‖bivarEval α β P‖ * 2 ^ (S0 ^ 11 * T0) ≤ (finalNat2 D δ h Θn Xn Yn ρn S1 L0 L1 T0 : ℝ) := by
  classical
  have hS1 : 1 ≤ S1 := hS0.trans hS01
  have hT01 := paramT2_mono hS01 L0 L1 T0
  have hN01 := paramN2_mono (δ := δ) hS01 L0 L1 T0
  have hB01 := wordLen2_mono hD hh hS01 L0 L1 T0
  have hB0 := one_le_wordLen2 hD hh hS0 hL1 L0 T0
  have hB1 := one_le_wordLen2 hD hh hS1 hL1 L0 T0
  have hωk : ω k0 ≠ 0 := bivar_omega_ne_zero hω k0
  have hbEval : bivarEval α β b ≠ 0 := PiTower.Round8BivarSiegelGmGeneral.bivarEval_ne_zero_of_algIndep hind hb
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  -- Step 1: Bivariate Siegel step on `[0, T0) × [0, S0)^11`
  have hw0 : ∀ (e : Fin T0 × (Fin 11 → Fin S0)) (lam : Fin (L0 + 1) × (Fin 10 → Fin (L1 + 1))),
      BivarRep α β ω b (paramT2 S0 L0 L1 T0) (δ * paramT2 S0 L0 L1 T0) (wordLen2 D h S0 L0 L1 T0)
        (dword2 x y (fun i j => Complex.exp (x i * y j)) (e.1 : ℕ) (fun i => (e.2 i : ℕ))
          lam.1 (fun j => (lam.2 j : ℕ))) :=
    fun e lam => rep_dword2 hgx hgy hgE hbdx hbdy hbh hh hD hS0 hL1 e.1.isLt.le
      (fun i => (e.2 i).isLt.le) (Nat.lt_succ_iff.mp lam.1.isLt)
      (fun j => Nat.lt_succ_iff.mp (lam.2 j).isLt)
  have hcardι : Fintype.card (Fin T0 × (Fin 11 → Fin S0)) = T0 * S0 ^ 11 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcardκ : Fintype.card (Fin (L0 + 1) × (Fin 10 → Fin (L1 + 1))) =
      (L0 + 1) * (L1 + 1) ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hι1 : 1 ≤ Fintype.card (Fin T0 × (Fin 11 → Fin S0)) := by
    rw [hcardι]
    exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨p, hpne, hpdx, hpdy, hplen, hpzero⟩ := bivar_siegel_step_gen
    (fun (e : Fin T0 × (Fin 11 → Fin S0)) (lam : Fin (L0 + 1) × (Fin 10 → Fin (L1 + 1))) =>
      dword2 x y (fun i j => Complex.exp (x i * y j)) (e.1 : ℕ) (fun i => (e.2 i : ℕ))
        lam.1 (fun j => (lam.2 j : ℕ)))
    hw0 hι1 hD hB0 (by rw [hcardι, hcardκ]; exact hcount)
  rw [hcardκ] at hplen
  -- Step 2: Vanishing to order `T0` on `[0, S0)^11`
  have hzero : ∀ (t : Fin T0) (s : Fin 11 → Fin S0),
      iteratedDeriv (t : ℕ) (auxFunBiv α β y p) (vecDot x (fun i => (s i : ℕ))) = 0 := by
    intro t s
    rw [iteratedDeriv_auxFunBiv_vecDot2]
    have h1 := hpzero (t, s) k0
    have h2 := (mul_eq_zero.mp h1).resolve_right hωk
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hbEval)
  -- Step 3: Nonvanishing derivative on `[0, S1)^11 × [0, T0)`
  obtain ⟨t1, s1, hs1⟩ := exists_deriv_bivar_grid_ne_zero hind hx hy hpne hX hY htij
  -- Step 4: Schwarz–Cauchy derivative bound
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℕ, Lp = (δ * paramT2 S0 L0 L1 T0 + 1) ^ 2 *
      ((L0 + 1) * (L1 + 1) ^ 10 * (δ * paramT2 S0 L0 L1 T0 + 1) ^ 2 * wordLen2 D h S0 L0 L1 T0) :=
    ⟨_, rfl⟩
  rw [← hLp] at hplen
  have hpnorm : ∀ lam, ‖bivarEval α β (p lam)‖ ≤
      (Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT2 S0 L0 L1 T0)) := by
    intro lam
    have hsumdeg : (Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S0 L0 L1 T0) =
        (Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT2 S0 L0 L1 T0)) := by
      congr 2; ring
    rw [← hsumdeg]
    exact (norm_bivarEval_le_bivarLen α β (p lam) hΘ1' hα hβ (hpdx lam) (hpdy lam)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hplen lam) (by positivity))
  have hRm : (1 : ℝ) ≤ 5 * ((S1 : ℝ) * (Xn : ℝ) + 1) := by
    have hSX : (0 : ℝ) ≤ (S1 : ℝ) * (Xn : ℝ) := by positivity
    linarith
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (((L0 + 1) * (L1 + 1) ^ 10 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (2 * (δ * paramT2 S0 L0 L1 T0))) *
      (5 * ((S1 : ℝ) * (Xn : ℝ) + 1)) ^ L0 *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ) + 1))) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hcirc : ∀ w : ℂ, ‖w‖ = 5 * ((S1 : ℝ) * (Xn : ℝ) + 1) → ‖auxFunBiv α β y p w‖ ≤ Bc := by
    intro w hw
    rw [hBc]
    exact norm_auxFunBiv_le hpnorm hRm hY (le_of_eq hw)
  have hsch := deriv_bivar_grid_bound hx hS01 hX hzero hBc0 hcirc (t1 : ℕ) s1
  -- Step 5: `BivarRep` multiplication table for `ξ`
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ,
      ξ = iteratedDeriv (t1 : ℕ) (auxFunBiv α β y p) (vecDot x (fun i => (s1 i : ℕ))) := ⟨_, rfl⟩
  rw [← hξdef] at hsch hs1
  have hξrep : BivarRep α β ω b (paramT2 S1 L0 L1 T0)
      (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)
      ((L0 + 1) * (L1 + 1) ^ 10 * (Lp * wordLen2 D h S1 L0 L1 T0)) ξ := by
    rw [hξdef, iteratedDeriv_auxFunBiv_vecDot2]
    have h1 := bivarRep_sum (Finset.univ : Finset (Fin (L0 + 1) × (Fin 10 → Fin (L1 + 1))))
      (fun lam => bivarEval α β (p lam) *
        dword2 x y (fun i j => Complex.exp (x i * y j)) (t1 : ℕ) (fun i => (s1 i : ℕ))
          lam.1 (fun j => (lam.2 j : ℕ)))
      (T := paramT2 S1 L0 L1 T0) (d := δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)
      (h := Lp * wordLen2 D h S1 L0 L1 T0)
      (fun lam _ => ((rep_dword2 hgx hgy hgE hbdx hbdy hbh hh hD hS1 hL1 t1.isLt.le
        (fun i => (s1 i).isLt.le) (Nat.lt_succ_iff.mp lam.1.isLt)
        (fun j => Nat.lt_succ_iff.mp (lam.2 j).isLt)).poly_mul (p lam)).mono
        (Nat.add_le_add_right (max_le (hpdx lam) (hpdy lam)) _)
        (Nat.mul_le_mul_right _ (hplen lam)))
    have hcard : (Finset.univ : Finset (Fin (L0 + 1) × (Fin 10 → Fin (L1 + 1)))).card =
        (L0 + 1) * (L1 + 1) ^ 10 := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at h1
    exact h1
  -- Step 6: Bivariate norm step
  have hLp1 : 1 ≤ Lp := by
    rw [hLp]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L0 + 1) * (L1 + 1) ^ 10 * (Lp * wordLen2 D h S1 L0 L1 T0) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdx, hPdy, hPlen, hPnorm⟩ :=
    bivar_norm_step hind hb hω hhF hs1 hξrep hΘ1' hα hβ k0
  have hF_le : (L0 + 1) * (L1 + 1) ^ 10 * (Lp * wordLen2 D h S1 L0 L1 T0) ≤
      paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 ^ 2 := by
    have e : (L0 + 1) * (L1 + 1) ^ 10 * (Lp * wordLen2 D h S1 L0 L1 T0) =
        paramN2 δ S0 L0 L1 T0 ^ 2 * (wordLen2 D h S0 L0 L1 T0 * wordLen2 D h S1 L0 L1 T0) := by
      rw [hLp]; unfold paramN2; ring
    rw [e]
    calc paramN2 δ S0 L0 L1 T0 ^ 2 * (wordLen2 D h S0 L0 L1 T0 * wordLen2 D h S1 L0 L1 T0)
        ≤ paramN2 δ S1 L0 L1 T0 ^ 2 * (wordLen2 D h S1 L0 L1 T0 * wordLen2 D h S1 L0 L1 T0) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) (Nat.mul_le_mul_right _ hB01)
      _ = paramN2 δ S1 L0 L1 T0 ^ 2 * wordLen2 D h S1 L0 L1 T0 ^ 2 := by ring
  have hdM_le : D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0) ≤
      2 * D * δ * paramT2 S1 L0 L1 T0 := by
    calc D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)
        ≤ D * (δ * paramT2 S1 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT01) _)
      _ = 2 * D * δ * paramT2 S1 L0 L1 T0 := by ring
  refine ⟨P, hPne, hPdx.trans hdM_le, hPdy.trans hdM_le,
    hPlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D)), ?_⟩
  have hωpos : 0 < ‖ω k0‖ := norm_pos_iff.mpr hωk
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = D.factorial *
      ((L0 + 1) * (L1 + 1) ^ 10 * (Lp * wordLen2 D h S1 L0 L1 T0)) ^ D := ⟨_, rfl⟩
  rw [← hG] at hPnorm
  have h1 : ‖bivarEval α β P‖ * ‖ω k0‖ ≤
      (‖bivarEval α β b‖ ^ paramT2 S1 L0 L1 T0 * ‖ξ‖ * ((G : ℝ) *
        (Θn : ℝ) ^ (2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)) * (ρn : ℝ))) *
        ‖ω k0‖ := by
    calc ‖bivarEval α β P‖ * ‖ω k0‖
        ≤ ‖bivarEval α β b‖ ^ paramT2 S1 L0 L1 T0 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)) * ∑ j, ‖ω j‖) :=
          hPnorm
      _ ≤ ‖bivarEval α β b‖ ^ paramT2 S1 L0 L1 T0 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (2 * D * (δ * paramT2 S0 L0 L1 T0 + δ * paramT2 S1 L0 L1 T0)) *
            ((ρn : ℝ) * ‖ω k0‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity)) (by positivity)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_right h1 hωpos
  have hbnorm : ‖bivarEval α β b‖ ≤ ((h * Θn ^ (2 * δ) : ℕ) : ℝ) := by
    have h1 := norm_bivarEval_le_bivarLen α β b hΘ1' hα hβ hbdx hbdy
    have h2 : (bivarLen b : ℝ) * (Θn : ℝ) ^ (δ + δ) ≤ ((h * Θn ^ (2 * δ) : ℕ) : ℝ) := by
      push_cast
      rw [show δ + δ = 2 * δ by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbh) (by positivity)
    exact h1.trans h2
  exact model2_analytic_tail (norm_nonneg _) (norm_nonneg _) hΘ1 hT0 t1.isLt hT01 hN01 hB01
    hLp hG hF_le hdM_le h2 hbnorm hBc0 hBc hsch

private theorem model2_count_ok {D : ℕ} (_hD : 1 ≤ D) (m t : ℕ) :
    2 * (m ^ 14 * (m ^ 7) ^ 11 * D ^ 2 * (2 * t + 1) ^ 2) ≤
      (8 * D ^ 2 * m ^ 11 + 1) * (m ^ 8 + 1) ^ 10 * (t + 1) ^ 2 := by
  have ht2 : (2 * t + 1) ^ 2 ≤ 4 * (t + 1) ^ 2 := by
    calc (2 * t + 1) ^ 2 ≤ (2 * t + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (t + 1) ^ 2 := by ring
  have hmpow : m ^ 14 * (m ^ 7) ^ 11 = m ^ 11 * (m ^ 8) ^ 10 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hL0 : 8 * D ^ 2 * m ^ 11 ≤ 8 * D ^ 2 * m ^ 11 + 1 := Nat.le_succ _
  have hL1 : (m ^ 8) ^ 10 ≤ (m ^ 8 + 1) ^ 10 := Nat.pow_le_pow_left (Nat.le_succ _) 10
  calc 2 * (m ^ 14 * (m ^ 7) ^ 11 * D ^ 2 * (2 * t + 1) ^ 2)
      ≤ 2 * (m ^ 14 * (m ^ 7) ^ 11 * D ^ 2 * (4 * (t + 1) ^ 2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ ht2)
    _ = (8 * D ^ 2 * m ^ 11) * (m ^ 8) ^ 10 * (t + 1) ^ 2 := by rw [hmpow]; ring
    _ ≤ (8 * D ^ 2 * m ^ 11 + 1) * (m ^ 8 + 1) ^ 10 * (t + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hL0 hL1)

private theorem model2_tijdeman_ok {D : ℕ} (_hD : 1 ≤ D) (Xn Yn : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    let M0 := 5 * 1024 * (8 * D ^ 2 + 1) + 9 * Xn * Yn + 2
    (5 / 2 : ℝ) * ((((m ^ 8 + 1) ^ 10 * (8 * D ^ 2 * m ^ 11 + 1) : ℕ) : ℝ)) +
        9 * (((M0 * m ^ 7 : ℕ) : ℝ) * (Xn : ℝ)) * (((m ^ 8 : ℕ) : ℝ) * (Yn : ℝ)) <
      ((m ^ 14 : ℕ) : ℝ) * (((M0 * m ^ 7 : ℕ) : ℝ)) ^ 11 := by
  intro M0
  have hM1 : 1 ≤ M0 := by dsimp [M0]; omega
  have hconst : 5 * 1024 * (8 * D ^ 2 + 1) + 18 * M0 * Xn * Yn < 2 * M0 ^ 11 := by
    have h2_11 : M0 ^ 2 ≤ M0 ^ 11 := Nat.pow_le_pow_right hM1 (by decide)
    have h4 : M0 ^ 2 = M0 * (5 * 1024 * (8 * D ^ 2 + 1)) + M0 * (9 * Xn * Yn) + 2 * M0 := by
      rw [sq]
      nth_rewrite 2 [show M0 = 5 * 1024 * (8 * D ^ 2 + 1) + 9 * Xn * Yn + 2 from rfl]
      ring
    have hlt2 : 5 * 1024 * (8 * D ^ 2 + 1) + 18 * M0 * Xn * Yn < 2 * M0 ^ 2 := by
      have hle : 5 * 1024 * (8 * D ^ 2 + 1) ≤ M0 * (5 * 1024 * (8 * D ^ 2 + 1)) :=
        Nat.le_mul_of_pos_left _ hM1
      nlinarith
    exact lt_of_lt_of_le hlt2 (Nat.mul_le_mul_left 2 h2_11)
  have hm11 : 1 ≤ m ^ 11 := Nat.one_le_pow _ _ hm
  have hm8 : 1 ≤ m ^ 8 := Nat.one_le_pow _ _ hm
  have hm15_91 : m ^ 15 ≤ m ^ 91 := Nat.pow_le_pow_right hm (by decide)
  have ha1 : (m ^ 8 + 1) ^ 10 ≤ 1024 * m ^ 80 := by
    calc (m ^ 8 + 1) ^ 10 ≤ (2 * m ^ 8) ^ 10 := Nat.pow_le_pow_left (by nlinarith) 10
      _ = 1024 * m ^ 80 := by rw [mul_pow, ← pow_mul]; norm_num
  have ha2 : 8 * D ^ 2 * m ^ 11 + 1 ≤ (8 * D ^ 2 + 1) * m ^ 11 := by nlinarith
  have hprod : (m ^ 8 + 1) ^ 10 * (8 * D ^ 2 * m ^ 11 + 1) ≤ 1024 * (8 * D ^ 2 + 1) * m ^ 91 := by
    calc (m ^ 8 + 1) ^ 10 * (8 * D ^ 2 * m ^ 11 + 1)
        ≤ (1024 * m ^ 80) * ((8 * D ^ 2 + 1) * m ^ 11) := Nat.mul_le_mul ha1 ha2
      _ = 1024 * (8 * D ^ 2 + 1) * (m ^ 80 * m ^ 11) := by ring
      _ = 1024 * (8 * D ^ 2 + 1) * m ^ 91 := by rw [← pow_add]
  have hrhs_pow : m ^ 14 * (M0 * m ^ 7) ^ 11 = M0 ^ 11 * m ^ 91 := by
    rw [mul_pow, ← pow_mul]
    have : m ^ 14 * (M0 ^ 11 * m ^ 77) = M0 ^ 11 * (m ^ 14 * m ^ 77) := by ring
    rw [this, ← pow_add]
  have hnat : 5 * ((m ^ 8 + 1) ^ 10 * (8 * D ^ 2 * m ^ 11 + 1)) +
      18 * (M0 * m ^ 7 * Xn) * (m ^ 8 * Yn) < 2 * (m ^ 14 * (M0 * m ^ 7) ^ 11) := by
    have e : 18 * (M0 * m ^ 7 * Xn) * (m ^ 8 * Yn) = 18 * M0 * Xn * Yn * m ^ 15 := by
      have h78 : m ^ 7 * m ^ 8 = m ^ 15 := by rw [← pow_add]
      calc 18 * (M0 * m ^ 7 * Xn) * (m ^ 8 * Yn) = 18 * M0 * Xn * Yn * (m ^ 7 * m ^ 8) := by ring
        _ = 18 * M0 * Xn * Yn * m ^ 15 := by rw [h78]
    rw [e, hrhs_pow]
    calc 5 * ((m ^ 8 + 1) ^ 10 * (8 * D ^ 2 * m ^ 11 + 1)) + 18 * M0 * Xn * Yn * m ^ 15
        ≤ 5 * (1024 * (8 * D ^ 2 + 1) * m ^ 91) + 18 * M0 * Xn * Yn * m ^ 91 :=
          Nat.add_le_add (Nat.mul_le_mul_left 5 hprod) (Nat.mul_le_mul_left _ hm15_91)
      _ = (5 * 1024 * (8 * D ^ 2 + 1) + 18 * M0 * Xn * Yn) * m ^ 91 := by ring
      _ < (2 * M0 ^ 11) * m ^ 91 := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 * (M0 ^ 11 * m ^ 91) := by ring
  have hreal : (5 : ℝ) * ((((m ^ 8 + 1) ^ 10 * (8 * D ^ 2 * m ^ 11 + 1) : ℕ) : ℝ)) +
      18 * (((M0 * m ^ 7 : ℕ) : ℝ) * (Xn : ℝ)) * (((m ^ 8 : ℕ) : ℝ) * (Yn : ℝ)) <
      2 * (((m ^ 14 : ℕ) : ℝ) * (((M0 * m ^ 7 : ℕ) : ℝ)) ^ 11) := by
    exact_mod_cast hnat
  linarith

private theorem paramT2_model2_le (D M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    paramT2 (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14) ≤
      (8 * D ^ 2 + 1 + 110 * M0) * m ^ 15 := by
  unfold paramT2
  have hm11 : m ^ 11 ≤ m ^ 15 := Nat.pow_le_pow_right hm (by decide)
  have hm14 : m ^ 14 ≤ m ^ 15 := Nat.pow_le_pow_right hm (by decide)
  have hm78 : m ^ 7 * m ^ 8 = m ^ 15 := by rw [← pow_add]
  calc 8 * D ^ 2 * m ^ 11 + m ^ 14 + 110 * (M0 * m ^ 7) * m ^ 8
      ≤ 8 * D ^ 2 * m ^ 15 + m ^ 15 + 110 * M0 * (m ^ 7 * m ^ 8) := by
        nlinarith [Nat.mul_le_mul_left (8 * D ^ 2) hm11]
    _ = (8 * D ^ 2 + 1 + 110 * M0) * m ^ 15 := by rw [hm78]; ring

private theorem paramN2_model2_le (D δ M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    paramN2 δ (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14) ≤
      (8 * D ^ 2 + 1) * 1024 * (δ * (8 * D ^ 2 + 1 + 110 * M0) + 1) ^ 2 * m ^ 121 := by
  unfold paramN2
  have h1 : 8 * D ^ 2 * m ^ 11 + 1 ≤ (8 * D ^ 2 + 1) * m ^ 11 := by
    have : 1 ≤ m ^ 11 := Nat.one_le_pow _ _ hm; nlinarith
  have h2 : (m ^ 8 + 1) ^ 10 ≤ 1024 * m ^ 80 := by
    have : 1 ≤ m ^ 8 := Nat.one_le_pow _ _ hm
    calc (m ^ 8 + 1) ^ 10 ≤ (2 * m ^ 8) ^ 10 := Nat.pow_le_pow_left (by nlinarith) 10
      _ = 1024 * m ^ 80 := by rw [mul_pow, ← pow_mul]; norm_num
  have h3 : (δ * paramT2 (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14) + 1) ^ 2 ≤
      (δ * (8 * D ^ 2 + 1 + 110 * M0) + 1) ^ 2 * m ^ 30 := by
    have hm15 : 1 ≤ m ^ 15 := Nat.one_le_pow _ _ hm
    have ha : δ * paramT2 (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14) + 1 ≤
        (δ * (8 * D ^ 2 + 1 + 110 * M0) + 1) * m ^ 15 := by
      have hT := paramT2_model2_le D M0 hm
      calc δ * paramT2 (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14) + 1
          ≤ δ * ((8 * D ^ 2 + 1 + 110 * M0) * m ^ 15) + m ^ 15 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hT) hm15
        _ = (δ * (8 * D ^ 2 + 1 + 110 * M0) + 1) * m ^ 15 := by ring
    calc (δ * paramT2 (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14) + 1) ^ 2
        ≤ ((δ * (8 * D ^ 2 + 1 + 110 * M0) + 1) * m ^ 15) ^ 2 := Nat.pow_le_pow_left ha 2
      _ = (δ * (8 * D ^ 2 + 1 + 110 * M0) + 1) ^ 2 * m ^ 30 := by rw [mul_pow, ← pow_mul]
  calc (8 * D ^ 2 * m ^ 11 + 1) * (m ^ 8 + 1) ^ 10 *
        (δ * paramT2 (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14) + 1) ^ 2
      ≤ ((8 * D ^ 2 + 1) * m ^ 11) * (1024 * m ^ 80) *
          ((δ * (8 * D ^ 2 + 1 + 110 * M0) + 1) ^ 2 * m ^ 30) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = (8 * D ^ 2 + 1) * 1024 * (δ * (8 * D ^ 2 + 1 + 110 * M0) + 1) ^ 2 *
          (m ^ 11 * m ^ 80 * m ^ 30) := by ring
    _ = _ := by rw [← pow_add, ← pow_add]

private theorem ebn_model2_wordLen (D h M0 : ℕ) :
    EBN 15 (fun m => wordLen2 D h (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14)) := by
  unfold wordLen2
  refine ebn_mul (ebn_mul (ebn_const 15 D) (ebn_mul ?_ (ebn_mul ?_ ?_)))
    (ebn_mul (ebn_const 15 (D ^ 110)) ?_)
  · refine ebn_const_pow 15 h (8 * D ^ 2 + 1) fun m hm => ?_
    have hm11 : m ^ 11 ≤ m ^ 15 := Nat.pow_le_pow_right hm (by decide)
    have hm14 : m ^ 14 ≤ m ^ 15 := Nat.pow_le_pow_right hm (by decide)
    nlinarith
  · refine ebn_poly_pow (by norm_num : 1 ≤ 15) (10 * D * h + 8 * D ^ 2 * h ^ 2) 11 1 14 (by decide)
      (fun m hm => ?_) (fun _ _ => by ring_nf; exact le_rfl)
    have hm8 : m ^ 8 ≤ m ^ 11 := Nat.pow_le_pow_right hm (by decide)
    have hterm : 10 * D * m ^ 8 * h ≤ 10 * D * m ^ 11 * h :=
      Nat.mul_le_mul_right h (Nat.mul_le_mul_left (10 * D) hm8)
    calc 10 * D * m ^ 8 * h + 8 * D ^ 2 * m ^ 11 * h ^ 2
        ≤ 10 * D * m ^ 11 * h + 8 * D ^ 2 * m ^ 11 * h ^ 2 := Nat.add_le_add_right hterm _
      _ = (10 * D * h + 8 * D ^ 2 * h ^ 2) * m ^ 11 := by ring
  · exact ebn_poly_pow (by norm_num : 1 ≤ 15) (11 * D * M0 * h) 7 (8 * D ^ 2) 11 (by decide)
      (fun m _ => le_of_eq (by ring)) (fun _ _ => le_rfl)
  · refine ebn_const_pow 15 (D * h) (110 * M0) fun m _ => le_of_eq ?_
    have hpow : m ^ 7 * m ^ 8 = m ^ 15 := by rw [← pow_add]
    calc 110 * (M0 * m ^ 7) * m ^ 8 = (110 * M0) * (m ^ 7 * m ^ 8) := by ring
      _ = (110 * M0) * m ^ 15 := by rw [hpow]

private theorem ebn_model2_finalNat (D δ h Θn Xn Yn ρn M0 : ℕ) :
    EBN 15 (fun m => finalNat2 D δ h Θn Xn Yn ρn (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14)) := by
  unfold finalNat2
  have hparamN : EBN 15 (fun m => paramN2 δ (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14)) :=
    ebn_poly (by norm_num : 1 ≤ 15) _ 121 fun m hm => paramN2_model2_le D δ M0 hm
  have hword : EBN 15 (fun m => wordLen2 D h (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14)) :=
    ebn_model2_wordLen D h M0
  have hTheta : ∀ k, EBN 15 (fun m =>
      Θn ^ (k * paramT2 (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14))) :=
    fun k => ebn_const_pow 15 Θn (k * (8 * D ^ 2 + 1 + 110 * M0)) fun m hm => by
      calc k * paramT2 (M0 * m ^ 7) (8 * D ^ 2 * m ^ 11) (m ^ 8) (m ^ 14)
          ≤ k * ((8 * D ^ 2 + 1 + 110 * M0) * m ^ 15) :=
            Nat.mul_le_mul_left k (paramT2_model2_le D M0 hm)
        _ = k * (8 * D ^ 2 + 1 + 110 * M0) * m ^ 15 := by ring
  refine ebn_mul (ebn_const_pow 15 (h * Θn ^ (2 * δ)) (8 * D ^ 2 + 1 + 110 * M0) fun _ hm =>
    paramT2_model2_le D M0 hm) (ebn_mul ?_ ?_)
  · refine ebn_mul (ebn_poly_pow (by norm_num : 1 ≤ 15) 1 14 1 14 (by decide)
      (fun _ _ => by ring_nf; exact le_rfl) (fun _ _ => by ring_nf; exact le_rfl))
      (ebn_mul (ebn_mul (ebn_mul (ebn_mul (ebn_pow hparamN 2) hword) (hTheta (2 * δ))) ?_) ?_)
    · refine ebn_poly_pow (by norm_num : 1 ≤ 15) (5 * (M0 * Xn + 1)) 7 (8 * D ^ 2) 11 (by decide)
        (fun m hm => ?_) (fun _ _ => le_rfl)
      have hm7 : 1 ≤ m ^ 7 := Nat.one_le_pow _ _ hm
      nlinarith
    · refine ebn_const_pow 15 3 (5 * (M0 * Xn + 1) * Yn) fun m hm => ?_
      have hm7 : 1 ≤ m ^ 7 := Nat.one_le_pow _ _ hm
      have h78 : m ^ 7 * m ^ 8 = m ^ 15 := by rw [← pow_add]
      have hbase : M0 * m ^ 7 * Xn + 1 ≤ (M0 * Xn + 1) * m ^ 7 := by nlinarith
      calc 5 * (M0 * m ^ 7 * Xn + 1) * m ^ 8 * Yn
          ≤ 5 * ((M0 * Xn + 1) * m ^ 7) * m ^ 8 * Yn :=
            Nat.mul_le_mul_right Yn (Nat.mul_le_mul_right (m ^ 8) (Nat.mul_le_mul_left 5 hbase))
        _ = (5 * (M0 * Xn + 1) * Yn) * (m ^ 7 * m ^ 8) := by ring
        _ = (5 * (M0 * Xn + 1) * Yn) * m ^ 15 := by rw [h78]
  · exact ebn_mul (ebn_mul (ebn_mul (ebn_const 15 _) (ebn_pow (ebn_mul (ebn_pow hparamN 2)
      (ebn_pow hword 2)) D)) (hTheta (4 * D * δ))) (ebn_const 15 ρn)

/-- **Main Model 2 Sequence Engine (`G_a^2 × G_m^{10}`, `11 × 10`, with derivatives, `σ = 15, E = 91`):**
given `AlgebraicIndependent ℚ ![α, β]`, `x : Fin 11 → ℂ` and `y : Fin 10 → ℂ` each `ℚ`-linearly
independent, with `x_i`, `y_j`, and `exp(x_i y_j)` ALL algebraic over `ℚ(α, β)`, produces nonzero
bivariate integer polynomials `P_m` with `degX, degY, log(bivarNorm) ≤ O(m^{15})` and
`‖bivarEval α β P_m‖ ≤ exp(-c₃ * m^{91})`. -/
theorem bivar_ga2_gm_11_10_exists_small_poly_seq {α β : ℂ}
    (hind : AlgebraicIndependent ℚ ![α, β]) {x : Fin 11 → ℂ} {y : Fin 10 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hx_alg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (x i))
    (hy_alg : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (y j))
    (hE_alg : ∀ i j, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ))
      (Complex.exp (x i * y j))) :
    ∃ (C₁ C₂ c₃ : ℝ) (M_start : ℕ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧
      ∀ m : ℕ, M_start ≤ m →
        ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
          (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ 15 ∧
          (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ 15 ∧
          Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ 15 ∧
          ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ 91) := by
  let g : (Fin 11 ⊕ Fin 10) ⊕ (Fin 11 × Fin 10) → ℂ :=
    Sum.elim (Sum.elim x y) (fun t => Complex.exp (x t.1 * y t.2))
  have hg : ∀ a, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (g a) := by
    rintro ((i | j) | ⟨i, j⟩)
    · exact hx_alg i
    · exact hy_alg j
    · exact hE_alg i j
  obtain ⟨D, ω, b, δ₀, h₀, hD, hb, hω, hrep⟩ := exists_bivar_package hind g hg
  let δ : ℕ := max δ₀ (max (degX b) (degY b))
  let h : ℕ := max (max h₀ (bivarLen b)) 1
  have hbdx : degX b ≤ δ := (le_max_left _ _).trans (le_max_right δ₀ _)
  have hbdy : degY b ≤ δ := (le_max_right _ _).trans (le_max_right δ₀ _)
  have hbh : bivarLen b ≤ h := (le_max_right h₀ _).trans (le_max_left _ 1)
  have hh : 1 ≤ h := le_max_right _ 1
  have hgx : ∀ i, BivarRep α β ω b 1 δ h (x i) := fun i =>
    (hrep (Sum.inl (Sum.inl i))).mono (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ 1))
  have hgy : ∀ j, BivarRep α β ω b 1 δ h (y j) := fun j =>
    (hrep (Sum.inl (Sum.inr j))).mono (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ 1))
  have hgE : ∀ i j, BivarRep α β ω b 1 δ h (Complex.exp (x i * y j)) := fun i j =>
    (hrep (Sum.inr (i, j))).mono (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ 1))
  let k0 : Fin D := ⟨0, hD⟩
  have hωk0 : ω k0 ≠ 0 := bivar_omega_ne_zero hω k0
  obtain ⟨Θn, hΘn⟩ := exists_nat_ge (max 1 (max ‖α‖ ‖β‖))
  have hΘ1 : 1 ≤ Θn := by
    have : (1 : ℝ) ≤ (Θn : ℝ) := (le_max_left _ _).trans hΘn
    exact_mod_cast this
  have hα : ‖α‖ ≤ Θn := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hΘn
  have hβ : ‖β‖ ≤ Θn := (le_max_right _ _ |>.trans (le_max_right _ _)).trans hΘn
  obtain ⟨Xn, hXn⟩ := exists_nat_ge (∑ i, ‖x i‖)
  obtain ⟨Yn, hYn⟩ := exists_nat_ge (∑ j, ‖y j‖)
  obtain ⟨ρn, hρn⟩ := exists_nat_ge ((∑ j, ‖ω j‖) / ‖ω k0‖)
  have hρ : ∑ j, ‖ω j‖ ≤ ρn * ‖ω k0‖ := (div_le_iff₀ (norm_pos_iff.mpr hωk0)).mp hρn
  let M0 : ℕ := 5 * 1024 * (8 * D ^ 2 + 1) + 9 * Xn * Yn + 2
  have hM1 : 1 ≤ M0 := by dsimp [M0]; omega
  let S0 : ℕ → ℕ := fun m => m ^ 7
  let S1 : ℕ → ℕ := fun m => M0 * m ^ 7
  let L0 : ℕ → ℕ := fun m => 8 * D ^ 2 * m ^ 11
  let L1 : ℕ → ℕ := fun m => m ^ 8
  let T0 : ℕ → ℕ := fun m => m ^ 14
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        degX P ≤ 2 * D * δ * paramT2 (S1 m) (L0 m) (L1 m) (T0 m) ∧
        degY P ≤ 2 * D * δ * paramT2 (S1 m) (L0 m) (L1 m) (T0 m) ∧
        bivarLen P ≤ D.factorial * (paramN2 δ (S1 m) (L0 m) (L1 m) (T0 m) ^ 2 *
          wordLen2 D h (S1 m) (L0 m) (L1 m) (T0 m) ^ 2) ^ D ∧
        ‖bivarEval α β P‖ * 2 ^ (m ^ 91) ≤
          (finalNat2 D δ h Θn Xn Yn ρn (S1 m) (L0 m) (L1 m) (T0 m) : ℝ) := by
    intro m hm
    have hS0pos : 1 ≤ S0 m := Nat.one_le_pow _ _ hm
    have hS01 : S0 m ≤ S1 m := Nat.le_mul_of_pos_left _ hM1
    have hL1pos : 1 ≤ L1 m := Nat.one_le_pow _ _ hm
    have hT0pos : 1 ≤ T0 m := Nat.one_le_pow _ _ hm
    have hpow91 : S0 m ^ 11 * T0 m = m ^ 91 := by
      dsimp [S0, T0]; rw [← pow_mul, ← pow_add]
    have hcount := model2_count_ok hD m (δ * paramT2 (S0 m) (L0 m) (L1 m) (T0 m))
    have hpow_comm : T0 m * S0 m ^ 11 = m ^ 14 * (m ^ 7) ^ 11 := by rfl
    rw [hpow_comm] at hcount
    rw [← hpow91]
    exact model2_core_step hind hx hy hD hb hω hbdx hbdy hbh hh hgx hgy hgE hΘ1 hα hβ
      hXn hYn k0 hρ hS0pos hS01 hL1pos hT0pos hcount (model2_tijdeman_ok hD Xn Yn hm)
  let C1 : ℕ := 2 * D * δ * (8 * D ^ 2 + 1 + 110 * M0) + 1
  have hC1pos : 1 ≤ C1 := by dsimp [C1]; omega
  have hdegB : ∀ m : ℕ, 1 ≤ m →
      2 * D * δ * paramT2 (S1 m) (L0 m) (L1 m) (T0 m) ≤ C1 * m ^ 15 := by
    intro m hm
    have hT := paramT2_model2_le D M0 hm
    calc 2 * D * δ * paramT2 (S1 m) (L0 m) (L1 m) (T0 m)
        ≤ 2 * D * δ * ((8 * D ^ 2 + 1 + 110 * M0) * m ^ 15) := Nat.mul_le_mul_left _ hT
      _ = 2 * D * δ * (8 * D ^ 2 + 1 + 110 * M0) * m ^ 15 := by ring
      _ ≤ C1 * m ^ 15 := Nat.mul_le_mul_right _ (by dsimp [C1]; omega)
  have hlenB : EBN 15 (fun m => D.factorial *
      (paramN2 δ (S1 m) (L0 m) (L1 m) (T0 m) ^ 2 *
        wordLen2 D h (S1 m) (L0 m) (L1 m) (T0 m) ^ 2) ^ D) :=
    ebn_mul (ebn_const 15 _) (ebn_pow (ebn_mul (ebn_pow
      (ebn_poly (by norm_num : 1 ≤ 15) _ 121 fun m hm => paramN2_model2_le D δ M0 hm) 2)
      (ebn_pow (ebn_model2_wordLen D h M0) 2)) D)
  exact bivar_ebn_to_poly_seq (by norm_num : 1 ≤ 15) (by norm_num : 15 < 91) hstep
    C1 hC1pos hdegB hlenB (ebn_model2_finalNat D δ h Θn Xn Yn ρn M0)

/-- **Unified Model 2 `3 ≤ Algebra.trdeg ℚ K` Theorem (`G_a^2 × G_m^{10}`, `11 × 10`, `σ = 15, E = 91`):**
works whenever `K` is algebraic over `ℚ(α, β)` and `x_i, y_j, exp(x_i y_j)` are algebraic over
`ℚ(α, β)` (covering both real `x_i, y_j ∈ K` and complex `x_i = (Iπ)^i, y_j = (Iπ)^{j+1}` over
`K ≤ ℂ`!). -/
theorem three_le_trdeg_ga2_gm_11_10_of_measure_deg3 (K : IntermediateField ℚ ℂ)
    {α : ℂ} (hαK : α ∈ K) (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K)
    {A_d A_H B : ℕ} (hmeas : HasPolyTranscendenceMeasureGenExp α A_d A_H B)
    (hA_pos : 1 ≤ A_d + A_H) (hA_le : A_d + A_H ≤ 3)
    {x : Fin 11 → ℂ} {y : Fin 10 → ℂ} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (halg_xy : ∀ β : ℂ, AlgebraicIndependent ℚ ![α, β] →
      (∀ z ∈ K, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) z) →
      (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (x i)) ∧
      (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (y j)) ∧
      (∀ i j, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (Complex.exp (x i * y j)))) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K := by
  refine three_le_trdeg_of_poly_measure_gen_exp_and_bivar_engine K hαK htr2 hmeas
    (σ := 15) (E := 91) (by norm_num) hA_pos (by nlinarith) ?_
  intro β _hβK hαβ halgK
  obtain ⟨hx_alg, hy_alg, hE_alg⟩ := halg_xy β hαβ halgK
  exact bivar_ga2_gm_11_10_exists_small_poly_seq hαβ hx hy hx_alg hy_alg hE_alg

/-- Convenience wrapper for Model 2 when `x_i, y_j, exp(x_i y_j) ∈ K` directly and `α` has
`HasPolyTranscendenceMeasureExp α A B` (`A ≤ 2`). -/
theorem three_le_trdeg_ga2_gm_11_10_of_mem_exp_deg2 (K : IntermediateField ℚ ℂ)
    {α : ℂ} (hαK : α ∈ K) (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K)
    {A B : ℕ} (hmeas : HasPolyTranscendenceMeasureExp α A B) (hA : A ≤ 2)
    {x : Fin 11 → ℂ} {y : Fin 10 → ℂ} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hxK : ∀ i, x i ∈ K) (hyK : ∀ j, y j ∈ K) (hgrid : ∀ i j, Complex.exp (x i * y j) ∈ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K :=
  three_le_trdeg_ga2_gm_11_10_of_measure_deg3 K hαK htr2
    (hasPolyTranscendenceMeasureGenExp_of_exp hmeas) (by omega) (by omega) hx hy
    (fun _ _ halgK => ⟨fun i => halgK _ (hxK i), fun j => halgK _ (hyK j),
      fun i j => halgK _ (hgrid i j)⟩)

end Model2Ga2Gm10

/-! ## Section 3: Record-Tight Unconditional `3 ≤ Algebra.trdeg ℚ K` Corollaries (19–21 Exponentials!) -/

section RecordTightCorollaries

private lemma real_to_complex_trdeg2 {S : Set ℝ} (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)) :
    let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
    (2 : Cardinal) ≤ Algebra.trdeg ℚ ((IntermediateField.adjoin ℚ S).map ι) := by
  intro ι
  let K := IntermediateField.adjoin ℚ S
  exact htr2.trans (trdeg_le_of_injective (K.equivMap ι).toAlgHom (K.equivMap ι).injective)

/-- **Corollary 1 (19-Exponential `e^e` Theorem, 20 numbers total!):**
`3 ≤ Algebra.trdeg ℚ ℚ(e, e^e, e^(e^2), ..., e^(e^19))` unconditionally via Model 2 (`11 × 10`,
with `k = 0` anchored at `e ∈ K`). -/
theorem three_le_trdeg_exp_e_powers_nineteen :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 19 ∧ r = Real.exp ((Real.exp 1) ^ k)})) := by
  let S : Set ℝ :=
    {Real.exp 1} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 19 ∧ r = Real.exp ((Real.exp 1) ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let LC : IntermediateField ℚ ℂ := LR.map ι
  have heR : Real.exp 1 ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have heC : Complex.exp 1 ∈ LC := ⟨Real.exp 1, heR, by simp [ι, Complex.ofReal_exp]⟩
  have htr2R : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S₈ : Set ℝ :=
      {Real.exp (Real.exp 1), Real.exp (Real.exp 1 ^ 2), Real.exp (Real.exp 1 ^ 3),
       Real.exp (Real.exp 1 ^ 4), Real.exp (Real.exp 1 ^ 5), Real.exp (Real.exp 1 ^ 6),
       Real.exp (Real.exp 1 ^ 7), Real.exp (Real.exp 1 ^ 8)}
    have hsub : IntermediateField.adjoin ℚ S₈ ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by rw [pow_one]⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨4, by omega, by omega, rfl⟩
      · exact ⟨5, by omega, by omega, rfl⟩
      · exact ⟨6, by omega, by omega, rfl⟩
      · exact ⟨7, by omega, by omega, rfl⟩
      · exact ⟨8, by omega, by omega, rfl⟩
    have h8 : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₈) := by
      exact_mod_cast PiTower.Round8PureGmTrdegTwo.two_le_trdeg_pure_exp_e_powers_eight
    exact h8.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  have htr2C : (2 : Cardinal) ≤ Algebra.trdeg ℚ LC := real_to_complex_trdeg2 htr2R
  have hmeas := PiTower.Round8CijsouwSharpEMeasure.cijsouw_e_transcendence_measure_exp
  have he_trans : Transcendental ℚ (Complex.exp 1) :=
    transcendental_of_hasPolyTranscendenceMeasureExp hmeas
  let x : Fin 11 → ℂ := fun i => (Complex.exp 1) ^ (i : ℕ)
  let y : Fin 10 → ℂ := fun j => (Complex.exp 1) ^ (j : ℕ)
  have hx : LinearIndependent ℚ x :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental he_trans 11
  have hy : LinearIndependent ℚ y :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental he_trans 10
  have hxK : ∀ i, x i ∈ LC := fun i => LC.pow_mem heC (i : ℕ)
  have hyK : ∀ j, y j ∈ LC := fun j => LC.pow_mem heC (j : ℕ)
  have hgrid : ∀ i j, Complex.exp (x i * y j) ∈ LC := by
    intro i j
    let k : ℕ := i.1 + j.1
    have hk19 : k ≤ 19 := by dsimp only [k]; have := i.2; have := j.2; omega
    have hexp1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := (Complex.ofReal_exp 1).symm
    have hpow : x i * y j = (((Real.exp 1 ^ k : ℝ) : ℂ)) := by
      dsimp only [x, y, k]
      rw [← pow_add, hexp1, Complex.ofReal_pow]
    rw [hpow, ← Complex.ofReal_exp]
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]
      simpa [Complex.ofReal_exp] using heC
    · refine ⟨Real.exp (Real.exp 1 ^ k), IntermediateField.subset_adjoin ℚ S
        (Set.mem_union_right _ ⟨k, Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0), hk19, rfl⟩), rfl⟩
  have htr3C := three_le_trdeg_ga2_gm_11_10_of_mem_exp_deg2 LC heC htr2C hmeas (by omega)
    hx hy hxK hyK hgrid
  exact PiTower.Round8EffectivePiAndLogTwoMeasures.three_le_trdeg_real_of_complex_map LR htr3C

/-- **Corollary 2 (19-Exponential Zero-`e` Euler-Collapse Theorem, 20 numbers total!):**
`3 ≤ Algebra.trdeg ℚ ℚ(π, e^{(Iπ)^2}, e^{(Iπ)^3}, ..., e^{(Iπ)^20})` unconditionally without `e`,
via Model 2 (`11 × 10`, `x_i = (Iπ)^i`, `y_j = (Iπ)^{j+1}`, `e^{(Iπ)^1} = -1 ∈ ℚ` dropping out!). -/
theorem three_le_trdeg_zero_e_euler_collapse_nineteen :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ)} ∪
        {z : ℂ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ 20 ∧ z = Complex.exp ((Complex.I * (Real.pi : ℂ)) ^ k)})) := by
  let S : Set ℂ := {(Real.pi : ℂ)} ∪
    {z : ℂ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ 20 ∧ z = Complex.exp ((Complex.I * (Real.pi : ℂ)) ^ k)}
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have hpiK : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have hpi_sq_trans : Transcendental ℚ (-(Real.pi ^ 2)) := by
    intro halg
    have h1 : IsAlgebraic ℚ (Real.pi ^ 2) := by simpa using halg.neg
    have h2 : IsAlgebraic ℚ Real.pi := by
      rcases h1 with ⟨P, hPne, hP⟩
      let Q : Polynomial ℚ := P.comp (Polynomial.X ^ 2)
      refine ⟨Q, ?_, ?_⟩
      · intro hQ0
        have hcomp : P.comp (Polynomial.X ^ 2) = 0 := hQ0
        have : P = 0 := by
          by_contra hPn
          have hd := Polynomial.natDegree_comp (p := P) (q := Polynomial.X ^ 2)
          rw [Polynomial.natDegree_X_pow] at hd
          have hdeg0 : (P.comp (Polynomial.X ^ 2)).natDegree = 0 := by rw [hcomp, Polynomial.natDegree_zero]
          rw [hd] at hdeg0
          have hPdeg0 : P.natDegree = 0 := by omega
          obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hPdeg0
          simp only [Polynomial.C_ne_zero] at hPn
          simp only [Polynomial.C_comp, Polynomial.C_eq_zero] at hcomp
          exact hPn hcomp
        exact hPne this
      · simp only [Q, Polynomial.aeval_def, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]
        simpa [Polynomial.aeval_def] using hP
    exact PiTower.transcendental_pi h2
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    let θ : ℝ := -(Real.pi ^ 2)
    let S₈ : Set ℝ :=
      {Real.exp (1 * θ), Real.exp (1 * θ ^ 2), Real.exp (1 * θ ^ 3),
       Real.exp (1 * θ ^ 4), Real.exp (1 * θ ^ 5), Real.exp (1 * θ ^ 6),
       Real.exp (1 * θ ^ 7), Real.exp (1 * θ ^ 8)}
    have h2R : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₈) := by
      exact_mod_cast PiTower.Round8PureGmTrdegTwo.pure_gm54_exp_powers_eight hpi_sq_trans one_ne_zero
    let LR₈ := IntermediateField.adjoin ℚ S₈
    let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
    have hsub : LR₈.map ι ≤ K := by
      rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
      intro r hr
      change ((r : ℝ) : ℂ) ∈ K
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      have heq_m : ∀ m : ℕ, ((Real.exp (1 * θ ^ m) : ℝ) : ℂ) =
          Complex.exp ((Complex.I * (Real.pi : ℂ)) ^ (2 * m)) := by
        intro m
        rw [one_mul, Complex.ofReal_exp]
        congr 1
        have hIpi : (Complex.I * (Real.pi : ℂ)) ^ 2 = ((θ : ℝ) : ℂ) := by
          calc (Complex.I * (Real.pi : ℂ)) ^ 2 = Complex.I ^ 2 * (Real.pi : ℂ) ^ 2 := by ring
            _ = (-1) * (Real.pi : ℂ) ^ 2 := by rw [Complex.I_sq]
            _ = ((θ : ℝ) : ℂ) := by simp [θ]
        calc ((θ ^ m : ℝ) : ℂ) = ((θ : ℂ)) ^ m := by push_cast; rfl
          _ = ((Complex.I * (Real.pi : ℂ)) ^ 2) ^ m := by rw [hIpi]
          _ = (Complex.I * (Real.pi : ℂ)) ^ (2 * m) := by rw [← pow_mul]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, by omega, by omega, by simpa using heq_m 1⟩
      · exact ⟨4, by omega, by omega, by simpa using heq_m 2⟩
      · exact ⟨6, by omega, by omega, by simpa using heq_m 3⟩
      · exact ⟨8, by omega, by omega, by simpa using heq_m 4⟩
      · exact ⟨10, by omega, by omega, by simpa using heq_m 5⟩
      · exact ⟨12, by omega, by omega, by simpa using heq_m 6⟩
      · exact ⟨14, by omega, by omega, by simpa using heq_m 7⟩
      · exact ⟨16, by omega, by omega, by simpa using heq_m 8⟩
    let φ : ↥LR₈ →ₐ[ℚ] ↥K :=
      (IntermediateField.inclusion hsub).comp (LR₈.equivMap ι).toAlgHom
    have hφ_inj : Function.Injective φ :=
      (IntermediateField.inclusion_injective hsub).comp (LR₈.equivMap ι).injective
    exact h2R.trans (trdeg_le_of_injective φ hφ_inj)
  have hmeas := hasPolyTranscendenceMeasureGenExp_of_exp
    (PiTower.Round8EffectivePiAndLogTwoMeasures.effective_pi_transcendence_measure_exp 5 le_rfl)
  let Ipi : ℂ := Complex.I * (Real.pi : ℂ)
  have hIpi_trans : Transcendental ℚ Ipi := by
    intro halg
    have hpi_alg : IsAlgebraic ℚ (Real.pi : ℂ) := by
      have hi_alg : IsAlgebraic ℚ Complex.I := by
        refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
        · intro h0
          have hev := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
          simp at hev
        · simp [Complex.I_sq]
      have hneg_i : IsAlgebraic ℚ (-Complex.I) := hi_alg.neg
      have hprod : IsAlgebraic ℚ ((-Complex.I) * Ipi) := hneg_i.mul halg
      have heq : (-Complex.I) * Ipi = (Real.pi : ℂ) := by
        calc (-Complex.I) * (Complex.I * (Real.pi : ℂ))
            = (-(Complex.I ^ 2)) * (Real.pi : ℂ) := by ring
          _ = (Real.pi : ℂ) := by simp [Complex.I_sq]
      rwa [heq] at hprod
    exact PiTower.PiTowerTrdegTwo.transcendental_pi_complex hpi_alg
  let x : Fin 11 → ℂ := fun i => Ipi ^ (i : ℕ)
  let y : Fin 10 → ℂ := fun j => Ipi ^ ((j : ℕ) + 1)
  have hx : LinearIndependent ℚ x :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental hIpi_trans 11
  have hIpi_ne : Ipi ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hy : LinearIndependent ℚ y := by
    have hbase := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental hIpi_trans 10
    rw [Fintype.linearIndependent_iff] at hbase ⊢
    intro c hc j
    have hc' : ∑ i : Fin 10, c i • Ipi ^ (i : ℕ) = 0 := by
      have hmul : Ipi * ∑ i : Fin 10, c i • Ipi ^ (i : ℕ) = ∑ i : Fin 10, c i • y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [y]
        rw [Algebra.smul_def, Algebra.smul_def, pow_succ]
        ring
      rw [hc] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hIpi_ne
    exact hbase c hc' j
  refine three_le_trdeg_ga2_gm_11_10_of_measure_deg3 K hpiK htr2 hmeas (by omega) (by omega) hx hy ?_
  intro β _ halgK
  let L := IntermediateField.adjoin ℚ ({(Real.pi : ℂ), β} : Set ℂ)
  have hIalg : IsAlgebraic L Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have hev := congrArg (fun p : Polynomial L => p.eval 0) h0
      simp at hev
    · simp [Complex.I_sq]
  have hpialg : IsAlgebraic L (Real.pi : ℂ) := halgK _ hpiK
  have hIpi_alg : IsAlgebraic L Ipi := hIalg.mul hpialg
  refine ⟨fun i => hIpi_alg.pow (i : ℕ), fun j => hIpi_alg.pow ((j : ℕ) + 1), fun i j => ?_⟩
  let k : ℕ := i.1 + j.1 + 1
  have hk20 : k ≤ 20 := by dsimp only [k]; have := i.2; have := j.2; omega
  have hxy : x i * y j = Ipi ^ k := by
    dsimp only [x, y, k]
    rw [← pow_add]
    congr 1
  rw [hxy]
  by_cases hk_eq1 : k = 1
  · rw [hk_eq1, pow_one]
    have heul : Complex.exp Ipi = (-1 : ℂ) := by
      dsimp only [Ipi]
      rw [mul_comm, Complex.exp_pi_mul_I]
    rw [heul]
    exact (isAlgebraic_one (R := L) (A := ℂ)).neg
  · exact halgK _ (IntermediateField.subset_adjoin ℚ S
      (Set.mem_union_right _ ⟨k, by omega, hk20, rfl⟩))

/-- **Corollary 3 (21-Exponential Zero-`e` `π^π` Theorem, 22 numbers total!):**
`3 ≤ Algebra.trdeg ℚ ℚ(π, π^π, π^(π^2), ..., π^(π^21))` unconditionally without `e`,
via Model 1 (`11 × 12`, with `k = 0` giving `π ∈ K`). -/
theorem three_le_trdeg_zero_e_pi_pow_pi_powers_twenty_one :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧ r = Real.pi ^ (Real.pi ^ k)})) := by
  let S : Set ℝ := {Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧ r = Real.pi ^ (Real.pi ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let LC : IntermediateField ℚ ℂ := LR.map ι
  have hpiR : Real.pi ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have hpiC : (Real.pi : ℂ) ∈ LC := ⟨Real.pi, hpiR, rfl⟩
  have htr2R : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S₈ : Set ℝ :=
      {Real.pi ^ Real.pi, Real.pi ^ (Real.pi ^ 2), Real.pi ^ (Real.pi ^ 3),
       Real.pi ^ (Real.pi ^ 4), Real.pi ^ (Real.pi ^ 5), Real.pi ^ (Real.pi ^ 6),
       Real.pi ^ (Real.pi ^ 7), Real.pi ^ (Real.pi ^ 8)}
    have hsub : IntermediateField.adjoin ℚ S₈ ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by rw [pow_one]⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨4, by omega, by omega, rfl⟩
      · exact ⟨5, by omega, by omega, rfl⟩
      · exact ⟨6, by omega, by omega, rfl⟩
      · exact ⟨7, by omega, by omega, rfl⟩
      · exact ⟨8, by omega, by omega, rfl⟩
    have h8 : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₈) := by
      exact_mod_cast PiTower.Round8PureGmTrdegTwo.two_le_trdeg_pure_pi_pow_pi_powers_eight
    exact h8.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  have htr2C : (2 : Cardinal) ≤ Algebra.trdeg ℚ LC := real_to_complex_trdeg2 htr2R
  have hmeas := PiTower.Round8EffectivePiAndLogTwoMeasures.effective_pi_transcendence_measure_exp 5 le_rfl
  let x : Fin 11 → ℂ := fun i => (Real.pi : ℂ) ^ (i : ℕ)
  let y : Fin 12 → ℂ := fun j => (Real.log Real.pi : ℂ) * (Real.pi : ℂ) ^ (j.1 : ℤ)
  have hx : LinearIndependent ℚ x :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex 11
  have hlogpi_ne : (Real.log Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr PiTower.PiTowerTrdegTwo.log_pi_ne_zero
  have hy : LinearIndependent ℚ y :=
    PiTower.Round8PureGmTrdegTwo.linearIndependent_mul_zpow_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex hlogpi_ne
      (fun a b hab => Fin.ext (Int.natCast_inj.mp hab))
  have hxK : ∀ i, x i ∈ LC := fun i => LC.pow_mem hpiC (i : ℕ)
  have hgrid : ∀ i j, Complex.exp (x i * y j) ∈ LC := by
    intro i j
    let k : ℕ := i.1 + j.1
    have hk21 : k ≤ 21 := by dsimp only [k]; have := i.2; have := j.2; omega
    have hxy : x i * y j = (((Real.pi ^ k * Real.log Real.pi : ℝ) : ℂ)) := by
      dsimp only [x, y, k]
      rw [zpow_natCast]
      calc (Real.pi : ℂ) ^ i.1 * ((Real.log Real.pi : ℂ) * (Real.pi : ℂ) ^ j.1)
          = ((Real.pi : ℂ) ^ i.1 * (Real.pi : ℂ) ^ j.1) * (Real.log Real.pi : ℂ) := by ring
        _ = (Real.pi : ℂ) ^ (i.1 + j.1) * (Real.log Real.pi : ℂ) := by rw [← pow_add]
        _ = (((Real.pi ^ (i.1 + j.1) * Real.log Real.pi : ℝ) : ℂ)) := by
            simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hxy, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos Real.pi_pos]
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero, Real.rpow_one]
      exact hpiC
    · refine ⟨Real.pi ^ (Real.pi ^ k), IntermediateField.subset_adjoin ℚ S
        (Set.mem_union_right _ ⟨k, Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0), hk21, rfl⟩), rfl⟩
  have htr3C := three_le_trdeg_ga_gm_11_12_of_measure_exp_deg2 LC hpiC htr2C hmeas (by omega)
    hx hy hxK hgrid
  exact PiTower.Round8EffectivePiAndLogTwoMeasures.three_le_trdeg_real_of_complex_map LR htr3C

/-- **Corollary 4 (21-Exponential Zero-`e` `^4 π = N` Conditional Theorem):**
if `PiTower.tetration Real.pi 4 = (N : ℝ)` (`N ∈ ℤ`), then
`3 ≤ Algebra.trdeg ℚ ℚ(π, N^π, N^(π^2), ..., N^(π^21))` without `e`. -/
theorem tet4_int_three_le_trdeg_zero_e_N_pow_pi_twenty_one {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧ r = (N : ℝ) ^ (Real.pi ^ k)})) := by
  let S : Set ℝ := {Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧ r = (N : ℝ) ^ (Real.pi ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let LC : IntermediateField ℚ ℂ := LR.map ι
  have hpiR : Real.pi ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have hpiC : (Real.pi : ℂ) ∈ LC := ⟨Real.pi, hpiR, rfl⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := hN ▸ PiTower.one_lt_tetration_pi (by decide : 1 ≤ 4)
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have htr2R : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S₇ : Set ℝ :=
      {(N : ℝ) ^ Real.pi, (N : ℝ) ^ (Real.pi ^ 2), (N : ℝ) ^ (Real.pi ^ 3),
       (N : ℝ) ^ (Real.pi ^ 4), (N : ℝ) ^ (Real.pi ^ 5), (N : ℝ) ^ (Real.pi ^ 6),
       (N : ℝ) ^ (Real.pi ^ 7)}
    have hsub : IntermediateField.adjoin ℚ S₇ ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by rw [pow_one]⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨4, by omega, by omega, rfl⟩
      · exact ⟨5, by omega, by omega, rfl⟩
      · exact ⟨6, by omega, by omega, rfl⟩
      · exact ⟨7, by omega, by omega, rfl⟩
    have h7 : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₇) := by
      exact_mod_cast PiTower.Round8PureGmTrdegTwo.tet4_int_two_le_trdeg_pure_N_pow_pi_seven hN
    exact h7.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  have htr2C : (2 : Cardinal) ≤ Algebra.trdeg ℚ LC := real_to_complex_trdeg2 htr2R
  have hmeas := PiTower.Round8EffectivePiAndLogTwoMeasures.effective_pi_transcendence_measure_exp 5 le_rfl
  let x : Fin 11 → ℂ := fun i => (Real.pi : ℂ) ^ (i : ℕ)
  let y : Fin 12 → ℂ := fun j => (Real.log (N : ℝ) : ℂ) * (Real.pi : ℂ) ^ (j.1 : ℤ)
  have hx : LinearIndependent ℚ x :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex 11
  have hlogN_ne : (Real.log (N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hN1).ne'
  have hy : LinearIndependent ℚ y :=
    PiTower.Round8PureGmTrdegTwo.linearIndependent_mul_zpow_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex hlogN_ne
      (fun a b hab => Fin.ext (Int.natCast_inj.mp hab))
  have hxK : ∀ i, x i ∈ LC := fun i => LC.pow_mem hpiC (i : ℕ)
  have hgrid : ∀ i j, Complex.exp (x i * y j) ∈ LC := by
    intro i j
    let k : ℕ := i.1 + j.1
    have hk21 : k ≤ 21 := by dsimp only [k]; have := i.2; have := j.2; omega
    have hxy : x i * y j = (((Real.pi ^ k * Real.log (N : ℝ) : ℝ) : ℂ)) := by
      dsimp only [x, y, k]
      rw [zpow_natCast]
      calc (Real.pi : ℂ) ^ i.1 * ((Real.log (N : ℝ) : ℂ) * (Real.pi : ℂ) ^ j.1)
          = ((Real.pi : ℂ) ^ i.1 * (Real.pi : ℂ) ^ j.1) * (Real.log (N : ℝ) : ℂ) := by ring
        _ = (Real.pi : ℂ) ^ (i.1 + j.1) * (Real.log (N : ℝ) : ℂ) := by rw [← pow_add]
        _ = (((Real.pi ^ (i.1 + j.1) * Real.log (N : ℝ) : ℝ) : ℂ)) := by
            simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hxy, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hN0]
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero, Real.rpow_one]
      exact ⟨(N : ℝ), LR.intCast_mem N, by simp [ι]⟩
    · refine ⟨(N : ℝ) ^ (Real.pi ^ k), IntermediateField.subset_adjoin ℚ S
        (Set.mem_union_right _ ⟨k, Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0), hk21, rfl⟩), rfl⟩
  have htr3C := three_le_trdeg_ga_gm_11_12_of_measure_exp_deg2 LC hpiC htr2C hmeas (by omega)
    hx hy hxK hgrid
  exact PiTower.Round8EffectivePiAndLogTwoMeasures.three_le_trdeg_real_of_complex_map LR htr3C

/-- **Corollary 5 (21-Exponential Zero-`e`, Zero-`log 2` `2^(2^(k√2))` Theorem, 22 numbers total!):**
`3 ≤ Algebra.trdeg ℚ ℚ(2^√2, {2^(2^(k√2)) | k ∈ [-10, 11] \ {0}})` via Model 1 (`11 × 12`) +
`effective_two_pow_sqrt2_measure_exp` (`A_d + A_H = 1 + 2 = 3`). -/
theorem three_le_trdeg_zero_e_zero_log2_two_pow_two_sqrt2_twenty_one :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(2 : ℝ) ^ Real.sqrt 2} ∪
        {r : ℝ | ∃ k ∈ (Finset.Icc (-10 : ℤ) 11).erase 0,
          r = (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2))})) := by
  let S : Set ℝ := {(2 : ℝ) ^ Real.sqrt 2} ∪
    {r : ℝ | ∃ k ∈ (Finset.Icc (-10 : ℤ) 11).erase 0,
      r = (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2))}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let LC : IntermediateField ℚ ℂ := LR.map ι
  let θR : ℝ := (2 : ℝ) ^ Real.sqrt 2
  let θC : ℂ := (θR : ℂ)
  have hθR : θR ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have hθC : θC ∈ LC := ⟨θR, hθR, rfl⟩
  have htr2R : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S7 : Set ℝ :=
      {(2 : ℝ) ^ ((2 : ℝ) ^ (-3 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-2 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (3 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (4 * ((1 : ℤ) : ℝ) * Real.sqrt 2))}
    have hsub : IntermediateField.adjoin ℚ S7 ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨-3, by decide, by push_cast; ring_nf⟩
      · exact ⟨-2, by decide, by push_cast; ring_nf⟩
      · exact ⟨-1, by decide, by push_cast; ring_nf⟩
      · exact ⟨1, by decide, by push_cast; ring_nf⟩
      · exact ⟨2, by decide, by push_cast; ring_nf⟩
      · exact ⟨3, by decide, by push_cast; ring_nf⟩
      · exact ⟨4, by decide, by push_cast; ring_nf⟩
    have h7 : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S7) := by
      exact_mod_cast PiTower.Round8PureGmTrdegTwo.two_le_trdeg_pure_two_pow_two_sqrt2_scaled_seven
        (1 : ℤ) one_ne_zero
    exact h7.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  have htr2C : (2 : Cardinal) ≤ Algebra.trdeg ℚ LC := real_to_complex_trdeg2 htr2R
  have hmeas := effective_two_pow_sqrt2_measure_exp
  have hθ_trans : Transcendental ℚ θC :=
    PiTower.MoonshotFourExpAndTowerReductions.transcendental_two_rpow_sqrt_two_C
  have hθ_ne : θC ≠ 0 := by
    have hpos : 0 < θR := Real.rpow_pos_of_pos zero_lt_two _
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  let x : Fin 11 → ℂ := fun i => θC ^ ((i.1 : ℤ) - 5)
  let y : Fin 12 → ℂ := fun j => ((Real.log 2 : ℂ) * θC ^ (-5 : ℤ)) * θC ^ (j.1 : ℤ)
  have hx' : LinearIndependent ℚ (fun i : Fin 11 => (1 : ℂ) * θC ^ ((i.1 : ℤ) - 5)) :=
    PiTower.Round8PureGmTrdegTwo.linearIndependent_mul_zpow_of_transcendental hθ_trans one_ne_zero
      (fun a b hab => Fin.ext (by omega))
  have hx_eq : x = (fun i : Fin 11 => (1 : ℂ) * θC ^ ((i.1 : ℤ) - 5)) := by
    funext i; simp [x]
  have hx_lin : LinearIndependent ℚ x := hx_eq ▸ hx'
  have hy_lin : LinearIndependent ℚ y :=
    PiTower.Round8PureGmTrdegTwo.linearIndependent_mul_zpow_of_transcendental hθ_trans
      (mul_ne_zero hlog2_ne (zpow_ne_zero (-5) hθ_ne))
      (fun a b hab => Fin.ext (Int.natCast_inj.mp hab))
  have hxK : ∀ i, x i ∈ LC := fun i => by
    dsimp only [x]
    rcases Int.eq_nat_or_neg ((i.1 : ℤ) - 5) with ⟨n, hn | hn⟩
    · rw [hn, zpow_natCast]; exact LC.pow_mem hθC n
    · rw [hn, zpow_neg, zpow_natCast]; exact LC.inv_mem (LC.pow_mem hθC n)
  have hgrid : ∀ i j, Complex.exp (x i * y j) ∈ LC := by
    intro i j
    let k : ℤ := (i.1 : ℤ) + (j.1 : ℤ) - 10
    have hk_lo : -10 ≤ k := by dsimp [k]; omega
    have hk_hi : k ≤ 11 := by dsimp [k]; have := i.2; have := j.2; omega
    have hpow_z : θC ^ k = (((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) : ℝ) : ℂ) := by
      have hr : ((2 : ℝ) ^ Real.sqrt 2) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) := by
        rw [← Real.rpow_intCast ((2 : ℝ) ^ Real.sqrt 2) k, ← Real.rpow_mul zero_le_two]
        ring_nf
      rw [← hr]
      dsimp only [θC, θR]
      rw [Complex.ofReal_zpow]
    have hxy : x i * y j = ((Real.log 2 * (2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) : ℝ) : ℂ) := by
      have hk_eq : θC ^ ((i.1 : ℤ) - 5) * (θC ^ (-5 : ℤ) * θC ^ (j.1 : ℤ)) = θC ^ k := by
        rw [← zpow_add₀ hθ_ne, ← zpow_add₀ hθ_ne]
        congr 1
        dsimp only [k]
        ring
      calc x i * y j
          = (Real.log 2 : ℂ) * (θC ^ ((i.1 : ℤ) - 5) * (θC ^ (-5 : ℤ) * θC ^ (j.1 : ℤ))) := by
            dsimp only [x, y]; ring
        _ = (Real.log 2 : ℂ) * θC ^ k := by rw [hk_eq]
        _ = ((Real.log 2 * (2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) : ℝ) : ℂ) := by
            rw [hpow_z]; push_cast; rfl
    rw [hxy, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos zero_lt_two]
    by_cases hk0 : k = 0
    · rw [hk0]
      simp only [Int.cast_zero, zero_mul, Real.rpow_zero, Real.rpow_one]
      exact ⟨(2 : ℝ), LR.intCast_mem 2, by simp [ι]⟩
    · have hk_mem : k ∈ (Finset.Icc (-10 : ℤ) 11).erase 0 :=
        Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩⟩
      exact ⟨(2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2)),
        IntermediateField.subset_adjoin ℚ S (Set.mem_union_right _ ⟨k, hk_mem, rfl⟩), rfl⟩
  have htr3C := three_le_trdeg_ga_gm_11_12_of_measure_deg3 LC hθC htr2C hmeas
    (by decide) (by decide) hx_lin hy_lin hxK hgrid
  exact PiTower.Round8EffectivePiAndLogTwoMeasures.three_le_trdeg_real_of_complex_map LR htr3C

/-- **Corollary 6a (20-Exponential Zero-`e` `e^π` Theorem, 21 numbers total!):**
`3 ≤ Algebra.trdeg ℚ ℚ(π, e^π, e^(π^2), ..., e^(π^20))` unconditionally without `e`, via
Model 2 (`11 × 10`, `x_i = π^i`, `y_j = π^{j+1}`). -/
theorem three_le_trdeg_zero_e_exp_pi_powers_twenty :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 20 ∧ r = Real.exp (Real.pi ^ k)})) := by
  let S : Set ℝ := {Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 20 ∧ r = Real.exp (Real.pi ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let LC : IntermediateField ℚ ℂ := LR.map ι
  have hpiR : Real.pi ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have hpiC : (Real.pi : ℂ) ∈ LC := ⟨Real.pi, hpiR, rfl⟩
  have htr2R : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S₈ : Set ℝ :=
      {Real.exp Real.pi, Real.exp (Real.pi ^ 2), Real.exp (Real.pi ^ 3),
       Real.exp (Real.pi ^ 4), Real.exp (Real.pi ^ 5), Real.exp (Real.pi ^ 6),
       Real.exp (Real.pi ^ 7), Real.exp (Real.pi ^ 8)}
    have hsub : IntermediateField.adjoin ℚ S₈ ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by rw [pow_one]⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨4, by omega, by omega, rfl⟩
      · exact ⟨5, by omega, by omega, rfl⟩
      · exact ⟨6, by omega, by omega, rfl⟩
      · exact ⟨7, by omega, by omega, rfl⟩
      · exact ⟨8, by omega, by omega, rfl⟩
    have h8 : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₈) := by
      exact_mod_cast PiTower.Round8PureGmTrdegTwo.two_le_trdeg_pure_exp_pi_powers_eight
    exact h8.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  have htr2C : (2 : Cardinal) ≤ Algebra.trdeg ℚ LC := real_to_complex_trdeg2 htr2R
  have hmeas := PiTower.Round8EffectivePiAndLogTwoMeasures.effective_pi_transcendence_measure_exp 5 le_rfl
  let x : Fin 11 → ℂ := fun i => (Real.pi : ℂ) ^ (i : ℕ)
  let y : Fin 10 → ℂ := fun j => (Real.pi : ℂ) ^ ((j : ℕ) + 1)
  have hx : LinearIndependent ℚ x :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex 11
  have hy_eq : y = (fun j : Fin 10 => (Real.pi : ℂ) * (Real.pi : ℂ) ^ ((j.1 : ℤ))) := by
    funext j; dsimp only [y]; rw [zpow_natCast, pow_succ']
  have hy_lin : LinearIndependent ℚ y := by
    rw [hy_eq]
    exact PiTower.Round8PureGmTrdegTwo.linearIndependent_mul_zpow_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (fun a b hab => Fin.ext (Int.natCast_inj.mp hab))
  have hxK : ∀ i, x i ∈ LC := fun i => LC.pow_mem hpiC (i : ℕ)
  have hyK : ∀ j, y j ∈ LC := fun j => by dsimp only [y]; exact LC.pow_mem hpiC ((j : ℕ) + 1)
  have hgrid : ∀ i j, Complex.exp (x i * y j) ∈ LC := by
    intro i j
    let k : ℕ := i.1 + j.1 + 1
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    have hk20 : k ≤ 20 := by dsimp only [k]; have := i.2; have := j.2; omega
    have hxy : x i * y j = ((Real.pi ^ k : ℝ) : ℂ) := by
      dsimp only [x, y, k]
      rw [← pow_add, Complex.ofReal_pow]
      congr 1
    rw [hxy, ← Complex.ofReal_exp]
    exact ⟨Real.exp (Real.pi ^ k),
      IntermediateField.subset_adjoin ℚ S (Set.mem_union_right _ ⟨k, hk1, hk20, rfl⟩), rfl⟩
  have htr3C := three_le_trdeg_ga2_gm_11_10_of_mem_exp_deg2 LC hpiC htr2C hmeas (by omega)
    hx hy_lin hxK hyK hgrid
  exact PiTower.Round8EffectivePiAndLogTwoMeasures.three_le_trdeg_real_of_complex_map LR htr3C

/-- **Corollary 6b (`21`-Power Superset Formulation of Zero-`e` `e^π`):**
`3 ≤ Algebra.trdeg ℚ ℚ(π, e^π, ..., e^(π^21))` (follows immediately from `three_le_trdeg_zero_e_exp_pi_powers_twenty`). -/
theorem three_le_trdeg_zero_e_exp_pi_powers_twenty_one :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧ r = Real.exp (Real.pi ^ k)})) := by
  have hsub : IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 20 ∧ r = Real.exp (Real.pi ^ k)}) ≤
      IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧ r = Real.exp (Real.pi ^ k)}) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro r (rfl | ⟨k, hk1, hk20, rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_union_left _ rfl)
    · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_union_right _ ⟨k, hk1, by omega, rfl⟩)
  exact three_le_trdeg_zero_e_exp_pi_powers_twenty.trans
    (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))

/-- **Corollary 6c (`19` Powers of `π` with `e`):**
`3 ≤ Algebra.trdeg ℚ ℚ(π, e, e^π, e^(π^2), ..., e^(π^19))` via Model 2 (`11 × 10`, `x_i = π^i`,
`y_j = π^j`, with `i + j = 0` anchored at `e ∈ K`). -/
theorem three_le_trdeg_e_pi_exp_pi_powers_nineteen :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.pi, Real.exp 1} ∪
        {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 19 ∧ r = Real.exp (Real.pi ^ k)})) := by
  let S : Set ℝ :=
    {Real.pi, Real.exp 1} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 19 ∧ r = Real.exp (Real.pi ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let LC : IntermediateField ℚ ℂ := LR.map ι
  have hpiR : Real.pi ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ (by simp))
  have heR : Real.exp 1 ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ (by simp))
  have hpiC : (Real.pi : ℂ) ∈ LC := ⟨Real.pi, hpiR, rfl⟩
  have heC : Complex.exp 1 ∈ LC := ⟨Real.exp 1, heR, by simp [ι, Complex.ofReal_exp]⟩
  have htr2R : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S₈ : Set ℝ :=
      {Real.exp Real.pi, Real.exp (Real.pi ^ 2), Real.exp (Real.pi ^ 3),
       Real.exp (Real.pi ^ 4), Real.exp (Real.pi ^ 5), Real.exp (Real.pi ^ 6),
       Real.exp (Real.pi ^ 7), Real.exp (Real.pi ^ 8)}
    have hsub : IntermediateField.adjoin ℚ S₈ ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by rw [pow_one]⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨4, by omega, by omega, rfl⟩
      · exact ⟨5, by omega, by omega, rfl⟩
      · exact ⟨6, by omega, by omega, rfl⟩
      · exact ⟨7, by omega, by omega, rfl⟩
      · exact ⟨8, by omega, by omega, rfl⟩
    have h8 : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₈) := by
      exact_mod_cast PiTower.Round8PureGmTrdegTwo.two_le_trdeg_pure_exp_pi_powers_eight
    exact h8.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  have htr2C : (2 : Cardinal) ≤ Algebra.trdeg ℚ LC := real_to_complex_trdeg2 htr2R
  have hmeas := PiTower.Round8EffectivePiAndLogTwoMeasures.effective_pi_transcendence_measure_exp 5 le_rfl
  let x : Fin 11 → ℂ := fun i => (Real.pi : ℂ) ^ (i : ℕ)
  let y : Fin 10 → ℂ := fun j => (Real.pi : ℂ) ^ (j : ℕ)
  have hx : LinearIndependent ℚ x :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex 11
  have hy : LinearIndependent ℚ y :=
    PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex 10
  have hxK : ∀ i, x i ∈ LC := fun i => LC.pow_mem hpiC (i : ℕ)
  have hyK : ∀ j, y j ∈ LC := fun j => LC.pow_mem hpiC (j : ℕ)
  have hgrid : ∀ i j, Complex.exp (x i * y j) ∈ LC := by
    intro i j
    let k : ℕ := i.1 + j.1
    have hk19 : k ≤ 19 := by dsimp only [k]; have := i.2; have := j.2; omega
    have hxy : x i * y j = ((Real.pi ^ k : ℝ) : ℂ) := by
      dsimp only [x, y, k]; rw [← pow_add, Complex.ofReal_pow]
    rw [hxy, ← Complex.ofReal_exp]
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]
      simpa using heC
    · exact ⟨Real.exp (Real.pi ^ k), IntermediateField.subset_adjoin ℚ S
        (Set.mem_union_right _ ⟨k, Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0), hk19, rfl⟩), rfl⟩
  have htr3C := three_le_trdeg_ga2_gm_11_10_of_mem_exp_deg2 LC hpiC htr2C hmeas (by omega)
    hx hy hxK hyK hgrid
  exact PiTower.Round8EffectivePiAndLogTwoMeasures.three_le_trdeg_real_of_complex_map LR htr3C

end RecordTightCorollaries

/-! ## Section 4: O3 Hypothesis-Necessity & Margin Controls -/

section O3Controls

/-- **O3 Control 1 (`θ = 2` Collapse for the `11 × 12` Grid):**
replacing the transcendental tower exponent `π` by rational `θ = 2` collapses
`ℚ(π, {2^(2^k) | 1 ≤ k ≤ 21})` to `ℚ(π)` of `trdeg_ℚ ≤ 1`, refuting `3 ≤ Algebra.trdeg ℚ`. -/
theorem o3_ga_gm_11_12_collapses_at_theta_two :
    let K₂ := IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧ r = (2 : ℝ) ^ ((2 : ℝ) ^ k)})
    Algebra.trdeg ℚ K₂ ≤ 1 ∧ ¬ ((3 : Cardinal) ≤ Algebra.trdeg ℚ K₂) := by
  let S₂ : Set ℝ := {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧ r = (2 : ℝ) ^ ((2 : ℝ) ^ k)}
  have hrat : ∀ r ∈ S₂, ∃ q : ℚ, r = (q : ℝ) := by
    rintro r ⟨k, _, _, rfl⟩
    refine ⟨((2 : ℕ) ^ (2 ^ k) : ℚ), ?_⟩
    have h1 : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
      have : (k : ℝ) = ((k : ℕ) : ℝ) := rfl
      rw [Real.rpow_natCast]
      norm_cast
    have h2 : (2 : ℝ) ^ ((2 : ℝ) ^ (k : ℝ)) = (((2 : ℕ) ^ (2 ^ k) : ℕ) : ℝ) := by
      rw [h1, Real.rpow_natCast]
      norm_cast
    simpa [Rat.cast_natCast] using h2
  have h0 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) = 0 :=
    (PiTower.Round8PureGmTrdegTwo.adjoin_eq_bot_and_trdeg_zero_of_forall_ratCast hrat).2.1
  have h1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi} ∪ S₂)) ≤ 1 := by
    rw [Set.singleton_union]
    have hstep := PiTower.MoonshotFourExpAndTowerReductions.trdeg_adjoin_insert_le_add_one Real.pi S₂
    rw [h0, zero_add] at hstep
    exact hstep
  refine ⟨h1, fun h3 => ?_⟩
  have hcontra : (3 : Cardinal) ≤ 1 := h3.trans h1
  norm_num at hcontra

/-- **O3 Control 2 (`x = 0` Hypothesis Failure for Model 2 `11 × 10`):**
setting `x = 0` breaks `LinearIndependent ℚ x` and collapses all `11 × 10` exponentials to `1`. -/
theorem o3_ga2_gm_11_10_x_zero_collapses {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β]) :
    ∃ (x : Fin 11 → ℂ) (y : Fin 10 → ℂ),
      ¬ LinearIndependent ℚ x ∧ LinearIndependent ℚ y ∧
      (∀ i j, Complex.exp (x i * y j) = 1) ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range x ∪ Set.range (fun q : Fin 11 × Fin 10 => Complex.exp (x q.1 * y q.2)))) = 0 := by
  have hα : Transcendental ℚ α := hind.transcendental 0
  let x : Fin 11 → ℂ := fun _ => 0
  let y : Fin 10 → ℂ := fun j => α ^ (j : ℕ)
  refine ⟨x, y, ?_, PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental hα 10,
    fun _ _ => by simp [x], ?_⟩
  · intro hx
    have h0 := Fintype.linearIndependent_iff.mp hx (fun _ => 1) (by simp [x]) ⟨0, by decide⟩
    exact one_ne_zero h0
  · have hInt : ∀ z ∈ (Set.range x ∪ Set.range (fun q : Fin 11 × Fin 10 => Complex.exp (x q.1 * y q.2))),
        IsIntegral ℚ z := by
      rintro z (⟨i, rfl⟩ | ⟨q, rfl⟩)
      · exact isIntegral_zero
      · simp only [x, zero_mul, Complex.exp_zero]
        exact isIntegral_one
    have _ : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ
        (Set.range x ∪ Set.range (fun q : Fin 11 × Fin 10 => Complex.exp (x q.1 * y q.2)))) :=
      IntermediateField.isAlgebraic_adjoin hInt
    exact trdeg_eq_zero

/-- **O3 Control 3 (Exact Model 1 & Model 2 Integer Exponent-Margin Certificate):**
verifies the sharp polynomial-threshold inequalities `6 * 9 < 55` (Model 1 `11 × 12`, `G_a × G_m^{12}`)
and `6 * 15 < 91` (Model 2 `11 × 10`, `G_a^2 × G_m^{10}`) along with all defining exponent identities. -/
theorem o3_model1_model2_exponent_margins :
    (6 * 9 < 55 ∧ 6 * 15 < 91) ∧
    (11 * 5 = 55 ∧ 7 + 12 * 4 = 55 ∧ 5 + 4 = 9) ∧
    (11 * 7 + 14 = 91 ∧ 11 + 10 * 8 = 91 ∧ 7 + 8 = 15) := by
  decide

end O3Controls

end

end PiTower.Staging.W12A1BivarCoupledTrdegThree
