import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.GeometricGridGelfondQuartic
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.Round8BetaIntegralsAndGammaQuarter
import PiTower.Verified.Round8CMQuasiPeriodsAndChudnovskyReduction
import PiTower.Verified.Round8ChudnovskyRowExtrapolation
import PiTower.Verified.Round8ChudnovskyRowJets
import PiTower.Verified.Round8ChudnovskySiegelStep
import PiTower.Verified.Round8ChudnovskySummedMultiplicity
import PiTower.Verified.Round8EllipticValenceAndComplexMultiplication
import PiTower.Verified.Round8LemniscatePeriodIntegral
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8SchneiderJetArithmetic
import PiTower.Verified.Round8SchneiderLatticePeriods
import PiTower.Verified.Round8SchneiderQuasiPeriodsAndZeta
import PiTower.Verified.Round8SchneiderTauJetArithmetic
import PiTower.Verified.Round8WeierstrassZetaAndLegendre

/-
# Chudnovsky's theorem (1976): `π` and `Γ(1/4)` are algebraically independent

Main results.
* `chudnovsky_pi_div_omega1_eta1_div_omega1_algIndep`: for every period pair with algebraic
  invariants `g₂`, `g₃`, the numbers `π / ω₁` and `η₁ / ω₁` are algebraically independent over `ℚ`.
* `chudnovsky_pi_gamma_quarter_algIndep`: `π` and `Γ(1/4)` are algebraically independent over `ℚ`
  (the lemniscatic pair `g₂ = 4`, `g₃ = 0` and the reduction of
  `Round8CMQuasiPeriodsAndChudnovskyReduction`).
* `transcendental_gamma_quarter`: `Γ(1/4)` is transcendental.
* O3, `o3_chudnovsky_needs_alg_invariants`: the square lattice scaled by `π` has `π / ω₁ = 1`.

Proof of the elliptic form. Put `θ = κ = η₁ / ω₁`, transcendental by Schneider's theorem
(`transcendental_weierstrassEta1_div_omega1`). Suppose `π / ω₁` is algebraic over `ℚ(θ)`. Then
`g₂ / 2`, `℘(ω₂ / 2)`, `κ` and `rowStep / 2 = ∓ π i / ω₁` have multiplication tables over `ℤ[θ]`
(`exists_package`), and so do all jets of `℘ ^ i * zetaTwist ^ j` at the rows
`rowPt k = ω₂ / 2 + k ω₂` (`chudnovsky_row_jets_rep_uncond`).

One step (`chudStep`), for parameters `L₁`, `L₂`, `T`, `K`, `K'`, `H`:
1. Siegel's lemma over `ℤ[θ]` (`chudnovsky_siegel_step_exact`, count `4 T K D² ≤ L₁ L₂`) gives
   `P = ∑ p (i, j) (θ) v ^ i u ^ j ≠ 0` whose jets of order `< T` vanish at the rows `k < K`.
2. The summed multiplicity estimate (`exists_min_row_iteratedDeriv_ne_zero`, count
   `4 L₁ L₂ + 2 L₂ + 2 L₁ K' < K' T`) gives a row `k₀ < K'` and a first nonzero jet `γ` of order
   `t₀ < T`.
3. Extrapolation (`chudnovsky_row_extrapolation_bound`) at radius
   `R = 6 (K + K' + H + 1) (‖ω₁‖ + ‖ω₂‖)`: the zeros on the rows `k < K` and their `ω₁`-translates
   `|h| ≤ H` give the factor `(1/2) ^ (T K (2 H + 1))`, against the growth `exp (A (L₁ + L₂) R²)`.
4. `γ` has a multiplication table (`rep_aux_jet`), and `norm_step` gives `Q ∈ ℤ[X]`, `Q ≠ 0`, of
   controlled degree and length with `‖Q(θ)‖ * 2 ^ G` bounded by a natural number, as soon as
   `2 An (L₁ + L₂) Rn² + G ≤ T K (2 H + 1)`.

Parameters (`chudSeq`). With `n = M₀ m`: `L₁ = 2 D² n⁷`, `L₂ = 2 n⁷`, `T = n⁸`, `K = n⁶`,
`K' = (32 D² + 8) n⁶`, `H = n⁶`, `G = n²⁰`. The Siegel count is an equality, the multiplicity
count holds for `n ≥ 8 D² + 1`, and `T K (2 H + 1) = 2 n²⁰ + n¹⁴` beats the growth, which is of
order `n¹⁹`, once `n ≥ 2 An (2 D² + 2) (1 + 6 (32 D² + 11) Ωn)²`. Degree and logarithmic length of
`Q` are of order `n⁹`, so `PiTowerTrdegTwo.gelfond_contradiction` applies.

Attribution: the theorem is due to G. V. Chudnovsky (1976). No source was read while writing this
file, so no bibliographic details are given here, and the parameter schedule above was worked out
for this formalization and was not compared with the original proof.
-/

namespace PiTower.Round8ChudnovskyPiGammaQuarter

open Polynomial
open scoped Polynomial.Bivariate
open PiTower.PiTowerTrdegTwo
  (Rep polyLen norm_aeval_le_polyLen aeval_ne_zero_of_transcendental beta_ne_zero norm_step
   exists_package EBN ebn_const ebn_mul ebn_pow ebn_const_pow ebn_poly ebn_poly_pow
   gelfond_contradiction algebraicIndependent_pair_of_transcendental)
open PiTower.Round8ChudnovskySummedMultiplicity
  (kappa zetaTwist rowStep rowPt degU auxPoly auxPoly_ne_zero natDegree_auxPoly_le degU_auxPoly_le
   iteratedDeriv_auxPoly_rowPt coeffNormSum_auxPoly_le exists_min_row_iteratedDeriv_ne_zero
   rowStep_div_two_eq weierstrassP_half_omega2_add_kappa_ne_zero_of_isAlgebraic)
open PiTower.Round8ChudnovskySiegelStep
  (chudnovskyJetDeg chudnovskyJetLen one_le_chudnovskyJetLen chudnovsky_siegel_step_exact
   rep_aux_jet)
open PiTower.Round8ChudnovskyRowJets (chudnovsky_row_jets_rep_uncond)
open PiTower.Round8ChudnovskyRowExtrapolation (chudnovsky_row_extrapolation_bound)
open PiTower.Round8SchneiderEllipticFoundation (omega1_ne_zero)
open PiTower.Round8SchneiderQuasiPeriodsAndZeta (transcendental_weierstrassEta1_div_omega1)
open PiTower.Round8LemniscatePeriodIntegral (exists_periodPair_g2_four_g3_zero_real)
open PiTower.Round8CMQuasiPeriodsAndChudnovskyReduction
  (algIndep_pi_gamma_quarter_of_algIndep_pi_div_omega1_eta1_div_omega1
   transcendental_gamma_quarter_of_algIndep_omega1_eta1
   algIndep_omega1_eta1_of_algIndep_pi_div_omega1_eta1_div_omega1)
open PiTower.Round8EllipticValenceAndComplexMultiplication (periodPairHomothety)
open PiTower.Round8SchneiderLatticePeriods (squarePeriodPair)
open PiTower.Round8SchneiderJetArithmetic (isAlgebraic_div_two)
open PiTower.Round8SchneiderTauJetArithmetic (isAlgebraic_weierstrassP_half_omega2)
open PiTower.GeometricGridGelfondQuartic (isAlgebraic_adjoin_simple_gen)
open PiTower.Round8WeierstrassZetaAndLegendre (weierstrassEta1)

noncomputable section

/- ## Part A: coefficient sums -/

private lemma coeff_coeff_swap_aux (P : ℂ[X][Y]) (m n : ℕ) :
    ((Bivariate.swap P).coeff m).coeff n = (P.coeff n).coeff m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial k q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial j r =>
      rw [Bivariate.swap_monomial_monomial, coeff_monomial, coeff_monomial]
      by_cases hj : j = m <;> by_cases hk : k = n <;> simp [hj, hk, coeff_monomial]

private lemma natDegree_coeff_le_degU (P : ℂ[X][Y]) (n : ℕ) : (P.coeff n).natDegree ≤ degU P := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have hm' : (Bivariate.swap P).natDegree < m := hm
  rw [← coeff_coeff_swap_aux, coeff_eq_zero_of_natDegree_lt hm', coeff_zero]

private lemma coeffSupportSum_le (P : ℂ[X][Y]) :
    ∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support, ‖(P.coeff n).coeff m‖ ≤
      ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (degU P + 1),
        ‖(P.coeff i).coeff j‖ := by
  refine (Finset.sum_le_sum fun n _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg supp_subset_range_natDegree_succ
      fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
  exact supp_subset_range_natDegree_succ.trans
    (Finset.range_subset_range.mpr (Nat.succ_le_succ (natDegree_coeff_le_degU P n)))

/- ## Part B: one step of the method -/

private def stepHp (b : ℤ[X]) (δ c h L₁ L₂ T K : ℕ) : ℕ :=
  (chudnovskyJetDeg b δ L₁ L₂ T + 1) *
    (L₁ * L₂ * (chudnovskyJetDeg b δ L₁ L₂ T + 1) * chudnovskyJetLen b c h L₁ L₂ T K)

private def stepHg (b : ℤ[X]) (δ c h L₁ L₂ T K K' : ℕ) : ℕ :=
  L₁ * L₂ * (stepHp b δ c h L₁ L₂ T K * chudnovskyJetLen b c h L₁ L₂ T K')

private def stepFinal (b : ℤ[X]) (D δ c h Θn ρn An Ωn L₁ L₂ T K K' H : ℕ) : ℕ :=
  (polyLen b * Θn ^ b.natDegree) ^ (2 * L₁ + L₂ + T) *
    (T ^ T * (L₁ * L₂ * (stepHp b δ c h L₁ L₂ T K * Θn ^ chudnovskyJetDeg b δ L₁ L₂ T)) *
      An ^ (L₁ + L₂ + 1) * (1 + 6 * (K + K' + H + 1) * Ωn) ^ L₂) *
    (D.factorial * stepHg b δ c h L₁ L₂ T K K' ^ D *
      Θn ^ (D * (chudnovskyJetDeg b δ L₁ L₂ T + chudnovskyJetDeg b δ L₁ L₂ T)) * ρn)

private theorem chudStep {L : PeriodPair} {θ : ℂ} (hθ : Transcendental ℚ θ)
    (hκ : PeriodPair.weierstrassP L (L.ω₂ / 2) + kappa L ≠ 0)
    {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h c : ℕ}
    (hjet : ∀ i j t k : ℕ, Rep θ β b (2 * i + j + t) (δ * (2 * i + j + t))
      ((c * (t + 1) * (k + 1) * (h + 1)) ^ (2 * i + j + t + 1))
      (iteratedDeriv t (fun z => PeriodPair.weierstrassP L z ^ i * zetaTwist L z ^ j)
        (rowPt L k)))
    {A : ℝ} (hA1 : 1 ≤ A)
    (hext : ∀ (K T H k₀ t₀ : ℕ) (P : ℂ[X][Y]),
      (∀ k < K, ∀ t < T, iteratedDeriv t
        (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) = 0) →
      (∀ t < t₀, iteratedDeriv t
        (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k₀) = 0) →
      ∀ R : ℝ, 4 * ((K : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) ≤ R →
        ‖iteratedDeriv t₀ (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z))
            (rowPt L k₀)‖ ≤
          (t₀.factorial : ℝ) *
            (∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support, ‖(P.coeff n).coeff m‖) *
            A ^ (P.natDegree + degU P + 1) * (1 + R) ^ (degU P) *
            Real.exp (A * ((P.natDegree : ℝ) + degU P) * R ^ 2) *
            (3 * ((K : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) / R) ^ (T * K * (2 * H + 1)))
    {Θn ρn An Ωn : ℕ} (hΘ1 : 1 ≤ Θn) (hΘ : ‖θ‖ ≤ Θn) (k0 : Fin D)
    (hρ : ∑ j, ‖β j‖ ≤ ρn * ‖β k0‖) (hAn : A ≤ An) (hΩ : ‖L.ω₁‖ + ‖L.ω₂‖ ≤ Ωn)
    {L₁ L₂ T K K' H G : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hcount : 4 * (T * K) * D ^ 2 ≤ L₁ * L₂)
    (hze : 4 * L₁ * L₂ + 2 * L₂ + 2 * L₁ * K' < K' * T)
    (hgain : 2 * (An * (L₁ + L₂) * (1 + 6 * (K + K' + H + 1) * Ωn) ^ 2) + G ≤
      T * K * (2 * H + 1)) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧
      Q.natDegree ≤ D * (chudnovskyJetDeg b δ L₁ L₂ T + chudnovskyJetDeg b δ L₁ L₂ T) ∧
      polyLen Q ≤ D.factorial * stepHg b δ c h L₁ L₂ T K K' ^ D ∧
      ‖aeval θ Q‖ * 2 ^ G ≤ (stepFinal b D δ c h Θn ρn An Ωn L₁ L₂ T K K' H : ℝ) := by
  classical
  have hbθ : aeval θ b ≠ 0 := aeval_ne_zero_of_transcendental hθ hb
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  -- Step 1: Siegel
  obtain ⟨p, ⟨lam₀, hlam₀⟩, hpd, hpl, hpz⟩ := chudnovsky_siegel_step_exact
    (jet := fun i j t k => iteratedDeriv t
      (fun z => PeriodPair.weierstrassP L z ^ i * zetaTwist L z ^ j) (rowPt L k))
    hjet hbθ ⟨k0, hβk⟩ hT hK hcount
  have hpl' : ∀ lam, polyLen (p lam) ≤ stepHp b δ c h L₁ L₂ T K := hpl
  -- Step 2: the auxiliary polynomial
  obtain ⟨a, ha⟩ : ∃ a : Fin L₁ × Fin L₂ → ℂ, a = fun lam => aeval θ (p lam) := ⟨_, rfl⟩
  have hP : auxPoly a ≠ 0 := by
    refine auxPoly_ne_zero ⟨lam₀, ?_⟩
    rw [ha]
    exact aeval_ne_zero_of_transcendental hθ hlam₀
  have hjetF : ∀ t k : ℕ, iteratedDeriv t
      (fun z => (auxPoly a).evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) =
      ∑ lam : Fin L₁ × Fin L₂, aeval θ (p lam) * iteratedDeriv t
        (fun z => PeriodPair.weierstrassP L z ^ (lam.1 : ℕ) * zetaTwist L z ^ (lam.2 : ℕ))
          (rowPt L k) := by
    intro t k
    rw [iteratedDeriv_auxPoly_rowPt, ha]
  have hvan : ∀ k < K, ∀ t < T, iteratedDeriv t
      (fun z => (auxPoly a).evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z))
      (rowPt L k) = 0 := fun k hk t ht => by
    rw [hjetF]
    exact hpz t ht k hk
  -- Step 3: the first nonzero jet
  have hd₁ : (auxPoly a).natDegree ≤ L₁ := natDegree_auxPoly_le a
  have hd₂ : degU (auxPoly a) ≤ L₂ := degU_auxPoly_le a
  have hKT : 4 * (auxPoly a).natDegree * degU (auxPoly a) + 2 * degU (auxPoly a) +
      2 * (auxPoly a).natDegree * K' < K' * T := by
    refine lt_of_le_of_lt ?_ hze
    gcongr
  obtain ⟨k₀, hk₀, t₀, ht₀, hlow, hne⟩ := exists_min_row_iteratedDeriv_ne_zero L hκ hP hKT
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, γ = iteratedDeriv t₀
      (fun z => (auxPoly a).evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z))
      (rowPt L k₀) := ⟨_, rfl⟩
  rw [← hγ] at hne
  -- Step 4: multiplication table and norm
  have hγrep : Rep θ β b (2 * L₁ + L₂ + T)
      (chudnovskyJetDeg b δ L₁ L₂ T + chudnovskyJetDeg b δ L₁ L₂ T)
      (stepHg b δ c h L₁ L₂ T K K') γ := by
    rw [hγ, hjetF]
    exact rep_aux_jet hjet p hpd hpl' ht₀ hk₀
  have hhp1 : 1 ≤ stepHp b δ c h L₁ L₂ T K :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL₁ hL₂)
      (Nat.succ_pos _)) (one_le_chudnovskyJetLen b c h L₁ L₂ T K))
  have hhg1 : 1 ≤ stepHg b δ c h L₁ L₂ T K K' :=
    Nat.mul_pos (Nat.mul_pos hL₁ hL₂)
      (Nat.mul_pos hhp1 (one_le_chudnovskyJetLen b c h L₁ L₂ T K'))
  obtain ⟨Q, hQne, hQdeg, hQlen, hQnorm⟩ := norm_step hθ hb hβ hhg1 hne hγrep hΘ1' hΘ k0
  refine ⟨Q, hQne, hQdeg, hQlen, ?_⟩
  -- Step 5: the analytic bound for the first nonzero jet
  obtain ⟨ωb, hωb⟩ : ∃ ωb : ℝ, ωb = ‖L.ω₁‖ + ‖L.ω₂‖ := ⟨_, rfl⟩
  have hωpos : 0 < ωb := by
    rw [hωb]
    exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (omega1_ne_zero L)) (norm_nonneg _)
  rw [← hωb] at hΩ
  obtain ⟨Rn, hRn⟩ : ∃ Rn : ℕ, Rn = 1 + 6 * (K + K' + H + 1) * Ωn := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 6 * ((K : ℝ) + K' + H + 1) * ωb := ⟨_, rfl⟩
  have hk₀' : (k₀ : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hk₀.le
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hk0 : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
  have hRpos : 0 < R := by
    rw [hR]
    exact mul_pos (by linarith) hωpos
  have hR4 : 4 * ((K : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) ≤ R := by
    rw [hR, ← hωb]
    exact mul_le_mul_of_nonneg_right (by linarith) hωpos.le
  have hbound := hext K T H k₀ t₀ (auxPoly a) hvan hlow R hR4
  rw [← hγ, ← hωb] at hbound
  have hratio : 3 * ((K : ℝ) + k₀ + H + 1) * ωb / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hRpos, hR]
    have h1 : 3 * ((K : ℝ) + k₀ + H + 1) * ωb ≤ 3 * ((K : ℝ) + K' + H + 1) * ωb :=
      mul_le_mul_of_nonneg_right (by linarith) hωpos.le
    linarith
  have hratio0 : 0 ≤ 3 * ((K : ℝ) + k₀ + H + 1) * ωb / R :=
    div_nonneg (mul_nonneg (by linarith) hωpos.le) hRpos.le
  have hAn1 : (1 : ℝ) ≤ (An : ℝ) := hA1.trans hAn
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hRn1 : (1 : ℝ) + R ≤ (Rn : ℝ) := by
    rw [hRn, hR]
    push_cast
    have h1 : 6 * ((K : ℝ) + K' + H + 1) * ωb ≤ 6 * ((K : ℝ) + K' + H + 1) * (Ωn : ℝ) :=
      mul_le_mul_of_nonneg_left hΩ (by linarith)
    linarith
  have hRRn : R ≤ (Rn : ℝ) := by linarith
  have hR1 : (0 : ℝ) ≤ 1 + R := by linarith
  have h_i : (t₀.factorial : ℝ) ≤ ((T ^ T : ℕ) : ℝ) := by
    exact_mod_cast (Nat.factorial_le_pow t₀).trans
      ((Nat.pow_le_pow_left ht₀.le t₀).trans (Nat.pow_le_pow_right hT ht₀.le))
  have h_ii : (∑ n ∈ (auxPoly a).support, ∑ m ∈ ((auxPoly a).coeff n).support,
      ‖((auxPoly a).coeff n).coeff m‖) ≤
      ((L₁ * L₂ * (stepHp b δ c h L₁ L₂ T K * Θn ^ chudnovskyJetDeg b δ L₁ L₂ T) : ℕ) : ℝ) := by
    refine (coeffSupportSum_le _).trans ((coeffNormSum_auxPoly_le a).trans ?_)
    have hterm : ∀ lam ∈ (Finset.univ : Finset (Fin L₁ × Fin L₂)), ‖a lam‖ ≤
        ((stepHp b δ c h L₁ L₂ T K * Θn ^ chudnovskyJetDeg b δ L₁ L₂ T : ℕ) : ℝ) := by
      intro lam _
      rw [ha]
      refine (norm_aeval_le_polyLen θ (p lam) hΘ1' hΘ (hpd lam)).trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpl' lam) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h_iii : A ^ ((auxPoly a).natDegree + degU (auxPoly a) + 1) ≤
      ((An ^ (L₁ + L₂ + 1) : ℕ) : ℝ) := by
    push_cast
    exact (pow_le_pow_left₀ hA0 hAn _).trans (pow_le_pow_right₀ hAn1 (by omega))
  have h_iv : (1 + R) ^ degU (auxPoly a) ≤ ((Rn ^ L₂ : ℕ) : ℝ) := by
    push_cast
    exact (pow_le_pow_left₀ hR1 hRn1 _).trans (pow_le_pow_right₀ (by linarith) hd₂)
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = An * (L₁ + L₂) * Rn ^ 2 := ⟨_, rfl⟩
  have h_v : Real.exp (A * (((auxPoly a).natDegree : ℝ) + degU (auxPoly a)) * R ^ 2) ≤
      (2 : ℝ) ^ (2 * E) := by
    have hle : A * (((auxPoly a).natDegree : ℝ) + degU (auxPoly a)) * R ^ 2 ≤ (E : ℝ) * 1 := by
      rw [hE]
      push_cast
      have h1 : ((auxPoly a).natDegree : ℝ) + degU (auxPoly a) ≤ (L₁ : ℝ) + L₂ := by
        exact_mod_cast Nat.add_le_add hd₁ hd₂
      have h2 : R ^ 2 ≤ (Rn : ℝ) ^ 2 := pow_le_pow_left₀ hRpos.le hRRn 2
      have h3 : (0 : ℝ) ≤ ((auxPoly a).natDegree : ℝ) + degU (auxPoly a) := by positivity
      rw [mul_one]
      exact mul_le_mul (mul_le_mul hAn h1 h3 (by linarith)) h2 (by positivity) (by positivity)
    have h3 : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp (A * (((auxPoly a).natDegree : ℝ) + degU (auxPoly a)) * R ^ 2)
        ≤ Real.exp ((E : ℝ) * 1) := Real.exp_le_exp.mpr hle
      _ = Real.exp 1 ^ E := Real.exp_nat_mul 1 E
      _ ≤ 4 ^ E := pow_le_pow_left₀ (Real.exp_pos 1).le h3 E
      _ = 2 ^ (2 * E) := by
          rw [pow_mul]
          norm_num
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = T * K * (2 * H + 1) := ⟨_, rfl⟩
  rw [← hRn, ← hE, ← hM] at hgain
  rw [← hM] at hbound
  have h_vi : (3 * ((K : ℝ) + k₀ + H + 1) * ωb / R) ^ M ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_left₀ hratio0 hratio M
  have h_vii : (2 : ℝ) ^ (2 * E) * (1 / 2) ^ M * 2 ^ G ≤ 1 := by
    calc (2 : ℝ) ^ (2 * E) * (1 / 2) ^ M * 2 ^ G = 2 ^ (2 * E + G) * (1 / 2) ^ M := by
          rw [pow_add]
          ring
      _ ≤ 2 ^ M * (1 / 2) ^ M :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hgain) (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = T ^ T *
      (L₁ * L₂ * (stepHp b δ c h L₁ L₂ T K * Θn ^ chudnovskyJetDeg b δ L₁ L₂ T)) *
      An ^ (L₁ + L₂ + 1) * Rn ^ L₂ := ⟨_, rfl⟩
  have hγle : ‖γ‖ * 2 ^ G ≤ (X : ℝ) := by
    have hprod : ‖γ‖ ≤ ((T ^ T : ℕ) : ℝ) *
        ((L₁ * L₂ * (stepHp b δ c h L₁ L₂ T K * Θn ^ chudnovskyJetDeg b δ L₁ L₂ T) : ℕ) : ℝ) *
        ((An ^ (L₁ + L₂ + 1) : ℕ) : ℝ) * ((Rn ^ L₂ : ℕ) : ℝ) * (2 : ℝ) ^ (2 * E) *
        (1 / 2) ^ M := by
      refine hbound.trans ?_
      gcongr
    have hXcast : ((T ^ T : ℕ) : ℝ) *
        ((L₁ * L₂ * (stepHp b δ c h L₁ L₂ T K * Θn ^ chudnovskyJetDeg b δ L₁ L₂ T) : ℕ) : ℝ) *
        ((An ^ (L₁ + L₂ + 1) : ℕ) : ℝ) * ((Rn ^ L₂ : ℕ) : ℝ) = (X : ℝ) := by
      rw [hX]
      push_cast
      ring
    rw [hXcast] at hprod
    calc ‖γ‖ * 2 ^ G ≤ ((X : ℝ) * (2 : ℝ) ^ (2 * E) * (1 / 2) ^ M) * 2 ^ G :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (X : ℝ) * ((2 : ℝ) ^ (2 * E) * (1 / 2) ^ M * 2 ^ G) := by ring
      _ ≤ (X : ℝ) * 1 := mul_le_mul_of_nonneg_left h_vii (Nat.cast_nonneg X)
      _ = (X : ℝ) := mul_one _
  -- Step 6: the norm polynomial is small
  have hβpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
  obtain ⟨Gn, hGn⟩ : ∃ Gn : ℕ, Gn = D.factorial * stepHg b δ c h L₁ L₂ T K K' ^ D := ⟨_, rfl⟩
  rw [← hGn] at hQnorm
  have h1 : ‖aeval θ Q‖ * ‖β k0‖ ≤ (‖aeval θ b‖ ^ (2 * L₁ + L₂ + T) * ‖γ‖ * ((Gn : ℝ) *
      (Θn : ℝ) ^ (D * (chudnovskyJetDeg b δ L₁ L₂ T + chudnovskyJetDeg b δ L₁ L₂ T)) *
      (ρn : ℝ))) * ‖β k0‖ := by
    calc ‖aeval θ Q‖ * ‖β k0‖
        ≤ ‖aeval θ b‖ ^ (2 * L₁ + L₂ + T) * ‖γ‖ * ((Gn : ℝ) *
            (Θn : ℝ) ^ (D * (chudnovskyJetDeg b δ L₁ L₂ T + chudnovskyJetDeg b δ L₁ L₂ T)) *
            ∑ j, ‖β j‖) := hQnorm
      _ ≤ ‖aeval θ b‖ ^ (2 * L₁ + L₂ + T) * ‖γ‖ * ((Gn : ℝ) *
            (Θn : ℝ) ^ (D * (chudnovskyJetDeg b δ L₁ L₂ T + chudnovskyJetDeg b δ L₁ L₂ T)) *
            ((ρn : ℝ) * ‖β k0‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity))
            (by positivity)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_right h1 hβpos
  have hbnorm : ‖aeval θ b‖ ≤ ((polyLen b * Θn ^ b.natDegree : ℕ) : ℝ) := by
    refine (norm_aeval_le_polyLen θ b hΘ1' hΘ le_rfl).trans (le_of_eq ?_)
    push_cast
    rfl
  calc ‖aeval θ Q‖ * 2 ^ G
      ≤ (‖aeval θ b‖ ^ (2 * L₁ + L₂ + T) * ‖γ‖ * ((Gn : ℝ) *
          (Θn : ℝ) ^ (D * (chudnovskyJetDeg b δ L₁ L₂ T + chudnovskyJetDeg b δ L₁ L₂ T)) *
          (ρn : ℝ))) * 2 ^ G := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ‖aeval θ b‖ ^ (2 * L₁ + L₂ + T) * (‖γ‖ * 2 ^ G) * ((Gn : ℝ) *
          (Θn : ℝ) ^ (D * (chudnovskyJetDeg b δ L₁ L₂ T + chudnovskyJetDeg b δ L₁ L₂ T)) *
          (ρn : ℝ)) := by ring
    _ ≤ ((polyLen b * Θn ^ b.natDegree : ℕ) : ℝ) ^ (2 * L₁ + L₂ + T) * (X : ℝ) * ((Gn : ℝ) *
          (Θn : ℝ) ^ (D * (chudnovskyJetDeg b δ L₁ L₂ T + chudnovskyJetDeg b δ L₁ L₂ T)) *
          (ρn : ℝ)) :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbnorm _) hγle (by positivity)
          (by positivity)) le_rfl (by positivity) (by positivity)
    _ = (stepFinal b D δ c h Θn ρn An Ωn L₁ L₂ T K K' H : ℝ) := by
        unfold stepFinal
        rw [hX, hGn, hRn]
        push_cast
        ring

/- ## Part C: the parameter choice
`n = M₀ m`, `L₁ = 2 D² n⁷`, `L₂ = 2 n⁷`, `T = n⁸`, `K = n⁶`, `K' = (32 D² + 8) n⁶`, `H = n⁶`. -/

private lemma weight_le (D n : ℕ) (hn : 1 ≤ n) :
    2 * (2 * D ^ 2 * n ^ 7) + 2 * n ^ 7 + n ^ 8 ≤ (4 * D ^ 2 + 3) * n ^ 8 := by
  have h78 : n ^ 7 ≤ n ^ 8 := Nat.pow_le_pow_right hn (by norm_num)
  calc 2 * (2 * D ^ 2 * n ^ 7) + 2 * n ^ 7 + n ^ 8 = (4 * D ^ 2 + 2) * n ^ 7 + n ^ 8 := by ring
    _ ≤ (4 * D ^ 2 + 2) * n ^ 8 + n ^ 8 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h78) _
    _ = (4 * D ^ 2 + 3) * n ^ 8 := by ring

private lemma weight_le_nine (D n : ℕ) (hn : 1 ≤ n) :
    2 * (2 * D ^ 2 * n ^ 7) + 2 * n ^ 7 + n ^ 8 ≤ (4 * D ^ 2 + 3) * n ^ 9 :=
  (weight_le D n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num)))

private lemma jetDeg_le (b : ℤ[X]) (δ D n : ℕ) (hn : 1 ≤ n) :
    chudnovskyJetDeg b δ (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) ≤
      (4 * D ^ 2 + 3) * (b.natDegree + δ) * n ^ 8 := by
  unfold chudnovskyJetDeg
  calc (2 * (2 * D ^ 2 * n ^ 7) + 2 * n ^ 7 + n ^ 8) * (b.natDegree + δ)
      ≤ (4 * D ^ 2 + 3) * n ^ 8 * (b.natDegree + δ) :=
        Nat.mul_le_mul_right _ (weight_le D n hn)
    _ = (4 * D ^ 2 + 3) * (b.natDegree + δ) * n ^ 8 := by ring

private lemma jetDeg_le_nine (b : ℤ[X]) (δ D n : ℕ) (hn : 1 ≤ n) :
    chudnovskyJetDeg b δ (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) ≤
      (4 * D ^ 2 + 3) * (b.natDegree + δ) * n ^ 9 :=
  (jetDeg_le b δ D n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num)))

private lemma count_siegel (D n : ℕ) :
    4 * (n ^ 8 * n ^ 6) * D ^ 2 ≤ 2 * D ^ 2 * n ^ 7 * (2 * n ^ 7) := le_of_eq (by ring)

private lemma count_zero (D n : ℕ) (hn : 8 * D ^ 2 + 1 ≤ n) :
    4 * (2 * D ^ 2 * n ^ 7) * (2 * n ^ 7) + 2 * (2 * n ^ 7) +
        2 * (2 * D ^ 2 * n ^ 7) * ((32 * D ^ 2 + 8) * n ^ 6) <
      (32 * D ^ 2 + 8) * n ^ 6 * n ^ 8 := by
  have hn1 : 1 ≤ n := by omega
  have hu : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ hn1
  have hv : 0 < n ^ 7 := pow_pos hn1 7
  have h1 : (16 * D ^ 2 + 8) * n ^ 6 * (8 * D ^ 2 + 1) ≤ (16 * D ^ 2 + 8) * n ^ 6 * n :=
    Nat.mul_le_mul_left _ hn
  have key : 16 * D ^ 2 * (n * n ^ 6) + 4 + 4 * D ^ 2 * ((32 * D ^ 2 + 8) * n ^ 6) <
      (32 * D ^ 2 + 8) * n ^ 6 * n := by
    nlinarith [h1, hu, Nat.zero_le (D ^ 2 * n ^ 6)]
  calc 4 * (2 * D ^ 2 * n ^ 7) * (2 * n ^ 7) + 2 * (2 * n ^ 7) +
        2 * (2 * D ^ 2 * n ^ 7) * ((32 * D ^ 2 + 8) * n ^ 6)
      = n ^ 7 * (16 * D ^ 2 * (n * n ^ 6) + 4 + 4 * D ^ 2 * ((32 * D ^ 2 + 8) * n ^ 6)) := by
        ring
    _ < n ^ 7 * ((32 * D ^ 2 + 8) * n ^ 6 * n) := Nat.mul_lt_mul_of_pos_left key hv
    _ = (32 * D ^ 2 + 8) * n ^ 6 * n ^ 8 := by ring

private lemma radius_le (D Ωn n : ℕ) (hn : 1 ≤ n) :
    1 + 6 * (n ^ 6 + (32 * D ^ 2 + 8) * n ^ 6 + n ^ 6 + 1) * Ωn ≤
      (1 + 6 * (32 * D ^ 2 + 11) * Ωn) * n ^ 6 := by
  have h6 : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ hn
  have h1 : n ^ 6 + (32 * D ^ 2 + 8) * n ^ 6 + n ^ 6 + 1 ≤ (32 * D ^ 2 + 11) * n ^ 6 := by
    calc n ^ 6 + (32 * D ^ 2 + 8) * n ^ 6 + n ^ 6 + 1
        ≤ n ^ 6 + (32 * D ^ 2 + 8) * n ^ 6 + n ^ 6 + n ^ 6 := Nat.add_le_add_left h6 _
      _ = (32 * D ^ 2 + 11) * n ^ 6 := by ring
  calc 1 + 6 * (n ^ 6 + (32 * D ^ 2 + 8) * n ^ 6 + n ^ 6 + 1) * Ωn
      ≤ n ^ 6 + 6 * ((32 * D ^ 2 + 11) * n ^ 6) * Ωn :=
        Nat.add_le_add h6 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
    _ = (1 + 6 * (32 * D ^ 2 + 11) * Ωn) * n ^ 6 := by ring

private lemma count_gain (D An Ωn n : ℕ) (hn1 : 1 ≤ n)
    (hn : 2 * An * (2 * D ^ 2 + 2) * (1 + 6 * (32 * D ^ 2 + 11) * Ωn) ^ 2 ≤ n) :
    2 * (An * (2 * D ^ 2 * n ^ 7 + 2 * n ^ 7) *
        (1 + 6 * (n ^ 6 + (32 * D ^ 2 + 8) * n ^ 6 + n ^ 6 + 1) * Ωn) ^ 2) + n ^ 20 ≤
      n ^ 8 * n ^ 6 * (2 * n ^ 6 + 1) := by
  have hR := radius_le D Ωn n hn1
  calc 2 * (An * (2 * D ^ 2 * n ^ 7 + 2 * n ^ 7) *
        (1 + 6 * (n ^ 6 + (32 * D ^ 2 + 8) * n ^ 6 + n ^ 6 + 1) * Ωn) ^ 2) + n ^ 20
      ≤ 2 * (An * (2 * D ^ 2 * n ^ 7 + 2 * n ^ 7) *
        ((1 + 6 * (32 * D ^ 2 + 11) * Ωn) * n ^ 6) ^ 2) + n ^ 20 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hR 2))) _
    _ = 2 * An * (2 * D ^ 2 + 2) * (1 + 6 * (32 * D ^ 2 + 11) * Ωn) ^ 2 * n ^ 19 + n ^ 20 := by
        ring
    _ ≤ n * n ^ 19 + n ^ 20 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _
    _ = 2 * n ^ 20 := by ring
    _ ≤ 2 * n ^ 20 + n ^ 14 := Nat.le_add_right _ _
    _ = n ^ 8 * n ^ 6 * (2 * n ^ 6 + 1) := by ring

private lemma ebn_jetLen (b : ℤ[X]) (c h D κ₀ : ℕ) (Kf : ℕ → ℕ)
    (hKf : ∀ n, 1 ≤ n → Kf n ≤ κ₀ * n ^ 6) :
    EBN (fun n => chudnovskyJetLen b c h (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) (Kf n)) := by
  unfold chudnovskyJetLen
  refine ebn_mul ?_ ?_
  · exact ebn_const_pow (polyLen b + 1) (4 * D ^ 2 + 3) fun n hn => weight_le_nine D n hn
  · refine ebn_poly_pow (c * κ₀ * (h + 1) + 1) 14 (4 * D ^ 2 + 4) (fun n hn => ?_)
      (fun n hn => ?_)
    · have h1 : c * n ^ 8 * Kf n * (h + 1) ≤ c * n ^ 8 * (κ₀ * n ^ 6) * (h + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hKf n hn))
      have h14 : 1 ≤ n ^ 14 := Nat.one_le_pow _ _ hn
      calc c * n ^ 8 * Kf n * (h + 1) + 1
          ≤ c * n ^ 8 * (κ₀ * n ^ 6) * (h + 1) + n ^ 14 := Nat.add_le_add h1 h14
        _ = (c * κ₀ * (h + 1) + 1) * n ^ 14 := by ring
    · have h8 : 1 ≤ n ^ 8 := Nat.one_le_pow _ _ hn
      calc 2 * (2 * D ^ 2 * n ^ 7) + 2 * n ^ 7 + n ^ 8 + 1
          ≤ (4 * D ^ 2 + 3) * n ^ 8 + n ^ 8 := Nat.add_le_add (weight_le D n hn) h8
        _ = (4 * D ^ 2 + 4) * n ^ 8 := by ring

private lemma ebn_jetDeg_succ (b : ℤ[X]) (δ D : ℕ) :
    EBN (fun n => chudnovskyJetDeg b δ (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) + 1) :=
  ebn_poly ((4 * D ^ 2 + 3) * (b.natDegree + δ) + 1) 8 fun n hn => by
    have h8 : 1 ≤ n ^ 8 := Nat.one_le_pow _ _ hn
    calc chudnovskyJetDeg b δ (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) + 1
        ≤ (4 * D ^ 2 + 3) * (b.natDegree + δ) * n ^ 8 + n ^ 8 :=
          Nat.add_le_add (jetDeg_le b δ D n hn) h8
      _ = ((4 * D ^ 2 + 3) * (b.natDegree + δ) + 1) * n ^ 8 := by ring

private lemma ebn_unknowns (D : ℕ) : EBN (fun n => 2 * D ^ 2 * n ^ 7 * (2 * n ^ 7)) :=
  ebn_poly (4 * D ^ 2) 14 fun n _ => le_of_eq (by ring)

private lemma ebn_stepHp (b : ℤ[X]) (δ c h D : ℕ) :
    EBN (fun n => stepHp b δ c h (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) (n ^ 6)) := by
  unfold stepHp
  exact ebn_mul (ebn_jetDeg_succ b δ D) (ebn_mul (ebn_mul (ebn_unknowns D)
    (ebn_jetDeg_succ b δ D)) (ebn_jetLen b c h D 1 (fun n => n ^ 6)
      fun n _ => le_of_eq (by ring)))

private lemma ebn_stepHg (b : ℤ[X]) (δ c h D : ℕ) :
    EBN (fun n => stepHg b δ c h (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) (n ^ 6)
      ((32 * D ^ 2 + 8) * n ^ 6)) := by
  unfold stepHg
  exact ebn_mul (ebn_unknowns D) (ebn_mul (ebn_stepHp b δ c h D)
    (ebn_jetLen b c h D (32 * D ^ 2 + 8) (fun n => (32 * D ^ 2 + 8) * n ^ 6)
      fun n _ => le_rfl))

private lemma ebn_stepLen (b : ℤ[X]) (δ c h D : ℕ) :
    EBN (fun n => D.factorial * stepHg b δ c h (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) (n ^ 6)
      ((32 * D ^ 2 + 8) * n ^ 6) ^ D) :=
  ebn_mul (ebn_const _) (ebn_pow (ebn_stepHg b δ c h D) D)

private lemma ebn_stepFinal (b : ℤ[X]) (D δ c h Θn ρn An Ωn : ℕ) :
    EBN (fun n => stepFinal b D δ c h Θn ρn An Ωn (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8)
      (n ^ 6) ((32 * D ^ 2 + 8) * n ^ 6) (n ^ 6)) := by
  unfold stepFinal
  refine ebn_mul (ebn_mul ?_ ?_) ?_
  · exact ebn_const_pow _ (4 * D ^ 2 + 3) fun n hn => weight_le_nine D n hn
  · refine ebn_mul (ebn_mul (ebn_mul ?_ ?_) ?_) ?_
    · exact ebn_poly_pow 1 8 1 (fun n _ => le_of_eq (by ring)) (fun n _ => le_of_eq (by ring))
    · exact ebn_mul (ebn_unknowns D) (ebn_mul (ebn_stepHp b δ c h D)
        (ebn_const_pow Θn ((4 * D ^ 2 + 3) * (b.natDegree + δ))
          fun n hn => jetDeg_le_nine b δ D n hn))
    · refine ebn_const_pow An (2 * D ^ 2 + 3) fun n hn => ?_
      have h79 : n ^ 7 ≤ n ^ 9 := Nat.pow_le_pow_right hn (by norm_num)
      have h9 : 1 ≤ n ^ 9 := Nat.one_le_pow _ _ hn
      calc 2 * D ^ 2 * n ^ 7 + 2 * n ^ 7 + 1 = (2 * D ^ 2 + 2) * n ^ 7 + 1 := by ring
        _ ≤ (2 * D ^ 2 + 2) * n ^ 9 + n ^ 9 := Nat.add_le_add (Nat.mul_le_mul_left _ h79) h9
        _ = (2 * D ^ 2 + 3) * n ^ 9 := by ring
    · exact ebn_poly_pow (1 + 6 * (32 * D ^ 2 + 11) * Ωn) 6 2
        (fun n hn => radius_le D Ωn n hn)
        (fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num)))
  · refine ebn_mul (ebn_mul (ebn_stepLen b δ c h D) ?_) (ebn_const ρn)
    refine ebn_const_pow Θn (D * (2 * ((4 * D ^ 2 + 3) * (b.natDegree + δ)))) fun n hn => ?_
    have hJ := jetDeg_le_nine b δ D n hn
    calc D * (chudnovskyJetDeg b δ (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) +
          chudnovskyJetDeg b δ (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8))
        ≤ D * ((4 * D ^ 2 + 3) * (b.natDegree + δ) * n ^ 9 +
          (4 * D ^ 2 + 3) * (b.natDegree + δ) * n ^ 9) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hJ hJ)
      _ = D * (2 * ((4 * D ^ 2 + 3) * (b.natDegree + δ))) * n ^ 9 := by ring

/- ## Part D: the sequence of small values -/

private theorem chudSeq {L : PeriodPair} {θ : ℂ} (hθ : Transcendental ℚ θ)
    (hκ : PeriodPair.weierstrassP L (L.ω₂ / 2) + kappa L ≠ 0)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h c : ℕ}
    (hjet : ∀ i j t k : ℕ, Rep θ β b (2 * i + j + t) (δ * (2 * i + j + t))
      ((c * (t + 1) * (k + 1) * (h + 1)) ^ (2 * i + j + t + 1))
      (iteratedDeriv t (fun z => PeriodPair.weierstrassP L z ^ i * zetaTwist L z ^ j)
        (rowPt L k)))
    {A : ℝ} (hA1 : 1 ≤ A)
    (hext : ∀ (K T H k₀ t₀ : ℕ) (P : ℂ[X][Y]),
      (∀ k < K, ∀ t < T, iteratedDeriv t
        (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) = 0) →
      (∀ t < t₀, iteratedDeriv t
        (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k₀) = 0) →
      ∀ R : ℝ, 4 * ((K : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) ≤ R →
        ‖iteratedDeriv t₀ (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z))
            (rowPt L k₀)‖ ≤
          (t₀.factorial : ℝ) *
            (∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support, ‖(P.coeff n).coeff m‖) *
            A ^ (P.natDegree + degU P + 1) * (1 + R) ^ (degU P) *
            Real.exp (A * ((P.natDegree : ℝ) + degU P) * R ^ 2) *
            (3 * ((K : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) / R) ^ (T * K * (2 * H + 1))) :
    ∃ cd W W' : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ cd * m ^ 9 ∧
      polyLen P ≤ W ^ (m ^ 9) ∧ ‖aeval θ P‖ * 2 ^ (m ^ 20) ≤ (W' : ℝ) ^ (m ^ 9) := by
  -- natural-number majorants of the real constants
  have k0 : Fin D := ⟨0, hD⟩
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  obtain ⟨Θn, hΘn⟩ : ∃ Θn : ℕ, Θn = ⌈‖θ‖⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨ρn, hρn⟩ : ∃ ρn : ℕ, ρn = ⌈(∑ j, ‖β j‖) / ‖β k0‖⌉₊ := ⟨_, rfl⟩
  obtain ⟨An, hAnd⟩ : ∃ An : ℕ, An = ⌈A⌉₊ := ⟨_, rfl⟩
  obtain ⟨Ωn, hΩn⟩ : ∃ Ωn : ℕ, Ωn = ⌈‖L.ω₁‖ + ‖L.ω₂‖⌉₊ := ⟨_, rfl⟩
  have hΘ1 : 1 ≤ Θn := by omega
  have hΘ : ‖θ‖ ≤ (Θn : ℝ) := by
    rw [hΘn]
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  have hρ : ∑ j, ‖β j‖ ≤ (ρn : ℝ) * ‖β k0‖ := by
    have hpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
    have h1 : (∑ j, ‖β j‖) / ‖β k0‖ ≤ (ρn : ℝ) := by
      rw [hρn]
      exact Nat.le_ceil _
    exact (div_le_iff₀ hpos).mp h1
  have hAn : A ≤ (An : ℝ) := by
    rw [hAnd]
    exact Nat.le_ceil _
  have hΩ : ‖L.ω₁‖ + ‖L.ω₂‖ ≤ (Ωn : ℝ) := by
    rw [hΩn]
    exact Nat.le_ceil _
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = 8 * D ^ 2 + 1 +
      2 * An * (2 * D ^ 2 + 2) * (1 + 6 * (32 * D ^ 2 + 11) * Ωn) ^ 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M₀ := by
    rw [hM₀]
    exact (Nat.le_add_left 1 _).trans (Nat.le_add_right _ _)
  obtain ⟨W, hW⟩ := ebn_stepLen b δ c h D
  obtain ⟨W', hW'⟩ := ebn_stepFinal b D δ c h Θn ρn An Ωn
  refine ⟨D * (2 * ((4 * D ^ 2 + 3) * (b.natDegree + δ))) * M₀ ^ 9, W ^ (M₀ ^ 9),
    W' ^ (M₀ ^ 9), fun m hm => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = M₀ * m := ⟨_, rfl⟩
  have hnM : M₀ ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_right _ hm
  have hn1 : 1 ≤ n := hM1.trans hnM
  have hmn : m ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left _ hM1
  have hn9 : n ^ 9 = M₀ ^ 9 * m ^ 9 := by rw [hn, mul_pow]
  have hnZ : 8 * D ^ 2 + 1 ≤ n := by
    refine le_trans ?_ hnM
    rw [hM₀]
    exact Nat.le_add_right _ _
  have hnG : 2 * An * (2 * D ^ 2 + 2) * (1 + 6 * (32 * D ^ 2 + 11) * Ωn) ^ 2 ≤ n := by
    refine le_trans ?_ hnM
    rw [hM₀]
    exact Nat.le_add_left _ _
  have hL₁ : 1 ≤ 2 * D ^ 2 * n ^ 7 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hD 2)) (pow_pos hn1 7)
  have hL₂ : 1 ≤ 2 * n ^ 7 := Nat.mul_pos (by norm_num) (pow_pos hn1 7)
  obtain ⟨Q, hQne, hQdeg, hQlen, hQnorm⟩ := chudStep hθ hκ hb hβ hjet hA1 hext hΘ1 hΘ k0 hρ hAn hΩ
    (L₁ := 2 * D ^ 2 * n ^ 7) (L₂ := 2 * n ^ 7) (T := n ^ 8) (K := n ^ 6)
    (K' := (32 * D ^ 2 + 8) * n ^ 6) (H := n ^ 6) (G := n ^ 20)
    (Nat.one_le_pow _ _ hn1) (Nat.one_le_pow _ _ hn1) hL₁ hL₂ (count_siegel D n)
    (count_zero D n hnZ) (count_gain D An Ωn n hn1 hnG)
  refine ⟨Q, hQne, ?_, ?_, ?_⟩
  · have hJ := jetDeg_le_nine b δ D n hn1
    calc Q.natDegree
        ≤ D * (chudnovskyJetDeg b δ (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8) +
          chudnovskyJetDeg b δ (2 * D ^ 2 * n ^ 7) (2 * n ^ 7) (n ^ 8)) := hQdeg
      _ ≤ D * ((4 * D ^ 2 + 3) * (b.natDegree + δ) * n ^ 9 +
          (4 * D ^ 2 + 3) * (b.natDegree + δ) * n ^ 9) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hJ hJ)
      _ = D * (2 * ((4 * D ^ 2 + 3) * (b.natDegree + δ))) * M₀ ^ 9 * m ^ 9 := by
          rw [hn9]
          ring
  · calc polyLen Q ≤ W ^ (n ^ 9) := hQlen.trans (hW n hn1)
      _ = (W ^ (M₀ ^ 9)) ^ (m ^ 9) := by rw [hn9, pow_mul]
  · have h20 : m ^ 20 ≤ n ^ 20 := Nat.pow_le_pow_left hmn 20
    calc ‖aeval θ Q‖ * 2 ^ (m ^ 20)
        ≤ ‖aeval θ Q‖ * 2 ^ (n ^ 20) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h20) (norm_nonneg _)
      _ ≤ ((W' ^ (n ^ 9) : ℕ) : ℝ) := hQnorm.trans (by exact_mod_cast hW' n hn1)
      _ = ((W' ^ (M₀ ^ 9) : ℕ) : ℝ) ^ (m ^ 9) := by
          rw [hn9, pow_mul]
          push_cast
          rfl

/- ## Part E: Chudnovsky's theorem -/

private lemma isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h0
    have hev := congrArg (fun f : ℚ[X] => f.eval 0) h0
    simp at hev
  · simp

private theorem not_isAlgebraic_pi_div_omega1 (L : PeriodPair) (hg₂ : IsAlgebraic ℚ L.g₂)
    (hg₃ : IsAlgebraic ℚ L.g₃) :
    ¬ IsAlgebraic (IntermediateField.adjoin ℚ ({kappa L} : Set ℂ)) ((Real.pi : ℂ) / L.ω₁) := by
  intro halg
  have hθ : Transcendental ℚ (kappa L) :=
    transcendental_weierstrassEta1_div_omega1 L hg₂ hg₃
  have hκ := weierstrassP_half_omega2_add_kappa_ne_zero_of_isAlgebraic L hg₂ hg₃
  have hI : IsAlgebraic (IntermediateField.adjoin ℚ ({kappa L} : Set ℂ)) Complex.I :=
    isAlgebraic_I.tower_top _
  have hprod : IsAlgebraic (IntermediateField.adjoin ℚ ({kappa L} : Set ℂ))
      ((Real.pi : ℂ) * Complex.I / L.ω₁) := by
    have he : (Real.pi : ℂ) * Complex.I / L.ω₁ = (Real.pi : ℂ) / L.ω₁ * Complex.I := by ring
    rw [he]
    exact (halg.isIntegral.mul hI.isIntegral).isAlgebraic
  have hstep : IsAlgebraic (IntermediateField.adjoin ℚ ({kappa L} : Set ℂ)) (rowStep L / 2) := by
    rcases rowStep_div_two_eq L with h | h
    · rw [h]
      exact hprod.neg
    · rw [h]
      exact hprod
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 → ℂ, g = fun a => if a = 0 then L.g₂ / 2 else
      if a = 1 then PeriodPair.weierstrassP L (L.ω₂ / 2) else
      if a = 2 then kappa L else rowStep L / 2 := ⟨_, rfl⟩
  have hg0 : g 0 = L.g₂ / 2 := by rw [hg]; rfl
  have hg1 : g 1 = PeriodPair.weierstrassP L (L.ω₂ / 2) := by rw [hg]; rfl
  have hg2 : g 2 = kappa L := by rw [hg]; rfl
  have hg3 : g 3 = rowStep L / 2 := by rw [hg]; rfl
  have hgalg : ∀ a, IsAlgebraic (IntermediateField.adjoin ℚ ({kappa L} : Set ℂ)) (g a) := by
    intro a
    fin_cases a
    · change IsAlgebraic _ (g 0)
      rw [hg0]
      exact (isAlgebraic_div_two hg₂).tower_top _
    · change IsAlgebraic _ (g 1)
      rw [hg1]
      exact (isAlgebraic_weierstrassP_half_omega2 L
        hg₂ hg₃).tower_top _
    · change IsAlgebraic _ (g 2)
      rw [hg2]
      exact isAlgebraic_adjoin_simple_gen (kappa L)
    · change IsAlgebraic _ (g 3)
      rw [hg3]
      exact hstep
  obtain ⟨D, β, b, δ, h, hD, hb, hβ, hrep⟩ := exists_package hθ g hgalg
  have hr0 := hrep 0
  have hr1 := hrep 1
  have hr2 := hrep 2
  have hr3 := hrep 3
  rw [hg0] at hr0
  rw [hg1] at hr1
  rw [hg2] at hr2
  rw [hg3] at hr3
  obtain ⟨c, hjet⟩ := chudnovsky_row_jets_rep_uncond L (kappa L) D β b δ h hr0 hr1 hr2 hr3
  obtain ⟨A, hA1, hext⟩ := chudnovsky_row_extrapolation_bound L
  exact gelfond_contradiction hθ (chudSeq hθ hκ hD hb hβ hjet hA1 hext)

/-- **Chudnovsky's theorem (1976), elliptic form.** For a period pair with algebraic invariants
`g₂`, `g₃`, the numbers `π / ω₁` and `η₁ / ω₁` are algebraically independent over `ℚ`. -/
theorem chudnovsky_pi_div_omega1_eta1_div_omega1_algIndep :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      AlgebraicIndependent ℚ
        (Matrix.vecCons ((Real.pi : ℂ) / L.ω₁)
          (Matrix.vecCons (weierstrassEta1 L / L.ω₁) Matrix.vecEmpty)) := by
  intro L hg₂ hg₃
  have hθ : Transcendental ℚ (kappa L) :=
    transcendental_weierstrassEta1_div_omega1 L hg₂ hg₃
  have htr : Transcendental (IntermediateField.adjoin ℚ ({kappa L} : Set ℂ))
      ((Real.pi : ℂ) / L.ω₁) := not_isAlgebraic_pi_div_omega1 L hg₂ hg₃
  have hC := algebraicIndependent_pair_of_transcendental hθ htr
  have hswap : Function.Injective (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  convert hC.comp (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) hswap using 1
  funext i
  fin_cases i <;> rfl

/-- **Chudnovsky's theorem (1976).** `π` and `Γ(1/4)` are algebraically independent over `ℚ`. -/
theorem chudnovsky_pi_gamma_quarter_algIndep :
    AlgebraicIndependent ℚ
      (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (1 / 4)) Matrix.vecEmpty)) := by
  obtain ⟨L, hg₂, hg₃, hϖ, hω₂⟩ :=
    exists_periodPair_g2_four_g3_zero_real
  have h2 : IsAlgebraic ℚ L.g₂ := by
    rw [hg₂]
    have h4 : IsAlgebraic ℚ ((4 : ℕ) : ℂ) := isAlgebraic_natCast 4
    simpa using h4
  have h3 : IsAlgebraic ℚ L.g₃ := by
    rw [hg₃]
    exact isAlgebraic_zero
  exact algIndep_pi_gamma_quarter_of_algIndep_pi_div_omega1_eta1_div_omega1
    L hg₂ hg₃ hϖ hω₂ (chudnovsky_pi_div_omega1_eta1_div_omega1_algIndep L h2 h3)

/-- **Chudnovsky's theorem (1976).** `Γ(1/4)` is transcendental. -/
theorem transcendental_gamma_quarter : Transcendental ℚ (Real.Gamma (1 / 4)) := by
  obtain ⟨L, hg₂, hg₃, hϖ, hω₂⟩ :=
    exists_periodPair_g2_four_g3_zero_real
  have h2 : IsAlgebraic ℚ L.g₂ := by
    rw [hg₂]
    have h4 : IsAlgebraic ℚ ((4 : ℕ) : ℂ) := isAlgebraic_natCast 4
    simpa using h4
  have h3 : IsAlgebraic ℚ L.g₃ := by
    rw [hg₃]
    exact isAlgebraic_zero
  exact transcendental_gamma_quarter_of_algIndep_omega1_eta1
    L hg₂ hg₃ hϖ hω₂
    (algIndep_omega1_eta1_of_algIndep_pi_div_omega1_eta1_div_omega1
      L hϖ hω₂ (chudnovsky_pi_div_omega1_eta1_div_omega1_algIndep L h2 h3))

/-- `Γ(1/2) = √π` is transcendental over `ℚ`. -/
theorem transcendental_gamma_one_half : Transcendental ℚ (Real.Gamma (1 / 2)) := by
  intro halg
  have hpi : IsAlgebraic ℚ Real.pi := by
    have hsq : Real.Gamma (1 / 2) ^ 2 = Real.pi := by
      rw [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
    rw [← hsq]
    exact halg.pow 2
  exact (chudnovsky_pi_gamma_quarter_algIndep.transcendental (0 : Fin 2)) hpi

/-- **Chudnovsky's theorem (1976), reflection corollary.** `π` and `Γ(3/4)` are algebraically
independent over `ℚ`. -/
theorem chudnovsky_pi_gamma_three_quarters_algIndep :
    AlgebraicIndependent ℚ
      (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (3 / 4)) Matrix.vecEmpty)) := by
  have hind := chudnovsky_pi_gamma_quarter_algIndep
  have hpi_tr : Transcendental ℚ Real.pi := hind.transcendental (0 : Fin 2)
  have hpair_iff : ∀ a b : ℝ,
      AlgebraicIndependent ℚ (Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)) ↔
        Transcendental ℚ a ∧ Transcendental (Algebra.adjoin ℚ ({a} : Set ℝ)) b := by
    intro a b
    let x : Fin 2 → ℝ := Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)
    change AlgebraicIndependent ℚ x ↔ _
    rw [AlgebraicIndependent.iff_transcendental_adjoin_image (i := (1 : Fin 2))]
    have : Subsingleton {j : Fin 2 // j ≠ 1} := by
      refine ⟨fun j₁ j₂ => ?_⟩
      rcases j₁ with ⟨j₁, hj₁⟩
      rcases j₂ with ⟨j₂, hj₂⟩
      fin_cases j₁ <;> fin_cases j₂ <;> simp at hj₁ hj₂ ⊢
    let j₀ : {j : Fin 2 // j ≠ 1} := ⟨0, by decide⟩
    have h1 : AlgebraicIndependent ℚ (fun j : {j : Fin 2 // j ≠ 1} => x j) ↔ Transcendental ℚ a := by
      rw [algebraicIndependent_singleton_iff j₀]; rfl
    have himg : x '' ({(1 : Fin 2)}ᶜ : Set (Fin 2)) = ({a} : Set ℝ) := by
      ext y; constructor
      · rintro ⟨j, hj, rfl⟩; fin_cases j
        · exact Set.mem_singleton a
        · exact False.elim (hj rfl)
      · intro hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨0, by decide, rfl⟩
    rw [h1, himg]; rfl
  have hq_tr : Transcendental (Algebra.adjoin ℚ ({Real.pi} : Set ℝ)) (Real.Gamma (1 / 4)) :=
    ((hpair_iff Real.pi (Real.Gamma (1 / 4))).mp hind).2
  refine (hpair_iff Real.pi (Real.Gamma (3 / 4))).mpr ⟨hpi_tr, fun h34_alg => hq_tr ?_⟩
  let R_pi : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({Real.pi} : Set ℝ)
  have hv_alg : IsAlgebraic R_pi (Real.Gamma (3 / 4) ^ 2) := h34_alg.pow 2
  obtain ⟨p, hp0, hpeval⟩ := hv_alg
  let r : R_pi := ⟨2 * Real.pi ^ 2, R_pi.mul_mem (R_pi.natCast_mem 2)
    (R_pi.pow_mem (Algebra.subset_adjoin (Set.mem_singleton Real.pi)) 2)⟩
  have hr_ne : (r : ℝ) ≠ 0 := by
    change 2 * Real.pi ^ 2 ≠ 0
    positivity
  have huv : Real.Gamma (1 / 4) ^ 2 * Real.Gamma (3 / 4) ^ 2 = (r : ℝ) := by
    have hrefl := PiTower.Round8BetaIntegralsAndGammaQuarter.gamma_quarter_mul_gamma_three_quarters
    calc
      Real.Gamma (1 / 4) ^ 2 * Real.Gamma (3 / 4) ^ 2
          = (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) ^ 2 := by ring
      _ = (Real.pi * Real.sqrt 2) ^ 2 := by rw [hrefl]
      _ = 2 * Real.pi ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  let d : ℕ := p.natDegree
  let q : Polynomial R_pi :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i * r ^ i) * Polynomial.X ^ (d - i)
  have hu_alg : IsAlgebraic R_pi (Real.Gamma (1 / 4) ^ 2) := by
    refine ⟨q, ?_, ?_⟩
    · intro hq0
      have hcoeff0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
      have hq_c0 : q.coeff 0 = p.coeff d * r ^ d := by
        dsimp [q]
        rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
        · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.lcoeff_apply, Polynomial.coeff_C_zero]
        · intro i hi hid
          have hi_lt : i < d := by have := Finset.mem_range.mp hi; omega
          have hdsub : d - i ≠ 0 := by omega
          simp [Polynomial.lcoeff_apply, hdsub.symm]
        · intro hd_not
          exact False.elim (hd_not (Finset.mem_range.mpr (Nat.lt_succ_self d)))
      rw [hq_c0] at hcoeff0
      have hval0 : (p.coeff d : ℝ) * (r : ℝ) ^ d = 0 := by
        simpa [Subalgebra.coe_mul] using congrArg Subtype.val hcoeff0
      rcases mul_eq_zero.mp hval0 with hpd | hrd
      · exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (Subtype.ext hpd)
      · exact pow_ne_zero d hr_ne hrd
    · dsimp [q]
      rw [map_sum]
      have hterm : ∀ i ∈ Finset.range (d + 1),
          (Polynomial.aeval (Real.Gamma (1 / 4) ^ 2))
              (Polynomial.C (p.coeff i * r ^ i) * Polynomial.X ^ (d - i)) =
            (Real.Gamma (1 / 4) ^ 2) ^ d * ((p.coeff i : ℝ) * (Real.Gamma (3 / 4) ^ 2) ^ i) := by
        intro i hi
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        let ci : ℝ := (p.coeff i : ℝ)
        let u : ℝ := Real.Gamma (1 / 4) ^ 2
        let v : ℝ := Real.Gamma (3 / 4) ^ 2
        change ci * (r : ℝ) ^ i * u ^ (d - i) = u ^ d * (ci * v ^ i)
        rw [← huv, mul_pow]
        calc
          ci * (u ^ i * v ^ i) * u ^ (d - i)
              = (u ^ i * u ^ (d - i)) * (ci * v ^ i) := by ring
          _ = u ^ d * (ci * v ^ i) := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum_eval : ∑ i ∈ Finset.range (d + 1),
          (p.coeff i : ℝ) * (Real.Gamma (3 / 4) ^ 2) ^ i = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self d)] at hpeval
        simpa [d] using hpeval
      rw [hsum_eval, mul_zero]
  exact hu_alg.of_pow (by decide : 0 < 2)

/-- `Γ(3/4)` is transcendental over `ℚ`. -/
theorem transcendental_gamma_three_quarters : Transcendental ℚ (Real.Gamma (3 / 4)) :=
  chudnovsky_pi_gamma_three_quarters_algIndep.transcendental (1 : Fin 2)

/-- **O3 (algebraic invariants are needed).** For the square lattice scaled by `π`, the first
period is `π`, so `π / ω₁ = 1` is algebraic and the pair `(π / ω₁, η₁ / ω₁)` is not algebraically
independent. -/
theorem o3_chudnovsky_needs_alg_invariants :
    ∃ L : PeriodPair,
      ¬ AlgebraicIndependent ℚ
          (Matrix.vecCons ((Real.pi : ℂ) / L.ω₁)
            (Matrix.vecCons (weierstrassEta1 L / L.ω₁) Matrix.vecEmpty)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨periodPairHomothety
    squarePeriodPair (Real.pi : ℂ) hπ, fun hind => ?_⟩
  have htr := hind.transcendental 0
  have hone : (Real.pi : ℂ) / (periodPairHomothety
      squarePeriodPair (Real.pi : ℂ) hπ).ω₁ = 1 := by
    change (Real.pi : ℂ) / ((Real.pi : ℂ) * 1) = 1
    rw [mul_one, div_self hπ]
  apply htr
  change IsAlgebraic ℚ ((Real.pi : ℂ) / _)
  rw [hone]
  exact isAlgebraic_one

end

end PiTower.Round8ChudnovskyPiGammaQuarter
