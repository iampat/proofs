import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8MahlerDiscEval
import PiTower.Verified.Round8MahlerOrbitIdealAndBaseChange

/-
# Mahler Orbit Non-Vanishing

Proves `orbitVal_eventually_ne_zero` for power-diagonal affine Mahler systems (`d ≥ 2`, `c ≥ 2`)
whose coordinate series are algebraically independent over `ℚ[z]`, combining the algebraic half
of orbit non-vanishing (`orbit_ideal_trivial`) and complex base change
(`algebraicIndependent_map_complex`) with radius-`ρ` Cauchy-product bounds and super-exponential
decay at `α^{d^k}`.
-/

namespace PiTower.Round8MahlerOrbitNonvanishing

open PiTower.Round8EFunAlgebra (evalC)
open PiTower.Round8MahlerDiscEval (PolyGrowth MahlerSys orbitB orbitPt orbitVal EvalPS
  evalPS_C evalPS_X evalPS_add evalPS_mul evalPS_pow evalPS_sum evalPS_aeval
  evalPS_map_of_polyGrowth polyGrowth_of_mahlerSys evalC_iterate norm_tsum_le_of_X_pow_dvd)
open PiTower.Round8MahlerOrbitIdealAndBaseChange (shiftFn orbit_ideal_trivial
  algebraicIndependent_map_complex)

/- Section 1: EvalPS helpers -/

private lemma evalPS_sub {S₁ S₂ : PowerSeries ℂ} {z v₁ v₂ : ℂ}
    (h₁ : EvalPS S₁ z v₁) (h₂ : EvalPS S₂ z v₂) :
    EvalPS (S₁ - S₂) z (v₁ - v₂) := by
  have hS : S₁ - S₂ = S₁ + PowerSeries.C (-1 : ℂ) * S₂ := by
    rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  have hv : v₁ - v₂ = v₁ + (-1 : ℂ) * v₂ := by ring
  rw [hS, hv]
  exact evalPS_add h₁ (evalPS_mul (evalPS_C (-1) z) h₂)

private lemma evalPS_eval₂ {ι : Type*} (g : ι → PowerSeries ℂ) (z : ℂ) (v : ι → ℂ)
    (hg : ∀ i, EvalPS (g i) z (v i)) (Q : Polynomial (MvPolynomial ι ℂ)) :
    EvalPS (Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) g).toRingHom PowerSeries.X Q) z
      (Polynomial.eval₂ (MvPolynomial.eval v) z Q) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  refine evalPS_sum (Finset.range (Q.natDegree + 1)) _ z _ fun n _ => ?_
  exact evalPS_mul (evalPS_aeval g z v hg (Q.coeff n)) (evalPS_pow (evalPS_X z) n)

/- Section 2: Radius-ρ disc norm algebra -/

private def HasDiscNorm (S : PowerSeries ℂ) (ρ B : ℝ) : Prop :=
  Summable (fun n => ‖PowerSeries.coeff n S‖ * ρ ^ n) ∧
    ∑' n, ‖PowerSeries.coeff n S‖ * ρ ^ n ≤ B

private lemma hasDiscNorm_mono {S : PowerSeries ℂ} {ρ B B' : ℝ}
    (h : HasDiscNorm S ρ B) (hBB' : B ≤ B') : HasDiscNorm S ρ B' :=
  ⟨h.1, h.2.trans hBB'⟩

private lemma hasDiscNorm_of_coeff_norm_le {S₁ S₂ : PowerSeries ℂ} {ρ B : ℝ} (hρ : 0 ≤ ρ)
    (hle : ∀ n, ‖PowerSeries.coeff n S₁‖ ≤ ‖PowerSeries.coeff n S₂‖)
    (h₂ : HasDiscNorm S₂ ρ B) : HasDiscNorm S₁ ρ B := by
  have hterm : ∀ n, ‖PowerSeries.coeff n S₁‖ * ρ ^ n ≤ ‖PowerSeries.coeff n S₂‖ * ρ ^ n :=
    fun n => mul_le_mul_of_nonneg_right (hle n) (pow_nonneg hρ n)
  have hs₁ : Summable (fun n => ‖PowerSeries.coeff n S₁‖ * ρ ^ n) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)) hterm h₂.1
  exact ⟨hs₁, (hs₁.tsum_le_tsum hterm h₂.1).trans h₂.2⟩

private lemma hasDiscNorm_C (a : ℂ) (ρ : ℝ) : HasDiscNorm (PowerSeries.C a) ρ ‖a‖ := by
  have h0 : ∀ n ∉ ({0} : Finset ℕ), ‖PowerSeries.coeff n (PowerSeries.C a)‖ * ρ ^ n = 0 :=
    fun n hn => by
      have hne : n ≠ 0 := by simpa using hn
      simp [PowerSeries.coeff_C_of_ne_zero hne]
  refine ⟨summable_of_ne_finset_zero h0, ?_⟩
  rw [tsum_eq_sum h0]
  simp

private lemma hasDiscNorm_X (ρ : ℝ) : HasDiscNorm PowerSeries.X ρ ρ := by
  have h0 : ∀ n ∉ ({1} : Finset ℕ),
      ‖PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ)‖ * ρ ^ n = 0 := fun n hn => by
    have hne : n ≠ 1 := by simpa using hn
    simp [PowerSeries.coeff_X, hne]
  refine ⟨summable_of_ne_finset_zero h0, ?_⟩
  rw [tsum_eq_sum h0]
  simp

private lemma hasDiscNorm_add {S₁ S₂ : PowerSeries ℂ} {ρ B₁ B₂ : ℝ} (hρ : 0 ≤ ρ)
    (h₁ : HasDiscNorm S₁ ρ B₁) (h₂ : HasDiscNorm S₂ ρ B₂) :
    HasDiscNorm (S₁ + S₂) ρ (B₁ + B₂) := by
  have hterm : ∀ n, ‖PowerSeries.coeff n (S₁ + S₂)‖ * ρ ^ n ≤
      ‖PowerSeries.coeff n S₁‖ * ρ ^ n + ‖PowerSeries.coeff n S₂‖ * ρ ^ n := fun n => by
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hρ n)
  have hs : Summable (fun n => ‖PowerSeries.coeff n (S₁ + S₂)‖ * ρ ^ n) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)) hterm
      (h₁.1.add h₂.1)
  refine ⟨hs, ?_⟩
  calc
    ∑' n, ‖PowerSeries.coeff n (S₁ + S₂)‖ * ρ ^ n
        ≤ ∑' n, (‖PowerSeries.coeff n S₁‖ * ρ ^ n + ‖PowerSeries.coeff n S₂‖ * ρ ^ n) :=
      hs.tsum_le_tsum hterm (h₁.1.add h₂.1)
    _ = ∑' n, ‖PowerSeries.coeff n S₁‖ * ρ ^ n + ∑' n, ‖PowerSeries.coeff n S₂‖ * ρ ^ n :=
      h₁.1.tsum_add h₂.1
    _ ≤ B₁ + B₂ := add_le_add h₁.2 h₂.2

private lemma hasDiscNorm_sub {S₁ S₂ : PowerSeries ℂ} {ρ B₁ B₂ : ℝ} (hρ : 0 ≤ ρ)
    (h₁ : HasDiscNorm S₁ ρ B₁) (h₂ : HasDiscNorm S₂ ρ B₂) :
    HasDiscNorm (S₁ - S₂) ρ (B₁ + B₂) := by
  rw [sub_eq_add_neg]
  refine hasDiscNorm_add hρ h₁ (hasDiscNorm_of_coeff_norm_le hρ (fun n => ?_) h₂)
  rw [map_neg, norm_neg]

private lemma hasDiscNorm_mul {S₁ S₂ : PowerSeries ℂ} {ρ B₁ B₂ : ℝ} (hρ : 0 ≤ ρ)
    (h₁ : HasDiscNorm S₁ ρ B₁) (h₂ : HasDiscNorm S₂ ρ B₂) :
    HasDiscNorm (S₁ * S₂) ρ (B₁ * B₂) := by
  let a : ℕ → ℝ := fun n => ‖PowerSeries.coeff n S₁‖ * ρ ^ n
  let b : ℕ → ℝ := fun n => ‖PowerSeries.coeff n S₂‖ * ρ ^ n
  have ha_nn : ∀ n, 0 ≤ a n := fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hρ n)
  have hb_nn : ∀ n, 0 ≤ b n := fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hρ n)
  have ha_norm : Summable (fun n => ‖a n‖) :=
    h₁.1.congr fun n => (Real.norm_of_nonneg (ha_nn n)).symm
  have hb_norm : Summable (fun n => ‖b n‖) :=
    h₂.1.congr fun n => (Real.norm_of_nonneg (hb_nn n)).symm
  have hconv_nn : ∀ n, 0 ≤ ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := fun n =>
    Finset.sum_nonneg fun kl _ => mul_nonneg (ha_nn kl.1) (hb_nn kl.2)
  have hconv_sum : Summable (fun n => ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm ha_norm hb_norm).congr fun n =>
      Real.norm_of_nonneg (hconv_nn n)
  have hterm : ∀ n, ‖PowerSeries.coeff n (S₁ * S₂)‖ * ρ ^ n ≤
      ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := by
    intro n
    rw [PowerSeries.coeff_mul]
    calc
      ‖∑ kl ∈ Finset.antidiagonal n, PowerSeries.coeff kl.1 S₁ * PowerSeries.coeff kl.2 S₂‖ * ρ ^ n
          ≤ (∑ kl ∈ Finset.antidiagonal n,
              ‖PowerSeries.coeff kl.1 S₁ * PowerSeries.coeff kl.2 S₂‖) * ρ ^ n :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hρ n)
      _ = ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun kl hkl => ?_
            have hkl_sum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
            rw [norm_mul, ← hkl_sum, pow_add]
            dsimp only [a, b]
            ring
  have hs : Summable (fun n => ‖PowerSeries.coeff n (S₁ * S₂)‖ * ρ ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hρ n)) hterm hconv_sum
  refine ⟨hs, ?_⟩
  have ha_tsum_nn : 0 ≤ ∑' n, a n := tsum_nonneg ha_nn
  have hb_tsum_nn : 0 ≤ ∑' n, b n := tsum_nonneg hb_nn
  calc
    ∑' n, ‖PowerSeries.coeff n (S₁ * S₂)‖ * ρ ^ n
        ≤ ∑' n, ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 :=
      hs.tsum_le_tsum hterm hconv_sum
    _ = (∑' n, a n) * (∑' n, b n) :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm).symm
    _ ≤ B₁ * B₂ := mul_le_mul h₁.2 h₂.2 hb_tsum_nn (ha_tsum_nn.trans h₁.2)

private lemma hasDiscNorm_pow {S : PowerSeries ℂ} {ρ B : ℝ} (hρ : 0 ≤ ρ)
    (h : HasDiscNorm S ρ B) (m : ℕ) : HasDiscNorm (S ^ m) ρ (B ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    simpa using hasDiscNorm_C (1 : ℂ) ρ
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact hasDiscNorm_mul hρ ih h

private lemma hasDiscNorm_of_polyGrowth (f : PowerSeries ℚ) (hf : PolyGrowth f) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ HasDiscNorm (PowerSeries.map (algebraMap ℚ ℂ) f) ρ B := by
  have hρC : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0]
    exact hρ1
  have hev := evalPS_map_of_polyGrowth f hf (ρ : ℂ) hρC
  have hs : Summable (fun n => ‖PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ ℂ) f)‖ * ρ ^ n) :=
    hev.1.congr fun n => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]
  exact ⟨∑' n, ‖PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ ℂ) f)‖ * ρ ^ n,
    tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 n), hs, le_rfl⟩

private lemma exists_hasDiscNorm_aeval {ι : Type*} (Q : MvPolynomial ι ℂ) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧
      ∀ (g : ι → PowerSeries ℂ) (ρ U : ℝ), 0 ≤ ρ → 1 ≤ U →
        (∀ i, HasDiscNorm (g i) ρ U) →
          HasDiscNorm (MvPolynomial.aeval (R := ℂ) g Q) ρ (C * U ^ D) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖, 0, norm_nonneg a, fun g ρ U _ _ _ => ?_⟩
    rw [MvPolynomial.aeval_C, ← PowerSeries.C_eq_algebraMap, pow_zero, mul_one]
    exact hasDiscNorm_C a ρ
  | add p q ihp ihq =>
    obtain ⟨C₁, D₁, hC₁, hp⟩ := ihp
    obtain ⟨C₂, D₂, hC₂, hq⟩ := ihq
    refine ⟨C₁ + C₂, max D₁ D₂, add_nonneg hC₁ hC₂, fun g ρ U hρ hU hg => ?_⟩
    rw [map_add, add_mul]
    have hp' := hasDiscNorm_mono (hp g ρ U hρ hU hg)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU (le_max_left D₁ D₂)) hC₁)
    have hq' := hasDiscNorm_mono (hq g ρ U hρ hU hg)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU (le_max_right D₁ D₂)) hC₂)
    exact hasDiscNorm_add hρ hp' hq'
  | mul_X p i ihp =>
    obtain ⟨C₁, D₁, hC₁, hp⟩ := ihp
    refine ⟨C₁, D₁ + 1, hC₁, fun g ρ U hρ hU hg => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, pow_succ, ← mul_assoc]
    exact hasDiscNorm_mul hρ (hp g ρ U hρ hU hg) (hg i)

private lemma exists_hasDiscNorm_eval₂ {ι : Type*} (P : Polynomial (MvPolynomial ι ℂ)) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧
      ∀ (g : ι → PowerSeries ℂ) (ρ U : ℝ), 0 ≤ ρ → ρ ≤ 1 → 1 ≤ U →
        (∀ i, HasDiscNorm (g i) ρ U) →
          HasDiscNorm (Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) g).toRingHom PowerSeries.X P)
            ρ (C * U ^ D) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨C₁, D₁, hC₁, hp⟩ := ihp
    obtain ⟨C₂, D₂, hC₂, hq⟩ := ihq
    refine ⟨C₁ + C₂, max D₁ D₂, add_nonneg hC₁ hC₂, fun g ρ U hρ hρ1 hU hg => ?_⟩
    rw [Polynomial.eval₂_add, add_mul]
    have hp' := hasDiscNorm_mono (hp g ρ U hρ hρ1 hU hg)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU (le_max_left D₁ D₂)) hC₁)
    have hq' := hasDiscNorm_mono (hq g ρ U hρ hρ1 hU hg)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU (le_max_right D₁ D₂)) hC₂)
    exact hasDiscNorm_add hρ hp' hq'
  | monomial n Q =>
    obtain ⟨C, D, hC, hQ⟩ := exists_hasDiscNorm_aeval Q
    refine ⟨C, D, hC, fun g ρ U hρ hρ1 hU hg => ?_⟩
    rw [Polynomial.eval₂_monomial]
    have hXn : HasDiscNorm (PowerSeries.X ^ n) ρ 1 := by
      simpa only [one_pow] using hasDiscNorm_pow hρ (hasDiscNorm_mono (hasDiscNorm_X ρ) hρ1) n
    have hmul := hasDiscNorm_mul hρ (hQ g ρ U hρ hU hg) hXn
    rw [mul_one] at hmul
    exact hmul

/- Section 3: Bivariate power series and specialization -/

private noncomputable def bivarSeries {r : ℕ} (fC : Fin r → PowerSeries ℂ)
    (θ : Fin r → ℂ) (e : Fin r → ℕ)
    (PC : Polynomial (MvPolynomial (Option (Fin r)) ℂ)) : PowerSeries (Polynomial ℂ) :=
  let ιC : ℂ →+* PowerSeries (Polynomial ℂ) :=
    (PowerSeries.C : Polynomial ℂ →+* PowerSeries (Polynomial ℂ)).comp Polynomial.C
  let arg : Option (Fin r) → PowerSeries (Polynomial ℂ) :=
    fun o => o.elim (PowerSeries.C Polynomial.X) fun i =>
      PowerSeries.C (Polynomial.C (θ i)) -
        PowerSeries.C (Polynomial.X ^ e i) * PowerSeries.map Polynomial.C (fC i)
  Polynomial.eval₂ (MvPolynomial.eval₂Hom ιC arg) PowerSeries.X PC

private lemma map_evalRingHom_bivarSeries {r : ℕ} (fC : Fin r → PowerSeries ℂ)
    (θ : Fin r → ℂ) (e : Fin r → ℕ)
    (PC : Polynomial (MvPolynomial (Option (Fin r)) ℂ)) (s : ℂ) :
    PowerSeries.map (Polynomial.evalRingHom s) (bivarSeries fC θ e PC) =
      Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ)
        (fun o : Option (Fin r) => o.elim (PowerSeries.C s) (shiftFn fC θ e s))).toRingHom
        PowerSeries.X PC := by
  unfold bivarSeries
  rw [Polynomial.hom_eval₂, PowerSeries.map_X]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [PowerSeries.map_C]
  · intro o
    cases o with
    | none => simp
    | some i =>
      have hmap : PowerSeries.map (Polynomial.evalRingHom s) (PowerSeries.map Polynomial.C (fC i)) =
          fC i := by
        ext n
        simp [PowerSeries.coeff_map]
      simp [shiftFn, hmap]

private lemma liftComplexPoly_ne_zero {r : ℕ}
    (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) (hP : P ≠ 0) :
    P.map (MvPolynomial.map (algebraMap ℚ ℂ)) ≠ 0 := by
  intro h0
  apply hP
  exact Polynomial.map_injective _ (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective)
    (h0.trans (Polynomial.map_zero _).symm)

private lemma eval₂_liftComplexPoly_eq_orbitVal {r : ℕ} (d c : ℕ) (e : Fin r → ℕ)
    (b : Fin r → Polynomial ℚ) (α : ℂ)
    (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) (k : ℕ) :
    Polynomial.eval₂ (MvPolynomial.eval (orbitPt d c e b α k)) (α ^ d ^ k)
        (P.map (MvPolynomial.map (algebraMap ℚ ℂ))) =
      orbitVal d c e b α P k := by
  unfold orbitVal
  rw [Polynomial.eval_map, Polynomial.eval₂_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro q
    simp
  · intro o
    simp

/- Section 4: Polynomial lower bound and super-exponential decay -/

private lemma norm_eval_poly_ge_leadingCoeff (g : Polynomial ℂ) (hg : g ≠ 0) (x : ℂ)
    (hx : 1 + (∑ i ∈ Finset.range g.natDegree, ‖g.coeff i‖) / ‖g.leadingCoeff‖ ≤ ‖x‖) :
    ‖g.leadingCoeff‖ ≤ ‖g.eval x‖ := by
  let m : ℕ := g.natDegree
  let a : ℂ := g.leadingCoeff
  let S : ℝ := ∑ i ∈ Finset.range m, ‖g.coeff i‖
  have heval : g.eval x = (∑ i ∈ Finset.range m, g.coeff i * x ^ i) + a * x ^ m := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    rfl
  by_cases hm : m = 0
  · have hge : g.eval x = a := by
      rw [heval, hm]
      simp [a]
    rw [hge]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hx1 : 1 ≤ ‖x‖ := by
      have hdiv : 0 ≤ S / ‖a‖ := div_nonneg hS_nn ha_pos.le
      change 1 + S / ‖a‖ ≤ ‖x‖ at hx
      linarith
    have hxpow1 : 1 ≤ ‖x‖ ^ (m - 1) := one_le_pow₀ hx1
    have hsum_le : ‖∑ i ∈ Finset.range m, g.coeff i * x ^ i‖ ≤ S * ‖x‖ ^ (m - 1) := by
      calc
        ‖∑ i ∈ Finset.range m, g.coeff i * x ^ i‖
            ≤ ∑ i ∈ Finset.range m, ‖g.coeff i * x ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range m, ‖g.coeff i‖ * ‖x‖ ^ (m - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have him : i < m := Finset.mem_range.mp hi
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega)) (norm_nonneg _)
        _ = S * ‖x‖ ^ (m - 1) := (Finset.sum_mul _ _ _).symm
    have hx_mul : ‖a‖ + S ≤ ‖a‖ * ‖x‖ := by
      have h := mul_le_mul_of_nonneg_left hx ha_pos.le
      change ‖a‖ * (1 + S / ‖a‖) ≤ ‖a‖ * ‖x‖ at h
      rw [mul_add, mul_one, mul_div_cancel₀ _ ha_pos.ne'] at h
      exact h
    have hm_succ : m = (m - 1) + 1 := by omega
    have hpow_m : ‖x‖ ^ m = ‖x‖ * ‖x‖ ^ (m - 1) := by
      conv_lhs => rw [hm_succ, pow_succ']
    have hlead_ge : (‖a‖ + S) * ‖x‖ ^ (m - 1) ≤ ‖a * x ^ m‖ := by
      rw [norm_mul, norm_pow, hpow_m, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hx_mul (pow_nonneg (norm_nonneg x) (m - 1))
    have hrev : ‖a * x ^ m‖ ≤ ‖g.eval x‖ + ‖∑ i ∈ Finset.range m, g.coeff i * x ^ i‖ := by
      have hsub : a * x ^ m = g.eval x - ∑ i ∈ Finset.range m, g.coeff i * x ^ i := by
        rw [heval]
        ring
      rw [hsub]
      exact norm_sub_le _ _
    have ha_le_pow : ‖a‖ ≤ ‖a‖ * ‖x‖ ^ (m - 1) := by
      calc
        ‖a‖ = ‖a‖ * 1 := (mul_one _).symm
        _ ≤ ‖a‖ * ‖x‖ ^ (m - 1) := mul_le_mul_of_nonneg_left hxpow1 ha_pos.le
    change ‖a‖ ≤ ‖g.eval x‖
    linarith

private lemma eventually_norm_eval_poly_ge (g : Polynomial ℂ) (hg : g ≠ 0) (c : ℕ) (hc : 2 ≤ c) :
    ∃ K₁ : ℕ, ∀ k ≥ K₁, ‖g.leadingCoeff‖ ≤ ‖g.eval ((c : ℂ) ^ k)‖ := by
  obtain ⟨K₁, hK₁⟩ :=
    exists_nat_ge (1 + (∑ i ∈ Finset.range g.natDegree, ‖g.coeff i‖) / ‖g.leadingCoeff‖)
  refine ⟨K₁, fun k hk => norm_eval_poly_ge_leadingCoeff g hg ((c : ℂ) ^ k) ?_⟩
  have hkc : K₁ ≤ c ^ k := hk.trans (Nat.lt_pow_self (by omega : 1 < c)).le
  have hkcR : (K₁ : ℝ) ≤ (c : ℝ) ^ k := by exact_mod_cast hkc
  have hnorm : ‖(c : ℂ) ^ k‖ = (c : ℝ) ^ k := by
    rw [norm_pow, Complex.norm_natCast]
  rw [hnorm]
  exact hK₁.trans hkcR

private lemma sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 * k + 1 ≤ k * k := by nlinarith
    have h2 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
      calc
        (k + 1) ^ 2 = k * k + (2 * k + 1) := by ring
        _ ≤ k * k + k * k := Nat.add_le_add_left h1 _
        _ = 2 * k ^ 2 := by ring
    calc
      (k + 1) ^ 2 ≤ 2 * k ^ 2 := h2
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

private lemma eventually_pow_mul_exp_pow_lt (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (hc : 2 ≤ c) (D : ℕ)
    {K_const δ r : ℝ} (hK : 0 ≤ K_const) (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ K₂ : ℕ, ∀ k ≥ K₂, K_const * (c : ℝ) ^ (k * D) * r ^ (d ^ k) < δ := by
  let B : ℝ := (c : ℝ) ^ D
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
  have hB1 : 1 ≤ B := one_le_pow₀ hc1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (2 * B)) hr1
  have hBrm_le : B * r ^ m ≤ 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hm hBpos
    have hEq : B * (1 / (2 * B)) = 1 / 2 := by
      field_simp [hBpos.ne']
    linarith
  have hBrm_nn : 0 ≤ B * r ^ m := mul_nonneg hBpos.le (pow_nonneg hr0 m)
  obtain ⟨K₃, hK₃⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / (K_const + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max (max 4 m) K₃, fun k hk => ?_⟩
  have hk4 : 4 ≤ k := (le_max_left 4 m).trans ((le_max_left _ K₃).trans hk)
  have hkm : m ≤ k := (le_max_right 4 m).trans ((le_max_left _ K₃).trans hk)
  have hk3 : K₃ ≤ k := (le_max_right _ K₃).trans hk
  have hmk_le_dk : m * k ≤ d ^ k := by
    calc
      m * k ≤ k * k := Nat.mul_le_mul_right k hkm
      _ = k ^ 2 := (sq k).symm
      _ ≤ 2 ^ k := sq_le_two_pow k hk4
      _ ≤ d ^ k := Nat.pow_le_pow_left hd k
  have hpow_r : r ^ (d ^ k) ≤ (r ^ m) ^ k := by
    calc
      r ^ (d ^ k) ≤ r ^ (m * k) := pow_le_pow_of_le_one hr0 hr1.le hmk_le_dk
      _ = (r ^ m) ^ k := pow_mul r m k
  have hpow_c : (c : ℝ) ^ (k * D) = B ^ k := by
    rw [mul_comm k D, pow_mul]
  have hprod_le : (c : ℝ) ^ (k * D) * r ^ (d ^ k) ≤ (1 / 2 : ℝ) ^ K₃ := by
    calc
      (c : ℝ) ^ (k * D) * r ^ (d ^ k)
          = B ^ k * r ^ (d ^ k) := by rw [hpow_c]
      _ ≤ B ^ k * (r ^ m) ^ k := mul_le_mul_of_nonneg_left hpow_r (pow_nonneg hBpos.le k)
      _ = (B * r ^ m) ^ k := (mul_pow B (r ^ m) k).symm
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hBrm_nn hBrm_le k
      _ ≤ (1 / 2 : ℝ) ^ K₃ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk3
  calc
    K_const * (c : ℝ) ^ (k * D) * r ^ (d ^ k)
        = K_const * ((c : ℝ) ^ (k * D) * r ^ (d ^ k)) := by ring
    _ ≤ K_const * (1 / 2 : ℝ) ^ K₃ := mul_le_mul_of_nonneg_left hprod_le hK
    _ ≤ (K_const + 1) * (1 / 2 : ℝ) ^ K₃ :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) K₃)
    _ < (K_const + 1) * (δ / (K_const + 1)) :=
        mul_lt_mul_of_pos_left hK₃ (by positivity)
    _ = δ := by field_simp [(by positivity : K_const + 1 ≠ 0)]

/- Section 5: Orbit non-vanishing theorem -/

/-- For a power-diagonal affine Mahler system with `d ≥ 2` and `c ≥ 2` whose coordinate series
are algebraically independent over `ℚ[z]`, any non-zero polynomial `P(z; s, w)` with rational
coefficients evaluates to a non-zero complex number at all sufficiently large orbit points
`(α^{d^k}, c^k, B_k(α))`, for `0 < ‖α‖ < 1`. -/
theorem orbitVal_eventually_ne_zero {r : ℕ} (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (hc : 2 ≤ c)
    (e : Fin r → ℕ) (b : Fin r → Polynomial ℚ) (f : Fin r → PowerSeries ℚ)
    (hsys : MahlerSys d (by omega) c e b f) (hfun : AlgebraicIndependent (Polynomial ℚ) f)
    (α : ℂ) (h0 : 0 < ‖α‖) (h1 : ‖α‖ < 1)
    (P : Polynomial (MvPolynomial (Option (Fin r)) ℚ)) (hP : P ≠ 0) :
    ∀ᶠ k in Filter.atTop, orbitVal d c e b α P k ≠ 0 := by
  classical
  let fC : Fin r → PowerSeries ℂ := fun i => PowerSeries.map (algebraMap ℚ ℂ) (f i)
  let θ : Fin r → ℂ := fun i => evalC (f i) α
  let PC : Polynomial (MvPolynomial (Option (Fin r)) ℂ) :=
    P.map (MvPolynomial.map (algebraMap ℚ ℂ))
  let G : PowerSeries (Polynomial ℂ) := bivarSeries fC θ e PC
  have hPC : PC ≠ 0 := liftComplexPoly_ne_zero P hP
  have hfC : AlgebraicIndependent (Polynomial ℂ) fC := algebraicIndependent_map_complex f hfun
  obtain ⟨s0, _, hs0⟩ := orbit_ideal_trivial fC hfC θ e PC hPC
  have hG : G ≠ 0 := by
    intro hG0
    apply hs0
    have hG0' : bivarSeries fC θ e PC = 0 := hG0
    rw [← map_evalRingHom_bivarSeries fC θ e PC s0, hG0', map_zero]
  have hG_exists : ∃ n : ℕ, PowerSeries.coeff n G ≠ 0 := by
    by_contra hcon
    apply hG
    apply PowerSeries.ext
    intro n
    rw [map_zero]
    by_contra hn
    exact hcon ⟨n, hn⟩
  let lam : ℕ := Nat.find hG_exists
  let g_lam : Polynomial ℂ := PowerSeries.coeff lam G
  have hg_lam : g_lam ≠ 0 := Nat.find_spec hG_exists
  have hG_lt : ∀ n < lam, PowerSeries.coeff n G = 0 := fun n hn => by
    by_contra hne
    exact Nat.find_min hG_exists hn hne
  let ρ : ℝ := (‖α‖ + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hα_le_ρ : ‖α‖ ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hBf_exists : ∀ i : Fin r, ∃ B : ℝ, 0 ≤ B ∧ HasDiscNorm (fC i) ρ B := fun i =>
    hasDiscNorm_of_polyGrowth (f i) (polyGrowth_of_mahlerSys d hd c e b f hsys i) hρ0.le hρ1
  let Bf : Fin r → ℝ := fun i => (hBf_exists i).choose
  have hBf_nn : ∀ i, 0 ≤ Bf i := fun i => (hBf_exists i).choose_spec.1
  have hBf : ∀ i, HasDiscNorm (fC i) ρ (Bf i) := fun i => (hBf_exists i).choose_spec.2
  let E : ℕ := max 1 (Finset.univ.sup e)
  have hE1 : 1 ≤ E := le_max_left 1 _
  have he_le_E : ∀ i : Fin r, e i ≤ E := fun i =>
    (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 1 _)
  let M_arg : ℝ := 1 + ∑ i : Fin r, (‖θ i‖ + Bf i)
  have hM_arg1 : 1 ≤ M_arg := by
    have hsum_nn : 0 ≤ ∑ i : Fin r, (‖θ i‖ + Bf i) :=
      Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (hBf_nn i)
    dsimp [M_arg]
    linarith
  have harg_disc : ∀ (k : ℕ) (o : Option (Fin r)),
      HasDiscNorm
        (o.elim (PowerSeries.C ((c : ℂ) ^ k)) (shiftFn fC θ e ((c : ℂ) ^ k)))
        ρ (M_arg * ((c : ℝ) ^ k) ^ E) := by
    intro k o
    have hck1 : (1 : ℝ) ≤ (c : ℝ) ^ k :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ c))
    have hckE_nn : 0 ≤ ((c : ℝ) ^ k) ^ E := pow_nonneg (by positivity) E
    have hck_le_E : (c : ℝ) ^ k ≤ ((c : ℝ) ^ k) ^ E := by
      simpa only [pow_one] using pow_le_pow_right₀ hck1 hE1
    cases o with
    | none =>
      refine hasDiscNorm_mono (hasDiscNorm_C ((c : ℂ) ^ k) ρ) ?_
      rw [norm_pow, Complex.norm_natCast]
      calc
        (c : ℝ) ^ k ≤ ((c : ℝ) ^ k) ^ E := hck_le_E
        _ = 1 * ((c : ℝ) ^ k) ^ E := (one_mul _).symm
        _ ≤ M_arg * ((c : ℝ) ^ k) ^ E := mul_le_mul_of_nonneg_right hM_arg1 hckE_nn
    | some i =>
      dsimp only [Option.elim, shiftFn]
      have hterm1 : HasDiscNorm (PowerSeries.C (θ i)) ρ ‖θ i‖ := hasDiscNorm_C (θ i) ρ
      have hterm2 : HasDiscNorm (PowerSeries.C (((c : ℂ) ^ k) ^ e i) * fC i) ρ
          (((c : ℝ) ^ k) ^ e i * Bf i) := by
        simpa only [norm_pow, Complex.norm_natCast] using
          hasDiscNorm_mul hρ0.le (hasDiscNorm_C (((c : ℂ) ^ k) ^ e i) ρ) (hBf i)
      refine hasDiscNorm_mono (hasDiscNorm_sub hρ0.le hterm1 hterm2) ?_
      have hck_e_le : ((c : ℝ) ^ k) ^ e i ≤ ((c : ℝ) ^ k) ^ E :=
        pow_le_pow_right₀ hck1 (he_le_E i)
      have hckE1 : 1 ≤ ((c : ℝ) ^ k) ^ E := one_le_pow₀ hck1
      have hsum_single : ‖θ i‖ + Bf i ≤ M_arg := by
        have hmem := Finset.single_le_sum
          (fun j _ => add_nonneg (norm_nonneg (θ j)) (hBf_nn j)) (Finset.mem_univ i)
        dsimp [M_arg]
        linarith
      calc
        ‖θ i‖ + ((c : ℝ) ^ k) ^ e i * Bf i
            ≤ ‖θ i‖ * ((c : ℝ) ^ k) ^ E + ((c : ℝ) ^ k) ^ E * Bf i := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right hck_e_le (hBf_nn i))
          calc
            ‖θ i‖ = ‖θ i‖ * 1 := (mul_one _).symm
            _ ≤ ‖θ i‖ * ((c : ℝ) ^ k) ^ E := mul_le_mul_of_nonneg_left hckE1 (norm_nonneg _)
        _ = (‖θ i‖ + Bf i) * ((c : ℝ) ^ k) ^ E := by ring
        _ ≤ M_arg * ((c : ℝ) ^ k) ^ E := mul_le_mul_of_nonneg_right hsum_single hckE_nn
  obtain ⟨C_P, D_P, hC_P, hP_disc⟩ := exists_hasDiscNorm_eval₂ PC
  let M : ℝ := C_P * M_arg ^ D_P
  let D_s : ℕ := E * D_P
  have hM_nn : 0 ≤ M := mul_nonneg hC_P (pow_nonneg (by linarith) D_P)
  have hGk_disc : ∀ k : ℕ,
      HasDiscNorm (PowerSeries.map (Polynomial.evalRingHom ((c : ℂ) ^ k)) G) ρ
        (M * (c : ℝ) ^ (k * D_s)) := by
    intro k
    have hU : 1 ≤ M_arg * ((c : ℝ) ^ k) ^ E := by
      have hck1 : (1 : ℝ) ≤ (c : ℝ) ^ k :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ c))
      have hckE1 : 1 ≤ ((c : ℝ) ^ k) ^ E := one_le_pow₀ hck1
      simpa using mul_le_mul hM_arg1 hckE1 zero_le_one (by linarith)
    have hdisc := hP_disc _ ρ (M_arg * ((c : ℝ) ^ k) ^ E) hρ0.le hρ1.le hU (harg_disc k)
    rw [← map_evalRingHom_bivarSeries fC θ e PC ((c : ℂ) ^ k)] at hdisc
    refine hasDiscNorm_mono hdisc ?_
    have hpow : C_P * (M_arg * ((c : ℝ) ^ k) ^ E) ^ D_P = M * (c : ℝ) ^ (k * D_s) := by
      dsimp only [M, D_s]
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring
    exact hpow.le
  let K_const : ℝ := M / ρ ^ (lam + 1)
  have hK_nn : 0 ≤ K_const := div_nonneg hM_nn (pow_nonneg hρ0.le _)
  let δ : ℝ := ‖g_lam.leadingCoeff‖
  have hδ : 0 < δ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg_lam)
  obtain ⟨K₁, hK₁⟩ := eventually_norm_eval_poly_ge g_lam hg_lam c hc
  obtain ⟨K₂, hK₂⟩ :=
    eventually_pow_mul_exp_pow_lt d hd c hc D_s hK_nn hδ (norm_nonneg α) h1
  rw [Filter.eventually_atTop]
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  let s_k : ℂ := (c : ℂ) ^ k
  let z_k : ℂ := α ^ d ^ k
  let Gk : PowerSeries ℂ := PowerSeries.map (Polynomial.evalRingHom s_k) G
  let Rk : PowerSeries ℂ := Gk - PowerSeries.C (g_lam.eval s_k) * PowerSeries.X ^ lam
  have hzk_lt1 : ‖z_k‖ < 1 := by
    dsimp only [z_k]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg α) h1 (pow_ne_zero k (by omega))
  have hzk_le_ρ : ‖z_k‖ ≤ ρ := by
    dsimp only [z_k]
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg α) h1.le (pow_ne_zero k (by omega))).trans hα_le_ρ
  have hEval_Gk : EvalPS Gk z_k (orbitVal d c e b α P k) := by
    dsimp only [Gk]
    rw [map_evalRingHom_bivarSeries fC θ e PC s_k,
      ← eval₂_liftComplexPoly_eq_orbitVal d c e b α P k]
    refine evalPS_eval₂ _ z_k (orbitPt d c e b α k) (fun o => ?_) PC
    cases o with
    | none =>
      simpa [orbitPt, s_k] using evalPS_C s_k z_k
    | some i =>
      dsimp only [Option.elim, shiftFn, orbitPt]
      have hfi : EvalPS (fC i) z_k (evalC (f i) z_k) :=
        evalPS_map_of_polyGrowth (f i) (polyGrowth_of_mahlerSys d hd c e b f hsys i) z_k hzk_lt1
      have hshift : EvalPS (PowerSeries.C (θ i) - PowerSeries.C (s_k ^ e i) * fC i) z_k
          (θ i - s_k ^ e i * evalC (f i) z_k) :=
        evalPS_sub (evalPS_C (θ i) z_k) (evalPS_mul (evalPS_C (s_k ^ e i) z_k) hfi)
      have hval : θ i - s_k ^ e i * evalC (f i) z_k = orbitB d c (e i) (b i) α k := by
        have hit := evalC_iterate d hd c e b f hsys α h1 i k
        have hpow_c : s_k ^ e i = (c : ℂ) ^ (e i * k) := by
          dsimp only [s_k]
          rw [← pow_mul, mul_comm k (e i)]
        rw [hpow_c]
        change evalC (f i) α - (c : ℂ) ^ (e i * k) * evalC (f i) (α ^ d ^ k) =
          orbitB d c (e i) (b i) α k
        rw [hit]
        ring
      rwa [← hval]
  have hEval_lead :
      EvalPS (PowerSeries.C (g_lam.eval s_k) * PowerSeries.X ^ lam) z_k (g_lam.eval s_k * z_k ^ lam) :=
    evalPS_mul (evalPS_C (g_lam.eval s_k) z_k) (evalPS_pow (evalPS_X z_k) lam)
  have hEval_Rk : EvalPS Rk z_k (orbitVal d c e b α P k - g_lam.eval s_k * z_k ^ lam) :=
    evalPS_sub hEval_Gk hEval_lead
  have hRk_zero_le : ∀ n ≤ lam, PowerSeries.coeff n Rk = 0 := by
    intro n hn
    dsimp only [Rk, Gk]
    rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [hG_lt n hlt, map_zero]
      simp [hlt.ne]
    · simp [g_lam]
  have hRk_dvd : PowerSeries.X ^ (lam + 1) ∣ Rk :=
    PowerSeries.X_pow_dvd_iff.mpr fun n hn => hRk_zero_le n (Nat.lt_succ_iff.mp hn)
  have hRk_coeff_le : ∀ n, ‖PowerSeries.coeff n Rk‖ ≤ ‖PowerSeries.coeff n Gk‖ := by
    intro n
    by_cases hn : n ≤ lam
    · rw [hRk_zero_le n hn, norm_zero]
      exact norm_nonneg _
    · have hgt : lam < n := Nat.lt_of_not_ge hn
      have hsub : PowerSeries.coeff n Rk = PowerSeries.coeff n Gk := by
        dsimp only [Rk]
        rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp [hgt.ne']
      rw [hsub]
  have hRk_disc : HasDiscNorm Rk ρ (M * (c : ℝ) ^ (k * D_s)) :=
    hasDiscNorm_of_coeff_norm_le hρ0.le hRk_coeff_le (hGk_disc k)
  have htail_bound :
      ‖orbitVal d c e b α P k - g_lam.eval s_k * z_k ^ lam‖ ≤
        (M * (c : ℝ) ^ (k * D_s)) * (‖z_k‖ / ρ) ^ (lam + 1) := by
    have hnorm_tsum := norm_tsum_le_of_X_pow_dvd Rk (lam + 1) hRk_dvd ρ hρ0 hRk_disc.1 z_k hzk_le_ρ
    rw [hEval_Rk.2] at hnorm_tsum
    exact hnorm_tsum.trans
      (mul_le_mul_of_nonneg_right hRk_disc.2 (pow_nonneg (div_nonneg (norm_nonneg _) hρ0.le) _))
  have htail_rewrite :
      (M * (c : ℝ) ^ (k * D_s)) * (‖z_k‖ / ρ) ^ (lam + 1) =
        (K_const * (c : ℝ) ^ (k * D_s) * ‖α‖ ^ (d ^ k)) * ‖z_k‖ ^ lam := by
    have hzk_norm : ‖z_k‖ = ‖α‖ ^ (d ^ k) := by
      dsimp only [z_k]
      exact norm_pow α (d ^ k)
    dsimp only [K_const]
    rw [div_pow, pow_succ (‖z_k‖) lam, hzk_norm]
    field_simp [hρ0.ne']
  have hlt_coeff : K_const * (c : ℝ) ^ (k * D_s) * ‖α‖ ^ (d ^ k) < ‖g_lam.eval s_k‖ :=
    (hK₂ k ((le_max_right K₁ K₂).trans hk)).trans_le (hK₁ k ((le_max_left K₁ K₂).trans hk))
  have hzk_lam_pos : 0 < ‖z_k‖ ^ lam := by
    dsimp only [z_k]
    rw [norm_pow]
    exact pow_pos (pow_pos h0 (d ^ k)) lam
  have hstrict :
      ‖orbitVal d c e b α P k - g_lam.eval s_k * z_k ^ lam‖ < ‖g_lam.eval s_k * z_k ^ lam‖ := by
    calc
      ‖orbitVal d c e b α P k - g_lam.eval s_k * z_k ^ lam‖
          ≤ (K_const * (c : ℝ) ^ (k * D_s) * ‖α‖ ^ (d ^ k)) * ‖z_k‖ ^ lam :=
            htail_bound.trans_eq htail_rewrite
      _ < ‖g_lam.eval s_k‖ * ‖z_k‖ ^ lam := mul_lt_mul_of_pos_right hlt_coeff hzk_lam_pos
      _ = ‖g_lam.eval s_k * z_k ^ lam‖ := by rw [← norm_pow z_k lam, ← norm_mul]
  intro hzero
  rw [hzero, zero_sub, norm_neg] at hstrict
  exact (lt_irrefl _) hstrict

end PiTower.Round8MahlerOrbitNonvanishing
