import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.Defs
import PiTower.Verified.Round8ElementaryEMeasure
import PiTower.Verified.TijdemanZeroEstimate
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.Round8ScaleSteppingTrdegThree
import PiTower.Verified.Round8BivarSiegelGmGeneral
import PiTower.Verified.Round8PureGmTrdegTwo
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.PiTranscendental
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.BorelDworkRationality

/-!
# Sharp Zero-Threshold Cijsouw–Tijdeman Transcendence Measure for `e` (`A = 2`) & `13 × 12` (`trdeg ≥ 3`) Shrinkage
(`PiTower.Staging.W11A2CijsouwSharpEMeasure`)

Unconditional Lean 4 formalization of:
1. **Elementary Re/Im Conjugate-Pigeonhole Siegel Lemma over `ℤ[α]` (`conjugate_pigeonhole_siegel_alpha`):**
   Zero geometry of numbers / Minkowski; achieves `log B_c ≤ O((L * S / d) * log M(Q) + T * log(K L S))`
   with `K * L = 3 * S * T`.
2. **Sharp Zero-Threshold Cijsouw–Tijdeman Measure for `e = Complex.exp 1`:**
   - `cijsouw_e_transcendence_measure_exp : HasPolyTranscendenceMeasureExp (Complex.exp 1) 2 1`
   - `cijsouw_e_transcendence_measure : HasPolyTranscendenceMeasure (Complex.exp 1) 2 1`
   valid for ALL nonzero integer polynomials `R : Polynomial ℤ` with `1 ≤ R.natDegree` (zero threshold on `H`).
3. **Halving the `trdeg ≥ 3` Exponential Grid (`25 × 24` → `13 × 12`):**
   Since `2 * (2 + 1) * 25 = 150 < 156`, plugs into `Round8BivarSiegelGmGeneral.bivar_gm_13_12_exists_small_poly_seq`
   and `Round8ScaleSteppingTrdegThree.three_le_trdeg_of_poly_measure_exp_and_bivar_engine` to prove
   `three_le_trdeg_pure_gm_13_12_with_e` and concrete `24`-, `23`-, and `22`-exponential `trdeg ≥ 3`
   corollaries (`e^e`, `π^π`, `2^(2^(k√2))`, and `^4 r = 2`), plus O3 necessity controls.
-/

namespace PiTower.Staging.W11A2CijsouwSharpEMeasure

open scoped Cardinal Polynomial BigOperators Real Nat
open Polynomial Complex Finset Metric
open PiTower.Round8BivariateGelfondResultant
open PiTower.SylvesterResultantAndGelfond
open PiTower.Round8ElementaryEMeasure
open PiTower.TijdemanZeroEstimate
open PiTower.Round8ScaleSteppingTrdegThree
open PiTower.Round8BivarSiegelGmGeneral
open PiTower.Round8PureGmTrdegTwo
open PiTower.PiTowerTrdegTwo

noncomputable section

/-! ## Section 1: Polynomial-Coefficient Auxiliary Function & Mahler Quotient Bound -/

section PolyCoeffAux

/-- Integer polynomial `P_{k,l}(X) = ∑ j < d, c_{k,l,j} X^j` for `c : Fin K × Fin L × Fin d → ℤ`. -/
def coeffPolyZ {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (k : Fin K) (l : Fin L) : Polynomial ℤ :=
  ∑ j : Fin d, C (c (k, l, j)) * X ^ j.1

/-- Auxiliary coefficient polynomial `P_l(z) = ∑ k < K, P_{k,l}(e) z^k` in `ℂ[X]`. -/
def auxCoeffPolyE {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (l : Fin L) : Polynomial ℂ :=
  ∑ k : Fin K, C (Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l)) * X ^ k.1

/-- Auxiliary exponential polynomial `F_e(z) = ∑ l < L, P_l(z) exp(l * z)`. -/
def auxExpFunE {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) : ℂ → ℂ :=
  expPoly (auxCoeffPolyE c) (fun l : Fin L => (l.1 : ℂ))

/-- Exact integer polynomial `U_{t, s}(X) ∈ ℤ[X]` satisfying `U_{t, s}(e) = F_e^{(t)}(s)`. -/
def derivEvalPolyE {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (t s : ℕ) : Polynomial ℤ :=
  ∑ l : Fin L, ∑ k : Fin K, C (derivCoeffInt t k.1 s l.1) * coeffPolyZ c k l * X ^ (l.1 * s)

theorem coeff_coeffPolyZ {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (k : Fin K) (l : Fin L) (j : Fin d) :
    (coeffPolyZ c k l).coeff j.1 = c (k, l, j) := by
  simp only [coeffPolyZ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : j.1 ≠ j'.1 := fun h => hj' (Fin.ext h.symm)
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem coeff_coeffPolyZ_eq_zero_of_le {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (k : Fin K) (l : Fin L) {m : ℕ} (hm : d ≤ m) :
    (coeffPolyZ c k l).coeff m = 0 := by
  simp only [coeffPolyZ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : m ≠ j.1 := by omega
  simp [hne]

theorem natDegree_coeffPolyZ_le {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (k : Fin K) (l : Fin L) :
    (coeffPolyZ c k l).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le

theorem natDegree_coeffPolyZ_lt {K L d : ℕ} (hd : 1 ≤ d)
    (c : Fin K × Fin L × Fin d → ℤ) (k : Fin K) (l : Fin L) :
    (coeffPolyZ c k l).natDegree < d := by
  by_cases h0 : coeffPolyZ c k l = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact hd
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_coeffPolyZ_eq_zero_of_le c k l hm

theorem polyLen_coeffPolyZ_le {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    {Hc : ℕ} (hc : ∀ p, (c p).natAbs ≤ Hc) (k : Fin K) (l : Fin L) :
    polyLen (coeffPolyZ c k l) ≤ d * Hc := by
  refine (polyLen_sum_le _ _).trans ?_
  calc ∑ j : Fin d, polyLen (C (c (k, l, j)) * X ^ j.1)
      ≤ ∑ _j : Fin d, Hc := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [polyLen_C_mul_X_pow]
        exact hc (k, l, j)
    _ = d * Hc := by simp

theorem norm_aeval_exp1_coeffPolyZ_le {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    {Hc : ℕ} (hc : ∀ p, (c p).natAbs ≤ Hc) (k : Fin K) (l : Fin L) :
    ‖Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l)‖ ≤
      (d : ℝ) * (Hc : ℝ) * (3 : ℝ) ^ d := by
  have he_le3 : ‖Complex.exp 1‖ ≤ (3 : ℝ) := by
    have h1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by simp
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have h1 := norm_aeval_le_polyLen (Complex.exp 1) (coeffPolyZ c k l)
    (by norm_num : (1 : ℝ) ≤ 3) he_le3 (natDegree_coeffPolyZ_le c k l)
  have h2 : (polyLen (coeffPolyZ c k l) : ℝ) ≤ (d : ℝ) * (Hc : ℝ) := by
    exact_mod_cast polyLen_coeffPolyZ_le c hc k l
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

theorem natDegree_auxCoeffPolyE_le {K L d : ℕ} (hK : 1 ≤ K)
    (c : Fin K × Fin L × Fin d → ℤ) (l : Fin L) :
    (auxCoeffPolyE c l).natDegree ≤ K - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_auxCoeffPolyE {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (k : Fin K) (l : Fin L) :
    (auxCoeffPolyE c l).coeff k.1 = Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l) := by
  simp only [auxCoeffPolyE, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    have hne : k.1 ≠ k'.1 := fun h => hk' (Fin.ext h.symm)
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem differentiable_auxExpFunE {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) :
    Differentiable ℂ (auxExpFunE c) :=
  differentiable_expPoly _ _

theorem diffOp_auxExpFunE_eq_zero {K L d : ℕ} (hK : 1 ≤ K) (c : Fin K × Fin L × Fin d → ℤ) :
    diffOp (fun i => (expPolyOpList (fun l : Fin L => (l.1 : ℂ)) (fun _ => K - 1)).getD i 0)
      (L * K) (auxExpFunE c) = 0 := by
  let ω_op : Fin L → ℂ := fun l => (l.1 : ℂ)
  let d_op : Fin L → ℕ := fun _ => K - 1
  have hsum_deg : ∑ _j : Fin L, (d_op _j + 1) = L * K := by
    simp [d_op, Nat.sub_add_cancel hK]
  change diffOp (fun i => (expPolyOpList ω_op d_op).getD i 0) (L * K)
    (expPoly (auxCoeffPolyE c) ω_op) = 0
  rw [← hsum_deg]
  exact diffOp_expPoly_eq_zero _ ω_op d_op fun l => natDegree_auxCoeffPolyE_le hK c l

theorem auxExpFunE_eq_double_sum {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (z : ℂ) :
    auxExpFunE c z =
      ∑ l : Fin L, ∑ k : Fin K,
        Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * z)) := by
  unfold auxExpFunE expPoly auxCoeffPolyE
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem iteratedDeriv_auxExpFunE_nat {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (t s : ℕ) :
    iteratedDeriv t (auxExpFunE c) (s : ℂ) =
      Polynomial.aeval (Complex.exp 1) (derivEvalPolyE c t s) := by
  have hfun : auxExpFunE c = fun z : ℂ =>
      ∑ l : Fin L, ∑ k : Fin K,
        Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * z)) :=
    funext (auxExpFunE_eq_double_sum c)
  have hsmooth_inner : ∀ (l : Fin L) (k : Fin K),
      ContDiffAt ℂ t (fun z : ℂ =>
        Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * z))) (s : ℂ) := by
    intro l k
    have h1 : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * z)) (s : ℂ) :=
      (((analyticAt_id.pow k.1).mul ((analyticAt_const.mul analyticAt_id).cexp)).contDiffAt).of_le le_top
    exact h1.const_smul (Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l))
  have hsmooth_outer : ∀ l : Fin L,
      ContDiffAt ℂ t (fun z : ℂ =>
        ∑ k : Fin K, Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * z))) (s : ℂ) :=
    fun l => ContDiffAt.sum fun k _ => hsmooth_inner l k
  rw [hfun, iteratedDeriv_fun_sum (fun l _ => hsmooth_outer l)]
  unfold derivEvalPolyE
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_fun_sum (fun k _ => hsmooth_inner l k), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsm : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * z)) (s : ℂ) :=
    (((analyticAt_id.pow k.1).mul ((analyticAt_const.mul analyticAt_id).cexp)).contDiffAt).of_le le_top
  rw [iteratedDeriv_const_mul _ hsm, iteratedDeriv_monomExp_nat]
  simp only [map_mul, map_pow, Polynomial.aeval_X, map_intCast, eq_intCast]
  ring

theorem natDegree_derivEvalPolyE_le {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (t s : ℕ) :
    (derivEvalPolyE c t s).natDegree ≤ L * s + d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (C (derivCoeffInt t k.1 s l.1) * coeffPolyZ c k l).natDegree ≤ d := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact natDegree_coeffPolyZ_le c k l
  have h2 : (X ^ (l.1 * s) : Polynomial ℤ).natDegree ≤ L * s :=
    (Polynomial.natDegree_X_pow_le _).trans (Nat.mul_le_mul_right s l.2.le)
  omega

theorem polyLen_derivEvalPolyE_le {K L d T S_bd : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    {Hc : ℕ} (hc : ∀ p, (c p).natAbs ≤ Hc)
    {t s : ℕ} (ht : t < T) (hs : s ≤ S_bd) (hSbd : 1 ≤ S_bd)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    polyLen (derivEvalPolyE c t s) ≤ K * L * d * Hc * (4 * K * L) ^ T * S_bd ^ K := by
  refine (polyLen_sum_le _ _).trans ?_
  have hinner : ∀ l : Fin L,
      polyLen (∑ k : Fin K, C (derivCoeffInt t k.1 s l.1) * coeffPolyZ c k l * X ^ (l.1 * s)) ≤
        K * d * Hc * (4 * K * L) ^ T * S_bd ^ K := by
    intro l
    refine (polyLen_sum_le _ _).trans ?_
    have hterm : ∀ k : Fin K,
        polyLen (C (derivCoeffInt t k.1 s l.1) * coeffPolyZ c k l * X ^ (l.1 * s)) ≤
          d * Hc * (4 * K * L) ^ T * S_bd ^ K := by
      intro k
      have hlen_X : polyLen (X ^ (l.1 * s) : Polynomial ℤ) ≤ 1 := by
        rw [← one_mul (X ^ (l.1 * s) : Polynomial ℤ), ← Polynomial.C_1, polyLen_C_mul_X_pow]
        norm_num
      calc polyLen (C (derivCoeffInt t k.1 s l.1) * coeffPolyZ c k l * X ^ (l.1 * s))
          ≤ polyLen (C (derivCoeffInt t k.1 s l.1) * coeffPolyZ c k l) *
              polyLen (X ^ (l.1 * s) : Polynomial ℤ) := polyLen_mul_le _ _
        _ ≤ polyLen (C (derivCoeffInt t k.1 s l.1)) * polyLen (coeffPolyZ c k l) * 1 := by
            gcongr; exact polyLen_mul_le _ _
        _ = (derivCoeffInt t k.1 s l.1).natAbs * polyLen (coeffPolyZ c k l) := by
            rw [mul_one, polyLen_C]
        _ ≤ ((4 * K * L) ^ T * S_bd ^ K) * (d * Hc) :=
            Nat.mul_le_mul (natAbs_derivCoeffInt_le ht k.2 hs hSbd l.2 hK hL hT)
              (polyLen_coeffPolyZ_le c hc k l)
        _ = d * Hc * (4 * K * L) ^ T * S_bd ^ K := by ring
    calc ∑ k : Fin K,
          polyLen (C (derivCoeffInt t k.1 s l.1) * coeffPolyZ c k l * X ^ (l.1 * s))
        ≤ ∑ _k : Fin K, d * Hc * (4 * K * L) ^ T * S_bd ^ K :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = K * (d * Hc * (4 * K * L) ^ T * S_bd ^ K) := by simp
      _ = K * d * Hc * (4 * K * L) ^ T * S_bd ^ K := by ring
  calc ∑ l : Fin L,
        polyLen (∑ k : Fin K, C (derivCoeffInt t k.1 s l.1) * coeffPolyZ c k l * X ^ (l.1 * s))
      ≤ ∑ _l : Fin L, K * d * Hc * (4 * K * L) ^ T * S_bd ^ K :=
        Finset.sum_le_sum fun l _ => hinner l
    _ = L * (K * d * Hc * (4 * K * L) ^ T * S_bd ^ K) := by simp
    _ = K * L * d * Hc * (4 * K * L) ^ T * S_bd ^ K := by ring

theorem polyL2_map_le_polyLen (p : Polynomial ℤ) (D : ℕ) :
    polyL2 (p.map (Int.castRingHom ℂ)) D ≤ (polyLen p : ℝ) := by
  have hsq : polyL2Sq (p.map (Int.castRingHom ℂ)) D ≤ ((polyLen p : ℝ)) ^ 2 := by
    unfold polyL2Sq
    have hcoeff : ∀ k : ℕ, ‖(p.map (Int.castRingHom ℂ)).coeff k‖ ^ 2 =
        ((p.coeff k).natAbs : ℝ) ^ 2 := by
      intro k
      rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.cast_natCast]
    simp_rw [hcoeff]
    have hsum_sq : ∑ k ∈ Finset.range (D + 1), ((p.coeff k).natAbs : ℝ) ^ 2 ≤
        (∑ k ∈ Finset.range (D + 1), ((p.coeff k).natAbs : ℝ)) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hsub : ∑ k ∈ Finset.range (D + 1), (p.coeff k).natAbs ≤ polyLen p := by
      unfold polyLen
      calc ∑ k ∈ Finset.range (D + 1), (p.coeff k).natAbs
          = ∑ k ∈ Finset.range (D + 1) ∩ p.support, (p.coeff k).natAbs := by
              have hs0 : ∑ k ∈ Finset.range (D + 1) \ (Finset.range (D + 1) ∩ p.support), (p.coeff k).natAbs = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hnot : k ∉ p.support := by
                  have h1 := Finset.mem_sdiff.mp hk
                  intro hsupp
                  exact h1.2 (Finset.mem_inter.mpr ⟨h1.1, hsupp⟩)
                rw [Polynomial.notMem_support_iff.mp hnot]
                simp
              have hsplit := Finset.sum_sdiff
                (Finset.inter_subset_left (s₁ := Finset.range (D + 1)) (s₂ := p.support))
                (f := fun k => (p.coeff k).natAbs)
              rw [hs0, zero_add] at hsplit
              exact hsplit.symm
        _ ≤ ∑ k ∈ p.support, (p.coeff k).natAbs :=
            Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have hsub_real : ∑ k ∈ Finset.range (D + 1), ((p.coeff k).natAbs : ℝ) ≤ (polyLen p : ℝ) := by
      exact_mod_cast hsub
    exact hsum_sq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsub_real 2)
  rw [← polyL2_sq (p.map (Int.castRingHom ℂ)) D] at hsq
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)

theorem polyMahlerInt_le_polyLen (p : Polynomial ℤ) :
    polyMahlerInt p ≤ (polyLen p : ℝ) := by
  unfold polyMahlerInt
  have h1 := Polynomial.mahlerMeasure_le_sum_norm_coeff (p.map (Int.castRingHom ℂ))
  refine h1.trans ?_
  rw [Polynomial.sum_def]
  have hsupp : (p.map (Int.castRingHom ℂ)).support ⊆ p.support := by
    intro i hi
    rw [Polynomial.mem_support_iff] at hi ⊢
    intro h0
    apply hi
    rw [Polynomial.coeff_map, h0, map_zero]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsupp (fun _ _ _ => norm_nonneg _)).trans ?_
  unfold polyLen
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast]

theorem norm_aeval_exp1_of_dvd {Q U : Polynomial ℤ} (hQ : Q ≠ 0) (hdvd : Q ∣ U)
    {D_U : ℕ} (hdegU : U.natDegree ≤ D_U) :
    ‖Polynomial.aeval (Complex.exp 1) U‖ ≤
      ((D_U + 1 : ℕ) : ℝ) * (6 : ℝ) ^ D_U * (polyLen U : ℝ) *
        ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
  rcases hdvd with ⟨W, rfl⟩
  by_cases hW : W = 0
  · subst hW
    simp only [mul_zero, map_zero, norm_zero]
    positivity
  have hdegW : W.natDegree ≤ D_U := by
    have hmul : (Q * W).natDegree = Q.natDegree + W.natDegree := Polynomial.natDegree_mul hQ hW
    omega
  have hM_le : polyMahlerInt W ≤ (polyLen (Q * W) : ℝ) := by
    have hmul : polyMahlerInt (Q * W) = polyMahlerInt Q * polyMahlerInt W := by
      unfold polyMahlerInt
      rw [Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
    have hQ1 : 1 ≤ polyMahlerInt Q := one_le_polyMahlerInt_of_ne_zero hQ
    have hW_nn : 0 ≤ polyMahlerInt W := Polynomial.mahlerMeasure_nonneg _
    calc polyMahlerInt W ≤ polyMahlerInt Q * polyMahlerInt W := le_mul_of_one_le_left hW_nn hQ1
      _ = polyMahlerInt (Q * W) := hmul.symm
      _ ≤ (polyLen (Q * W) : ℝ) := polyMahlerInt_le_polyLen (Q * W)
  have he_le3 : ‖Complex.exp 1‖ ≤ (3 : ℝ) := by
    have h1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by simp
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hW_eval : ‖Polynomial.aeval (Complex.exp 1) W‖ ≤
      ((D_U + 1 : ℕ) : ℝ) * (6 : ℝ) ^ D_U * (polyLen (Q * W) : ℝ) := by
    let WC : Polynomial ℂ := W.map (Int.castRingHom ℂ)
    have hdegWC : WC.natDegree = W.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective W
    have hsum : Polynomial.aeval (Complex.exp 1) W =
        ∑ k ∈ Finset.range (D_U + 1), WC.coeff k * (Complex.exp 1) ^ k := by
      have h1 : Polynomial.aeval (Complex.exp 1) W = WC.eval (Complex.exp 1) := by
        simp [WC, Polynomial.aeval_def, Polynomial.eval_map]
      rw [h1, Polynomial.eval_eq_sum_range' (by omega : WC.natDegree < D_U + 1)]
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (D_U + 1), ‖WC.coeff k * (Complex.exp 1) ^ k‖
        ≤ ∑ _k ∈ Finset.range (D_U + 1), (6 : ℝ) ^ D_U * (polyLen (Q * W) : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkD : k ≤ D_U := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have he_pow : ‖Complex.exp 1‖ ^ k ≤ (3 : ℝ) ^ D_U :=
            (pow_le_pow_left₀ (norm_nonneg _) he_le3 k).trans
              (pow_le_pow_right₀ (by norm_num) hkD)
          have hcoef : ‖WC.coeff k‖ ≤ (2 : ℝ) ^ D_U * (polyLen (Q * W) : ℝ) := by
            by_cases hkw : k ≤ W.natDegree
            · have hm : ‖WC.coeff k‖ ≤ (W.natDegree.choose k : ℝ) * polyMahlerInt W := by
                have h := WC.norm_coeff_le_choose_mul_mahlerMeasure k
                rwa [hdegWC] at h
              have hch_nat : W.natDegree.choose k ≤ 2 ^ W.natDegree := by
                rw [← Nat.sum_range_choose W.natDegree]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hkw))
              have hch : (W.natDegree.choose k : ℝ) ≤ (2 : ℝ) ^ D_U := by
                exact_mod_cast hch_nat.trans (Nat.pow_le_pow_right (by norm_num) hdegW)
              calc ‖WC.coeff k‖ ≤ (W.natDegree.choose k : ℝ) * polyMahlerInt W := hm
                _ ≤ (2 : ℝ) ^ D_U * (polyLen (Q * W) : ℝ) :=
                    mul_le_mul hch hM_le (Polynomial.mahlerMeasure_nonneg _) (by positivity)
            · have hk_gt : W.natDegree < k := not_le.mp hkw
              have hWC0 : WC.coeff k = 0 := by
                rw [← hdegWC] at hk_gt
                exact Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt
              rw [hWC0, norm_zero]
              positivity
          rw [norm_mul, norm_pow]
          calc ‖WC.coeff k‖ * ‖Complex.exp 1‖ ^ k
              ≤ ((2 : ℝ) ^ D_U * (polyLen (Q * W) : ℝ)) * (3 : ℝ) ^ D_U :=
                mul_le_mul hcoef he_pow (by positivity) (by positivity)
            _ = (6 : ℝ) ^ D_U * (polyLen (Q * W) : ℝ) := by
                rw [show (6 : ℝ) ^ D_U = (2 * 3 : ℝ) ^ D_U by norm_num, mul_pow]; ring
      _ = ((D_U + 1 : ℕ) : ℝ) * (6 : ℝ) ^ D_U * (polyLen (Q * W) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [map_mul, norm_mul, mul_comm ‖Polynomial.aeval (Complex.exp 1) Q‖]
  exact mul_le_mul_of_nonneg_right hW_eval (norm_nonneg _)

end PolyCoeffAux

/-! ## Section 2: Elementary Complex Re/Im Conjugate-Pigeonhole Siegel Lemma over `ℤ[α]` -/

section ConjugatePigeonhole

/-- **Elementary Re/Im Conjugate-Pigeonhole Siegel Lemma over `ℤ[α]`:**
For any primitive irreducible `Q : Polynomial ℤ` of degree `d ≥ 1` and `K * L = 3 * S * T`,
`L * S + d = q_deg * d`, there exists a nonzero coefficient tensor `c : Fin K × Fin L × Fin d → ℤ`
with `(c p).natAbs ≤ B_c` such that `Q ∣ derivEvalPolyE c t s` for all `t < T, s < S`,
achieving `B_c = ⌈(8 * M₀)^2 * M(Q)^(2 * q_deg)⌉ + 1` (dividing `L * S * log M(Q)` by `d`!)
with zero Minkowski / geometry of numbers. -/
theorem conjugate_pigeonhole_siegel_alpha
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) (hQ_deg : 1 ≤ Q.natDegree)
    {K L S T q_deg : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hS : 1 ≤ S) (hT : 1 ≤ T)
    (hKL : K * L = 3 * S * T) (hdeg_eq : L * S + Q.natDegree = q_deg * Q.natDegree) :
    let d : ℕ := Q.natDegree
    let M₀ : ℕ := K * L * d * (4 * K * L) ^ T * S ^ K
    let B_c : ℕ := Nat.ceil (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)) + 1
    ∃ c : Fin K × Fin L × Fin d → ℤ,
      (∃ p, c p ≠ 0) ∧ (∀ p, (c p).natAbs ≤ B_c) ∧
        ∀ t < T, ∀ s < S, Q ∣ derivEvalPolyE c t s := by
  classical
  intro d M₀ B_c
  have hd1 : 1 ≤ d := hQ_deg
  have hQ_ne : Q ≠ 0 := by intro h0; simp [h0] at hQ_deg
  have hM₀1 : 1 ≤ M₀ := by
    dsimp only [M₀]
    exact Nat.succ_le_of_lt (by positivity)
  have hBc1 : 1 ≤ B_c := by dsimp only [B_c]; omega
  let QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hQC_splits : QC.Splits := IsAlgClosed.splits QC
  have hQC_deg : QC.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
  have hroots_card : QC.roots.card = d := by
    rw [← hQC_deg, hQC_splits.natDegree_eq_card_roots]
  let rootsList : List ℂ := QC.roots.toList
  have hlen : rootsList.length = d := by
    dsimp only [rootsList]
    rw [Multiset.length_toList, hroots_card]
  let α : Fin d → ℂ := fun i => rootsList[i.1]'(by omega)
  have hofFn_roots : (List.ofFn α : Multiset ℂ) = QC.roots := by
    have hlist : List.ofFn α = rootsList := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp [α]
    rw [hlist]
    exact Multiset.coe_toList QC.roots
  have hprod_fin : ∀ {M : Type} [CommMonoid M] (f : ℂ → M),
      (QC.roots.map f).prod = ∏ i : Fin d, f (α i) := by
    intro M _ f
    rw [← hofFn_roots, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, Fin.prod_ofFn]
    rfl
  have hlead_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  have hlead_ge1 : (1 : ℝ) ≤ ‖(Q.leadingCoeff : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hlead_ne
  have hlead_pos : 0 < ‖(Q.leadingCoeff : ℂ)‖ := lt_of_lt_of_le zero_lt_one hlead_ge1
  have hQC_lead : QC.leadingCoeff = (Q.leadingCoeff : ℂ) := by
    dsimp only [QC]
    rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℂ))]
    simp
  have hmahler_eq : polyMahlerInt Q =
      ‖(Q.leadingCoeff : ℂ)‖ * ∏ i : Fin d, max 1 ‖α i‖ := by
    unfold polyMahlerInt
    change QC.mahlerMeasure = _
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots QC, hQC_lead]
    congr 1
    exact hprod_fin (M := ℝ) (fun a => max 1 ‖a‖)
  have hres_eq : ∀ U : Polynomial ℤ, U.natDegree ≤ q_deg * d →
      ((Q.resultant U d (q_deg * d) : ℤ) : ℂ) =
        (Q.leadingCoeff : ℂ) ^ (q_deg * d) * ∏ i : Fin d, Polynomial.aeval (α i) U := by
    intro U hUdeg
    let UC : Polynomial ℂ := U.map (Int.castRingHom ℂ)
    have hUC_deg : UC.natDegree ≤ q_deg * d := by
      rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective U]
    have hmap_res : ((Q.resultant U d (q_deg * d) : ℤ) : ℂ) =
        QC.resultant UC d (q_deg * d) := by
      simp [QC, UC]
    have hres_prod := Polynomial.resultant_eq_prod_eval QC UC (q_deg * d) hUC_deg hQC_splits
    rw [hQC_deg, hQC_lead] at hres_prod
    have hprod_eval := hprod_fin (M := ℂ) (fun x => UC.eval x)
    rw [hprod_eval] at hres_prod
    rw [hmap_res, hres_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [UC, Polynomial.aeval_def, Polynomial.eval_map]
  -- Define step δ and bucket grid counts N i per root α i.
  let δ : ℝ := (2 * ‖(Q.leadingCoeff : ℂ)‖ ^ q_deg)⁻¹
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let R_box : Fin d → ℝ := fun i =>
    2 * (B_c : ℝ) * (M₀ : ℝ) * ‖(Q.leadingCoeff : ℂ)‖ ^ q_deg * (max 1 ‖α i‖) ^ (q_deg * d)
  have hR_ge2 : ∀ i : Fin d, 2 ≤ R_box i := by
    intro i
    have h1 : (1 : ℝ) ≤ (B_c : ℝ) := by exact_mod_cast hBc1
    have h2 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀1
    have h3 : (1 : ℝ) ≤ ‖(Q.leadingCoeff : ℂ)‖ ^ q_deg := one_le_pow₀ hlead_ge1
    have h4 : (1 : ℝ) ≤ (max 1 ‖α i‖) ^ (q_deg * d) := one_le_pow₀ (le_max_left 1 _)
    have hprod : (1 : ℝ) ≤ (B_c : ℝ) * (M₀ : ℝ) * ‖(Q.leadingCoeff : ℂ)‖ ^ q_deg *
        (max 1 ‖α i‖) ^ (q_deg * d) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
    dsimp only [R_box]
    linarith
  let N_box : Fin d → ℕ := fun i => Nat.ceil (R_box i)
  have hN_ge2 : ∀ i : Fin d, 2 ≤ N_box i := by
    intro i
    by_contra hlt
    have h1 : (N_box i : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (not_le.mp hlt)
    linarith [Nat.le_ceil (R_box i), hR_ge2 i]
  have h2N1_le : ∀ i : Fin d, ((2 * N_box i + 1 : ℕ) : ℝ) ≤ 4 * R_box i := by
    intro i
    have hceil := Nat.ceil_lt_add_one (by linarith [hR_ge2 i] : 0 ≤ R_box i)
    have hN_lt : (N_box i : ℝ) < R_box i + 1 := hceil
    have hR2 : 2 ≤ R_box i := hR_ge2 i
    push_cast
    linarith only [hN_lt, hR2]
  -- For any coeff vector c bounded by B_c in absolute value, bound ‖U(α_i)‖ / δ ≤ R_box i.
  have hU_eval_bound : ∀ (f : Fin K × Fin L × Fin d → ℤ), (∀ p, (f p).natAbs ≤ B_c) →
      ∀ (t s : ℕ), t < T → s < S → ∀ (i : Fin d),
        ‖Polynomial.aeval (α i) (derivEvalPolyE f t s)‖ / δ ≤ R_box i := by
    intro f hf t s ht hs i
    let U := derivEvalPolyE f t s
    have hUdeg : U.natDegree ≤ q_deg * d := by
      rw [← hdeg_eq]
      exact (natDegree_derivEvalPolyE_le f t s).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left L hs.le) d)
    have hUlen : polyLen U ≤ B_c * M₀ := by
      have h1 := polyLen_derivEvalPolyE_le f hf ht hs.le hS hK hL hT
      dsimp only [M₀]
      calc polyLen U ≤ K * L * d * B_c * (4 * K * L) ^ T * S ^ K := h1
        _ = B_c * (K * L * d * (4 * K * L) ^ T * S ^ K) := by ring
    have hnorm : ‖Polynomial.aeval (α i) U‖ ≤
        (B_c : ℝ) * (M₀ : ℝ) * (max 1 ‖α i‖) ^ (q_deg * d) := by
      have h1 := norm_aeval_le_polyLen (α i) U (le_max_left 1 _) (le_max_right 1 _) hUdeg
      have h2 : (polyLen U : ℝ) ≤ (B_c : ℝ) * (M₀ : ℝ) := by exact_mod_cast hUlen
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    dsimp only [δ, R_box]
    rw [div_inv_eq_mul]
    calc ‖Polynomial.aeval (α i) U‖ * (2 * ‖(Q.leadingCoeff : ℂ)‖ ^ q_deg)
        ≤ ((B_c : ℝ) * (M₀ : ℝ) * (max 1 ‖α i‖) ^ (q_deg * d)) *
            (2 * ‖(Q.leadingCoeff : ℂ)‖ ^ q_deg) :=
          mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = 2 * (B_c : ℝ) * (M₀ : ℝ) * ‖(Q.leadingCoeff : ℂ)‖ ^ q_deg *
            (max 1 ‖α i‖) ^ (q_deg * d) := by ring
  -- Define the box of nonnegative integer vectors and the Re/Im bucket map.
  let Dom := (Fin K × Fin L × Fin d) → Fin (B_c + 1)
  let toInt : Dom → (Fin K × Fin L × Fin d → ℤ) := fun x p => ((x p).1 : ℤ)
  have htoInt_bd : ∀ (x : Dom) (p : Fin K × Fin L × Fin d), (toInt x p).natAbs ≤ B_c := by
    intro x p
    have hlt : (x p).1 < B_c + 1 := (x p).2
    simpa [toInt] using Nat.lt_succ_iff.mp hlt
  have hre_nonneg : ∀ (x : Dom) (t s : ℕ) (ht : t < T) (hs : s < S) (i : Fin d),
      0 ≤ Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ) + (N_box i : ℤ) := by
    intro x t s ht hs i
    have hnorm := hU_eval_bound (toInt x) (htoInt_bd x) t s ht hs i
    have hN_geR : R_box i ≤ (N_box i : ℝ) := Nat.le_ceil _
    have hre_abs : |(Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ| ≤ (N_box i : ℝ) := by
      rw [abs_div, abs_of_pos hδ_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hδ_pos.le).trans (hnorm.trans hN_geR)
    have hlo : -((N_box i : ℝ)) ≤ (Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ :=
      (abs_le.mp hre_abs).1
    have hfl : -(N_box i : ℤ) ≤ Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ) :=
      Int.le_floor.mpr (by simpa using hlo)
    omega
  have hre_lt : ∀ (x : Dom) (t s : ℕ) (ht : t < T) (hs : s < S) (i : Fin d),
      (Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ) + (N_box i : ℤ)).toNat <
        2 * N_box i + 1 := by
    intro x t s ht hs i
    have hnorm := hU_eval_bound (toInt x) (htoInt_bd x) t s ht hs i
    have hN_geR : R_box i ≤ (N_box i : ℝ) := Nat.le_ceil _
    have hre_abs : |(Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ| ≤ (N_box i : ℝ) := by
      rw [abs_div, abs_of_pos hδ_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hδ_pos.le).trans (hnorm.trans hN_geR)
    have hhi : (Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ ≤ (N_box i : ℝ) :=
      (abs_le.mp hre_abs).2
    have hfl : Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ) ≤ (N_box i : ℤ) := by
      by_contra hnot
      have hge : (N_box i : ℤ) + 1 ≤ Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ) := by
        omega
      have hgeR : (N_box i : ℝ) + 1 ≤ (Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ) : ℝ) := by
        exact_mod_cast hge
      linarith [Int.floor_le ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).re / δ)]
    omega
  have him_nonneg : ∀ (x : Dom) (t s : ℕ) (ht : t < T) (hs : s < S) (i : Fin d),
      0 ≤ Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ) + (N_box i : ℤ) := by
    intro x t s ht hs i
    have hnorm := hU_eval_bound (toInt x) (htoInt_bd x) t s ht hs i
    have hN_geR : R_box i ≤ (N_box i : ℝ) := Nat.le_ceil _
    have him_abs : |(Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ| ≤ (N_box i : ℝ) := by
      rw [abs_div, abs_of_pos hδ_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hδ_pos.le).trans (hnorm.trans hN_geR)
    have hlo : -((N_box i : ℝ)) ≤ (Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ :=
      (abs_le.mp him_abs).1
    have hfl : -(N_box i : ℤ) ≤ Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ) :=
      Int.le_floor.mpr (by simpa using hlo)
    omega
  have him_lt : ∀ (x : Dom) (t s : ℕ) (ht : t < T) (hs : s < S) (i : Fin d),
      (Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ) + (N_box i : ℤ)).toNat <
        2 * N_box i + 1 := by
    intro x t s ht hs i
    have hnorm := hU_eval_bound (toInt x) (htoInt_bd x) t s ht hs i
    have hN_geR : R_box i ≤ (N_box i : ℝ) := Nat.le_ceil _
    have him_abs : |(Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ| ≤ (N_box i : ℝ) := by
      rw [abs_div, abs_of_pos hδ_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hδ_pos.le).trans (hnorm.trans hN_geR)
    have hhi : (Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ ≤ (N_box i : ℝ) :=
      (abs_le.mp him_abs).2
    have hfl : Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ) ≤ (N_box i : ℤ) := by
      by_contra hnot
      have hge : (N_box i : ℤ) + 1 ≤ Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ) := by
        omega
      have hgeR : (N_box i : ℝ) + 1 ≤ (Int.floor ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ) : ℝ) := by
        exact_mod_cast hge
      linarith [Int.floor_le ((Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)).im / δ)]
    omega
  let bucketFun : Dom → (p : Fin T × Fin S × Fin d) → Fin (2 * N_box p.2.2 + 1) × Fin (2 * N_box p.2.2 + 1) :=
    fun x p =>
      (⟨(Int.floor ((Polynomial.aeval (α p.2.2) (derivEvalPolyE (toInt x) p.1.1 p.2.1.1)).re / δ) +
            (N_box p.2.2 : ℤ)).toNat, hre_lt x p.1.1 p.2.1.1 p.1.2 p.2.1.2 p.2.2⟩,
       ⟨(Int.floor ((Polynomial.aeval (α p.2.2) (derivEvalPolyE (toInt x) p.1.1 p.2.1.1)).im / δ) +
            (N_box p.2.2 : ℤ)).toNat, him_lt x p.1.1 p.2.1.1 p.1.2 p.2.1.2 p.2.2⟩)
  -- Cardinality comparison: card(codomain) < card(Dom).
  have hcard_lt : Fintype.card ((p : Fin T × Fin S × Fin d) →
      Fin (2 * N_box p.2.2 + 1) × Fin (2 * N_box p.2.2 + 1)) < Fintype.card Dom := by
    have hcod_eq : Fintype.card ((p : Fin T × Fin S × Fin d) →
        Fin (2 * N_box p.2.2 + 1) × Fin (2 * N_box p.2.2 + 1)) =
        (∏ i : Fin d, (2 * N_box i + 1) ^ 2) ^ (T * S) := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, Fintype.card_fin, ← sq]
      have hsplit : ∏ p : Fin T × Fin S × Fin d, (2 * N_box p.2.2 + 1) ^ 2 =
          ∏ _t : Fin T, ∏ _s : Fin S, ∏ i : Fin d, (2 * N_box i + 1) ^ 2 := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [Fintype.prod_prod_type]
      rw [hsplit]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, mul_comm T S]
    have hdom_eq : Fintype.card Dom = ((B_c + 1) ^ (3 * d)) ^ (T * S) := by
      dsimp only [Dom]
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      rw [← mul_assoc, hKL, show 3 * S * T * d = 3 * d * (T * S) by ring, pow_mul]
    have hprod_R : ∏ i : Fin d, (4 * R_box i) =
        ((8 * B_c * M₀ : ℕ) : ℝ) ^ d * (polyMahlerInt Q) ^ (q_deg * d) := by
      have h4R : ∀ i : Fin d, 4 * R_box i =
          ((8 * B_c * M₀ : ℕ) : ℝ) * ‖(Q.leadingCoeff : ℂ)‖ ^ q_deg *
            (max 1 ‖α i‖) ^ (q_deg * d) := by
        intro i; dsimp only [R_box]; push_cast; ring
      simp_rw [h4R, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow_prod : ∏ x : Fin d, max 1 ‖α x‖ ^ (q_deg * d) =
          (∏ x : Fin d, max 1 ‖α x‖) ^ (q_deg * d) := by
        rw [← Finset.prod_pow]
      rw [hpow_prod, ← pow_mul (‖(Q.leadingCoeff : ℂ)‖) q_deg d]
      have hcomb : (((8 * B_c * M₀ : ℕ) : ℝ) ^ d * ‖(Q.leadingCoeff : ℂ)‖ ^ (q_deg * d)) *
          (∏ x : Fin d, max 1 ‖α x‖) ^ (q_deg * d) =
          ((8 * B_c * M₀ : ℕ) : ℝ) ^ d * (‖(Q.leadingCoeff : ℂ)‖ * ∏ x : Fin d, max 1 ‖α x‖) ^ (q_deg * d) := by
        rw [mul_pow]; ring
      rw [hcomb, ← hmahler_eq]
    have hprod_sq_le : ((∏ i : Fin d, (2 * N_box i + 1) ^ 2 : ℕ) : ℝ) ≤ (B_c : ℝ) ^ (3 * d) := by
      have h1 : ((∏ i : Fin d, (2 * N_box i + 1) ^ 2 : ℕ) : ℝ) =
          (∏ i : Fin d, ((2 * N_box i + 1 : ℕ) : ℝ)) ^ 2 := by
        push_cast
        rw [Finset.prod_pow]
      have h2 : (∏ i : Fin d, ((2 * N_box i + 1 : ℕ) : ℝ)) ≤ ∏ i : Fin d, (4 * R_box i) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h2N1_le i)
      have h3 : (∏ i : Fin d, (4 * R_box i)) ^ 2 =
          ((B_c : ℝ) ^ 2 * (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg))) ^ d := by
        rw [hprod_R, mul_pow, ← pow_mul, ← pow_mul]
        have hsplit : ((8 * B_c * M₀ : ℕ) : ℝ) ^ (d * 2) =
            ((B_c : ℝ) ^ 2) ^ d * (((8 * M₀ : ℕ) : ℝ) ^ 2) ^ d := by
          calc ((8 * B_c * M₀ : ℕ) : ℝ) ^ (d * 2)
              = ((B_c : ℝ) * ((8 * M₀ : ℕ) : ℝ)) ^ (2 * d) := by
                  push_cast
                  rw [show d * 2 = 2 * d by ring,
                    show (8 : ℝ) * (B_c : ℝ) * (M₀ : ℝ) = (B_c : ℝ) * (8 * (M₀ : ℝ)) by ring]
            _ = (((B_c : ℝ) * ((8 * M₀ : ℕ) : ℝ)) ^ 2) ^ d := by rw [pow_mul]
            _ = ((B_c : ℝ) ^ 2) ^ d * (((8 * M₀ : ℕ) : ℝ) ^ 2) ^ d := by rw [mul_pow, mul_pow]
        have hMpow : (polyMahlerInt Q) ^ (q_deg * d * 2) =
            ((polyMahlerInt Q) ^ (2 * q_deg)) ^ d := by
          rw [← pow_mul]
          congr 1; ring
        rw [hsplit, hMpow, mul_pow]
        ring
      have hceil_le : ((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg) ≤ (B_c : ℝ) := by
        have hnat : Nat.ceil (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)) ≤ B_c := by
          dsimp only [B_c]; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have hbase_nn : 0 ≤ (B_c : ℝ) ^ 2 * (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)) := by
        have hM_nn : 0 ≤ polyMahlerInt Q := Polynomial.mahlerMeasure_nonneg _
        positivity
      have h4 : ((B_c : ℝ) ^ 2 * (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg))) ^ d ≤
          ((B_c : ℝ) ^ 2 * (B_c : ℝ)) ^ d :=
        pow_le_pow_left₀ hbase_nn (mul_le_mul_of_nonneg_left hceil_le (sq_nonneg _)) d
      have h5 : ((B_c : ℝ) ^ 2 * (B_c : ℝ)) ^ d = (B_c : ℝ) ^ (3 * d) := by
        rw [show (B_c : ℝ) ^ 2 * (B_c : ℝ) = (B_c : ℝ) ^ 3 by ring, ← pow_mul]
      calc ((∏ i : Fin d, (2 * N_box i + 1) ^ 2 : ℕ) : ℝ)
          = (∏ i : Fin d, ((2 * N_box i + 1 : ℕ) : ℝ)) ^ 2 := h1
        _ ≤ (∏ i : Fin d, (4 * R_box i)) ^ 2 :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) h2 2
        _ = ((B_c : ℝ) ^ 2 * (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg))) ^ d := h3
        _ ≤ ((B_c : ℝ) ^ 2 * (B_c : ℝ)) ^ d := h4
        _ = (B_c : ℝ) ^ (3 * d) := h5
    have hprod_nat : ∏ i : Fin d, (2 * N_box i + 1) ^ 2 < (B_c + 1) ^ (3 * d) := by
      have hle_nat : ∏ i : Fin d, (2 * N_box i + 1) ^ 2 ≤ B_c ^ (3 * d) := by
        exact_mod_cast hprod_sq_le
      exact hle_nat.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self B_c) (by omega))
    rw [hcod_eq, hdom_eq]
    exact Nat.pow_lt_pow_left hprod_nat (Nat.mul_pos hT hS).ne'
  obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucketFun hcard_lt
  let c : Fin K × Fin L × Fin d → ℤ := fun p => toInt x p - toInt y p
  refine ⟨c, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hxy_ne
    refine ⟨p, ?_⟩
    have hv : (x p).1 ≠ (y p).1 := Fin.val_ne_of_ne hp
    dsimp only [c, toInt]
    omega
  · intro p
    have hx := (x p).2
    have hy := (y p).2
    dsimp only [c, toInt]
    omega
  · intro t ht s hs
    let U := derivEvalPolyE c t s
    have hU_eq : ∀ i : Fin d, Polynomial.aeval (α i) U =
        Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s) -
          Polynomial.aeval (α i) (derivEvalPolyE (toInt y) t s) := by
      intro i
      have hc_eq : ∀ k l, coeffPolyZ c k l = coeffPolyZ (toInt x) k l - coeffPolyZ (toInt y) k l := by
        intro k l
        ext j
        rw [Polynomial.coeff_sub]
        by_cases hj : j < d
        · have h1 := coeff_coeffPolyZ c k l ⟨j, hj⟩
          have h2 := coeff_coeffPolyZ (toInt x) k l ⟨j, hj⟩
          have h3 := coeff_coeffPolyZ (toInt y) k l ⟨j, hj⟩
          dsimp only at h1 h2 h3
          rw [h1, h2, h3]
        · have h1 := coeff_coeffPolyZ_eq_zero_of_le c k l (not_lt.mp hj)
          have h2 := coeff_coeffPolyZ_eq_zero_of_le (toInt x) k l (not_lt.mp hj)
          have h3 := coeff_coeffPolyZ_eq_zero_of_le (toInt y) k l (not_lt.mp hj)
          rw [h1, h2, h3, sub_zero]
      have hU_poly : U = derivEvalPolyE (toInt x) t s - derivEvalPolyE (toInt y) t s := by
        dsimp only [U]
        unfold derivEvalPolyE
        simp_rw [hc_eq, mul_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hU_poly, map_sub]
    have hU_root_lt : ∀ i : Fin d, ‖Polynomial.aeval (α i) U‖ < (‖(Q.leadingCoeff : ℂ)‖ ^ q_deg)⁻¹ := by
      intro i
      let p : Fin T × Fin S × Fin d := (⟨t, ht⟩, ⟨s, hs⟩, i)
      have hbucket := congrFun hxy_eq p
      let zx := Polynomial.aeval (α i) (derivEvalPolyE (toInt x) t s)
      let zy := Polynomial.aeval (α i) (derivEvalPolyE (toInt y) t s)
      have hre_eq : Int.floor (zx.re / δ) = Int.floor (zy.re / δ) := by
        have h1 := congrArg (fun q => (q.1 : ℕ)) hbucket
        change (Int.floor (zx.re / δ) + (N_box i : ℤ)).toNat =
          (Int.floor (zy.re / δ) + (N_box i : ℤ)).toNat at h1
        have h1Z : ((Int.floor (zx.re / δ) + (N_box i : ℤ)).toNat : ℤ) =
            ((Int.floor (zy.re / δ) + (N_box i : ℤ)).toNat : ℤ) := by exact_mod_cast h1
        rw [Int.toNat_of_nonneg (hre_nonneg x t s ht hs i),
          Int.toNat_of_nonneg (hre_nonneg y t s ht hs i)] at h1Z
        dsimp only [zx, zy] at h1Z ⊢
        omega
      have him_eq : Int.floor (zx.im / δ) = Int.floor (zy.im / δ) := by
        have h1 := congrArg (fun q => (q.2 : ℕ)) hbucket
        change (Int.floor (zx.im / δ) + (N_box i : ℤ)).toNat =
          (Int.floor (zy.im / δ) + (N_box i : ℤ)).toNat at h1
        have h1Z : ((Int.floor (zx.im / δ) + (N_box i : ℤ)).toNat : ℤ) =
            ((Int.floor (zy.im / δ) + (N_box i : ℤ)).toNat : ℤ) := by exact_mod_cast h1
        rw [Int.toNat_of_nonneg (him_nonneg x t s ht hs i),
          Int.toNat_of_nonneg (him_nonneg y t s ht hs i)] at h1Z
        dsimp only [zx, zy] at h1Z ⊢
        omega
      have hre_diff : |(zx - zy).re| < δ := by
        have hx1 := Int.floor_le (zx.re / δ)
        have hx2 := Int.lt_floor_add_one (zx.re / δ)
        have hy1 := Int.floor_le (zy.re / δ)
        have hy2 := Int.lt_floor_add_one (zy.re / δ)
        rw [hre_eq] at hx1 hx2
        have hdiv : |zx.re / δ - zy.re / δ| < 1 := by
          rw [abs_lt]
          constructor <;> linarith
        have hrew : (zx - zy).re / δ = zx.re / δ - zy.re / δ := by
          simp only [Complex.sub_re, sub_div]
        rw [← hrew, abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at hdiv
        exact hdiv
      have him_diff : |(zx - zy).im| < δ := by
        have hx1 := Int.floor_le (zx.im / δ)
        have hx2 := Int.lt_floor_add_one (zx.im / δ)
        have hy1 := Int.floor_le (zy.im / δ)
        have hy2 := Int.lt_floor_add_one (zy.im / δ)
        rw [him_eq] at hx1 hx2
        have hdiv : |zx.im / δ - zy.im / δ| < 1 := by
          rw [abs_lt]
          constructor <;> linarith
        have hrew : (zx - zy).im / δ = zx.im / δ - zy.im / δ := by
          simp only [Complex.sub_im, sub_div]
        rw [← hrew, abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at hdiv
        exact hdiv
      have hnorm_sq : ‖Polynomial.aeval (α i) U‖ ^ 2 < (2 * δ) ^ 2 := by
        have heq_z : Polynomial.aeval (α i) U = zx - zy := hU_eq i
        rw [heq_z, Complex.sq_norm, Complex.normSq_apply]
        have hre_sq : (zx - zy).re * (zx - zy).re < δ ^ 2 := by
          rw [← sq]
          exact sq_lt_sq' (abs_lt.mp hre_diff).1 (abs_lt.mp hre_diff).2
        have him_sq : (zx - zy).im * (zx - zy).im < δ ^ 2 := by
          rw [← sq]
          exact sq_lt_sq' (abs_lt.mp him_diff).1 (abs_lt.mp him_diff).2
        linarith [show (2 * δ) ^ 2 = 4 * δ ^ 2 by ring, sq_pos_of_pos hδ_pos]
      have hnorm_lt : ‖Polynomial.aeval (α i) U‖ < 2 * δ := by
        by_contra hge
        have h1 : (2 * δ) ^ 2 ≤ ‖Polynomial.aeval (α i) U‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) (not_lt.mp hge) 2
        linarith
      have h2δ : 2 * δ = (‖(Q.leadingCoeff : ℂ)‖ ^ q_deg)⁻¹ := by
        dsimp only [δ]
        have hne : ‖(Q.leadingCoeff : ℂ)‖ ^ q_deg ≠ 0 := (pow_pos hlead_pos q_deg).ne'
        field_simp [hne]
      rwa [← h2δ]
    have hUdeg : U.natDegree ≤ q_deg * d := by
      rw [← hdeg_eq]
      exact (natDegree_derivEvalPolyE_le c t s).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left L hs.le) d)
    have hres_lt1 : ‖((Q.resultant U d (q_deg * d) : ℤ) : ℂ)‖ < 1 := by
      rw [hres_eq U hUdeg, norm_mul, norm_pow, norm_prod]
      by_cases hzero : ∃ i : Fin d, Polynomial.aeval (α i) U = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        have hprod0 : ∏ i : Fin d, ‖Polynomial.aeval (α i) U‖ = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [hprod0, mul_zero]
        exact zero_lt_one
      · push Not at hzero
        have hprod_lt : ∏ i : Fin d, ‖Polynomial.aeval (α i) U‖ <
            ∏ _i : Fin d, (‖(Q.leadingCoeff : ℂ)‖ ^ q_deg)⁻¹ :=
          Finset.prod_lt_prod_of_nonempty₀
            (fun i _ => norm_pos_iff.mpr (hzero i))
            (fun i _ => hU_root_lt i)
            ⟨⟨0, hd1⟩, Finset.mem_univ _⟩
        have hprod_eq : (∏ _i : Fin d, (‖(Q.leadingCoeff : ℂ)‖ ^ q_deg)⁻¹) =
            (‖(Q.leadingCoeff : ℂ)‖ ^ (q_deg * d))⁻¹ := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        have hmul_lt := mul_lt_mul_of_pos_left hprod_lt (pow_pos hlead_pos (q_deg * d))
        rw [hprod_eq, mul_inv_cancel₀ (pow_pos hlead_pos (q_deg * d)).ne'] at hmul_lt
        exact hmul_lt
    have hres_zero : Q.resultant U d (q_deg * d) = 0 := by
      by_contra hnz
      have h1 : (1 : ℝ) ≤ ‖((Q.resultant U d (q_deg * d) : ℤ) : ℂ)‖ := by
        rw [Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs hnz
      linarith
    have hres_def0 : Q.resultant U = 0 := by
      have hadd := Polynomial.resultant_add_right_deg Q U d U.natDegree (q_deg * d - U.natDegree) le_rfl
      rw [Nat.add_sub_cancel' hUdeg] at hadd
      change Q.resultant U d (q_deg * d) = Q.coeff d ^ (q_deg * d - U.natDegree) * Q.resultant U at hadd
      rw [hres_zero, Polynomial.coeff_natDegree] at hadd
      have hpow_ne : Q.leadingCoeff ^ (q_deg * d - U.natDegree) ≠ 0 :=
        pow_ne_zero _ hlead_ne
      exact (mul_eq_zero.mp hadd.symm).resolve_left hpow_ne
    have hnot_cop : ¬ IsCoprime (Q.map (Int.castRingHom ℚ)) (U.map (Int.castRingHom ℚ)) :=
      ((resultant_int_eq_zero_iff Q U).mp hres_def0).2
    have hdvdQ : Q.map (Int.castRingHom ℚ) ∣ U.map (Int.castRingHom ℚ) :=
      hQ_irr.coprime_iff_not_dvd.not_left.mp hnot_cop
    exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q U hQ_prim).mpr hdvdQ

end ConjugatePigeonhole

/-! ## Section 3: General-Radius Approximate Multiplicity Schwarz & Annihilator Lower Bound -/

section RadiusSchwarzAndAnnihilator

/-- **General-Radius Approximate Multiplicity Schwarz Interpolation Bound:**
If an entire function `F : ℂ → ℂ` satisfies `‖iteratedDeriv t F (s : ℂ)‖ ≤ ε` for all `s < S, t < T`,
and `‖F w‖ ≤ M_R` on `‖w‖ = R` (with `(S : ℝ) ≤ r`, `3 * r ≤ R`, `1 ≤ S`, `1 ≤ T`), then for every
`‖z₀‖ ≤ r`:
`‖F z₀‖ ≤ M_R * ((2 * r) / (R - r)) ^ (S * T) + 2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (R + r) ^ ((S + 2) * T)`. -/
theorem approx_schwarz_interpolation_bound_mult_radius {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {S T : ℕ} (hS1 : 1 ≤ S) (hT1 : 1 ≤ T)
    {r R M_R ε : ℝ} (hSr : (S : ℝ) ≤ r) (hR3r : 3 * r ≤ R) (hMR : 0 ≤ M_R) (hε : 0 ≤ ε)
    (hderiv : ∀ s : ℕ, s < S → ∀ t : ℕ, t < T → ‖iteratedDeriv t F (s : ℂ)‖ ≤ ε)
    (hcircle : ∀ w : ℂ, ‖w‖ = R → ‖F w‖ ≤ M_R)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ r) :
    ‖F z₀‖ ≤
      M_R * ((2 * r) / (R - r)) ^ (S * T) +
        2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (R + r) ^ ((S + 2) * T) := by
  classical
  have hr1 : (1 : ℝ) ≤ r := le_trans (by exact_mod_cast hS1) hSr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hrR : r < R := by linarith
  have hRr1 : (1 : ℝ) ≤ R + r := by linarith
  let prodLinear : ℕ → Polynomial ℂ := fun s =>
    ∏ u ∈ (Finset.range S).erase s, (C ((s : ℂ) - (u : ℂ)) + X) ^ T
  let Qinv : ℕ → Polynomial ℂ := fun s =>
    ∏ u ∈ (Finset.range S).erase s, (geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T
  let Pjet : ℕ → Polynomial ℂ := fun s =>
    ∑ t ∈ Finset.range T, C (((t.factorial : ℂ)⁻¹) * iteratedDeriv t F (s : ℂ)) * X ^ t
  let H : ℂ → ℂ := fun z =>
    ∑ s ∈ Finset.range S, (Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (z - (s : ℂ))
  have hH_diff : Differentiable ℂ H := by
    unfold H
    refine Differentiable.fun_sum fun s _ => ?_
    exact (Pjet s * truncPoly T (Qinv s) * prodLinear s).differentiable.comp
      (differentiable_id.sub (differentiable_const (s : ℂ)))
  have hdiv_one : ∀ s ∈ Finset.range S,
      (X : Polynomial ℂ) ^ T ∣ prodLinear s * truncPoly T (Qinv s) - 1 := by
    intro s _
    have hprod_div : (X : Polynomial ℂ) ^ T ∣ prodLinear s * Qinv s - 1 := by
      have hmul : prodLinear s * Qinv s =
          ∏ u ∈ (Finset.range S).erase s,
            ((C ((s : ℂ) - (u : ℂ)) + X) * geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T := by
        unfold prodLinear Qinv
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [mul_pow]
      rw [hmul]
      have hgen : ∀ A : Finset ℕ, (∀ u ∈ A, u ≠ s) →
          (X : Polynomial ℂ) ^ T ∣
            (∏ u ∈ A, ((C ((s : ℂ) - (u : ℂ)) + X) * geomInvPoly T ((s : ℂ) - (u : ℂ))) ^ T) - 1 := by
        intro A hA
        induction A using Finset.induction with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.prod_insert hat]
          have hne_as : (s : ℂ) - (a : ℂ) ≠ 0 := by
            intro h0
            apply hA a (Finset.mem_insert_self a t)
            exact Nat.cast_injective (sub_eq_zero.mp h0).symm
          have ha_dvd : (X : Polynomial ℂ) ^ T ∣
              ((C ((s : ℂ) - (a : ℂ)) + X) * geomInvPoly T ((s : ℂ) - (a : ℂ))) ^ T - 1 :=
            X_pow_dvd_pow_sub_one_of_dvd (X_pow_dvd_mul_geomInvPoly_sub_one T hne_as) T
          exact X_pow_dvd_mul_sub_one_of_dvd ha_dvd (ih fun u hu => hA u (Finset.mem_insert_of_mem hu))
      exact hgen ((Finset.range S).erase s) fun u hu => (Finset.mem_erase.mp hu).1
    have htrunc_div : (X : Polynomial ℂ) ^ T ∣ Qinv s - truncPoly T (Qinv s) :=
      X_pow_dvd_sub_truncPoly T (Qinv s)
    have hrew : prodLinear s * truncPoly T (Qinv s) - 1 =
        (prodLinear s * Qinv s - 1) - prodLinear s * (Qinv s - truncPoly T (Qinv s)) := by ring
    rw [hrew]
    exact dvd_sub hprod_div (dvd_mul_of_dvd_right htrunc_div _)
  have hvan : ∀ s₀ ∈ Finset.range S, ∀ t < T,
      iteratedDeriv t (fun z => F z - H z) (s₀ : ℂ) = 0 := by
    intro s₀ hs₀ t ht
    obtain ⟨R₀, hR₀⟩ := hdiv_one s₀ hs₀
    have hF_an : AnalyticAt ℂ (fun w : ℂ => F (w + (s₀ : ℂ))) 0 :=
      (hF.comp (differentiable_id.add (differentiable_const _))).analyticAt 0
    obtain ⟨G, hG_an, hG_eq⟩ := hF_an.exists_eq_sum_add_pow_mul T
    have hPjet_eval : ∀ w : ℂ,
        ∑ i ∈ Finset.range T,
          (w ^ i / (i.factorial : ℂ)) • iteratedDeriv i (fun u : ℂ => F (u + (s₀ : ℂ))) 0 =
        (Pjet s₀).eval w := by
      intro w
      unfold Pjet
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomp : iteratedDeriv i (fun u : ℂ => F (u + (s₀ : ℂ))) 0 = iteratedDeriv i F (s₀ : ℂ) := by
        simpa using congrFun (iteratedDeriv_comp_add_const i F (s₀ : ℂ)) 0
      rw [hcomp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        smul_eq_mul]
      ring
    have hother : ∀ s ∈ (Finset.range S).erase s₀,
        ∃ P_other : Polynomial ℂ, ∀ w : ℂ,
          (Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w + (s₀ : ℂ) - (s : ℂ)) =
            w ^ T * P_other.eval w := by
      intro s hs
      have hs₀_mem : s₀ ∈ (Finset.range S).erase s :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs).1.symm, hs₀⟩
      have hProd_eq : prodLinear s = (C ((s : ℂ) - (s₀ : ℂ)) + X) ^ T *
          ∏ u ∈ ((Finset.range S).erase s).erase s₀, (C ((s : ℂ) - (u : ℂ)) + X) ^ T := by
        unfold prodLinear
        rw [← Finset.mul_prod_erase ((Finset.range S).erase s)
          (fun u => (C ((s : ℂ) - (u : ℂ)) + X) ^ T) hs₀_mem]
      let P_base : Polynomial ℂ :=
        Pjet s * truncPoly T (Qinv s) *
          ∏ u ∈ ((Finset.range S).erase s).erase s₀, (C ((s : ℂ) - (u : ℂ)) + X) ^ T
      refine ⟨P_base.comp (X + C ((s₀ : ℂ) - (s : ℂ))), fun w => ?_⟩
      have hX_val : (C ((s : ℂ) - (s₀ : ℂ)) + X).eval (w + (s₀ : ℂ) - (s : ℂ)) = w := by
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; ring
      have hP_eval : (prodLinear s).eval (w + (s₀ : ℂ) - (s : ℂ)) =
          w ^ T * (∏ u ∈ ((Finset.range S).erase s).erase s₀,
            (C ((s : ℂ) - (u : ℂ)) + X) ^ T).eval (w + (s₀ : ℂ) - (s : ℂ)) := by
        rw [hProd_eq, Polynomial.eval_mul, Polynomial.eval_pow, hX_val]
      have hcomp_eval : (P_base.comp (X + C ((s₀ : ℂ) - (s : ℂ)))).eval w =
          (Pjet s).eval (w + (s₀ : ℂ) - (s : ℂ)) *
            (truncPoly T (Qinv s)).eval (w + (s₀ : ℂ) - (s : ℂ)) *
            (∏ u ∈ ((Finset.range S).erase s).erase s₀,
              (C ((s : ℂ) - (u : ℂ)) + X) ^ T).eval (w + (s₀ : ℂ) - (s : ℂ)) := by
        dsimp only [P_base]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          show w + ((s₀ : ℂ) - (s : ℂ)) = w + (s₀ : ℂ) - (s : ℂ) by ring,
          Polynomial.eval_mul, Polynomial.eval_mul]
      simp only [Polynomial.eval_mul, hP_eval, hcomp_eval]
      ring
    choose P_other hP_other using hother
    let E_rem : ℂ → ℂ := fun w =>
      G w - (Pjet s₀ * R₀).eval w -
        ∑ s ∈ (Finset.range S).erase s₀,
          (if h : s ∈ (Finset.range S).erase s₀ then (P_other s h).eval w else 0)
    have hE_an : AnalyticAt ℂ E_rem 0 := by
      have h1 : AnalyticAt ℂ (fun w => (Pjet s₀ * R₀).eval w) 0 :=
        (Polynomial.differentiable _).analyticAt 0
      have h2 : AnalyticAt ℂ (fun w => ∑ s ∈ (Finset.range S).erase s₀,
          if h : s ∈ (Finset.range S).erase s₀ then (P_other s h).eval w else 0) 0 := by
        refine Finset.analyticAt_fun_sum _ fun s hs => ?_
        have heq : (fun w => if h : s ∈ (Finset.range S).erase s₀ then (P_other s h).eval w else 0) =
            fun w => (P_other s hs).eval w := funext fun w => by simp [hs]
        rw [heq]
        exact (Polynomial.differentiable _).analyticAt 0
      exact (hG_an.sub h1).sub h2
    have hFH_eq : ∀ w : ℂ, F (w + (s₀ : ℂ)) - H (w + (s₀ : ℂ)) = w ^ T * E_rem w := by
      intro w
      have hH_split : H (w + (s₀ : ℂ)) =
          (Pjet s₀ * truncPoly T (Qinv s₀) * prodLinear s₀).eval (w + (s₀ : ℂ) - (s₀ : ℂ)) +
            ∑ s ∈ (Finset.range S).erase s₀,
              (Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w + (s₀ : ℂ) - (s : ℂ)) := by
        unfold H
        rw [← Finset.add_sum_erase (Finset.range S) _ hs₀]
      have hs₀_term : (Pjet s₀ * truncPoly T (Qinv s₀) * prodLinear s₀).eval (w + (s₀ : ℂ) - (s₀ : ℂ)) =
          (Pjet s₀).eval w + w ^ T * (Pjet s₀ * R₀).eval w := by
        have harg : w + (s₀ : ℂ) - (s₀ : ℂ) = w := by ring
        rw [harg]
        have hR₀_eval : (prodLinear s₀).eval w * (truncPoly T (Qinv s₀)).eval w =
            1 + w ^ T * R₀.eval w := by
          have h1 := congrArg (Polynomial.eval w) hR₀
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
            Polynomial.eval_pow, Polynomial.eval_X] at h1
          linear_combination h1
        simp only [Polynomial.eval_mul]
        calc (Pjet s₀).eval w * (truncPoly T (Qinv s₀)).eval w * (prodLinear s₀).eval w
            = (Pjet s₀).eval w * ((prodLinear s₀).eval w * (truncPoly T (Qinv s₀)).eval w) := by ring
          _ = (Pjet s₀).eval w * (1 + w ^ T * R₀.eval w) := by rw [hR₀_eval]
          _ = (Pjet s₀).eval w + w ^ T * ((Pjet s₀).eval w * R₀.eval w) := by ring
      have hsum_other : ∑ s ∈ (Finset.range S).erase s₀,
            (Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w + (s₀ : ℂ) - (s : ℂ)) =
          w ^ T * ∑ s ∈ (Finset.range S).erase s₀,
            (if h : s ∈ (Finset.range S).erase s₀ then (P_other s h).eval w else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [hs, ↓reduceDIte, hP_other s hs]
      have hFw : F (w + (s₀ : ℂ)) = (Pjet s₀).eval w + w ^ T * G w := by
        have h1 := hG_eq w
        rw [hPjet_eval w, smul_eq_mul] at h1
        exact h1
      rw [hFw, hH_split, hs₀_term, hsum_other]
      dsimp only [E_rem]
      ring
    have hcomp_deriv : iteratedDeriv t (fun z => F z - H z) (s₀ : ℂ) =
        iteratedDeriv t (fun w => w ^ T * E_rem w) 0 := by
      have h1 : (fun w => F (w + (s₀ : ℂ)) - H (w + (s₀ : ℂ))) = fun w => w ^ T * E_rem w :=
        funext hFH_eq
      rw [← h1]
      simpa using (congrFun (iteratedDeriv_comp_add_const t (fun z => F z - H z) (s₀ : ℂ)) 0).symm
    rw [hcomp_deriv]
    have hpow_sm : ContDiffAt ℂ t (fun w : ℂ => w ^ T) 0 :=
      ((analyticAt_id.pow T).contDiffAt).of_le le_top
    have hE_sm : ContDiffAt ℂ t E_rem 0 := hE_an.contDiffAt.of_le le_top
    change iteratedDeriv t ((fun w : ℂ => w ^ T) * E_rem) 0 = 0
    rw [iteratedDeriv_mul (n := t) (x := (0 : ℂ)) hpow_sm hE_sm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjT : j < T := lt_of_le_of_lt hjt ht
    have hpoly_pow : (fun w : ℂ => w ^ T) = fun w : ℂ => (X ^ T : Polynomial ℂ).eval w := by
      funext w; simp
    rw [hpoly_pow, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
      Polynomial.coeff_X_pow]
    simp [hjT.ne]
  let B_H : ℝ := ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (R + r) ^ ((S + 2) * T)
  have hBH_nonneg : 0 ≤ B_H := by dsimp only [B_H]; positivity
  have hH_bound : ∀ w : ℂ, ‖w‖ ≤ R → ‖H w‖ ≤ B_H := by
    intro w hw
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
    unfold H
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ s ∈ Finset.range S,
        ‖(Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w - (s : ℂ))‖ ≤
          ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (R + r) ^ ((S + 2) * T) := by
      intro s hs
      have hs_lt : s < S := Finset.mem_range.mp hs
      have hs_le : (s : ℝ) ≤ r := le_trans (by exact_mod_cast hs_lt.le) hSr
      have hz_norm : ‖w - (s : ℂ)‖ ≤ R + r := by
        calc ‖w - (s : ℂ)‖ ≤ ‖w‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
          _ = ‖w‖ + (s : ℝ) := by simp
          _ ≤ R + r := add_le_add hw hs_le
      have hP_bd : ‖(Pjet s).eval (w - (s : ℂ))‖ ≤ (T : ℝ) * ε * (R + r) ^ T := by
        unfold Pjet
        rw [Polynomial.eval_finsetSum]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ t ∈ Finset.range T,
              ‖(C (((t.factorial : ℂ)⁻¹) * iteratedDeriv t F (s : ℂ)) * X ^ t).eval (w - (s : ℂ))‖
            ≤ ∑ _t ∈ Finset.range T, ε * (R + r) ^ T := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht_lt : t < T := Finset.mem_range.mp ht
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
              have hfac1 : (t.factorial : ℝ)⁻¹ ≤ 1 := by
                apply inv_le_one_of_one_le₀
                exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos t)
              have hd_le : ‖iteratedDeriv t F (s : ℂ)‖ ≤ ε := hderiv s hs_lt t ht_lt
              have hcoef : (t.factorial : ℝ)⁻¹ * ‖iteratedDeriv t F (s : ℂ)‖ ≤ ε := by
                calc (t.factorial : ℝ)⁻¹ * ‖iteratedDeriv t F (s : ℂ)‖
                    ≤ 1 * ε := mul_le_mul hfac1 hd_le (norm_nonneg _) zero_le_one
                  _ = ε := one_mul _
              have hz_pow : ‖w - (s : ℂ)‖ ^ t ≤ (R + r) ^ T :=
                (pow_le_pow_left₀ (norm_nonneg _) hz_norm t).trans (pow_le_pow_right₀ hRr1 ht_lt.le)
              exact mul_le_mul hcoef hz_pow (by positivity) hε
          _ = (T : ℝ) * ε * (R + r) ^ T := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hQ_bd : ‖(truncPoly T (Qinv s)).eval (w - (s : ℂ))‖ ≤
          (T : ℝ) * (2 : ℝ) ^ (S * T) * (R + r) ^ T := by
        have hcoeff_bd : ∀ k : ℕ, k < T → ‖(Qinv s).coeff k‖ ≤ (2 : ℝ) ^ (S * T) := by
          intro k hk
          have hdy := norm_coeff_prod_pow_dyadic ((Finset.range S).erase s)
            (fun u => geomInvPoly T ((s : ℂ) - (u : ℂ))) T
            (fun u hu j => by
              have hus : u ≠ s := (Finset.mem_erase.mp hu).1
              have hge1 : (1 : ℝ) ≤ ‖(s : ℂ) - (u : ℂ)‖ := by
                have hdiff_Z : (s : ℤ) - (u : ℤ) ≠ 0 := by omega
                have hcast : ((s : ℂ) - (u : ℂ)) = (((s : ℤ) - (u : ℤ) : ℤ) : ℂ) := by push_cast; ring
                rw [hcast, Complex.norm_intCast]
                exact_mod_cast Int.one_le_abs hdiff_Z
              exact norm_coeff_geomInvPoly_le T hge1 j) k
          have hcard : ((Finset.range S).erase s).card = S - 1 := by
            rw [Finset.card_erase_of_mem hs, Finset.card_range]
          rw [hcard] at hdy
          have hexp : (S - 1) * T + k ≤ S * T := by
            have hS_sub : S - 1 + 1 = S := Nat.sub_add_cancel hS1
            calc (S - 1) * T + k ≤ (S - 1) * T + T := Nat.add_le_add_left hk.le _
              _ = (S - 1 + 1) * T := by ring
              _ = S * T := by rw [hS_sub]
          exact hdy.trans (pow_le_pow_right₀ (by norm_num) hexp)
        unfold truncPoly
        rw [Polynomial.eval_finsetSum]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ Finset.range T,
              ‖(C ((Qinv s).coeff k) * X ^ k).eval (w - (s : ℂ))‖
            ≤ ∑ _k ∈ Finset.range T, (2 : ℝ) ^ (S * T) * (R + r) ^ T := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_lt : k < T := Finset.mem_range.mp hk
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                norm_mul, norm_pow]
              have hz_pow : ‖w - (s : ℂ)‖ ^ k ≤ (R + r) ^ T :=
                (pow_le_pow_left₀ (norm_nonneg _) hz_norm k).trans (pow_le_pow_right₀ hRr1 hk_lt.le)
              exact mul_le_mul (hcoeff_bd k hk_lt) hz_pow (by positivity) (by positivity)
          _ = (T : ℝ) * (2 : ℝ) ^ (S * T) * (R + r) ^ T := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hProd_bd : ‖(prodLinear s).eval (w - (s : ℂ))‖ ≤ (R + r) ^ (S * T) := by
        unfold prodLinear
        rw [Polynomial.eval_prod, norm_prod]
        have hfac : ∀ u ∈ (Finset.range S).erase s,
            ‖((C ((s : ℂ) - (u : ℂ)) + X) ^ T).eval (w - (s : ℂ))‖ ≤ (R + r) ^ T := by
          intro u hu
          have hu_lt : u < S := Finset.mem_range.mp (Finset.mem_of_mem_erase hu)
          have hu_le : (u : ℝ) ≤ r := le_trans (by exact_mod_cast hu_lt.le) hSr
          rw [Polynomial.eval_pow, norm_pow]
          have harg : (C ((s : ℂ) - (u : ℂ)) + X).eval (w - (s : ℂ)) = w - (u : ℂ) := by
            simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; ring
          rw [harg]
          have hwu : ‖w - (u : ℂ)‖ ≤ R + r := by
            calc ‖w - (u : ℂ)‖ ≤ ‖w‖ + ‖(u : ℂ)‖ := norm_sub_le _ _
              _ = ‖w‖ + (u : ℝ) := by simp
              _ ≤ R + r := add_le_add hw hu_le
          exact pow_le_pow_left₀ (norm_nonneg _) hwu T
        calc ∏ u ∈ (Finset.range S).erase s, ‖((C ((s : ℂ) - (u : ℂ)) + X) ^ T).eval (w - (s : ℂ))‖
            ≤ ∏ _u ∈ (Finset.range S).erase s, (R + r) ^ T :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
          _ = ((R + r) ^ T) ^ ((Finset.range S).erase s).card := by simp
          _ ≤ ((R + r) ^ T) ^ S := by
              refine pow_le_pow_right₀ (one_le_pow₀ hRr1) ?_
              exact Finset.card_erase_le.trans (by simp)
          _ = (R + r) ^ (S * T) := by rw [← pow_mul, mul_comm T S]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, norm_mul, norm_mul]
      calc ‖(Pjet s).eval (w - (s : ℂ))‖ * ‖(truncPoly T (Qinv s)).eval (w - (s : ℂ))‖ *
            ‖(prodLinear s).eval (w - (s : ℂ))‖
          ≤ ((T : ℝ) * ε * (R + r) ^ T) * ((T : ℝ) * (2 : ℝ) ^ (S * T) * (R + r) ^ T) *
              (R + r) ^ (S * T) := by gcongr
        _ = ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (R + r) ^ ((S + 2) * T) := by
            rw [show (S + 2) * T = T + T + S * T by ring, pow_add, pow_add]
            ring
    calc ∑ s ∈ Finset.range S,
          ‖(Pjet s * truncPoly T (Qinv s) * prodLinear s).eval (w - (s : ℂ))‖
        ≤ ∑ _s ∈ Finset.range S, ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (R + r) ^ ((S + 2) * T) :=
          Finset.sum_le_sum hterm
      _ = (S : ℝ) * (ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (R + r) ^ ((S + 2) * T)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B_H := by
          have hT2 : (T : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * T) := by
            have hT_pow : (T : ℝ) ≤ (2 : ℝ) ^ T := by
              exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2) (n := T)).le
            calc (T : ℝ) ^ 2 ≤ ((2 : ℝ) ^ T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_pow 2
              _ = (2 : ℝ) ^ (2 * T) := by rw [← pow_mul, mul_comm]
          have hpow_sum : (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (S * T) = (2 : ℝ) ^ ((S + 2) * T) := by
            rw [← pow_add]; congr 1; ring
          calc (S : ℝ) * (ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (S * T) * (R + r) ^ ((S + 2) * T))
              ≤ (S : ℝ) * (ε * (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (S * T) * (R + r) ^ ((S + 2) * T)) := by
                gcongr
            _ = ε * (S : ℝ) * ((2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (S * T)) * (R + r) ^ ((S + 2) * T) := by ring
            _ = B_H := by rw [hpow_sum]
  let Z : Finset ℂ := (Finset.range S).image (Nat.cast : ℕ → ℂ)
  have hZ_card : Z.card = S := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hZ_zero : ∀ c ∈ Z, ∀ t < T, iteratedDeriv t (fun z => F z - H z) c = 0 := by
    intro c hc t ht
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hc
    exact hvan s₀ hs₀ t ht
  have hZ_norm : ∀ c ∈ Z, ‖c‖ ≤ r := by
    intro c hc
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hc
    have hs_lt : s₀ < S := Finset.mem_range.mp hs₀
    simpa using (by exact_mod_cast hs_lt.le : (s₀ : ℝ) ≤ S).trans hSr
  have hFH_circle : ∀ w : ℂ, ‖w‖ = R → ‖F w - H w‖ ≤ M_R + B_H := by
    intro w hw
    exact (norm_sub_le _ _).trans (add_le_add (hcircle w hw) (hH_bound w hw.le))
  have hsch := schwarz_interpolation_bound_mult (hF.sub hH_diff) Z (fun _ => T) hZ_zero
    hr_pos.le hrR (add_nonneg hMR hBH_nonneg) hZ_norm hz₀ hFH_circle
  have hsum_mult : ∑ _c ∈ Z, T = S * T := by simp [hZ_card]
  rw [hsum_mult] at hsch
  have hz₀_R : ‖z₀‖ ≤ R := hz₀.trans hrR.le
  have hratio_le1 : ((2 * r) / (R - r)) ^ (S * T) ≤ 1 := by
    have hden : 0 < R - r := sub_pos.mpr hrR
    have hdiv_le : (2 * r) / (R - r) ≤ 1 := (div_le_one hden).mpr (by linarith)
    exact pow_le_one₀ (div_nonneg (by linarith) hden.le) hdiv_le
  calc ‖F z₀‖ = ‖(F z₀ - H z₀) + H z₀‖ := by ring_nf
    _ ≤ ‖F z₀ - H z₀‖ + ‖H z₀‖ := norm_add_le _ _
    _ ≤ (M_R + B_H) * ((2 * r) / (R - r)) ^ (S * T) + B_H := add_le_add hsch (hH_bound z₀ hz₀_R)
    _ = M_R * ((2 * r) / (R - r)) ^ (S * T) + B_H * ((2 * r) / (R - r)) ^ (S * T) + B_H := by ring
    _ ≤ M_R * ((2 * r) / (R - r)) ^ (S * T) + B_H * 1 + B_H := by gcongr
    _ = M_R * ((2 * r) / (R - r)) ^ (S * T) +
          2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (R + r) ^ ((S + 2) * T) := by
        dsimp only [B_H]; ring

/-- Iterated complex differential shift along a list of frequencies `bs` acting on `P(z) * exp(a * z)`. -/
def polyDiffListC (a : ℂ) : List ℂ → Polynomial ℂ → Polynomial ℂ
  | [], P => P
  | b :: bs, P => polyDiffListC a bs (polyDiffShift (a - b) P)

theorem diffList_polyDiffListC (a : ℂ) :
    ∀ (bs : List ℂ) (P : Polynomial ℂ),
      diffList bs (fun z => P.eval z * Complex.exp (a * z)) =
        fun z => (polyDiffListC a bs P).eval z * Complex.exp (a * z) := by
  intro bs
  induction bs with
  | nil => intro P; rfl
  | cons b bs ih =>
    intro P
    simp only [diffList, polyDiffListC, diffShift_poly_mul_exp_general]
    exact ih (polyDiffShift (a - b) P)

theorem natDegree_and_leadingCoeff_polyDiffListC (a : ℂ) :
    ∀ (bs : List ℂ), (∀ b ∈ bs, 1 ≤ ‖a - b‖) → ∀ {P : Polynomial ℂ}, P ≠ 0 →
      polyDiffListC a bs P ≠ 0 ∧
      (polyDiffListC a bs P).natDegree = P.natDegree ∧
      ‖P.leadingCoeff‖ ≤ ‖(polyDiffListC a bs P).leadingCoeff‖ := by
  intro bs
  induction bs with
  | nil => intro _ P hP; exact ⟨hP, rfl, le_rfl⟩
  | cons b bs ih =>
    intro hge P hP
    have h1 : 1 ≤ ‖a - b‖ := hge b (List.mem_cons_self ..)
    have hne : a - b ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      linarith
    have hstep := polyDiffShift_ne_zero hne hP
    have hdeg_le : (polyDiffShift (a - b) P).natDegree ≤ P.natDegree := by
      unfold polyDiffShift
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)
      · exact Polynomial.natDegree_C_mul_le (a - b) P
    have hcoeff : (polyDiffShift (a - b) P).coeff P.natDegree = (a - b) * P.leadingCoeff := by
      unfold polyDiffShift
      rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
      have htop : P.coeff (P.natDegree + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree)
      rw [htop, zero_mul, zero_add]
      rfl
    have hc_ne : (polyDiffShift (a - b) P).coeff P.natDegree ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero hne (Polynomial.leadingCoeff_ne_zero.mpr hP)
    have hdeg_ge : P.natDegree ≤ (polyDiffShift (a - b) P).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hc_ne
    have hdeg_eq : (polyDiffShift (a - b) P).natDegree = P.natDegree :=
      le_antisymm hdeg_le hdeg_ge
    have hlead_eq : (polyDiffShift (a - b) P).leadingCoeff = (a - b) * P.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff]
    have hlead_le : ‖P.leadingCoeff‖ ≤ ‖(polyDiffShift (a - b) P).leadingCoeff‖ := by
      rw [hlead_eq, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) h1
    have ihstep := ih (fun x hx => hge x (List.mem_cons_of_mem b hx)) hstep
    exact ⟨ihstep.1, ihstep.2.1.trans hdeg_eq, hlead_le.trans ihstep.2.2⟩

/-- **Polynomial-Coefficient Annihilator Non-Vanishing Lower Bound (`auxExpFunE`):**
If `∃ p, c p ≠ 0`, there exist `(k₀, l₀)` with `P := coeffPolyZ c k₀ l₀ ≠ 0` (`P.natDegree < d`) and
`zStar ∈ closedBall 0 r₀` (`1 ≤ r₀`) maximizing `‖auxExpFunE c‖` on `closedBall 0 r₀`, such that
`‖P(e)‖ ≤ (2 * L)^(K * L) * (K * L)! * ‖auxExpFunE c zStar‖`. -/
theorem diffList_annihilator_lower_bound_E {K L d : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hd : 1 ≤ d)
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) (c : Fin K × Fin L × Fin d → ℤ) (hc_ne : ∃ p, c p ≠ 0) :
    ∃ (k₀ : Fin K) (l₀ : Fin L) (zStar : ℂ),
      zStar ∈ Metric.closedBall (0 : ℂ) r₀ ∧
      coeffPolyZ c k₀ l₀ ≠ 0 ∧
      (coeffPolyZ c k₀ l₀).natDegree < d ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖auxExpFunE c z‖ ≤ ‖auxExpFunE c zStar‖) ∧
      ‖Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k₀ l₀)‖ ≤
        (4 * (L : ℝ)) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxExpFunE c zStar‖ := by
  obtain ⟨⟨k₀', l₀, j₀'⟩, hck⟩ := hc_ne
  have hk'_ne : coeffPolyZ c k₀' l₀ ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun p : Polynomial ℤ => p.coeff j₀'.1) h0
    rw [coeff_coeffPolyZ, Polynomial.coeff_zero] at hc0
    exact hck hc0
  by_cases hP₀ : auxCoeffPolyE c l₀ = 0
  · have hev0 : Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k₀' l₀) = 0 := by
      have hc0 := congrArg (fun p : Polynomial ℂ => p.coeff k₀'.1) hP₀
      rw [coeff_auxCoeffPolyE, Polynomial.coeff_zero] at hc0
      exact hc0
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r₀) := isCompact_closedBall (0 : ℂ) r₀
    have hnonempty : (Metric.closedBall (0 : ℂ) r₀).Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith)⟩
    obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
      hcomp.exists_isMaxOn hnonempty (differentiable_auxExpFunE c).continuous.norm.continuousOn
    refine ⟨k₀', l₀, zStar, hzStar_mem, hk'_ne, natDegree_coeffPolyZ_lt hd c k₀' l₀,
      fun z hz => hzStar_max hz, ?_⟩
    rw [hev0, norm_zero]
    positivity
  · let P₀ : Polynomial ℂ := auxCoeffPolyE c l₀
    let k₀_nat : ℕ := P₀.natDegree
    have hk₀_lt : k₀_nat < K := by
      have hle := natDegree_auxCoeffPolyE_le hK c l₀
      dsimp only [k₀_nat, P₀]
      omega
    let k₀ : Fin K := ⟨k₀_nat, hk₀_lt⟩
    have hleadP₀ : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀
    have hk₀_eval_ne : Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k₀ l₀) ≠ 0 := by
      rwa [← coeff_auxCoeffPolyE c k₀ l₀]
    have hk₀_ne : coeffPolyZ c k₀ l₀ ≠ 0 := fun h0 => hk₀_eval_ne (by simp [h0])
    let rest : List (Fin L) := (Finset.univ.erase l₀).toList
    have hrest_len : rest.length = L - 1 := by
      dsimp only [rest]
      rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_fin]
    let otherC : List ℂ := rest.flatMap (fun u => List.replicate K (u.1 : ℂ))
    let ls : List ℂ := otherC ++ List.replicate k₀_nat (l₀.1 : ℂ)
    have hls_len : ls.length ≤ K * L := by
      have hother_len : otherC.length = (L - 1) * K := by
        dsimp only [otherC]
        rw [List.length_flatMap]
        calc (rest.map (fun u => (List.replicate K (u.1 : ℂ)).length)).sum
            = (rest.map (fun _ => K)).sum := by simp [List.length_replicate]
          _ = rest.length * K := by simp
          _ = (L - 1) * K := by rw [hrest_len]
      dsimp only [ls]
      rw [List.length_append, List.length_replicate, hother_len]
      calc (L - 1) * K + k₀_nat ≤ (L - 1) * K + K := Nat.add_le_add_left hk₀_lt.le _
        _ = (L - 1 + 1) * K := by rw [add_mul, one_mul]
        _ = L * K := by rw [Nat.sub_add_cancel hL]
        _ = K * L := Nat.mul_comm L K
    have hls_norm : ∀ α ∈ ls, ‖α‖ ≤ (L : ℝ) := by
      intro α hα
      dsimp only [ls] at hα
      rcases List.mem_append.mp hα with h1 | h2
      · rw [List.mem_flatMap] at h1
        rcases h1 with ⟨u, _, hu⟩
        rw [(List.mem_replicate.mp hu).2, Complex.norm_natCast]
        exact_mod_cast u.2.le
      · rw [(List.mem_replicate.mp h2).2, Complex.norm_natCast]
        exact_mod_cast l₀.2.le
    have hterm_diff : ∀ l : Fin L,
        Differentiable ℂ (fun z => (auxCoeffPolyE c l).eval z * Complex.exp ((l.1 : ℂ) * z)) :=
      fun l => (auxCoeffPolyE c l).differentiable.mul ((differentiable_id.const_mul (l.1 : ℂ)).cexp)
    have hother_zero : ∀ l ∈ Finset.univ.erase l₀,
        diffList ls (fun z => (auxCoeffPolyE c l).eval z * Complex.exp ((l.1 : ℂ) * z)) = 0 := by
      intro l hl
      have hl_rest : l ∈ rest := Finset.mem_toList.mpr hl
      obtain ⟨r₁, r₂, hr⟩ := List.mem_iff_append.mp hl_rest
      let pre : List ℂ := r₁.flatMap (fun u => List.replicate K (u.1 : ℂ))
      let post : List ℂ := (r₂.flatMap (fun u => List.replicate K (u.1 : ℂ))) ++
        List.replicate k₀_nat (l₀.1 : ℂ)
      have hls_split : ls = pre ++ List.replicate K (l.1 : ℂ) ++ post := by
        dsimp only [ls, otherC, pre, post]
        rw [hr, List.flatMap_append, List.flatMap_cons]
        simp only [List.append_assoc]
      have hdeg_l : (auxCoeffPolyE c l).natDegree ≤ K - 1 := natDegree_auxCoeffPolyE_le hK c l
      have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
      have hrep0 : diffList (List.replicate K (l.1 : ℂ))
          (fun z => (auxCoeffPolyE c l).eval z * Complex.exp ((l.1 : ℂ) * z)) = 0 := by
        have h0 := diffList_replicate_poly_mul_exp_eq_zero hdeg_l (l.1 : ℂ)
        rwa [← hK_eq] at h0
      rw [hls_split, diffList_append, diffList_append, diffList_append,
        diffList_comm_list pre (List.replicate K (l.1 : ℂ)) (hterm_diff l),
        hrep0, diffList_zero, diffList_zero, diffList_zero]
    have hotherC_ge1 : ∀ b ∈ otherC, 1 ≤ ‖(l₀.1 : ℂ) - b‖ := by
      intro b hb
      dsimp only [otherC] at hb
      rw [List.mem_flatMap] at hb
      rcases hb with ⟨u, hu_rest, hu_rep⟩
      have hu_erase : u ∈ Finset.univ.erase l₀ := Finset.mem_toList.mp hu_rest
      have hu_ne : u ≠ l₀ := (Finset.mem_erase.mp hu_erase).1
      rw [(List.mem_replicate.mp hu_rep).2]
      have hdiff_Z : (l₀.1 : ℤ) - (u.1 : ℤ) ≠ 0 := by
        intro h0
        apply hu_ne
        exact Fin.ext (by omega)
      have hcast : (l₀.1 : ℂ) - (u.1 : ℂ) = (((l₀.1 : ℤ) - (u.1 : ℤ) : ℤ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hdiff_Z
    let P₁ : Polynomial ℂ := polyDiffListC (l₀.1 : ℂ) otherC P₀
    have hP₁ := natDegree_and_leadingCoeff_polyDiffListC (l₀.1 : ℂ) otherC hotherC_ge1 hP₀
    have hP₁_deg : P₁.natDegree = k₀_nat := hP₁.2.1
    have hP₁_lead : ‖P₀.leadingCoeff‖ ≤ ‖P₁.leadingCoeff‖ := hP₁.2.2
    have hl₀_eq : diffList ls (fun z => (auxCoeffPolyE c l₀).eval z * Complex.exp ((l₀.1 : ℂ) * z)) =
        fun z => (Polynomial.derivative^[k₀_nat] P₁).eval z * Complex.exp ((l₀.1 : ℂ) * z) := by
      dsimp only [ls, P₀, P₁]
      rw [diffList_append, diffList_polyDiffListC, diffList_replicate_poly_mul_exp]
    have hls_at_zero : diffList ls (auxExpFunE c) 0 =
        ((k₀_nat.factorial : ℂ) * P₁.leadingCoeff) := by
      have hsum_fn : auxExpFunE c = fun z => ∑ l : Fin L,
          (auxCoeffPolyE c l).eval z * Complex.exp ((l.1 : ℂ) * z) := rfl
      rw [hsum_fn, diffList_finset_sum Finset.univ ls _ (fun l _ => hterm_diff l)]
      dsimp only
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
      have hsum0 : ∑ x ∈ Finset.univ.erase l₀,
          diffList ls (fun z => (auxCoeffPolyE c x).eval z * Complex.exp ((x.1 : ℂ) * z)) 0 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hother_zero x hx]; rfl
      rw [hsum0, add_zero, hl₀_eq]
      simp only [Complex.exp_zero, mul_zero, mul_one]
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative P₁ 0,
        zero_add, Nat.descFactorial_self, nsmul_eq_mul, Polynomial.leadingCoeff, hP₁_deg]
    have hF_ne_zero : ∃ z : ℂ, auxExpFunE c z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hfun0 : auxExpFunE c = 0 := funext hcon
      have h0 : diffList ls (auxExpFunE c) 0 = 0 := by rw [hfun0, diffList_zero]; rfl
      rw [hls_at_zero] at h0
      have hfac_ne : (k₀_nat.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₀_nat)
      have hP₁_lead_ne : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁.1
      exact mul_ne_zero hfac_ne hP₁_lead_ne h0
    have hcoeff_le_diff : ‖Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k₀ l₀)‖ ≤
        ‖diffList ls (auxExpFunE c) 0‖ := by
      rw [← coeff_auxCoeffPolyE c k₀ l₀]
      have hlead_eq : P₀.leadingCoeff = P₀.coeff k₀.1 := by rfl
      have hfac1 : (1 : ℝ) ≤ (k₀_nat.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k₀_nat)
      rw [hls_at_zero, norm_mul, Complex.norm_natCast]
      calc ‖P₀.coeff k₀.1‖ = ‖P₀.leadingCoeff‖ := by rw [← hlead_eq]
        _ ≤ ‖P₁.leadingCoeff‖ := hP₁_lead
        _ ≤ (k₀_nat.factorial : ℝ) * ‖P₁.leadingCoeff‖ := le_mul_of_one_le_left (norm_nonneg _) hfac1
    have hode := diffOp_auxExpFunE_eq_zero hK c
    have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀
    obtain ⟨zStar, hzStar_mem, hzStar_max, _⟩ :=
      exists_pos_max_on_closedBall_of_diffOp_eq_zero (differentiable_auxExpFunE c) hode
        hF_ne_zero hr₀_pos
    let lam : ℕ → ℂ := fun i => ls.getD i 0
    let M : ℕ := ls.length
    have hlam_norm : ∀ i < M, ‖lam i‖ ≤ (L : ℝ) := by
      intro i hi
      have hmem : ls.getD i 0 ∈ ls := by
        simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      exact hls_norm _ hmem
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r₀, ‖auxExpFunE c z‖ ≤ ‖auxExpFunE c zStar‖ :=
      fun z hz => hzStar_max z (Metric.sphere_subset_closedBall hz)
    have hcauchy : ∀ s : ℕ, ‖iteratedDeriv s (auxExpFunE c) 0‖ ≤
        (s.factorial : ℝ) * ‖auxExpFunE c zStar‖ := by
      intro s
      have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s hr₀_pos
        (differentiable_auxExpFunE c).differentiableOn.diffContOnCl hsphere
      exact hc.trans (div_le_self (by positivity) (one_le_pow₀ hr₀))
    have hdiff_upper : ‖diffList ls (auxExpFunE c) 0‖ ≤
        (4 * (L : ℝ)) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxExpFunE c zStar‖ := by
      rw [diffList_eq_diffOp, diffOp_eq_sum_iteratedDeriv lam (differentiable_auxExpFunE c)]
      refine (norm_sum_le _ _).trans ?_
      have hM_le_2M : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (K * L) := by
        have h1 : M + 1 ≤ 2 ^ M := Nat.lt_pow_self (by norm_num : 1 < 2) (n := M)
        exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) hls_len)
      have hterm_bd : ∀ s ∈ Finset.range (M + 1),
          ‖diffOpCoeff lam M s * iteratedDeriv s (auxExpFunE c) 0‖ ≤
            (2 : ℝ) ^ M * (L : ℝ) ^ M * ((K * L).factorial : ℝ) * ‖auxExpFunE c zStar‖ := by
        intro s hs
        have hs_le : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have h1 : ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * (L : ℝ) ^ (M - s) :=
          norm_diffOpCoeff_le lam (Nat.cast_nonneg L) M hlam_norm s
        have hch : (M.choose s : ℝ) ≤ (2 : ℝ) ^ M := by
          exact_mod_cast (by
            rw [← Nat.sum_range_choose M]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le)) : M.choose s ≤ 2 ^ M)
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have hLpow : (L : ℝ) ^ (M - s) ≤ (L : ℝ) ^ M :=
          pow_le_pow_right₀ hL1 (Nat.sub_le M s)
        have hfac : (s.factorial : ℝ) ≤ ((K * L).factorial : ℝ) :=
          by exact_mod_cast Nat.factorial_le (hs_le.trans hls_len)
        rw [norm_mul]
        calc ‖diffOpCoeff lam M s‖ * ‖iteratedDeriv s (auxExpFunE c) 0‖
            ≤ ((2 : ℝ) ^ M * (L : ℝ) ^ M) * ((s.factorial : ℝ) * ‖auxExpFunE c zStar‖) :=
              mul_le_mul (h1.trans (mul_le_mul hch hLpow (by positivity) (by positivity)))
                (hcauchy s) (norm_nonneg _) (by positivity)
          _ ≤ ((2 : ℝ) ^ M * (L : ℝ) ^ M) * (((K * L).factorial : ℝ) * ‖auxExpFunE c zStar‖) :=
              by gcongr
          _ = (2 : ℝ) ^ M * (L : ℝ) ^ M * ((K * L).factorial : ℝ) * ‖auxExpFunE c zStar‖ := by ring
      calc ∑ s ∈ Finset.range (M + 1), ‖diffOpCoeff lam M s * iteratedDeriv s (auxExpFunE c) 0‖
          ≤ ∑ _s ∈ Finset.range (M + 1),
              (2 : ℝ) ^ M * (L : ℝ) ^ M * ((K * L).factorial : ℝ) * ‖auxExpFunE c zStar‖ :=
            Finset.sum_le_sum hterm_bd
        _ = ((M : ℝ) + 1) * (2 : ℝ) ^ M * (L : ℝ) ^ M * ((K * L).factorial : ℝ) *
              ‖auxExpFunE c zStar‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 : ℝ) ^ (K * L) * (2 : ℝ) ^ M * (L : ℝ) ^ M * ((K * L).factorial : ℝ) *
              ‖auxExpFunE c zStar‖ := by gcongr
        _ ≤ (2 : ℝ) ^ (K * L) * (2 : ℝ) ^ (K * L) * (L : ℝ) ^ (K * L) *
              ((K * L).factorial : ℝ) * ‖auxExpFunE c zStar‖ := by
            gcongr
            · norm_num
            · exact_mod_cast hL
        _ = (4 * (L : ℝ)) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxExpFunE c zStar‖ := by
            have h4L_pow : (2 : ℝ) ^ (K * L) * (2 : ℝ) ^ (K * L) * (L : ℝ) ^ (K * L) =
                (4 * (L : ℝ)) ^ (K * L) := by
              rw [← mul_pow, ← mul_pow]
              congr 1; ring
            rw [h4L_pow]
    exact ⟨k₀, l₀, zStar, hzStar_mem, hk₀_ne, natDegree_coeffPolyZ_lt hd c k₀ l₀,
      fun z hz => hzStar_max z hz, hcoeff_le_diff.trans hdiff_upper⟩

end RadiusSchwarzAndAnnihilator

/-! ## Section 4: Sharp Zero-Threshold Cijsouw–Tijdeman Transcendence Measure for `e` (`A = 2, B = 1`) -/

section SharpCijsouwEMeasure

private theorem polyLen_Q_le_two_pow {Q : Polynomial ℤ} (hQ_ne : Q ≠ 0) :
    let d : ℕ := Q.natDegree
    let H : ℕ := polyNorm Q
    let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 1024
    (polyLen Q : ℝ) ≤ (2 : ℝ) ^ (2 * h_eff) := by
  intro d H h_eff
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast one_le_polyNorm_of_ne_zero hQ_ne
  have hlen_le : (polyLen Q : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (H : ℝ) := by
    exact_mod_cast polyLen_le_natDegree_add_one_mul_polyNorm Q
  have hd1_exp : ((d + 1 : ℕ) : ℝ) ≤ Real.exp (d : ℝ) := by
    push_cast
    linarith [Real.add_one_le_exp (d : ℝ)]
  have hH_exp : (H : ℝ) ≤ Real.exp (Real.log ((H : ℝ) + 2)) := by
    rw [Real.exp_log (by positivity)]
    linarith
  have hprod : ((d + 1 : ℕ) : ℝ) * (H : ℝ) ≤ Real.exp (Real.log ((H : ℝ) + 2) + (d : ℝ)) := by
    rw [Real.exp_add, mul_comm (Real.exp (Real.log ((H : ℝ) + 2)))]
    exact mul_le_mul hd1_exp hH_exp (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hlog_heff : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (h_eff : ℝ) := by
    have hceil := Nat.le_ceil (Real.log ((H : ℝ) + 2) + (d : ℝ))
    have hle : Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) ≤ h_eff := Nat.le_add_right _ 1024
    exact hceil.trans (Nat.cast_le.mpr hle)
  exact hlen_le.trans (hprod.trans (exp_real_le_two_pow hlog_heff))

private theorem polyMahlerInt_le_two_pow {Q : Polynomial ℤ} (hQ_ne : Q ≠ 0) :
    let d : ℕ := Q.natDegree
    let H : ℕ := polyNorm Q
    let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 1024
    polyMahlerInt Q ≤ (2 : ℝ) ^ (2 * h_eff) :=
  (polyMahlerInt_le_polyLen Q).trans (polyLen_Q_le_two_pow hQ_ne)

private theorem polyL2_map_le_two_pow {Q : Polynomial ℤ} (hQ_ne : Q ≠ 0) :
    let d : ℕ := Q.natDegree
    let H : ℕ := polyNorm Q
    let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 1024
    polyL2 (Q.map (Int.castRingHom ℂ)) d ≤ (2 : ℝ) ^ (2 * h_eff) :=
  (polyL2_map_le_polyLen Q Q.natDegree).trans (polyLen_Q_le_two_pow hQ_ne)

private theorem norm_auxExpFunE_le_of_norm_le {K L d B_c : ℕ}
    (_hK : 1 ≤ K) (_hL : 1 ≤ L) (_hd : 1 ≤ d)
    (c : Fin K × Fin L × Fin d → ℤ) (hc : ∀ p, (c p).natAbs ≤ B_c)
    {R : ℝ} (hR : 1 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖auxExpFunE c w‖ ≤
      ((K * L * d : ℕ) : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d * R ^ K * Real.exp ((L : ℝ) * R) := by
  rw [auxExpFunE_eq_double_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l : Fin L,
      ‖∑ k : Fin K, Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l) *
          (w ^ k.1 * Complex.exp ((l.1 : ℂ) * w))‖ ≤
        ((K * d : ℕ) : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d * R ^ K * Real.exp ((L : ℝ) * R) := by
    intro l
    refine (norm_sum_le _ _).trans ?_
    have hk_term : ∀ k : Fin K,
        ‖Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l) *
            (w ^ k.1 * Complex.exp ((l.1 : ℂ) * w))‖ ≤
          (d : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d * R ^ K * Real.exp ((L : ℝ) * R) := by
      intro k
      rw [norm_mul, norm_mul, norm_pow]
      have h1 := norm_aeval_exp1_coeffPolyZ_le c hc k l
      have h2 : ‖w‖ ^ k.1 ≤ R ^ K :=
        (pow_le_pow_left₀ (norm_nonneg w) hw k.1).trans (pow_le_pow_right₀ hR k.2.le)
      have h3 : ‖Complex.exp ((l.1 : ℂ) * w)‖ ≤ Real.exp ((L : ℝ) * R) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc ((l.1 : ℂ) * w).re ≤ |((l.1 : ℂ) * w).re| := le_abs_self _
          _ ≤ ‖(l.1 : ℂ) * w‖ := Complex.abs_re_le_norm _
          _ = (l.1 : ℝ) * ‖w‖ := by rw [norm_mul, Complex.norm_natCast]
          _ ≤ (L : ℝ) * R := mul_le_mul (by exact_mod_cast l.2.le) hw (norm_nonneg w)
              (Nat.cast_nonneg L)
      calc ‖Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l)‖ *
            (‖w‖ ^ k.1 * ‖Complex.exp ((l.1 : ℂ) * w)‖)
          ≤ ((d : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d) * (R ^ K * Real.exp ((L : ℝ) * R)) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (d : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d * R ^ K * Real.exp ((L : ℝ) * R) := by ring
    calc ∑ k : Fin K, ‖Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l) *
            (w ^ k.1 * Complex.exp ((l.1 : ℂ) * w))‖
        ≤ ∑ _k : Fin K, (d : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d * R ^ K * Real.exp ((L : ℝ) * R) :=
          Finset.sum_le_sum fun k _ => hk_term k
      _ = ((K * d : ℕ) : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d * R ^ K * Real.exp ((L : ℝ) * R) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc ∑ l : Fin L, ‖∑ k : Fin K, Polynomial.aeval (Complex.exp 1) (coeffPolyZ c k l) *
          (w ^ k.1 * Complex.exp ((l.1 : ℂ) * w))‖
      ≤ ∑ _l : Fin L, ((K * d : ℕ) : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d * R ^ K * Real.exp ((L : ℝ) * R) :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = ((K * L * d : ℕ) : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d * R ^ K * Real.exp ((L : ℝ) * R) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem nat_pow_le_two_pow_of_lt_two_pow {a b k : ℕ} (ha : a ≤ 2 ^ b) :
    a * k ≤ 2 ^ b * k := Nat.mul_le_mul_right k ha

private theorem cijsouw_nat_bounds {d h_eff m S L T K S₁ r_rad R₂ q_deg D_U : ℕ}
    (hd1 : 1 ≤ d) (hh1024 : 1024 ≤ h_eff) (hd_le : d ≤ h_eff)
    (hm_def : m = Nat.log 2 h_eff)
    (hS_def : S = 512 * d)
    (hL_def : L = 512 * d)
    (hT_def : T = 4194304 * d * h_eff)
    (hK_def : K = 3 * T)
    (hS₁_def : S₁ = 16 * S)
    (hr_def : r_rad = S₁ + 1)
    (hR₂_def : R₂ = 262144 * d * h_eff)
    (hq_def : q_deg = 262144 * d + 1)
    (hDU_def : D_U = L * S₁ + d) :
    10 ≤ m ∧ 2 ^ m ≤ h_eff ∧ h_eff < 2 ^ (m + 1) ∧ d < 2 ^ (m + 1) ∧
    K * L = 3 * S * T ∧ L * S + d = q_deg * d ∧ 16 * L * R₂ = S * T ∧
    (2 * 2 ^ m + 1) * r_rad ≤ R₂ ∧ 3 * r_rad ≤ R₂ ∧
    S ≤ 2 ^ (m + 10) ∧ L ≤ 2 ^ (m + 10) ∧ 4 * L ≤ 2 ^ (3 * m) ∧
    S₁ ≤ 2 ^ (3 * m) ∧ 6 * S₁ ≤ 2 ^ (3 * m) ∧ R₂ + r_rad ≤ 2 ^ (5 * m) ∧
    T ≤ 2 ^ (5 * m) ∧ K ≤ 2 ^ (2 * m + 26) ∧ 4 * K * L ≤ 2 ^ (7 * m) ∧
    K * L ≤ 2 ^ (7 * m) ∧ K * L * d ≤ 2 ^ (8 * m) ∧
    D_U ≤ 2 * T ∧ D_U + 1 ≤ 2 ^ (m * T) ∧ 3 * D_U ≤ m * T ∧
    2 * h_eff * D_U ≤ d * m * T ∧ 2 * L * R₂ ≤ 7 * d * m * T ∧
    4 * h_eff * q_deg ≤ T ∧
    9 * S * T + 12 * S₁ * L + 1 ≤ S₁ * T ∧
    S + 2 ≤ 2 * S ∧ S₁ + 2 ≤ 17 * S ∧ 4 * S₁ ≤ 2 ^ (m * S * T) ∧
    111 * d * m * T + 2 ≤ 512 * d * m * T ∧
    13 * m * S * T + 2 ≤ 200 * m * S * T ∧
    86 * m * S * T + 1 ≤ 200 * m * S * T := by
  have hh_ne : h_eff ≠ 0 := by omega
  have hm10 : 10 ≤ m := by
    rw [hm_def]
    exact Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hh1024)
  have h2m_le : 2 ^ m ≤ h_eff := by rw [hm_def]; exact Nat.pow_log_le_self 2 hh_ne
  have hh_lt : h_eff < 2 ^ (m + 1) := by rw [hm_def]; exact Nat.lt_pow_succ_log_self (by norm_num) h_eff
  have hd_lt : d < 2 ^ (m + 1) := lt_of_le_of_lt hd_le hh_lt
  have hd_le2 : d ≤ 2 ^ (m + 1) := hd_lt.le
  have hKL_eq : K * L = 3 * S * T := by rw [hK_def, hS_def, hL_def]; ring
  have hdeg_eq : L * S + d = q_deg * d := by rw [hL_def, hS_def, hq_def]; ring
  have h16LR : 16 * L * R₂ = S * T := by rw [hL_def, hR₂_def, hS_def, hT_def]; ring
  have hr_le_8193 : r_rad ≤ 8193 * d := by rw [hr_def, hS₁_def, hS_def]; omega
  have h2r_le_R₂ : (2 * 2 ^ m + 1) * r_rad ≤ R₂ := by
    have hm_pow_le_2 : 2 * 2 ^ m + 1 ≤ 3 * h_eff := by omega
    have h1 : (2 * 2 ^ m + 1) * r_rad ≤ 24579 * (d * h_eff) := by
      calc (2 * 2 ^ m + 1) * r_rad ≤ (3 * h_eff) * (8193 * d) :=
            Nat.mul_le_mul hm_pow_le_2 hr_le_8193
        _ = 24579 * (d * h_eff) := by ring
    have h2 : 24579 * (d * h_eff) ≤ R₂ := by
      rw [hR₂_def, mul_assoc]
      exact Nat.mul_le_mul_right _ (by norm_num)
    exact h1.trans h2
  have h3r_le_R₂ : 3 * r_rad ≤ R₂ := by
    have h1 : 3 * r_rad ≤ 24579 * d := by omega
    have h2 : 24579 * d ≤ 262144 * d * 1 := by omega
    have h3 : 262144 * d * 1 ≤ R₂ := by rw [hR₂_def]; exact Nat.mul_le_mul_left _ (by omega)
    exact h1.trans (h2.trans h3)
  have hS_pow : S ≤ 2 ^ (m + 10) := by
    calc S = 2 ^ 9 * d := by rw [hS_def]; norm_num
      _ ≤ 2 ^ 9 * 2 ^ (m + 1) := Nat.mul_le_mul_left _ hd_le2
      _ = 2 ^ (m + 10) := by rw [← pow_add]; congr 1; omega
  have hL_pow : L ≤ 2 ^ (m + 10) := by rw [hL_def, ← hS_def]; exact hS_pow
  have h4L_pow : 4 * L ≤ 2 ^ (3 * m) := by
    calc 4 * L ≤ 4 * 2 ^ (m + 10) := Nat.mul_le_mul_left 4 hL_pow
      _ = 2 ^ (m + 12) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS₁_pow : S₁ ≤ 2 ^ (3 * m) := by
    calc S₁ = 2 ^ 4 * S := by rw [hS₁_def]; norm_num
      _ ≤ 2 ^ 4 * 2 ^ (m + 10) := Nat.mul_le_mul_left _ hS_pow
      _ = 2 ^ (m + 14) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6S₁_pow : 6 * S₁ ≤ 2 ^ (3 * m) := by
    have hS₁_14 : S₁ ≤ 2 ^ (m + 14) := by
      calc S₁ = 2 ^ 4 * S := by rw [hS₁_def]; norm_num
        _ ≤ 2 ^ 4 * 2 ^ (m + 10) := Nat.mul_le_mul_left _ hS_pow
        _ = 2 ^ (m + 14) := by rw [← pow_add]; congr 1; omega
    calc 6 * S₁ ≤ 2 ^ 3 * S₁ := Nat.mul_le_mul_right S₁ (by norm_num)
      _ ≤ 2 ^ 3 * 2 ^ (m + 14) := Nat.mul_le_mul_left _ hS₁_14
      _ = 2 ^ (m + 17) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT_pow2 : T ≤ 2 ^ (2 * m + 24) := by
    calc T = 2 ^ 22 * d * h_eff := by rw [hT_def]; norm_num
      _ ≤ 2 ^ 22 * 2 ^ (m + 1) * 2 ^ (m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hd_le2) hh_lt.le
      _ = 2 ^ (2 * m + 24) := by
          rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
  have hT_pow5 : T ≤ 2 ^ (5 * m) :=
    hT_pow2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR₂_pow : R₂ ≤ 2 ^ (2 * m + 20) := by
    calc R₂ = 2 ^ 18 * d * h_eff := by rw [hR₂_def]; norm_num
      _ ≤ 2 ^ 18 * 2 ^ (m + 1) * 2 ^ (m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hd_le2) hh_lt.le
      _ = 2 ^ (2 * m + 20) := by
          rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
  have hr_le_R₂ : r_rad ≤ R₂ := by omega
  have hR₂r_pow : R₂ + r_rad ≤ 2 ^ (5 * m) := by
    calc R₂ + r_rad ≤ R₂ + R₂ := Nat.add_le_add_left hr_le_R₂ R₂
      _ = 2 * R₂ := by ring
      _ ≤ 2 * 2 ^ (2 * m + 20) := Nat.mul_le_mul_left 2 hR₂_pow
      _ = 2 ^ (2 * m + 21) := by rw [← pow_succ']
      _ ≤ 2 ^ (5 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK_pow : K ≤ 2 ^ (2 * m + 26) := by
    calc K = 3 * T := hK_def
      _ ≤ 2 ^ 2 * 2 ^ (2 * m + 24) := Nat.mul_le_mul (by norm_num) hT_pow2
      _ = 2 ^ (2 * m + 26) := by rw [← pow_add]; congr 1; omega
  have h4KL_pow : 4 * K * L ≤ 2 ^ (7 * m) := by
    calc 4 * K * L ≤ 2 ^ 2 * 2 ^ (2 * m + 26) * 2 ^ (m + 10) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hK_pow) hL_pow
      _ = 2 ^ (3 * m + 38) := by
          rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (7 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hKL_pow : K * L ≤ 2 ^ (7 * m) := by
    have : K * L ≤ 4 * K * L := by
      calc K * L = 1 * (K * L) := by ring
        _ ≤ 4 * (K * L) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 4 * K * L := by ring
    exact this.trans h4KL_pow
  have hKLd_pow : K * L * d ≤ 2 ^ (8 * m) := by
    have hKL_tight : K * L ≤ 2 ^ (3 * m + 36) := by
      calc K * L ≤ 2 ^ (2 * m + 26) * 2 ^ (m + 10) := Nat.mul_le_mul hK_pow hL_pow
        _ = 2 ^ (3 * m + 36) := by rw [← pow_add]; congr 1; omega
    calc K * L * d ≤ 2 ^ (3 * m + 36) * 2 ^ (m + 1) := Nat.mul_le_mul hKL_tight hd_le2
      _ = 2 ^ (4 * m + 37) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (8 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdh_pos : 1 ≤ d * h_eff := Nat.mul_pos hd1 (by omega)
  have hT_big : 4194304 ≤ T := by
    rw [hT_def, mul_assoc]
    exact Nat.le_mul_of_pos_right 4194304 hdh_pos
  have hd_le_T : d ≤ T := by
    have h1 : d ≤ 4194304 * d := by omega
    have h2 : 4194304 * d ≤ T := by
      rw [hT_def]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact h1.trans h2
  have hDU_le_2T : D_U ≤ 2 * T := by
    have hL_S1 : L * S₁ = 4194304 * d * d := by rw [hL_def, hS₁_def, hS_def]; ring
    have hdd : 4194304 * d * d ≤ T := by
      rw [hT_def]
      exact Nat.mul_le_mul_left _ hd_le
    rw [hDU_def, hL_S1]
    omega
  have hDU1_pow : D_U + 1 ≤ 2 ^ (m * T) := by
    have h1 : D_U + 1 ≤ 2 ^ (2 * m + 26) := by
      have h2T : 2 * T ≤ 2 ^ (2 * m + 25) := by
        calc 2 * T ≤ 2 * 2 ^ (2 * m + 24) := Nat.mul_le_mul_left 2 hT_pow2
          _ = 2 ^ (2 * m + 25) := by rw [← pow_succ']
      calc D_U + 1 ≤ 2 * T + 1 := Nat.add_le_add_right hDU_le_2T 1
        _ ≤ 2 ^ (2 * m + 25) + 2 ^ (2 * m + 25) := Nat.add_le_add h2T Nat.one_le_two_pow
        _ = 2 ^ (2 * m + 26) := by rw [← two_mul, ← pow_succ']
    have h5T : 5 ≤ T := by omega
    have h2 : 2 * m + 26 ≤ m * T := by
      have h5m : 5 * m ≤ m * T := by rw [mul_comm m T]; exact Nat.mul_le_mul_right m h5T
      omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have h3DU : 3 * D_U ≤ m * T := by
    have h6T : 3 * D_U ≤ 6 * T := by omega
    have h10T : 10 * T ≤ m * T := Nat.mul_le_mul_right T hm10
    omega
  have h2heff_DU : 2 * h_eff * D_U ≤ d * m * T := by
    have hhDU : h_eff * D_U = d * T + d * h_eff := by
      rw [hDU_def, hL_def, hS₁_def, hS_def, hT_def]; ring
    have hdh : 2 * (d * h_eff) ≤ d * T := by
      rw [hT_def]
      calc 2 * (d * h_eff) ≤ (4194304 * d) * (d * h_eff) := Nat.mul_le_mul_right _ (by omega)
        _ = d * (4194304 * d * h_eff) := by ring
    have h1 : 2 * h_eff * D_U ≤ 3 * (d * T) := by
      have h2eq : 2 * h_eff * D_U = 2 * (h_eff * D_U) := by ring
      omega
    have h2 : 3 * (d * T) ≤ m * (d * T) := Nat.mul_le_mul_right (d * T) (by omega)
    have h3 : m * (d * T) = d * m * T := by ring
    exact h1.trans (h2.trans_eq h3)
  have h2LR₂ : 2 * L * R₂ ≤ 7 * d * m * T := by
    have hLR : L * R₂ = 32 * d * T := by
      have h1 : 16 * (L * R₂) = 16 * (32 * d * T) := by
        calc 16 * (L * R₂) = 16 * L * R₂ := by ring
          _ = S * T := h16LR
          _ = 512 * d * T := by rw [hS_def]
          _ = 16 * (32 * d * T) := by ring
      omega
    have h64 : 2 * L * R₂ = 64 * (d * T) := by
      calc 2 * L * R₂ = 2 * (L * R₂) := by ring
        _ = 64 * (d * T) := by rw [hLR]; ring
    have hm70 : 64 * (d * T) ≤ 7 * m * (d * T) :=
      Nat.mul_le_mul_right (d * T) (by omega)
    have h7eq : 7 * m * (d * T) = 7 * d * m * T := by ring
    exact (h64.trans_le hm70).trans_eq h7eq
  have h4hq : 4 * h_eff * q_deg ≤ T := by
    have h1 : 4 * h_eff * q_deg = 1048576 * (d * h_eff) + 4 * h_eff := by
      rw [hq_def]; ring
    have hdh : 4 * h_eff ≤ 4 * (d * h_eff) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right h_eff (by omega)
    have hT_eq : T = 4194304 * (d * h_eff) := by rw [hT_def]; ring
    omega
  have htij : 9 * S * T + 12 * S₁ * L + 1 ≤ S₁ * T := by
    have hS1_eq : S₁ * T = 16 * S * T := by rw [hS₁_def]
    have h12 : 12 * S₁ * L + 1 ≤ 7 * S * T := by
      have hA : 12 * S₁ * L + 1 ≤ 50331649 * (d * d) := by
        have hd_prod : 1 ≤ d * d := Nat.mul_pos hd1 hd1
        have heq : 12 * S₁ * L = 50331648 * (d * d) := by rw [hS₁_def, hS_def, hL_def]; ring
        omega
      have hB : 50331649 * (d * d) ≤ 7 * S * T := by
        calc 50331649 * (d * d) ≤ 15032385536 * (d * d) := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ 15032385536 * (d * d * h_eff) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
          _ = 7 * S * T := by rw [hS_def, hT_def]; ring
      exact hA.trans hB
    rw [hS1_eq]
    linarith
  have hS2 : S + 2 ≤ 2 * S := by rw [hS_def]; omega
  have hS₁2 : S₁ + 2 ≤ 17 * S := by rw [hS₁_def, hS_def]; omega
  have h4S₁ : 4 * S₁ ≤ 2 ^ (m * S * T) := by
    have h1 : 4 * S₁ ≤ 2 ^ (3 * m) := (by omega : 4 * S₁ ≤ 6 * S₁).trans h6S₁_pow
    have hST3 : 3 ≤ S * T := by
      have hS512 : 512 ≤ S := by rw [hS_def]; omega
      calc 3 ≤ S := by omega
        _ = S * 1 := by ring
        _ ≤ S * T := Nat.mul_le_mul_left S (by omega)
    have h2 : 3 * m ≤ m * S * T := by
      rw [mul_comm 3 m, mul_assoc]
      exact Nat.mul_le_mul_left m hST3
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hdmT1 : 1 ≤ d * m * T := Nat.mul_pos (Nat.mul_pos hd1 (by omega)) (by omega)
  have hS_pos : 1 ≤ S := by rw [hS_def]; omega
  have hmST1 : 1 ≤ m * S * T := Nat.mul_pos (Nat.mul_pos (by omega) hS_pos) (by omega)
  have h111 : 111 * d * m * T + 2 ≤ 512 * d * m * T := by
    have : 111 * (d * m * T) + 2 ≤ 512 * (d * m * T) := by omega
    linarith
  have h13 : 13 * m * S * T + 2 ≤ 200 * m * S * T := by
    have : 13 * (m * S * T) + 2 ≤ 200 * (m * S * T) := by omega
    linarith
  have h86 : 86 * m * S * T + 1 ≤ 200 * m * S * T := by
    have : 86 * (m * S * T) + 1 ≤ 200 * (m * S * T) := by omega
    linarith
  exact ⟨hm10, h2m_le, hh_lt, hd_lt, hKL_eq, hdeg_eq, h16LR, h2r_le_R₂, h3r_le_R₂,
    hS_pow, hL_pow, h4L_pow, hS₁_pow, h6S₁_pow, hR₂r_pow, hT_pow5, hK_pow, h4KL_pow,
    hKL_pow, hKLd_pow, hDU_le_2T, hDU1_pow, h3DU, h2heff_DU, h2LR₂, h4hq, htij,
    hS2, hS₁2, h4S₁, h111, h13, h86⟩

private theorem cijsouw_Bc_and_eval_bounds
    {Q : Polynomial ℤ} (hQ_ne : Q ≠ 0) (hQ_deg : 1 ≤ Q.natDegree)
    {d h_eff m S L T K S₁ r_rad R₂ q_deg D_U M₀ B_c : ℕ}
    (hd_def : d = Q.natDegree)
    (hh_def : h_eff = Nat.ceil (Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ)) + 1024)
    (hm_def : m = Nat.log 2 h_eff)
    (hS_def : S = 512 * d)
    (hL_def : L = 512 * d)
    (hT_def : T = 4194304 * d * h_eff)
    (hK_def : K = 3 * T)
    (hS₁_def : S₁ = 16 * S)
    (hr_def : r_rad = S₁ + 1)
    (hR₂_def : R₂ = 262144 * d * h_eff)
    (hq_def : q_deg = 262144 * d + 1)
    (hDU_def : D_U = L * S₁ + d)
    (hM₀_def : M₀ = K * L * d * (4 * K * L) ^ T * S ^ K)
    (hBc_def : B_c = Nat.ceil (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)) + 1) :
    B_c ≤ 2 ^ (32 * m * T) ∧
      ∀ (c : Fin K × Fin L × Fin d → ℤ), (∀ p, (c p).natAbs ≤ B_c) →
        (∀ t < T, ∀ s ≤ S₁, polyLen (derivEvalPolyE c t s) ≤ 2 ^ (50 * m * T)) ∧
        (∀ t < T, ∀ s ≤ S₁, Q ∣ derivEvalPolyE c t s →
          ‖iteratedDeriv t (auxExpFunE c) (s : ℂ)‖ ≤
            (2 : ℝ) ^ (52 * m * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖) ∧
        (∀ w : ℂ, ‖w‖ ≤ (R₂ : ℝ) →
          ‖auxExpFunE c w‖ ≤ (2 : ℝ) ^ (53 * d * m * T)) := by
  have hd1 : 1 ≤ d := hd_def ▸ hQ_deg
  have hh1024 : 1024 ≤ h_eff := by rw [hh_def]; omega
  have hd_le_heff : d ≤ h_eff := by
    have hH_nn : (0 : ℝ) ≤ (polyNorm Q : ℝ) := Nat.cast_nonneg _
    have hlog_nn : 0 ≤ Real.log ((polyNorm Q : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h1 : (d : ℝ) ≤ Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ) := by linarith
    have h2 : (d : ℝ) ≤ (h_eff : ℝ) := by
      have hceil := Nat.le_ceil (Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ))
      have hle : Nat.ceil (Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ)) ≤ h_eff := by rw [hh_def]; omega
      exact h1.trans (hceil.trans (Nat.cast_le.mpr hle))
    exact_mod_cast h2
  obtain ⟨hm10, _, hh_lt, hd_lt, _, _, _, _, _, hS_pow, _, _, hS₁_pow, _, _,
      _, _, h4KL_pow, _, hKLd_pow, _, hDU1_pow, h3DU, _, h2LR₂, h4hq, _, _, _, _, _, _, _⟩ :=
    cijsouw_nat_bounds hd1 hh1024 hd_le_heff hm_def hS_def hL_def hT_def hK_def hS₁_def hr_def hR₂_def hq_def hDU_def
  have hdh_pos : 1 ≤ d * h_eff := Nat.mul_pos hd1 (by omega)
  have hT_ge8 : 8 ≤ T := by
    rw [hT_def]
    calc 8 ≤ 4194304 * 1 := by norm_num
      _ ≤ 4194304 * (d * h_eff) := Nat.mul_le_mul_left _ hdh_pos
      _ = 4194304 * d * h_eff := by ring
  have hKLd_mT : K * L * d ≤ 2 ^ (m * T) :=
    hKLd_pow.trans (Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm m T]; exact Nat.mul_le_mul_right m hT_ge8))
  have hS_2m : S ≤ 2 ^ (2 * m) :=
    hS_pow.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hM₀_pow : M₀ ≤ 2 ^ (14 * m * T) := by
    have h1 : (4 * K * L) ^ T ≤ 2 ^ (7 * m * T) := by
      calc (4 * K * L) ^ T ≤ (2 ^ (7 * m)) ^ T := Nat.pow_le_pow_left h4KL_pow T
        _ = 2 ^ (7 * m * T) := by rw [← pow_mul]
    have h2 : S ^ K ≤ 2 ^ (6 * m * T) := by
      calc S ^ K = S ^ (3 * T) := by rw [hK_def]
        _ ≤ (2 ^ (2 * m)) ^ (3 * T) := Nat.pow_le_pow_left hS_2m _
        _ = 2 ^ (6 * m * T) := by rw [← pow_mul, show 2 * m * (3 * T) = 6 * m * T by ring]
    calc M₀ = K * L * d * (4 * K * L) ^ T * S ^ K := hM₀_def
      _ ≤ 2 ^ (m * T) * 2 ^ (7 * m * T) * 2 ^ (6 * m * T) :=
          Nat.mul_le_mul (Nat.mul_le_mul hKLd_mT h1) h2
      _ = 2 ^ (14 * m * T) := by
          rw [← pow_add, ← pow_add, show m * T + 7 * m * T + 6 * m * T = 14 * m * T by ring]
  have hmT_ge3 : 3 ≤ m * T := by
    have : 10 * 8 ≤ m * T := Nat.mul_le_mul hm10 hT_ge8
    omega
  have h8M₀_sq : ((8 * M₀ : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (30 * m * T) := by
    have h8M : 8 * M₀ ≤ 2 ^ (15 * m * T) := by
      have hexp15 : 14 * m * T + 3 ≤ 15 * m * T := by
        rw [show 15 * m * T = 14 * m * T + m * T by ring]
        exact Nat.add_le_add_left hmT_ge3 _
      calc 8 * M₀ ≤ 2 ^ 3 * 2 ^ (14 * m * T) := Nat.mul_le_mul_left 8 hM₀_pow
        _ = 2 ^ (14 * m * T + 3) := by rw [← pow_add, add_comm]
        _ ≤ 2 ^ (15 * m * T) := Nat.pow_le_pow_right (by norm_num) hexp15
    have h8M_real : ((8 * M₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (15 * m * T) := by exact_mod_cast h8M
    calc ((8 * M₀ : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (15 * m * T)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h8M_real 2
      _ = (2 : ℝ) ^ (30 * m * T) := by rw [← pow_mul, show 15 * m * T * 2 = 30 * m * T by ring]
  have hMahler_pow : (polyMahlerInt Q) ^ (2 * q_deg) ≤ (2 : ℝ) ^ (m * T) := by
    have hMQ : polyMahlerInt Q ≤ (2 : ℝ) ^ (2 * h_eff) := by
      simpa only [← hd_def, ← hh_def] using polyMahlerInt_le_two_pow hQ_ne
    have hMQ_nn : 0 ≤ polyMahlerInt Q := Polynomial.mahlerMeasure_nonneg _
    have hexp_le : 4 * h_eff * q_deg ≤ m * T := by
      have : T ≤ m * T := Nat.le_mul_of_pos_left T (by omega)
      exact h4hq.trans this
    calc (polyMahlerInt Q) ^ (2 * q_deg) ≤ ((2 : ℝ) ^ (2 * h_eff)) ^ (2 * q_deg) :=
          pow_le_pow_left₀ hMQ_nn hMQ _
      _ = (2 : ℝ) ^ (4 * h_eff * q_deg) := by rw [← pow_mul, show 2 * h_eff * (2 * q_deg) = 4 * h_eff * q_deg by ring]
      _ ≤ (2 : ℝ) ^ (m * T) := pow_le_pow_right₀ (by norm_num) hexp_le
  have hBc_le : B_c ≤ 2 ^ (32 * m * T) := by
    have hceil_arg : ((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg) ≤
        (2 : ℝ) ^ (31 * m * T) := by
      have hMQ_nn : 0 ≤ (polyMahlerInt Q) ^ (2 * q_deg) :=
        pow_nonneg (Polynomial.mahlerMeasure_nonneg _) _
      calc ((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)
          ≤ (2 : ℝ) ^ (30 * m * T) * (2 : ℝ) ^ (m * T) :=
            mul_le_mul h8M₀_sq hMahler_pow hMQ_nn (by positivity)
        _ = (2 : ℝ) ^ (31 * m * T) := by rw [← pow_add, show 30 * m * T + m * T = 31 * m * T by ring]
    have hceil_nat : Nat.ceil (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)) ≤
        2 ^ (31 * m * T) :=
      Nat.ceil_le.mpr (by exact_mod_cast hceil_arg)
    have hpow_ge1 : 1 ≤ 2 ^ (31 * m * T) := Nat.one_le_two_pow
    have hexp32 : 31 * m * T + 1 ≤ 32 * m * T := by
      rw [show 32 * m * T = 31 * m * T + m * T by ring]
      exact Nat.add_le_add_left (by omega : 1 ≤ m * T) _
    calc B_c = Nat.ceil (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)) + 1 := hBc_def
      _ ≤ 2 ^ (31 * m * T) + 2 ^ (31 * m * T) := Nat.add_le_add hceil_nat hpow_ge1
      _ = 2 ^ (31 * m * T + 1) := by rw [← two_mul, ← pow_succ']
      _ ≤ 2 ^ (32 * m * T) := Nat.pow_le_pow_right (by norm_num) hexp32
  refine ⟨hBc_le, fun c hc => ?_⟩
  have hlen_deriv : ∀ t < T, ∀ s ≤ S₁, polyLen (derivEvalPolyE c t s) ≤ 2 ^ (50 * m * T) := by
    intro t ht s hs
    have hS₁_ge1 : 1 ≤ S₁ := by rw [hS₁_def, hS_def]; omega
    have hK1 : 1 ≤ K := by rw [hK_def]; omega
    have hL1 : 1 ≤ L := by rw [hL_def]; omega
    have hT1 : 1 ≤ T := by omega
    have h1 := polyLen_derivEvalPolyE_le c hc ht hs hS₁_ge1 hK1 hL1 hT1
    have h2 : (4 * K * L) ^ T ≤ 2 ^ (7 * m * T) := by
      calc (4 * K * L) ^ T ≤ (2 ^ (7 * m)) ^ T := Nat.pow_le_pow_left h4KL_pow T
        _ = 2 ^ (7 * m * T) := by rw [← pow_mul]
    have h3 : S₁ ^ K ≤ 2 ^ (9 * m * T) := by
      calc S₁ ^ K = S₁ ^ (3 * T) := by rw [hK_def]
        _ ≤ (2 ^ (3 * m)) ^ (3 * T) := Nat.pow_le_pow_left hS₁_pow _
        _ = 2 ^ (9 * m * T) := by rw [← pow_mul, show 3 * m * (3 * T) = 9 * m * T by ring]
    have h49_50 : 49 * m * T ≤ 50 * m * T := by
      rw [show 49 * m * T = 49 * (m * T) by ring, show 50 * m * T = 50 * (m * T) by ring]
      exact Nat.mul_le_mul_right (m * T) (by norm_num)
    calc polyLen (derivEvalPolyE c t s)
        ≤ K * L * d * B_c * (4 * K * L) ^ T * S₁ ^ K := h1
      _ ≤ 2 ^ (m * T) * 2 ^ (32 * m * T) * 2 ^ (7 * m * T) * 2 ^ (9 * m * T) := by
          gcongr
      _ = 2 ^ (49 * m * T) := by
          rw [← pow_add, ← pow_add, ← pow_add,
            show m * T + 32 * m * T + 7 * m * T + 9 * m * T = 49 * m * T by ring]
      _ ≤ 2 ^ (50 * m * T) := Nat.pow_le_pow_right (by norm_num) h49_50
  have hdvd_deriv : ∀ t < T, ∀ s ≤ S₁, Q ∣ derivEvalPolyE c t s →
      ‖iteratedDeriv t (auxExpFunE c) (s : ℂ)‖ ≤
        (2 : ℝ) ^ (52 * m * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
    intro t ht s hs hdvd
    rw [iteratedDeriv_auxExpFunE_nat]
    have hdegU : (derivEvalPolyE c t s).natDegree ≤ D_U := by
      rw [hDU_def]
      exact (natDegree_derivEvalPolyE_le c t s).trans (Nat.add_le_add_right (Nat.mul_le_mul_left L hs) d)
    have hnorm := norm_aeval_exp1_of_dvd hQ_ne hdvd hdegU
    have hDU1_R : ((D_U + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m * T) := by exact_mod_cast hDU1_pow
    have h6_R : (6 : ℝ) ^ D_U ≤ (2 : ℝ) ^ (m * T) := by
      calc (6 : ℝ) ^ D_U ≤ ((2 : ℝ) ^ 3) ^ D_U :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (2 : ℝ) ^ (3 * D_U) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (m * T) := pow_le_pow_right₀ (by norm_num) h3DU
    have hlen_R : (polyLen (derivEvalPolyE c t s) : ℝ) ≤ (2 : ℝ) ^ (50 * m * T) := by
      exact_mod_cast hlen_deriv t ht s hs
    calc ‖Polynomial.aeval (Complex.exp 1) (derivEvalPolyE c t s)‖
        ≤ ((D_U + 1 : ℕ) : ℝ) * (6 : ℝ) ^ D_U *
            (polyLen (derivEvalPolyE c t s) : ℝ) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := hnorm
      _ ≤ ((2 : ℝ) ^ (m * T) * (2 : ℝ) ^ (m * T) * (2 : ℝ) ^ (50 * m * T)) *
            ‖Polynomial.aeval (Complex.exp 1) Q‖ := by gcongr
      _ = (2 : ℝ) ^ (52 * m * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
          rw [← pow_add, ← pow_add, show m * T + m * T + 50 * m * T = 52 * m * T by ring]
  have hcircle_bd : ∀ w : ℂ, ‖w‖ ≤ (R₂ : ℝ) →
      ‖auxExpFunE c w‖ ≤ (2 : ℝ) ^ (53 * d * m * T) := by
    intro w hw
    have hK1 : 1 ≤ K := by rw [hK_def]; omega
    have hL1 : 1 ≤ L := by rw [hL_def]; omega
    have hR₂1_nat : 1 ≤ R₂ := by
      rw [hR₂_def, mul_assoc]
      exact (by norm_num : 1 ≤ 262144).trans (Nat.le_mul_of_pos_right _ hdh_pos)
    have hR₂1 : (1 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR₂1_nat
    have hbase := norm_auxExpFunE_le_of_norm_le hK1 hL1 hd1 c hc hR₂1 hw
    have hKLd_R : ((K * L * d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m * T) := by exact_mod_cast hKLd_mT
    have hBc_R : (B_c : ℝ) ≤ (2 : ℝ) ^ (32 * m * T) := by exact_mod_cast hBc_le
    have h3d_R : (3 : ℝ) ^ d ≤ (2 : ℝ) ^ (m * T) := by
      have h2d_mT : 2 * d ≤ m * T := by
        have h1 : 2 * d ≤ T := by
          rw [hT_def]
          calc 2 * d ≤ (4194304 * h_eff) * d := Nat.mul_le_mul_right d (by omega)
            _ = 4194304 * d * h_eff := by ring
        exact h1.trans (Nat.le_mul_of_pos_left T (by omega))
      calc (3 : ℝ) ^ d ≤ ((2 : ℝ) ^ 2) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
        _ = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (m * T) := pow_le_pow_right₀ (by norm_num) h2d_mT
    have hR₂_powK : (R₂ : ℝ) ^ K ≤ (2 : ℝ) ^ (12 * m * T) := by
      have hR₂_4m : R₂ ≤ 2 ^ (4 * m) := by
        have hR20 : R₂ ≤ 2 ^ (2 * m + 20) := by
          calc R₂ = 2 ^ 18 * d * h_eff := by rw [hR₂_def]; norm_num
            _ ≤ 2 ^ 18 * 2 ^ (m + 1) * 2 ^ (m + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hd_lt.le) hh_lt.le
            _ = 2 ^ (2 * m + 20) := by rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
        exact hR20.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hR₂_R : (R₂ : ℝ) ≤ (2 : ℝ) ^ (4 * m) := by exact_mod_cast hR₂_4m
      calc (R₂ : ℝ) ^ K ≤ ((2 : ℝ) ^ (4 * m)) ^ (3 * T) := by
            rw [hK_def]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hR₂_R _
        _ = (2 : ℝ) ^ (12 * m * T) := by rw [← pow_mul, show 4 * m * (3 * T) = 12 * m * T by ring]
    have hexp_LR : Real.exp ((L : ℝ) * (R₂ : ℝ)) ≤ (2 : ℝ) ^ (7 * d * m * T) := by
      have hnat : Real.exp ((L : ℝ) * (R₂ : ℝ)) = Real.exp (((L * R₂ : ℕ) : ℝ)) := by
        push_cast; rfl
      rw [hnat]
      refine (exp_nat_le_two_pow (L * R₂)).trans ?_
      exact pow_le_pow_right₀ (by norm_num) (by rw [show 2 * (L * R₂) = 2 * L * R₂ by ring]; exact h2LR₂)
    have h46_le : 46 * m * T + 7 * d * m * T ≤ 53 * d * m * T := by
      have h46d : 46 ≤ 46 * d := Nat.le_mul_of_pos_right 46 hd1
      calc 46 * m * T + 7 * d * m * T = 46 * (m * T) + 7 * (d * m * T) := by ring
        _ ≤ (46 * d) * (m * T) + 7 * (d * m * T) := Nat.add_le_add_right (Nat.mul_le_mul_right _ h46d) _
        _ = 53 * d * m * T := by ring
    calc ‖auxExpFunE c w‖
        ≤ ((K * L * d : ℕ) : ℝ) * (B_c : ℝ) * (3 : ℝ) ^ d * (R₂ : ℝ) ^ K *
            Real.exp ((L : ℝ) * (R₂ : ℝ)) := hbase
      _ ≤ (2 : ℝ) ^ (m * T) * (2 : ℝ) ^ (32 * m * T) * (2 : ℝ) ^ (m * T) *
            (2 : ℝ) ^ (12 * m * T) * (2 : ℝ) ^ (7 * d * m * T) := by gcongr
      _ = (2 : ℝ) ^ (46 * m * T + 7 * d * m * T) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
            show m * T + 32 * m * T + m * T + 12 * m * T + 7 * d * m * T =
              46 * m * T + 7 * d * m * T by ring]
      _ ≤ (2 : ℝ) ^ (53 * d * m * T) := pow_le_pow_right₀ (by norm_num) h46_le
  exact ⟨hlen_deriv, hdvd_deriv, hcircle_bd⟩

private theorem cijsouw_case1
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) (hQ_deg : 1 ≤ Q.natDegree)
    {d h_eff m S L T K S₁ r_rad R₂ q_deg D_U M₀ B_c : ℕ}
    (hd_def : d = Q.natDegree)
    (hh_def : h_eff = Nat.ceil (Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ)) + 1024)
    (hm_def : m = Nat.log 2 h_eff)
    (hS_def : S = 512 * d)
    (hL_def : L = 512 * d)
    (hT_def : T = 4194304 * d * h_eff)
    (hK_def : K = 3 * T)
    (hS₁_def : S₁ = 16 * S)
    (hr_def : r_rad = S₁ + 1)
    (hR₂_def : R₂ = 262144 * d * h_eff)
    (hq_def : q_deg = 262144 * d + 1)
    (hDU_def : D_U = L * S₁ + d)
    (hM₀_def : M₀ = K * L * d * (4 * K * L) ^ T * S ^ K)
    (hBc_def : B_c = Nat.ceil (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)) + 1)
    (c : Fin K × Fin L × Fin d → ℤ)
    (hc_bd : ∀ p, (c p).natAbs ≤ B_c)
    (hsmall : ‖Polynomial.aeval (Complex.exp 1) Q‖ < (1 / 2 : ℝ) ^ (200 * m * S * T))
    (hvanish : ∀ t < T, ∀ s < S, Q ∣ derivEvalPolyE c t s)
    (hex : ∃ s₁ < S₁, ∃ t₁ < T, ¬ Q ∣ derivEvalPolyE c t₁ s₁) : False := by
  have hQ_ne : Q ≠ 0 := fun h0 => by simp [h0] at hQ_deg
  have hd1 : 1 ≤ d := hd_def ▸ hQ_deg
  have hh1024 : 1024 ≤ h_eff := by rw [hh_def]; omega
  have hd_le_heff : d ≤ h_eff := by
    have hH_nn : (0 : ℝ) ≤ (polyNorm Q : ℝ) := Nat.cast_nonneg _
    have hlog_nn : 0 ≤ Real.log ((polyNorm Q : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h1 : (d : ℝ) ≤ Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ) := by linarith
    have h2 : (d : ℝ) ≤ (h_eff : ℝ) := by
      have hceil := Nat.le_ceil (Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ))
      have hle : Nat.ceil (Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ)) ≤ h_eff := by rw [hh_def]; omega
      exact h1.trans (hceil.trans (Nat.cast_le.mpr hle))
    exact_mod_cast h2
  obtain ⟨hm10, _, _, _, _, _, _, h2r_le_R₂, h3r_le_R₂,
      hS_pow, _, _, _, _, hR₂r_pow, hT_pow5, _, _, _, _, _, hDU1_pow, h3DU, h2heff_DU, _, _, _,
      hS2, _, _, h111, h13, _⟩ :=
    cijsouw_nat_bounds hd1 hh1024 hd_le_heff hm_def hS_def hL_def hT_def hK_def hS₁_def hr_def hR₂_def hq_def hDU_def
  obtain ⟨hlen_deriv, hdvd_deriv, hcircle_bd⟩ :=
    (cijsouw_Bc_and_eval_bounds hQ_ne hQ_deg hd_def hh_def hm_def hS_def hL_def hT_def hK_def hS₁_def
      hr_def hR₂_def hq_def hDU_def hM₀_def hBc_def).2 c hc_bd
  obtain ⟨s₁, hs₁, t₁, ht₁, hnot_dvd⟩ := hex
  let U₁ : Polynomial ℤ := derivEvalPolyE c t₁ s₁
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (U₁.map (Int.castRingHom ℚ)) := by
    apply hQ_irr.coprime_iff_not_dvd.mpr
    intro hdvdQ
    exact hnot_dvd ((Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q U₁ hQ_prim).mpr hdvdQ)
  have hU₁_deg : U₁.natDegree ≤ D_U := by
    rw [hDU_def]
    exact (natDegree_derivEvalPolyE_le c t₁ s₁).trans (Nat.add_le_add_right (Nat.mul_le_mul_left L hs₁.le) d)
  have hS1 : 1 ≤ S := by rw [hS_def]; omega
  have hT1 : 1 ≤ T := by
    rw [hT_def]
    have : 1 ≤ d * h_eff := Nat.mul_pos hd1 (by omega)
    calc 1 ≤ 4194304 * (d * h_eff) := by omega
      _ = 4194304 * d * h_eff := by ring
  let ε : ℝ := (2 : ℝ) ^ (52 * m * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖
  let M_R : ℝ := (2 : ℝ) ^ (53 * d * m * T)
  have hSr : (S : ℝ) ≤ (r_rad : ℝ) := by exact_mod_cast (by rw [hr_def, hS₁_def]; omega : S ≤ r_rad)
  have hR3r : 3 * (r_rad : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast h3r_le_R₂
  have hderiv : ∀ s : ℕ, s < S → ∀ t : ℕ, t < T → ‖iteratedDeriv t (auxExpFunE c) (s : ℂ)‖ ≤ ε :=
    fun s hs t ht => hdvd_deriv t ht s (by rw [hS₁_def]; omega) (hvanish t ht s hs)
  have hcircle : ∀ w : ℂ, ‖w‖ = (R₂ : ℝ) → ‖auxExpFunE c w‖ ≤ M_R :=
    fun w hw => hcircle_bd w hw.le
  have hball_bd : ∀ z : ℂ, ‖z‖ ≤ (r_rad : ℝ) →
      ‖auxExpFunE c z‖ ≤
        M_R * ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T) +
          2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T) :=
    fun z hz => approx_schwarz_interpolation_bound_mult_radius (differentiable_auxExpFunE c)
      hS1 hT1 hSr hR3r (by positivity) (by positivity) hderiv hcircle hz
  have hsphere : ∀ z ∈ Metric.sphere (s₁ : ℂ) 1,
      ‖auxExpFunE c z‖ ≤
        M_R * ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T) +
          2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T) := by
    intro z hz
    have hdist : ‖z - (s₁ : ℂ)‖ = 1 := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    have hz_le : ‖z‖ ≤ (r_rad : ℝ) := by
      have htri : ‖z‖ ≤ ‖z - (s₁ : ℂ)‖ + ‖(s₁ : ℂ)‖ :=
        by simpa [sub_eq_add_neg] using norm_le_add_norm_add z (-(s₁ : ℂ))
      have hs₁_R : (s₁ : ℝ) + 1 ≤ (r_rad : ℝ) := by exact_mod_cast (by rw [hr_def]; omega : s₁ + 1 ≤ r_rad)
      rw [hdist, Complex.norm_natCast] at htri
      linarith
    exact hball_bd z hz_le
  have hcauchy : ‖iteratedDeriv t₁ (auxExpFunE c) (s₁ : ℂ)‖ ≤
      (t₁.factorial : ℝ) *
        (M_R * ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T) +
          2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T)) := by
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t₁ (by positivity : (0 : ℝ) < 1)
      (differentiable_auxExpFunE c).differentiableOn.diffContOnCl hsphere
    simpa using h1
  have hfac_t₁ : (t₁.factorial : ℝ) ≤ (2 : ℝ) ^ (5 * m * T) := by
    have h1 : t₁.factorial ≤ t₁ ^ t₁ := factorial_le_pow_self t₁
    have h2 : t₁ ^ t₁ ≤ T ^ T := (Nat.pow_le_pow_left ht₁.le _).trans (Nat.pow_le_pow_right hT1 ht₁.le)
    have h3 : T ^ T ≤ (2 ^ (5 * m)) ^ T := Nat.pow_le_pow_left hT_pow5 T
    have h4 : t₁.factorial ≤ 2 ^ (5 * m * T) := h1.trans (h2.trans (h3.trans_eq (by rw [← pow_mul])))
    exact_mod_cast h4
  have hfac_t₁_d : (t₁.factorial : ℝ) ≤ (2 : ℝ) ^ (5 * d * m * T) :=
    hfac_t₁.trans (pow_le_pow_right₀ (by norm_num) (by
      rw [show 5 * d * m * T = d * (5 * m * T) by ring]
      exact Nat.le_mul_of_pos_left _ hd1))
  have hr1 : (1 : ℝ) ≤ (r_rad : ℝ) := by
    exact_mod_cast (by rw [hr_def]; omega : 1 ≤ r_rad)
  have hRm_pos : 0 < (R₂ : ℝ) - (r_rad : ℝ) := by linarith
  have hratio : (2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
    refine (div_le_iff₀ hRm_pos).mpr ?_
    have hnat_R : (2 * (2 : ℝ) ^ m + 1) * (r_rad : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast h2r_le_R₂
    have h2m_mul : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
      rw [← mul_pow]; norm_num
    calc 2 * (r_rad : ℝ) = (2 * (2 : ℝ) ^ m * (r_rad : ℝ)) * (1 / 2 : ℝ) ^ m := by
          calc 2 * (r_rad : ℝ) = 2 * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) * (r_rad : ℝ) := by rw [h2m_mul, mul_one]
            _ = (2 * (2 : ℝ) ^ m * (r_rad : ℝ)) * (1 / 2 : ℝ) ^ m := by ring
      _ ≤ ((R₂ : ℝ) - (r_rad : ℝ)) * (1 / 2 : ℝ) ^ m := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 2 : ℝ) ^ m * ((R₂ : ℝ) - (r_rad : ℝ)) := by ring
  have hratio_pow : ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T) ≤
      (1 / 2 : ℝ) ^ (512 * d * m * T) := by
    have hnn : 0 ≤ (2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ)) := by positivity
    calc ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T)
        ≤ ((1 / 2 : ℝ) ^ m) ^ (S * T) := pow_le_pow_left₀ hnn hratio (S * T)
      _ = (1 / 2 : ℝ) ^ (512 * d * m * T) := by
          rw [← pow_mul, hS_def, show m * (512 * d * T) = 512 * d * m * T by ring]
  have hε_part : (t₁.factorial : ℝ) *
      (2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T)) ≤
      (2 : ℝ) ^ (12 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
    have h2S_pow : 2 * S ≤ 2 ^ (m + 11) := by
      calc 2 * S ≤ 2 * 2 ^ (m + 10) := Nat.mul_le_mul_left 2 hS_pow
        _ = 2 ^ (m + 11) := by rw [← pow_succ']
    have hpre_ε : (t₁.factorial : ℝ) * (2 * (S : ℝ)) * (2 : ℝ) ^ (52 * m * T) ≤ (2 : ℝ) ^ (m * S * T) := by
      have hm11_2mT : m + 11 ≤ 2 * m * T := by
        have hm10_2m : m + 11 ≤ 3 * m := by omega
        have hT2 : 2 ≤ T := by
          rw [hT_def]
          have hdh_pos : 1 ≤ d * h_eff := Nat.mul_pos hd1 (by omega)
          calc 2 ≤ 4194304 * (d * h_eff) := by omega
            _ = 4194304 * d * h_eff := by ring
        have h3T : 3 ≤ 2 * T := by omega
        have h3m_2mT : 3 * m ≤ 2 * m * T := by
          calc 3 * m = m * 3 := by ring
            _ ≤ m * (2 * T) := Nat.mul_le_mul_left m h3T
            _ = 2 * m * T := by ring
        exact hm10_2m.trans h3m_2mT
      have h2S_mT : (2 * (S : ℝ)) ≤ (2 : ℝ) ^ (2 * m * T) := by
        exact_mod_cast h2S_pow.trans (Nat.pow_le_pow_right (by norm_num) hm11_2mT)
      have h59 : 5 * m * T + 2 * m * T + 52 * m * T ≤ m * S * T := by
        have h59_S : 59 ≤ S := by rw [hS_def]; omega
        calc 5 * m * T + 2 * m * T + 52 * m * T = 59 * (m * T) := by ring
          _ ≤ S * (m * T) := Nat.mul_le_mul_right (m * T) h59_S
          _ = m * S * T := by ring
      calc (t₁.factorial : ℝ) * (2 * (S : ℝ)) * (2 : ℝ) ^ (52 * m * T)
          ≤ (2 : ℝ) ^ (5 * m * T) * (2 : ℝ) ^ (2 * m * T) * (2 : ℝ) ^ (52 * m * T) := by gcongr
        _ = (2 : ℝ) ^ (5 * m * T + 2 * m * T + 52 * m * T) := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (m * S * T) := pow_le_pow_right₀ (by norm_num) h59
    have h2_S2 : (2 : ℝ) ^ ((S + 2) * T) ≤ (2 : ℝ) ^ (m * S * T) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      calc (S + 2) * T ≤ (2 * S) * T := Nat.mul_le_mul_right T hS2
        _ = 2 * (S * T) := by ring
        _ ≤ m * (S * T) := Nat.mul_le_mul_right (S * T) (by omega)
        _ = m * S * T := by ring
    have hRr_S2 : ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T) ≤ (2 : ℝ) ^ (10 * m * S * T) := by
      have hRr_5m : (R₂ : ℝ) + (r_rad : ℝ) ≤ (2 : ℝ) ^ (5 * m) := by exact_mod_cast hR₂r_pow
      have hS2_2ST : (S + 2) * T ≤ 2 * S * T := by
        calc (S + 2) * T ≤ (2 * S) * T := Nat.mul_le_mul_right T hS2
          _ = 2 * S * T := by ring
      calc ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T)
          ≤ ((2 : ℝ) ^ (5 * m)) ^ ((S + 2) * T) := pow_le_pow_left₀ (by positivity) hRr_5m _
        _ = (2 : ℝ) ^ (5 * m * ((S + 2) * T)) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (5 * m * (2 * S * T)) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hS2_2ST)
        _ = (2 : ℝ) ^ (10 * m * S * T) := by rw [show 5 * m * (2 * S * T) = 10 * m * S * T by ring]
    calc (t₁.factorial : ℝ) *
          (2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T))
        = ((t₁.factorial : ℝ) * (2 * (S : ℝ)) * (2 : ℝ) ^ (52 * m * T)) *
            (2 : ℝ) ^ ((S + 2) * T) * ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T) *
            ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
          dsimp only [ε]; ring
      _ ≤ (2 : ℝ) ^ (m * S * T) * (2 : ℝ) ^ (m * S * T) * (2 : ℝ) ^ (10 * m * S * T) *
            ‖Polynomial.aeval (Complex.exp 1) Q‖ := by gcongr
      _ = (2 : ℝ) ^ (12 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
          rw [← pow_add, ← pow_add, show m * S * T + m * S * T + 10 * m * S * T = 12 * m * S * T by ring]
  have hU₁_eval_bd : ‖Polynomial.aeval (Complex.exp 1) U₁‖ ≤
      (2 : ℝ) ^ (58 * d * m * T) * (1 / 2 : ℝ) ^ (512 * d * m * T) +
        (2 : ℝ) ^ (12 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
    have hmain : (t₁.factorial : ℝ) * (M_R * ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T)) ≤
        (2 : ℝ) ^ (58 * d * m * T) * (1 / 2 : ℝ) ^ (512 * d * m * T) := by
      have hM_mul : M_R * ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T) ≤
          (2 : ℝ) ^ (53 * d * m * T) * (1 / 2 : ℝ) ^ (512 * d * m * T) :=
        mul_le_mul_of_nonneg_left hratio_pow (by positivity)
      calc (t₁.factorial : ℝ) * (M_R * ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T))
          ≤ (2 : ℝ) ^ (5 * d * m * T) * ((2 : ℝ) ^ (53 * d * m * T) * (1 / 2 : ℝ) ^ (512 * d * m * T)) :=
            mul_le_mul hfac_t₁_d hM_mul (mul_nonneg (by positivity) (pow_nonneg (by positivity) _)) (by positivity)
        _ = (2 : ℝ) ^ (58 * d * m * T) * (1 / 2 : ℝ) ^ (512 * d * m * T) := by
            rw [← mul_assoc, ← pow_add, show 5 * d * m * T + 53 * d * m * T = 58 * d * m * T by ring]
    dsimp only [U₁]
    rw [← iteratedDeriv_auxExpFunE_nat]
    calc ‖iteratedDeriv t₁ (auxExpFunE c) (s₁ : ℂ)‖
        ≤ (t₁.factorial : ℝ) *
            (M_R * ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T) +
              2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T)) := hcauchy
      _ = (t₁.factorial : ℝ) * (M_R * ((2 * (r_rad : ℝ)) / ((R₂ : ℝ) - (r_rad : ℝ))) ^ (S * T)) +
            (t₁.factorial : ℝ) *
              (2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * ((R₂ : ℝ) + (r_rad : ℝ)) ^ ((S + 2) * T)) := by ring
      _ ≤ (2 : ℝ) ^ (58 * d * m * T) * (1 / 2 : ℝ) ^ (512 * d * m * T) +
            (2 : ℝ) ^ (12 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := add_le_add hmain hε_part
  -- Bound the two resultant prefactors for (Q, U₁).
  have hQ_l2 : polyL2 (Q.map (Int.castRingHom ℂ)) d ≤ (2 : ℝ) ^ (2 * h_eff) := by
    simpa only [← hd_def, ← hh_def] using polyL2_map_le_two_pow hQ_ne
  have hU₁_l2 : polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree ≤ (2 : ℝ) ^ (50 * m * T) :=
    (polyL2_map_le_polyLen U₁ U₁.natDegree).trans (by exact_mod_cast hlen_deriv t₁ ht₁ s₁ hs₁.le)
  have he_le4 : max 1 ‖Complex.exp 1‖ ≤ (2 : ℝ) ^ 2 := by
    have h1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by simp
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
    exact max_le (by norm_num) (by linarith [Real.exp_one_lt_d9])
  have hpow_max_e : ∀ n ≤ D_U, (max 1 ‖Complex.exp 1‖) ^ n ≤ (2 : ℝ) ^ (m * T) := by
    intro n hn
    calc (max 1 ‖Complex.exp 1‖) ^ n ≤ ((2 : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (by positivity) he_le4 n
      _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (m * T) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hQ_l2_pow : ∀ n ≤ D_U, (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ n ≤ (2 : ℝ) ^ (d * m * T) := by
    intro n hn
    have hnn : 0 ≤ polyL2 (Q.map (Int.castRingHom ℂ)) d := polyL2_nonneg _ _
    calc (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ n ≤ ((2 : ℝ) ^ (2 * h_eff)) ^ n :=
          pow_le_pow_left₀ hnn hQ_l2 n
      _ = (2 : ℝ) ^ (2 * h_eff * n) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * h_eff * D_U) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hn)
      _ ≤ (2 : ℝ) ^ (d * m * T) := pow_le_pow_right₀ (by norm_num) h2heff_DU
  have hU₁_l2_pow : ∀ n ≤ d, (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ n ≤
      (2 : ℝ) ^ (50 * d * m * T) := by
    intro n hn
    have hnn : 0 ≤ polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree := polyL2_nonneg _ _
    calc (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ n
        ≤ ((2 : ℝ) ^ (50 * m * T)) ^ n := pow_le_pow_left₀ hnn hU₁_l2 n
      _ = (2 : ℝ) ^ (50 * m * T * n) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (50 * m * T * d) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hn)
      _ = (2 : ℝ) ^ (50 * d * m * T) := by rw [show 50 * m * T * d = 50 * d * m * T by ring]
  have hmT_le_dmT_nat : m * T ≤ d * m * T := by
    rw [show d * m * T = d * (m * T) by ring]
    exact Nat.le_mul_of_pos_left _ hd1
  have hd_le_dmT : (d : ℝ) ≤ (2 : ℝ) ^ (d * m * T) := by
    have h1 : d ≤ D_U + 1 := by rw [hDU_def]; omega
    exact_mod_cast (h1.trans hDU1_pow).trans (Nat.pow_le_pow_right (by norm_num) hmT_le_dmT_nat)
  have hUdeg_le_dmT : (U₁.natDegree : ℝ) ≤ (2 : ℝ) ^ (d * m * T) := by
    have h1 : U₁.natDegree ≤ D_U + 1 := by omega
    exact_mod_cast (h1.trans hDU1_pow).trans (Nat.pow_le_pow_right (by norm_num) hmT_le_dmT_nat)
  have hmT_le_dmT : (2 : ℝ) ^ (m * T) ≤ (2 : ℝ) ^ (d * m * T) :=
    pow_le_pow_right₀ (by norm_num) hmT_le_dmT_nat
  have h53_le_mST : (2 : ℝ) ^ (53 * d * m * T) ≤ (2 : ℝ) ^ (m * S * T) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    have h53_S : 53 * d ≤ S := by rw [hS_def]; omega
    calc 53 * d * m * T = (53 * d) * (m * T) := by ring
      _ ≤ S * (m * T) := Nat.mul_le_mul_right _ h53_S
      _ = m * S * T := by ring
  have hpref1 : (U₁.natDegree : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (U₁.natDegree - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ (U₁.natDegree - 1) *
      (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ d ≤ (2 : ℝ) ^ (m * S * T) := by
    have hA : (max 1 ‖Complex.exp 1‖) ^ (U₁.natDegree - 1) ≤ (2 : ℝ) ^ (d * m * T) :=
      (hpow_max_e _ (by omega)).trans hmT_le_dmT
    have hB : (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ (U₁.natDegree - 1) ≤ (2 : ℝ) ^ (d * m * T) :=
      hQ_l2_pow _ (by omega)
    have hC : (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ d ≤ (2 : ℝ) ^ (50 * d * m * T) :=
      hU₁_l2_pow d le_rfl
    have hnn1 : 0 ≤ (max 1 ‖Complex.exp 1‖) ^ (U₁.natDegree - 1) := by positivity
    have hnn2 : 0 ≤ polyL2 (Q.map (Int.castRingHom ℂ)) d ^ (U₁.natDegree - 1) :=
      pow_nonneg (polyL2_nonneg _ _) _
    have hnn3 : 0 ≤ polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree ^ d :=
      pow_nonneg (polyL2_nonneg _ _) _
    calc (U₁.natDegree : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (U₁.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ (U₁.natDegree - 1) *
          (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ d
        ≤ (2 : ℝ) ^ (d * m * T) * (2 : ℝ) ^ (d * m * T) * (2 : ℝ) ^ (d * m * T) *
            (2 : ℝ) ^ (50 * d * m * T) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hUdeg_le_dmT hA hnn1 (by positivity))
            hB hnn2 (by positivity)) hC hnn3 (by positivity)
      _ = (2 : ℝ) ^ (53 * d * m * T) := by
          rw [← pow_add, ← pow_add, ← pow_add,
            show d * m * T + d * m * T + d * m * T + 50 * d * m * T = 53 * d * m * T by ring]
      _ ≤ (2 : ℝ) ^ (m * S * T) := h53_le_mST
  have hd_le_DU : d ≤ D_U := by rw [hDU_def]; omega
  have hpref2 : (d : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (d - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ U₁.natDegree *
      (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ (d - 1) ≤ (2 : ℝ) ^ (53 * d * m * T) := by
    have hA : (max 1 ‖Complex.exp 1‖) ^ (d - 1) ≤ (2 : ℝ) ^ (d * m * T) :=
      (hpow_max_e _ (by omega)).trans hmT_le_dmT
    have hB : (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ U₁.natDegree ≤ (2 : ℝ) ^ (d * m * T) :=
      hQ_l2_pow _ hU₁_deg
    have hC : (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ (d - 1) ≤ (2 : ℝ) ^ (50 * d * m * T) :=
      hU₁_l2_pow _ (by omega)
    have hnn1 : 0 ≤ (max 1 ‖Complex.exp 1‖) ^ (d - 1) := by positivity
    have hnn2 : 0 ≤ polyL2 (Q.map (Int.castRingHom ℂ)) d ^ U₁.natDegree :=
      pow_nonneg (polyL2_nonneg _ _) _
    have hnn3 : 0 ≤ polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree ^ (d - 1) :=
      pow_nonneg (polyL2_nonneg _ _) _
    calc (d : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (d - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ U₁.natDegree *
          (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ (d - 1)
        ≤ (2 : ℝ) ^ (d * m * T) * (2 : ℝ) ^ (d * m * T) * (2 : ℝ) ^ (d * m * T) *
            (2 : ℝ) ^ (50 * d * m * T) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hd_le_dmT hA hnn1 (by positivity))
            hB hnn2 (by positivity)) hC hnn3 (by positivity)
      _ = (2 : ℝ) ^ (53 * d * m * T) := by
          rw [← pow_add, ← pow_add, ← pow_add,
            show d * m * T + d * m * T + d * m * T + 50 * d * m * T = 53 * d * m * T by ring]
  have hterm1 : (U₁.natDegree : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (U₁.natDegree - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ (U₁.natDegree - 1) *
      (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ d *
      ‖Polynomial.aeval (Complex.exp 1) Q‖ ≤ 1 / 4 := by
    have hmST1 : 1 ≤ m * S * T := Nat.mul_pos (Nat.mul_pos (by omega) hS1) hT1
    have hmST_200 : m * S * T + 2 ≤ 200 * m * S * T := by
      have : 1 * (m * S * T) + 2 ≤ 200 * (m * S * T) := by omega
      linarith
    calc _ ≤ (2 : ℝ) ^ (m * S * T) * (1 / 2 : ℝ) ^ (200 * m * S * T) :=
          mul_le_mul hpref1 hsmall.le (norm_nonneg _) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le hmST_200
      _ = 1 / 4 := by norm_num
  have hterm2 : (d : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (d - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ U₁.natDegree *
      (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ (d - 1) *
      ‖Polynomial.aeval (Complex.exp 1) U₁‖ ≤ 1 / 2 := by
    have hpart1 : (2 : ℝ) ^ (53 * d * m * T) *
        ((2 : ℝ) ^ (58 * d * m * T) * (1 / 2 : ℝ) ^ (512 * d * m * T)) ≤ 1 / 4 := by
      rw [← mul_assoc, ← pow_add, show 53 * d * m * T + 58 * d * m * T = 111 * d * m * T by ring]
      exact (two_pow_mul_half_pow_le h111).trans (by norm_num)
    have hpart2 : (2 : ℝ) ^ (53 * d * m * T) *
        ((2 : ℝ) ^ (12 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖) ≤ 1 / 4 := by
      have h1 : (2 : ℝ) ^ (53 * d * m * T) * (2 : ℝ) ^ (12 * m * S * T) ≤ (2 : ℝ) ^ (13 * m * S * T) := by
        calc (2 : ℝ) ^ (53 * d * m * T) * (2 : ℝ) ^ (12 * m * S * T)
            ≤ (2 : ℝ) ^ (m * S * T) * (2 : ℝ) ^ (12 * m * S * T) :=
              mul_le_mul_of_nonneg_right h53_le_mST (by positivity)
          _ = (2 : ℝ) ^ (13 * m * S * T) := by rw [← pow_add, show m * S * T + 12 * m * S * T = 13 * m * S * T by ring]
      calc (2 : ℝ) ^ (53 * d * m * T) *
            ((2 : ℝ) ^ (12 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖)
          = ((2 : ℝ) ^ (53 * d * m * T) * (2 : ℝ) ^ (12 * m * S * T)) *
              ‖Polynomial.aeval (Complex.exp 1) Q‖ := by ring
        _ ≤ (2 : ℝ) ^ (13 * m * S * T) * (1 / 2 : ℝ) ^ (200 * m * S * T) :=
            mul_le_mul h1 hsmall.le (norm_nonneg _) (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le h13
        _ = 1 / 4 := by norm_num
    calc _ ≤ (2 : ℝ) ^ (53 * d * m * T) *
            ((2 : ℝ) ^ (58 * d * m * T) * (1 / 2 : ℝ) ^ (512 * d * m * T) +
              (2 : ℝ) ^ (12 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖) :=
          mul_le_mul hpref2 hU₁_eval_bd (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (53 * d * m * T) *
            ((2 : ℝ) ^ (58 * d * m * T) * (1 / 2 : ℝ) ^ (512 * d * m * T)) +
          (2 : ℝ) ^ (53 * d * m * T) *
            ((2 : ℝ) ^ (12 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖) := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hpart1 hpart2
      _ = 1 / 2 := by norm_num
  have hsum_lt : (U₁.natDegree : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (U₁.natDegree - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ (U₁.natDegree - 1) *
      (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ d *
      ‖Polynomial.aeval (Complex.exp 1) Q‖ +
      (d : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (d - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ U₁.natDegree *
      (polyL2 (U₁.map (Int.castRingHom ℂ)) U₁.natDegree) ^ (d - 1) *
      ‖Polynomial.aeval (Complex.exp 1) U₁‖ < 1 := by
    linarith
  have hres_lt := hsum_lt
  rw [hd_def] at hres_lt
  exact (two_poly_elimination_not_isCoprime (by omega : 0 < Q.natDegree + U₁.natDegree)
    (Complex.exp 1) hres_lt) hcop

private theorem cijsouw_case2
    {Q : Polynomial ℤ} (_hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) (hQ_deg : 1 ≤ Q.natDegree)
    {d h_eff m S L T K S₁ r_rad R₂ q_deg D_U M₀ B_c : ℕ}
    (hd_def : d = Q.natDegree)
    (hh_def : h_eff = Nat.ceil (Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ)) + 1024)
    (hm_def : m = Nat.log 2 h_eff)
    (hS_def : S = 512 * d)
    (hL_def : L = 512 * d)
    (hT_def : T = 4194304 * d * h_eff)
    (hK_def : K = 3 * T)
    (hS₁_def : S₁ = 16 * S)
    (hr_def : r_rad = S₁ + 1)
    (hR₂_def : R₂ = 262144 * d * h_eff)
    (hq_def : q_deg = 262144 * d + 1)
    (hDU_def : D_U = L * S₁ + d)
    (hM₀_def : M₀ = K * L * d * (4 * K * L) ^ T * S ^ K)
    (hBc_def : B_c = Nat.ceil (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)) + 1)
    (c : Fin K × Fin L × Fin d → ℤ)
    (hc_ne : ∃ p, c p ≠ 0)
    (hc_bd : ∀ p, (c p).natAbs ≤ B_c)
    (hsmall : ‖Polynomial.aeval (Complex.exp 1) Q‖ < (1 / 2 : ℝ) ^ (200 * m * S * T))
    (hvanish : ∀ s < S₁, ∀ t < T, Q ∣ derivEvalPolyE c t s) : False := by
  have hQ_ne : Q ≠ 0 := fun h0 => by simp [h0] at hQ_deg
  have hd1 : 1 ≤ d := hd_def ▸ hQ_deg
  have hh1024 : 1024 ≤ h_eff := by rw [hh_def]; omega
  have hd_le_heff : d ≤ h_eff := by
    have hH_nn : (0 : ℝ) ≤ (polyNorm Q : ℝ) := Nat.cast_nonneg _
    have hlog_nn : 0 ≤ Real.log ((polyNorm Q : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h1 : (d : ℝ) ≤ Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ) := by linarith
    have h2 : (d : ℝ) ≤ (h_eff : ℝ) := by
      have hceil := Nat.le_ceil (Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ))
      have hle : Nat.ceil (Real.log ((polyNorm Q : ℝ) + 2) + (d : ℝ)) ≤ h_eff := by rw [hh_def]; omega
      exact h1.trans (hceil.trans (Nat.cast_le.mpr hle))
    exact_mod_cast h2
  obtain ⟨hm10, _, _, hd_lt, hKL_eq, _, _, _, _, _, _, h4L_pow, _, h6S₁_pow, _, _, _, _,
      hKL_pow, _, _, _, _, _, _, _, htij, _, hS₁2, h4S₁, _, _, _⟩ :=
    cijsouw_nat_bounds hd1 hh1024 hd_le_heff hm_def hS_def hL_def hT_def hK_def hS₁_def hr_def hR₂_def hq_def hDU_def
  have hBc_all := cijsouw_Bc_and_eval_bounds hQ_ne hQ_deg hd_def hh_def hm_def hS_def hL_def hT_def hK_def
    hS₁_def hr_def hR₂_def hq_def hDU_def hM₀_def hBc_def
  have hBc_le : B_c ≤ 2 ^ (32 * m * T) := hBc_all.1
  obtain ⟨_, hdvd_deriv, _⟩ := hBc_all.2 c hc_bd
  have hdh_pos : 1 ≤ d * h_eff := Nat.mul_pos hd1 (by omega)
  have hT1 : 1 ≤ T := by
    rw [hT_def]
    calc 1 ≤ 4194304 * (d * h_eff) := by omega
      _ = 4194304 * d * h_eff := by ring
  have hK1 : 1 ≤ K := by rw [hK_def]; omega
  have hL1 : 1 ≤ L := by rw [hL_def]; omega
  have hS1 : 1 ≤ S := by rw [hS_def]; omega
  have hS₁1 : 1 ≤ S₁ := by rw [hS₁_def]; exact Nat.mul_pos (by omega) hS1
  have hr₀ : (1 : ℝ) ≤ (S₁ : ℝ) := by exact_mod_cast hS₁1
  obtain ⟨k₀, l₀, zStar, hzStar_mem, hP_ne, hP_deg, hzStar_max, hP_low⟩ :=
    diffList_annihilator_lower_bound_E hK1 hL1 hd1 hr₀ c hc_ne
  let P : Polynomial ℤ := coeffPolyZ c k₀ l₀
  have hP_deg' : P.natDegree < d := hP_deg
  let M : ℝ := ‖auxExpFunE c zStar‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (P.map (Int.castRingHom ℚ)) := by
    apply hQ_irr.coprime_iff_not_dvd.mpr
    intro hdvd
    have hP_Q_ne : P.map (Int.castRingHom ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hP_Q_ne
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective P] at hdeg_le
    rw [← hd_def] at hdeg_le
    omega
  -- Apply Turán–Tijdeman growth bound on sphere 0 S₁ to sphere 0 (5 * S₁).
  let lam : ℕ → ℂ := fun i =>
    (expPolyOpList (fun l : Fin L => (l.1 : ℂ)) (fun _ => K - 1)).getD i 0
  have hode : diffOp lam (L * K) (auxExpFunE c) = 0 := diffOp_auxExpFunE_eq_zero hK1 c
  have hΩ : ∀ i < L * K, ‖lam i‖ ≤ (L : ℝ) := by
    intro i _
    refine norm_getD_expPolyOpList_le _ _ (Nat.cast_nonneg L) (fun l => ?_) i
    rw [Complex.norm_natCast]
    exact_mod_cast l.2.le
  have hsphere_r : ∀ z ∈ Metric.sphere (0 : ℂ) (S₁ : ℝ), ‖auxExpFunE c z‖ ≤ M :=
    fun z hz => hzStar_max z (Metric.sphere_subset_closedBall hz)
  have hcircle_5S₁ : ∀ w : ℂ, ‖w‖ = 5 * (S₁ : ℝ) →
      ‖auxExpFunE c w‖ ≤ M * (5 : ℝ) ^ (L * K) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) :=
    fun w hw => turan_tijdeman_growth_bound (differentiable_auxExpFunE c) hode
      (Nat.cast_nonneg L) (by positivity) hM_nn hΩ hsphere_r hw.le
  let ε : ℝ := (2 : ℝ) ^ (52 * m * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖
  have hderiv : ∀ s < S₁, ∀ t < T, ‖iteratedDeriv t (auxExpFunE c) (s : ℂ)‖ ≤ ε :=
    fun s hs t ht => hdvd_deriv t ht s hs.le (hvanish s hs t ht)
  have hzStar_norm : ‖zStar‖ ≤ (S₁ : ℝ) := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hzStar_mem
  have hschwarz := approx_schwarz_interpolation_bound_mult_radius (differentiable_auxExpFunE c)
    hS₁1 hT1 le_rfl (by linarith) (by positivity) (by positivity) hderiv hcircle_5S₁ hzStar_norm
  have hratio_eq : (2 * (S₁ : ℝ)) / (5 * (S₁ : ℝ) - (S₁ : ℝ)) = 1 / 2 := by
    have hS₁_ne : (S₁ : ℝ) ≠ 0 := by positivity
    field_simp [hS₁_ne]; ring
  rw [hratio_eq] at hschwarz
  have hgrowth_cancel : (5 : ℝ) ^ (L * K) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) * (1 / 2 : ℝ) ^ (S₁ * T) ≤ 1 / 2 := by
    have h5 : (5 : ℝ) ^ (L * K) ≤ (2 : ℝ) ^ (3 * (L * K)) := by
      calc (5 : ℝ) ^ (L * K) ≤ ((2 : ℝ) ^ 3) ^ (L * K) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (2 : ℝ) ^ (3 * (L * K)) := by rw [← pow_mul]
    have hexp : Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) ≤ (2 : ℝ) ^ (12 * S₁ * L) := by
      have h1 : 6 * (S₁ : ℝ) * (L : ℝ) = ((6 * S₁ * L : ℕ) : ℝ) := by push_cast; ring
      rw [h1]
      refine (exp_nat_le_two_pow (6 * S₁ * L)).trans ?_
      rw [show 2 * (6 * S₁ * L) = 12 * S₁ * L by ring]
    have hKL_ST : 3 * (L * K) = 9 * S * T := by rw [mul_comm L K, hKL_eq]; ring
    calc (5 : ℝ) ^ (L * K) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) * (1 / 2 : ℝ) ^ (S₁ * T)
        ≤ ((2 : ℝ) ^ (9 * S * T) * (2 : ℝ) ^ (12 * S₁ * L)) * (1 / 2 : ℝ) ^ (S₁ * T) := by
          rw [← hKL_ST]; gcongr
      _ = (2 : ℝ) ^ (9 * S * T + 12 * S₁ * L) * (1 / 2 : ℝ) ^ (S₁ * T) := by rw [← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 1 := two_pow_mul_half_pow_le htij
      _ = 1 / 2 := by norm_num
  have hM_le : M ≤ 4 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T) := by
    have hfirst : M * (5 : ℝ) ^ (L * K) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) * (1 / 2 : ℝ) ^ (S₁ * T) ≤
        1 / 2 * M := by
      calc M * (5 : ℝ) ^ (L * K) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) * (1 / 2 : ℝ) ^ (S₁ * T)
          = M * ((5 : ℝ) ^ (L * K) * Real.exp (6 * (S₁ : ℝ) * (L : ℝ)) * (1 / 2 : ℝ) ^ (S₁ * T)) := by ring
        _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hgrowth_cancel hM_nn
        _ = 1 / 2 * M := by ring
    have h56 : 5 * (S₁ : ℝ) + (S₁ : ℝ) = 6 * (S₁ : ℝ) := by ring
    change M ≤ _ at hschwarz
    rw [h56] at hschwarz
    linarith
  have h4L_powK : (4 * (L : ℝ)) ^ (K * L) ≤ (2 : ℝ) ^ (9 * m * S * T) := by
    have h1 : (4 * (L : ℝ)) ≤ (2 : ℝ) ^ (3 * m) := by exact_mod_cast h4L_pow
    calc (4 * (L : ℝ)) ^ (K * L) ≤ ((2 : ℝ) ^ (3 * m)) ^ (3 * S * T) := by
          rw [hKL_eq]; exact pow_le_pow_left₀ (by positivity) h1 _
      _ = (2 : ℝ) ^ (9 * m * S * T) := by rw [← pow_mul]; congr 1; ring
  have hKL_fac : ((K * L).factorial : ℝ) ≤ (2 : ℝ) ^ (21 * m * S * T) := by
    have h1 : (K * L).factorial ≤ (K * L) ^ (K * L) := factorial_le_pow_self (K * L)
    have h2 : (K * L) ^ (K * L) ≤ (2 ^ (7 * m)) ^ (3 * S * T) := by
      calc (K * L) ^ (K * L) = (K * L) ^ (3 * S * T) := by rw [hKL_eq]
        _ ≤ (2 ^ (7 * m)) ^ (3 * S * T) := Nat.pow_le_pow_left hKL_pow _
    have h3 : (K * L).factorial ≤ 2 ^ (21 * m * S * T) :=
      h1.trans (h2.trans_eq (by rw [← pow_mul]; congr 1; ring))
    exact_mod_cast h3
  have hP_eval_le : ‖Polynomial.aeval (Complex.exp 1) P‖ ≤
      (2 : ℝ) ^ (85 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
    have h4S₁_R : 4 * (S₁ : ℝ) ≤ (2 : ℝ) ^ (m * S * T) := by exact_mod_cast h4S₁
    have hε_le : ε ≤ (2 : ℝ) ^ (m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
      have h52_S : 52 ≤ S := by rw [hS_def]; omega
      have h1 : 52 * m * T ≤ m * S * T := by
        calc 52 * m * T = 52 * (m * T) := by ring
          _ ≤ S * (m * T) := Nat.mul_le_mul_right _ h52_S
          _ = m * S * T := by ring
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h1) (norm_nonneg _)
    have h2_S₁2 : (2 : ℝ) ^ ((S₁ + 2) * T) ≤ (2 : ℝ) ^ (2 * m * S * T) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h1 : (S₁ + 2) * T ≤ 17 * S * T := by
        calc (S₁ + 2) * T ≤ (17 * S) * T := Nat.mul_le_mul_right T hS₁2
          _ = 17 * S * T := by ring
      have h2 : 17 ≤ 2 * m := by omega
      calc (S₁ + 2) * T ≤ 17 * (S * T) := by linarith
        _ ≤ (2 * m) * (S * T) := Nat.mul_le_mul_right (S * T) h2
        _ = 2 * m * S * T := by ring
    have h6_S₁2 : (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T) ≤ (2 : ℝ) ^ (51 * m * S * T) := by
      have h6S₁_R : 6 * (S₁ : ℝ) ≤ (2 : ℝ) ^ (3 * m) := by exact_mod_cast h6S₁_pow
      have hS₁2_le : (S₁ + 2) * T ≤ 17 * S * T := by
        calc (S₁ + 2) * T ≤ (17 * S) * T := Nat.mul_le_mul_right T hS₁2
          _ = 17 * S * T := by ring
      calc (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T) ≤ ((2 : ℝ) ^ (3 * m)) ^ ((S₁ + 2) * T) :=
            pow_le_pow_left₀ (by positivity) h6S₁_R _
        _ = (2 : ℝ) ^ (3 * m * ((S₁ + 2) * T)) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (3 * m * (17 * S * T)) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hS₁2_le)
        _ = (2 : ℝ) ^ (51 * m * S * T) := by congr 1; ring
    have hM_bound : M ≤ (2 : ℝ) ^ (55 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
      calc M ≤ 4 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T) := hM_le
        _ = (4 * (S₁ : ℝ)) * ε * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T) := by ring
        _ ≤ (2 : ℝ) ^ (m * S * T) * ((2 : ℝ) ^ (m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖) *
              (2 : ℝ) ^ (2 * m * S * T) * (2 : ℝ) ^ (51 * m * S * T) := by gcongr
        _ = ((2 : ℝ) ^ (m * S * T) * (2 : ℝ) ^ (m * S * T) * (2 : ℝ) ^ (2 * m * S * T) *
              (2 : ℝ) ^ (51 * m * S * T)) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by ring
        _ = (2 : ℝ) ^ (55 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
            rw [← pow_add, ← pow_add, ← pow_add,
              show m * S * T + m * S * T + 2 * m * S * T + 51 * m * S * T = 55 * m * S * T by ring]
    calc ‖Polynomial.aeval (Complex.exp 1) P‖
        ≤ (4 * (L : ℝ)) ^ (K * L) * ((K * L).factorial : ℝ) * M := hP_low
      _ ≤ (2 : ℝ) ^ (9 * m * S * T) * (2 : ℝ) ^ (21 * m * S * T) *
            ((2 : ℝ) ^ (55 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖) := by gcongr
      _ = ((2 : ℝ) ^ (9 * m * S * T) * (2 : ℝ) ^ (21 * m * S * T) * (2 : ℝ) ^ (55 * m * S * T)) *
            ‖Polynomial.aeval (Complex.exp 1) Q‖ := by ring
      _ = (2 : ℝ) ^ (85 * m * S * T) * ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
          rw [← pow_add, ← pow_add,
            show 9 * m * S * T + 21 * m * S * T + 55 * m * S * T = 85 * m * S * T by ring]
  -- Bound resultant prefactors for (Q, P).
  have hQ_l2 : polyL2 (Q.map (Int.castRingHom ℂ)) d ≤ (2 : ℝ) ^ (2 * h_eff) := by
    have hh_Q : h_eff = Nat.ceil (Real.log ((polyNorm Q : ℝ) + 2) + (Q.natDegree : ℝ)) + 1024 := by
      rw [← hd_def]; exact hh_def
    rw [hd_def, hh_Q]
    exact polyL2_map_le_two_pow hQ_ne
  have hmT_ge_m : m ≤ m * T := Nat.le_mul_of_pos_right m hT1
  have hm_plus_1_le_mT : m + 1 ≤ m * T := by
    have h1 : 10 + 1 ≤ 10 * 2 := by norm_num
    have hT2 : 2 ≤ T := by
      rw [hT_def]
      calc 2 ≤ 4194304 * (d * h_eff) := by omega
        _ = 4194304 * d * h_eff := by ring
    calc m + 1 ≤ 2 * m := by omega
      _ = m * 2 := by ring
      _ ≤ m * T := Nat.mul_le_mul_left m hT2
  have hP_l2 : polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ≤ (2 : ℝ) ^ (33 * m * T) := by
    have h1 := polyL2_map_le_polyLen P P.natDegree
    have h2 : polyLen P ≤ d * B_c := polyLen_coeffPolyZ_le c hc_bd k₀ l₀
    have hd_mT : d ≤ 2 ^ (m * T) :=
      hd_lt.le.trans (Nat.pow_le_pow_right (by norm_num) hm_plus_1_le_mT)
    have h3 : polyLen P ≤ 2 ^ (33 * m * T) := by
      calc polyLen P ≤ d * B_c := h2
        _ ≤ 2 ^ (m * T) * 2 ^ (32 * m * T) := Nat.mul_le_mul hd_mT hBc_le
        _ = 2 ^ (33 * m * T) := by rw [← pow_add, show m * T + 32 * m * T = 33 * m * T by ring]
    exact h1.trans (by exact_mod_cast h3)
  have he_le4 : max 1 ‖Complex.exp 1‖ ≤ (2 : ℝ) ^ 2 := by
    have h1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by simp
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
    exact max_le (by norm_num) (by linarith [Real.exp_one_lt_d9])
  have hd_mT : (d : ℝ) ≤ (2 : ℝ) ^ (m * T) := by
    have h1 : d ≤ 2 ^ (m * T) :=
      hd_lt.le.trans (Nat.pow_le_pow_right (by norm_num) hm_plus_1_le_mT)
    exact_mod_cast h1
  have h2d_le_mT : 2 * d ≤ m * T := by
    have h1 : 2 * d ≤ T := by
      rw [hT_def]
      calc 2 * d ≤ (4194304 * h_eff) * d := Nat.mul_le_mul_right d (by omega)
        _ = 4194304 * d * h_eff := by ring
    exact h1.trans (Nat.le_mul_of_pos_left T (by omega))
  have h2dheff_le_mT : 2 * d * h_eff ≤ m * T := by
    have h1 : 2 * d * h_eff ≤ T := by
      rw [hT_def]
      calc 2 * d * h_eff = 2 * (d * h_eff) := by ring
        _ ≤ 4194304 * (d * h_eff) := Nat.mul_le_mul_right _ (by omega)
        _ = 4194304 * d * h_eff := by ring
    exact h1.trans (Nat.le_mul_of_pos_left T (by omega))
  have hpow_max_d : ∀ n ≤ d, (max 1 ‖Complex.exp 1‖) ^ n ≤ (2 : ℝ) ^ (m * T) := by
    intro n hn
    calc (max 1 ‖Complex.exp 1‖) ^ n ≤ ((2 : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (by positivity) he_le4 n
      _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (2 : ℝ) ^ (m * T) := pow_le_pow_right₀ (by norm_num) h2d_le_mT
  have hQ_l2_pow : ∀ n ≤ d, (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ n ≤ (2 : ℝ) ^ (m * T) := by
    intro n hn
    have hnn : 0 ≤ polyL2 (Q.map (Int.castRingHom ℂ)) d := polyL2_nonneg _ _
    calc (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ n ≤ ((2 : ℝ) ^ (2 * h_eff)) ^ n :=
          pow_le_pow_left₀ hnn hQ_l2 n
      _ = (2 : ℝ) ^ (2 * h_eff * n) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * d * h_eff) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          calc 2 * h_eff * n ≤ 2 * h_eff * d := Nat.mul_le_mul_left _ hn
            _ = 2 * d * h_eff := by ring
      _ ≤ (2 : ℝ) ^ (m * T) := pow_le_pow_right₀ (by norm_num) h2dheff_le_mT
  have hP_l2_pow : ∀ n ≤ d, (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ n ≤
      (2 : ℝ) ^ (33 * d * m * T) := by
    intro n hn
    have hnn : 0 ≤ polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree := polyL2_nonneg _ _
    calc (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ n
        ≤ ((2 : ℝ) ^ (33 * m * T)) ^ n := pow_le_pow_left₀ hnn hP_l2 n
      _ = (2 : ℝ) ^ (33 * m * T * n) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (33 * d * m * T) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          calc 33 * m * T * n ≤ 33 * m * T * d := Nat.mul_le_mul_left _ hn
            _ = 33 * d * m * T := by ring
  have h36_le_mST : (2 : ℝ) ^ (36 * d * m * T) ≤ (2 : ℝ) ^ (m * S * T) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    have h36_S : 36 * d ≤ S := by rw [hS_def]; omega
    calc 36 * d * m * T = (36 * d) * (m * T) := by ring
      _ ≤ S * (m * T) := Nat.mul_le_mul_right _ h36_S
      _ = m * S * T := by ring
  have hmT_le_dmT : (2 : ℝ) ^ (m * T) ≤ (2 : ℝ) ^ (d * m * T) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    calc m * T = 1 * (m * T) := (one_mul _).symm
      _ ≤ d * (m * T) := Nat.mul_le_mul_right _ hd1
      _ = d * m * T := by ring
  have hpref : ∀ (degA exp1 exp2 exp3 : ℕ), degA ≤ d → exp1 ≤ d → exp2 ≤ d → exp3 ≤ d →
      (degA : ℝ) * (max 1 ‖Complex.exp 1‖) ^ exp1 *
        (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ exp2 *
        (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ exp3 ≤ (2 : ℝ) ^ (m * S * T) := by
    intro degA exp1 exp2 exp3 hA h1 h2 h3
    have hdeg_R : (degA : ℝ) ≤ (2 : ℝ) ^ (d * m * T) :=
      (by exact_mod_cast hA : (degA : ℝ) ≤ (d : ℝ)).trans (hd_mT.trans hmT_le_dmT)
    have hE1 : (max 1 ‖Complex.exp 1‖) ^ exp1 ≤ (2 : ℝ) ^ (d * m * T) :=
      (hpow_max_d exp1 h1).trans hmT_le_dmT
    have hE2 : (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ exp2 ≤ (2 : ℝ) ^ (d * m * T) :=
      (hQ_l2_pow exp2 h2).trans hmT_le_dmT
    have hE3 : (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ exp3 ≤ (2 : ℝ) ^ (33 * d * m * T) :=
      hP_l2_pow exp3 h3
    have hnn1 : 0 ≤ (max 1 ‖Complex.exp 1‖) ^ exp1 := by positivity
    have hnn2 : 0 ≤ (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ exp2 := pow_nonneg (polyL2_nonneg _ _) _
    have hnn3 : 0 ≤ (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ exp3 := pow_nonneg (polyL2_nonneg _ _) _
    calc (degA : ℝ) * (max 1 ‖Complex.exp 1‖) ^ exp1 *
          (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ exp2 *
          (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ exp3
        ≤ (2 : ℝ) ^ (d * m * T) * (2 : ℝ) ^ (d * m * T) * (2 : ℝ) ^ (d * m * T) *
            (2 : ℝ) ^ (33 * d * m * T) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hdeg_R hE1 hnn1 (by positivity))
            hE2 hnn2 (by positivity)) hE3 hnn3 (by positivity)
      _ = (2 : ℝ) ^ (36 * d * m * T) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (m * S * T) := h36_le_mST
  have hmST1 : 1 ≤ m * S * T := Nat.mul_pos (Nat.mul_pos (by omega) hS1) hT1
  have hmST_200 : m * S * T + 2 ≤ 200 * m * S * T := by
    have : 1 * (m * S * T) + 2 ≤ 200 * (m * S * T) := by omega
    linarith
  have h86_200 : 86 * m * S * T + 2 ≤ 200 * m * S * T := by
    have : 86 * (m * S * T) + 2 ≤ 200 * (m * S * T) := by omega
    linarith
  have hterm1 : (P.natDegree : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (P.natDegree - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ (P.natDegree - 1) *
      (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ d *
      ‖Polynomial.aeval (Complex.exp 1) Q‖ ≤ 1 / 4 := by
    have hp := hpref P.natDegree (P.natDegree - 1) (P.natDegree - 1) d hP_deg'.le (by omega) (by omega) le_rfl
    calc _ ≤ (2 : ℝ) ^ (m * S * T) * (1 / 2 : ℝ) ^ (200 * m * S * T) :=
          mul_le_mul hp hsmall.le (norm_nonneg _) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le hmST_200
      _ = 1 / 4 := by norm_num
  have hterm2 : (d : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (d - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ P.natDegree *
      (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (d - 1) *
      ‖Polynomial.aeval (Complex.exp 1) P‖ ≤ 1 / 4 := by
    have hp := hpref d (d - 1) P.natDegree (d - 1) le_rfl (by omega) hP_deg'.le (by omega)
    calc _ ≤ (2 : ℝ) ^ (m * S * T) * ((2 : ℝ) ^ (85 * m * S * T) * (1 / 2 : ℝ) ^ (200 * m * S * T)) :=
          mul_le_mul hp
            (mul_le_mul_of_nonneg_left hsmall.le (by positivity) |>.trans'
              (by simpa [mul_assoc] using hP_eval_le))
            (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (86 * m * S * T) * (1 / 2 : ℝ) ^ (200 * m * S * T) := by
          rw [← mul_assoc, ← pow_add, show m * S * T + 85 * m * S * T = 86 * m * S * T by ring]
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le h86_200
      _ = 1 / 4 := by norm_num
  have hsum_lt : (P.natDegree : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (P.natDegree - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ (P.natDegree - 1) *
      (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ d *
      ‖Polynomial.aeval (Complex.exp 1) Q‖ +
      (d : ℝ) * (max 1 ‖Complex.exp 1‖) ^ (d - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) d) ^ P.natDegree *
      (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (d - 1) *
      ‖Polynomial.aeval (Complex.exp 1) P‖ < 1 := by
    linarith
  rw [hd_def] at hsum_lt
  exact (two_poly_elimination_not_isCoprime (by omega : 0 < Q.natDegree + P.natDegree)
    (Complex.exp 1) hsum_lt) hcop

private theorem irreducible_cijsouw_e_measure_core_opaque
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) (hQ_deg : 1 ≤ Q.natDegree)
    {h_eff m S L T K S₁ r_rad R₂ q_deg D_U M₀ B_c : ℕ}
    (hh_def : h_eff = Nat.ceil (Real.log ((polyNorm Q : ℝ) + 2) + (Q.natDegree : ℝ)) + 1024)
    (hm_def : m = Nat.log 2 h_eff)
    (hS_def : S = 512 * Q.natDegree)
    (hL_def : L = 512 * Q.natDegree)
    (hT_def : T = 4194304 * Q.natDegree * h_eff)
    (hK_def : K = 3 * T)
    (hS₁_def : S₁ = 16 * S)
    (hr_def : r_rad = S₁ + 1)
    (hR₂_def : R₂ = 262144 * Q.natDegree * h_eff)
    (hq_def : q_deg = 262144 * Q.natDegree + 1)
    (hDU_def : D_U = L * S₁ + Q.natDegree)
    (hM₀_def : M₀ = K * L * Q.natDegree * (4 * K * L) ^ T * S ^ K)
    (hBc_def : B_c = Nat.ceil (((8 * M₀ : ℕ) : ℝ) ^ 2 * (polyMahlerInt Q) ^ (2 * q_deg)) + 1) :
    ((1 / 2 : ℝ) ^ (200 * m * S * T)) ≤ ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
  by_contra hlt
  push Not at hlt
  have hh1024 : 1024 ≤ h_eff := by rw [hh_def]; omega
  have hd_le_heff : Q.natDegree ≤ h_eff := by
    have hH_nn : (0 : ℝ) ≤ (polyNorm Q : ℝ) := Nat.cast_nonneg _
    have hlog_nn : 0 ≤ Real.log ((polyNorm Q : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h1 : (Q.natDegree : ℝ) ≤ Real.log ((polyNorm Q : ℝ) + 2) + (Q.natDegree : ℝ) := by linarith
    have h2 : (Q.natDegree : ℝ) ≤ (h_eff : ℝ) := by
      have hceil := Nat.le_ceil (Real.log ((polyNorm Q : ℝ) + 2) + (Q.natDegree : ℝ))
      have hle : Nat.ceil (Real.log ((polyNorm Q : ℝ) + 2) + (Q.natDegree : ℝ)) ≤ h_eff := by
        rw [hh_def]; omega
      exact h1.trans (hceil.trans (Nat.cast_le.mpr hle))
    exact_mod_cast h2
  obtain ⟨_, _, _, _, hKL, hdeg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    cijsouw_nat_bounds hQ_deg hh1024 hd_le_heff hm_def hS_def hL_def hT_def hK_def hS₁_def hr_def hR₂_def hq_def hDU_def
  have hdh_pos : 1 ≤ Q.natDegree * h_eff := Nat.mul_pos hQ_deg (by omega)
  have hT1 : 1 ≤ T := by
    rw [hT_def]
    calc 1 ≤ 4194304 * (Q.natDegree * h_eff) := by omega
      _ = 4194304 * Q.natDegree * h_eff := by ring
  have hK1 : 1 ≤ K := by rw [hK_def]; omega
  have hL1 : 1 ≤ L := by rw [hL_def]; omega
  have hS1 : 1 ≤ S := by rw [hS_def]; omega
  obtain ⟨c, hc_ne, hc_bd, hvanish_S⟩ :=
    conjugate_pigeonhole_siegel_alpha hQ_prim hQ_irr hQ_deg hK1 hL1 hS1 hT1 hKL hdeg
  rw [← hM₀_def, ← hBc_def] at hc_bd
  by_cases hex : ∃ s₁ < S₁, ∃ t₁ < T, ¬ Q ∣ derivEvalPolyE c t₁ s₁
  · exact cijsouw_case1 hQ_prim hQ_irr hQ_deg rfl hh_def hm_def hS_def hL_def hT_def hK_def
      hS₁_def hr_def hR₂_def hq_def hDU_def hM₀_def hBc_def c hc_bd hlt hvanish_S hex
  · push Not at hex
    exact cijsouw_case2 hQ_prim hQ_irr hQ_deg rfl hh_def hm_def hS_def hL_def hT_def hK_def
      hS₁_def hr_def hR₂_def hq_def hDU_def hM₀_def hBc_def c hc_ne hc_bd hlt hex

/-- **Core Cijsouw–Tijdeman Dyadic Transcendence Measure for `e` on Primitive Irreducible `Q`:**
`(1 / 2) ^ (200 * m * S * T) ≤ ‖Q(e)‖` with `S = 512 * d`, `T = 2^22 * d * h_eff`,
`m = ⌊log₂ h_eff⌋`, giving exact degree dependence `O(d^2 * h_eff * log h_eff)`. -/
theorem irreducible_cijsouw_e_measure_core {Q : Polynomial ℤ}
    (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) :
    let d : ℕ := Q.natDegree
    let H : ℕ := polyNorm Q
    let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 1024
    let m : ℕ := Nat.log 2 h_eff
    let S : ℕ := 512 * d
    let T : ℕ := 4194304 * d * h_eff
    ((1 / 2 : ℝ) ^ (200 * m * S * T)) ≤ ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
  intro d H h_eff m S T
  exact irreducible_cijsouw_e_measure_core_opaque hQ_prim hQ_irr hQ_deg
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Sharp `polySizeInt` Measure on Primitive Irreducible `Q` (`A = 2, B = 1`):** -/
theorem irreducible_cijsouw_e_measure_polySizeInt {Q : Polynomial ℤ}
    (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) :
    Real.exp (-(429496729600 * 6174 : ℝ) * (Q.natDegree : ℝ) ^ 2 *
        Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100) * polySizeInt Q) ≤
      ‖Polynomial.aeval (Complex.exp 1) Q‖ := by
  have hQ_ne : Q ≠ 0 := fun h0 => by simp [h0] at hQ_deg
  let d : ℕ := Q.natDegree
  let H : ℕ := polyNorm Q
  let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 1024
  let m : ℕ := Nat.log 2 h_eff
  have hcore := irreducible_cijsouw_e_measure_core hQ_prim hQ_irr hQ_deg
  change ((1 / 2 : ℝ) ^ (200 * m * (512 * d) * (4194304 * d * h_eff))) ≤
    ‖Polynomial.aeval (Complex.exp 1) Q‖ at hcore
  let t : ℝ := polySizeInt Q
  have ht1 : (1 : ℝ) ≤ t := one_le_polySizeInt_of_pos_deg hQ_deg
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hQ_deg
  have hd_le_t : (d : ℝ) ≤ t := natDegree_le_polySizeInt_of_ne_zero hQ_ne
  have hH_exp : (H : ℝ) ≤ Real.exp t := polyNorm_le_exp_polySizeInt hQ_ne
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hlogH2_nn : 0 ≤ Real.log ((H : ℝ) + 2) := Real.log_nonneg (by linarith only [hH_nn])
  have h3_exp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h4 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [sq_nonneg (Real.exp 1 - 5 / 2)]
  have hlogH2_le : Real.log ((H : ℝ) + 2) ≤ 3 * t := by
    have h1_expt : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp (by linarith only [ht1])
    have hH2_le_3exp : (H : ℝ) + 2 ≤ 3 * Real.exp t := by linarith only [hH_exp, h1_expt]
    have h3exp_le : 3 * Real.exp t ≤ Real.exp (3 * t) := by
      calc 3 * Real.exp t ≤ Real.exp 2 * Real.exp t :=
            mul_le_mul_of_nonneg_right h3_exp2 (Real.exp_pos t).le
        _ = Real.exp (2 + t) := (Real.exp_add 2 t).symm
        _ ≤ Real.exp (3 * t) := Real.exp_le_exp.mpr (by linarith only [ht1])
    rw [← Real.log_exp (3 * t)]
    exact Real.log_le_log (by linarith only [hH_nn]) (hH2_le_3exp.trans h3exp_le)
  have h_eff_le : (h_eff : ℝ) ≤ 1029 * t := by
    have h0 : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := add_nonneg hlogH2_nn (Nat.cast_nonneg d)
    have hc := Nat.ceil_lt_add_one h0
    have heff_lt : (h_eff : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) + 1025 := by
      dsimp only [h_eff]; push_cast; linarith only [hc]
    linarith only [heff_lt, hlogH2_le, hd_le_t, ht1]
  let X : ℝ := (d : ℝ) * t + 100
  have hX_ge : (101 : ℝ) ≤ X := by
    have hdt : 1 ≤ (d : ℝ) * t := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (d : ℝ) * t := mul_le_mul hd1 ht1 zero_le_one (by linarith only [hd1])
    dsimp only [X]; linarith only [hdt]
  have hm_le : (m : ℝ) ≤ 6 * Real.log X := by
    have h2m_le : (2 : ℝ) ^ m ≤ (h_eff : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by dsimp only [h_eff]; omega)
    have ht_le_X : t ≤ X := by
      have h1 : t ≤ (d : ℝ) * t := le_mul_of_one_le_left (by linarith only [ht1]) hd1
      dsimp only [X]; linarith only [h1]
    have h_eff_X3 : (h_eff : ℝ) ≤ X ^ 3 := by
      have h1029 : (1029 : ℝ) ≤ X ^ 2 := by nlinarith only [hX_ge]
      calc (h_eff : ℝ) ≤ 1029 * t := h_eff_le
        _ ≤ X ^ 2 * X := mul_le_mul h1029 ht_le_X (by linarith only [ht1]) (by positivity)
        _ = X ^ 3 := by ring
    have h2m_X3 : (2 : ℝ) ^ m ≤ X ^ 3 := h2m_le.trans h_eff_X3
    have hlog_cmp := Real.log_le_log (by positivity) h2m_X3
    rw [Real.log_pow, Real.log_pow] at hlog_cmp
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith only [h]
    have hm_cast : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h3_cast : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3_cast] at hlog_cmp
    calc (m : ℝ) = 2 * ((m : ℝ) * (1 / 2)) := by ring
      _ ≤ 2 * ((m : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2_half hm_cast) (by norm_num)
      _ ≤ 2 * (3 * Real.log X) := mul_le_mul_of_nonneg_left hlog_cmp (by norm_num)
      _ = 6 * Real.log X := by ring
  have hexp_half : Real.exp (-(200 * m * (512 * d) * (4194304 * d * h_eff) : ℕ)) ≤
      (1 / 2 : ℝ) ^ (200 * m * (512 * d) * (4194304 * d * h_eff)) := by
    have hexp_m1 : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      exact (inv_anti₀ (by norm_num) h2e).trans (by norm_num)
    have h1 : Real.exp (-(200 * m * (512 * d) * (4194304 * d * h_eff) : ℕ)) =
        (Real.exp (-1 : ℝ)) ^ (200 * m * (512 * d) * (4194304 * d * h_eff)) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_m1 _
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith only [hX_ge])
  have h_N_le : ((200 * m * (512 * d) * (4194304 * d * h_eff) : ℕ) : ℝ) ≤
      (429496729600 * 6174 : ℝ) * (d : ℝ) ^ 2 * Real.log X * t := by
    have hmh_le : (m : ℝ) * (h_eff : ℝ) ≤ 6174 * (Real.log X * t) := by
      have h1 := mul_le_mul hm_le h_eff_le (Nat.cast_nonneg h_eff) (by positivity)
      linarith only [h1]
    have hcast : ((200 * m * (512 * d) * (4194304 * d * h_eff) : ℕ) : ℝ) =
        429496729600 * (d : ℝ) ^ 2 * ((m : ℝ) * (h_eff : ℝ)) := by
      push_cast; ring
    rw [hcast]
    calc 429496729600 * (d : ℝ) ^ 2 * ((m : ℝ) * (h_eff : ℝ))
        ≤ 429496729600 * (d : ℝ) ^ 2 * (6174 * (Real.log X * t)) :=
          mul_le_mul_of_nonneg_left hmh_le (by positivity)
      _ = (429496729600 * 6174 : ℝ) * (d : ℝ) ^ 2 * Real.log X * t := by ring
  exact ((Real.exp_le_exp.mpr (by linarith only [h_N_le])).trans hexp_half).trans hcore

private theorem primitive_cijsouw_e_measure_polySizeInt (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (h_irr : ∀ Q : Polynomial ℤ, Q.IsPrimitive → 1 ≤ Q.natDegree →
      Irreducible (Q.map (Int.castRingHom ℚ)) →
      Real.exp (-C₀ * (Q.natDegree : ℝ) ^ 2 *
          Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100) * polySizeInt Q) ≤
        ‖Polynomial.aeval (Complex.exp 1) Q‖) :
    ∀ n : ℕ, ∀ F : Polynomial ℤ, F.natDegree = n → F.IsPrimitive → 1 ≤ F.natDegree →
      Real.exp (-C₀ * (F.natDegree : ℝ) ^ 2 *
          Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) * polySizeInt F) ≤
        ‖Polynomial.aeval (Complex.exp 1) F‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hFn hF_prim hF_deg
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hFB, -⟩ :=
      exists_primitive_irreducible_primary_split hF_prim hF_deg
    have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
    have hQpow_ne : Q ^ e ≠ 0 := pow_ne_zero e hQ_ne
    have hB_ne : B ≠ 0 := hB_prim.ne_zero
    let A : Polynomial ℤ := Q ^ e
    have hA_ne : A ≠ 0 := hQpow_ne
    have hFB_deg : F.natDegree = A.natDegree + B.natDegree := by
      rw [hFB, Polynomial.natDegree_mul hA_ne hB_ne]
    have hA_deg_eq : A.natDegree = e * Q.natDegree := by
      rw [Polynomial.natDegree_pow]
    have hQ_le_F : Q.natDegree ≤ F.natDegree := by
      have h1 : Q.natDegree ≤ e * Q.natDegree := Nat.le_mul_of_pos_left Q.natDegree he1
      omega
    have hB_le_F : B.natDegree ≤ F.natDegree := by omega
    have hF_sz : polySizeInt F = polySizeInt A + polySizeInt B := by
      rw [hFB, polySizeInt_mul hA_ne hB_ne]
    have hA_sz : polySizeInt A = (e : ℝ) * polySizeInt Q := polySizeInt_pow hQ_ne e
    have hQ_sz_nn : 0 ≤ polySizeInt Q := polySizeInt_nonneg_of_ne_zero hQ_ne
    have hB_sz_nn : 0 ≤ polySizeInt B := polySizeInt_nonneg_of_ne_zero hB_ne
    have hA_sz_nn : 0 ≤ polySizeInt A := polySizeInt_nonneg_of_ne_zero hA_ne
    have hQ_sz_le_F : polySizeInt Q ≤ polySizeInt F := by
      have hQ_le_A : polySizeInt Q ≤ polySizeInt A := by
        rw [hA_sz]
        have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
        exact le_mul_of_one_le_left hQ_sz_nn heR
      linarith only [hF_sz, hQ_le_A, hB_sz_nn]
    have hB_sz_le_F : polySizeInt B ≤ polySizeInt F := by
      linarith only [hF_sz, hA_sz_nn]
    have hmono : ∀ G : Polynomial ℤ, G.natDegree ≤ F.natDegree →
        polySizeInt G ≤ polySizeInt F → 0 ≤ polySizeInt G →
        (G.natDegree : ℝ) ^ 2 * Real.log ((G.natDegree : ℝ) * polySizeInt G + 100) ≤
          (F.natDegree : ℝ) ^ 2 * Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) := by
      intro G hG_deg hG_sz hGs0
      have hGd : (G.natDegree : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hG_deg
      have harg_le : (G.natDegree : ℝ) * polySizeInt G + 100 ≤
          (F.natDegree : ℝ) * polySizeInt F + 100 := by
        have hmul := mul_le_mul hGd hG_sz hGs0 (Nat.cast_nonneg F.natDegree)
        linarith only [hmul]
      have hprod_nn : 0 ≤ (G.natDegree : ℝ) * polySizeInt G :=
        mul_nonneg (Nat.cast_nonneg _) hGs0
      have hlogG_pos : 0 ≤ Real.log ((G.natDegree : ℝ) * polySizeInt G + 100) :=
        Real.log_nonneg (by linarith only [hprod_nn])
      have hlog_le : Real.log ((G.natDegree : ℝ) * polySizeInt G + 100) ≤
          Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) :=
        Real.log_le_log (by linarith only [hprod_nn]) harg_le
      exact mul_le_mul
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hGd 2)
        hlog_le hlogG_pos (pow_nonneg (Nat.cast_nonneg _) 2)
    have hA_low : Real.exp (-C₀ * (F.natDegree : ℝ) ^ 2 *
          Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) * polySizeInt A) ≤
        ‖Polynomial.aeval (Complex.exp 1) A‖ := by
      have hQ_low := h_irr Q hQ_prim hQ_deg hQ_irr
      have hpow : (Real.exp (-C₀ * (Q.natDegree : ℝ) ^ 2 *
            Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100) * polySizeInt Q)) ^ e ≤
          ‖Polynomial.aeval (Complex.exp 1) Q‖ ^ e :=
        pow_le_pow_left₀ (Real.exp_pos _).le hQ_low e
      rw [← Real.exp_nat_mul] at hpow
      have hpow_eq : (e : ℝ) * (-C₀ * (Q.natDegree : ℝ) ^ 2 *
            Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100) * polySizeInt Q) =
          -C₀ * (Q.natDegree : ℝ) ^ 2 *
            Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100) * polySizeInt A := by
        rw [hA_sz]; ring
      rw [hpow_eq, ← norm_pow, ← map_pow] at hpow
      have hpowA : Real.exp (-C₀ * (Q.natDegree : ℝ) ^ 2 *
            Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100) * polySizeInt A) ≤
          ‖Polynomial.aeval (Complex.exp 1) A‖ := hpow
      have hcoef := hmono Q hQ_le_F hQ_sz_le_F hQ_sz_nn
      have hexp_le : -C₀ * (F.natDegree : ℝ) ^ 2 *
            Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) * polySizeInt A ≤
          -C₀ * (Q.natDegree : ℝ) ^ 2 *
            Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100) * polySizeInt A := by
        have h1 : C₀ * ((Q.natDegree : ℝ) ^ 2 *
              Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ≤
            C₀ * ((F.natDegree : ℝ) ^ 2 *
              Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) :=
          mul_le_mul_of_nonneg_left hcoef hC₀
        have h2 := mul_le_mul_of_nonneg_right h1 hA_sz_nn
        linarith only [h2]
      exact (Real.exp_le_exp.mpr hexp_le).trans hpowA
    by_cases hB_deg0 : B.natDegree = 0
    · have hBC : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB_deg0
      have hBu : IsUnit (B.coeff 0) := hB_prim (B.coeff 0) (by rw [← hBC])
      have hBabs : ‖((B.coeff 0 : ℤ) : ℂ)‖ = 1 := by
        rcases Int.isUnit_iff.mp hBu with h1 | hm1
        · simp [h1]
        · simp [hm1]
      have hB_eval1 : ‖Polynomial.aeval (Complex.exp 1) B‖ = 1 := by
        rw [hBC, Polynomial.aeval_C]
        simpa using hBabs
      have hB_mahler1 : polyMahlerInt B = 1 := by
        unfold polyMahlerInt
        rw [hBC, Polynomial.map_C, Polynomial.mahlerMeasure_const]
        simpa using hBabs
      have hB_size0 : polySizeInt B = 0 := by
        unfold polySizeInt
        rw [hB_deg0, hB_mahler1]
        simp
      have hFA_sz : polySizeInt F = polySizeInt A := by rw [hF_sz, hB_size0, add_zero]
      have hFA_eval : ‖Polynomial.aeval (Complex.exp 1) F‖ = ‖Polynomial.aeval (Complex.exp 1) A‖ := by
        rw [hFB, map_mul, norm_mul, hB_eval1, mul_one]
      have hgoal_eq : ∀ u : ℝ, u * polySizeInt F = u * polySizeInt A := fun u => by rw [hFA_sz]
      rw [hgoal_eq, hFA_eval]
      exact hA_low
    · have hB_deg1 : 1 ≤ B.natDegree := Nat.pos_of_ne_zero hB_deg0
      have hA_deg1 : 1 ≤ A.natDegree := by rw [hA_deg_eq]; exact Nat.mul_pos he1 hQ_deg
      have hB_lt : B.natDegree < n := by omega
      have hB_ih := ih B.natDegree hB_lt B rfl hB_prim hB_deg1
      have hB_low : Real.exp (-C₀ * (F.natDegree : ℝ) ^ 2 *
            Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) * polySizeInt B) ≤
          ‖Polynomial.aeval (Complex.exp 1) B‖ := by
        have hcoef := hmono B hB_le_F hB_sz_le_F hB_sz_nn
        have hexp_le : -C₀ * (F.natDegree : ℝ) ^ 2 *
              Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) * polySizeInt B ≤
            -C₀ * (B.natDegree : ℝ) ^ 2 *
              Real.log ((B.natDegree : ℝ) * polySizeInt B + 100) * polySizeInt B := by
          have h1 : C₀ * ((B.natDegree : ℝ) ^ 2 *
                Real.log ((B.natDegree : ℝ) * polySizeInt B + 100)) ≤
              C₀ * ((F.natDegree : ℝ) ^ 2 *
                Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) :=
            mul_le_mul_of_nonneg_left hcoef hC₀
          have h2 := mul_le_mul_of_nonneg_right h1 hB_sz_nn
          linarith only [h2]
        exact (Real.exp_le_exp.mpr hexp_le).trans hB_ih
      have hmul := mul_le_mul hA_low hB_low (Real.exp_pos _).le (norm_nonneg _)
      rw [← Real.exp_add] at hmul
      have hadd_eq : -C₀ * (F.natDegree : ℝ) ^ 2 *
            Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) * polySizeInt A +
          -C₀ * (F.natDegree : ℝ) ^ 2 *
            Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) * polySizeInt B =
          -C₀ * (F.natDegree : ℝ) ^ 2 *
            Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) * polySizeInt F := by
        rw [hF_sz]; ring
      rw [hadd_eq, ← norm_mul, ← map_mul, ← hFB] at hmul
      exact hmul

/-- **General Zero-Threshold `polySizeInt` Measure for `e` (`A = 2, B = 1`):** -/
theorem general_cijsouw_e_measure_polySizeInt {R : Polynomial ℤ} (hR_deg : 1 ≤ R.natDegree) :
    Real.exp (-(429496729600 * 6174 : ℝ) * (R.natDegree : ℝ) ^ 2 *
        Real.log ((R.natDegree : ℝ) * polySizeInt R + 100) * polySizeInt R) ≤
      ‖Polynomial.aeval (Complex.exp 1) R‖ := by
  have hR0 : R ≠ 0 := fun h => by simp [h] at hR_deg
  have hprim : R.primPart.IsPrimitive := R.isPrimitive_primPart
  have hdeg_prim : R.primPart.natDegree = R.natDegree := R.natDegree_primPart
  have hprim_low :=
    primitive_cijsouw_e_measure_polySizeInt (429496729600 * 6174 : ℝ) (by positivity)
      (fun Q hQp hQd hQi => irreducible_cijsouw_e_measure_polySizeInt hQp hQi hQd)
      R.natDegree R.primPart hdeg_prim hprim (by omega)
  have hR_eq : Polynomial.C R.content * R.primPart = R := R.eq_C_content_mul_primPart.symm
  have hcont_ne : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR0
  have hcont_ge1 : (1 : ℝ) ≤ ‖((R.content : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hcont_ne
  have hnorm_le : ‖Polynomial.aeval (Complex.exp 1) R.primPart‖ ≤
      ‖Polynomial.aeval (Complex.exp 1) R‖ := by
    have hev : Polynomial.aeval (Complex.exp 1) R =
        ((R.content : ℤ) : ℂ) * Polynomial.aeval (Complex.exp 1) R.primPart := by
      conv_lhs => rw [← hR_eq]
      rw [map_mul, Polynomial.aeval_C]
      rfl
    rw [hev, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hcont_ge1
  have hsz_le : polySizeInt R.primPart ≤ polySizeInt R := polySizeInt_primPart_le hR0
  have hsz_nn : 0 ≤ polySizeInt R.primPart := polySizeInt_nonneg_of_ne_zero hprim.ne_zero
  have hexp_le : -(429496729600 * 6174 : ℝ) * (R.natDegree : ℝ) ^ 2 *
        Real.log ((R.natDegree : ℝ) * polySizeInt R + 100) * polySizeInt R ≤
      -(429496729600 * 6174 : ℝ) * (R.primPart.natDegree : ℝ) ^ 2 *
        Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100) *
        polySizeInt R.primPart := by
    rw [hdeg_prim]
    have hprod_nn : 0 ≤ (R.natDegree : ℝ) * polySizeInt R.primPart :=
      mul_nonneg (Nat.cast_nonneg _) hsz_nn
    have hlog_le : Real.log ((R.natDegree : ℝ) * polySizeInt R.primPart + 100) ≤
        Real.log ((R.natDegree : ℝ) * polySizeInt R + 100) := by
      refine Real.log_le_log (by linarith only [hprod_nn]) ?_
      have := mul_le_mul_of_nonneg_left hsz_le (Nat.cast_nonneg R.natDegree)
      linarith only [this]
    have hlog_nn : 0 ≤ Real.log ((R.natDegree : ℝ) * polySizeInt R.primPart + 100) :=
      Real.log_nonneg (by linarith only [hprod_nn])
    have hmul_le : Real.log ((R.natDegree : ℝ) * polySizeInt R.primPart + 100) *
          polySizeInt R.primPart ≤
        Real.log ((R.natDegree : ℝ) * polySizeInt R + 100) * polySizeInt R :=
      mul_le_mul hlog_le hsz_le hsz_nn (hlog_nn.trans hlog_le)
    have hpref_nn : 0 ≤ (429496729600 * 6174 : ℝ) * (R.natDegree : ℝ) ^ 2 := by positivity
    have hprod := mul_le_mul_of_nonneg_left hmul_le hpref_nn
    linarith only [hprod]
  exact ((Real.exp_le_exp.mpr hexp_le).trans hprim_low).trans hnorm_le

private theorem cijsouw_e_measure_sharp_exp_aux {R : Polynomial ℤ} (hR_ne : R ≠ 0)
    (hR_deg : 1 ≤ R.natDegree) :
    let d : ℝ := (R.natDegree : ℝ)
    let H : ℝ := (polyNorm R : ℝ)
    Real.exp (-(6 * (429496729600 * 6174 : ℝ)) * d ^ 2 *
        Real.log (d * Real.log (H + 2) + 100) * (Real.log (H + 2) + d)) ≤
      ‖Polynomial.aeval (Complex.exp 1) R‖ := by
  intro d H
  let t : ℝ := polySizeInt R
  let X_hd : ℝ := d * Real.log (H + 2) + 100
  have hd1 : (1 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hR_deg
  have hH1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2_gt1 : 1 < Real.log (H + 2) := by
    have he3 : Real.exp 1 < H + 2 := by linarith only [Real.exp_one_lt_d9, hH1]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he3
  have ht_le : t ≤ 2 * (Real.log (H + 2) + d) := by
    have h1 := polySizeInt_le_three_halves_polyNaiveSizeInt hR_ne
    have hnaive : polyNaiveSizeInt R ≤ Real.log (H + 2) + d := by
      unfold polyNaiveSizeInt
      rw [polySupNormInt_eq_polyNorm]
      change d + Real.log H ≤ Real.log (H + 2) + d
      have hlog : Real.log H ≤ Real.log (H + 2) :=
        Real.log_le_log (by linarith only [hH1]) (by linarith only [hH1])
      linarith only [hlog]
    have hpos : 0 ≤ Real.log (H + 2) + d := by linarith only [hlogH2_gt1, hd1]
    calc t ≤ (3 / 2 : ℝ) * polyNaiveSizeInt R := h1
      _ ≤ (3 / 2 : ℝ) * (Real.log (H + 2) + d) := by gcongr
      _ ≤ 2 * (Real.log (H + 2) + d) := by linarith only [hpos]
  have ht_nn : 0 ≤ t := polySizeInt_nonneg_of_ne_zero hR_ne
  have hX_ge : (100 : ℝ) ≤ X_hd := by
    have hd_log : 0 ≤ d * Real.log (H + 2) := mul_nonneg (by linarith only [hd1]) (by linarith only [hlogH2_gt1])
    dsimp only [X_hd]; linarith only [hd_log]
  have hlog_t_le : Real.log (d * t + 100) ≤ 3 * Real.log X_hd := by
    have hd_le_prod : d ≤ d * Real.log (H + 2) :=
      le_mul_of_one_le_right (by linarith only [hd1]) hlogH2_gt1.le
    have hd_le_X : d ≤ X_hd := by dsimp only [X_hd]; linarith only [hd_le_prod]
    have hmul_le : d * t + 100 ≤ X_hd ^ 3 := by
      have h1 : d * t ≤ 2 * d * Real.log (H + 2) + 2 * d ^ 2 := by
        have := mul_le_mul_of_nonneg_left ht_le (by linarith only [hd1] : 0 ≤ d)
        linarith only [this]
      have h2 : 2 * d * Real.log (H + 2) ≤ 2 * X_hd := by dsimp only [X_hd]; linarith only
      have h3 : 2 * d ^ 2 ≤ 2 * X_hd ^ 2 := by
        have := pow_le_pow_left₀ (by linarith only [hd1] : 0 ≤ d) hd_le_X 2
        linarith only [this]
      have h4 : 2 * X_hd + 100 ≤ 2 * X_hd ^ 2 := by nlinarith only [hX_ge]
      have h5 : 4 * X_hd ^ 2 ≤ X_hd ^ 3 := by nlinarith only [hX_ge]
      linarith only [h1, h2, h3, h4, h5]
    have hpos : 0 < d * t + 100 := by
      have hdt : 0 ≤ d * t := mul_nonneg (by linarith only [hd1]) ht_nn
      linarith only [hdt]
    calc Real.log (d * t + 100) ≤ Real.log (X_hd ^ 3) := Real.log_le_log hpos hmul_le
      _ = 3 * Real.log X_hd := by rw [Real.log_pow]; norm_num
  have hmul_lt : Real.log (d * t + 100) * t ≤
      6 * Real.log X_hd * (Real.log (H + 2) + d) := by
    have hlogdt_pos : 0 ≤ Real.log (d * t + 100) := by
      refine Real.log_nonneg ?_
      have hdt : 0 ≤ d * t := mul_nonneg (by linarith only [hd1]) ht_nn
      linarith only [hdt]
    have hlogX_pos : 0 ≤ Real.log X_hd := Real.log_nonneg (by linarith only [hX_ge])
    have h1 := mul_le_mul hlog_t_le ht_le ht_nn (mul_nonneg (by norm_num) hlogX_pos)
    linarith only [h1]
  have hgen := general_cijsouw_e_measure_polySizeInt hR_deg
  have hexp_le : -(6 * (429496729600 * 6174 : ℝ)) * d ^ 2 *
        Real.log X_hd * (Real.log (H + 2) + d) ≤
      -(429496729600 * 6174 : ℝ) * d ^ 2 * Real.log (d * t + 100) * t := by
    have hpref_nn : 0 ≤ (429496729600 * 6174 : ℝ) * d ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmul_lt hpref_nn
    linarith only [h1]
  exact (Real.exp_le_exp.mpr hexp_le).trans hgen

/-- **Unconditional Zero-Threshold Sharp Cijsouw–Tijdeman Transcendence Measure for `e` (`A = 2, B = 1`):**
`‖aeval (Complex.exp 1) R‖ ≥ exp(-C * d² * log(d * log(H + 2) + 100) * (log(H + 2) + d))`
for ALL nonzero `R : Polynomial ℤ` with `1 ≤ R.natDegree` (zero threshold on `H`). -/
theorem cijsouw_e_transcendence_measure_exp :
    HasPolyTranscendenceMeasureExp (Complex.exp 1) 2 1 := by
  refine ⟨6 * (429496729600 * 6174 : ℝ), by positivity, fun R hR_ne hR_deg => ?_⟩
  intro d H
  have h := cijsouw_e_measure_sharp_exp_aux hR_ne hR_deg
  simpa only [pow_one] using h

/-- **Logarithmic Form of `cijsouw_e_transcendence_measure_exp` (`A = 2, B = 1`):** -/
theorem cijsouw_e_transcendence_measure :
    HasPolyTranscendenceMeasure (Complex.exp 1) 2 1 :=
  hasPolyTranscendenceMeasureExp_exp_one_iff.mp cijsouw_e_transcendence_measure_exp

end SharpCijsouwEMeasure

/-! ## Section 5: `13 × 12` (`24`-Exponential) `trdeg ≥ 3` Shrinkage, Corollaries, and O3 Controls -/

section TrdegThreeShrinkage13x12

/-- **General `13 × 12` Pure `𝔾_m` `trdeg ≥ 3` Bridge with `e` (Subfield Membership Form):**
Since `e` has unconditional sharp transcendence measure exponent `A = 2`, the scale-stepping condition
`2 * (A + 1) * σ < E` is satisfied with `σ = 25`, `E = 156` (`150 < 156`), upgrading `13 × 12` from
`2 ≤ trdeg` down from `25 × 24` (`600` grid exponentials) to `13 × 12` (`156` grid exponentials). -/
theorem three_le_trdeg_pure_gm_13_12_with_e_of_mem
    (K : IntermediateField ℚ ℂ) {x : Fin 13 → ℂ} {y : Fin 12 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (heK : Complex.exp 1 ∈ K)
    (hxyK : ∀ (i : Fin 13) (j : Fin 12), Complex.exp (x i * y j) ∈ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K := by
  let x5 : Fin 5 → ℂ := fun i => x (Fin.castLE (by omega) i)
  let y4 : Fin 4 → ℂ := fun j => y (Fin.castLE (by omega) j)
  have hx5 : LinearIndependent ℚ x5 := hx.comp _ (Fin.castLE_injective _)
  have hy4 : LinearIndependent ℚ y4 := hy.comp _ (Fin.castLE_injective _)
  have h0 := gm_trdeg_two_five_four hx5 hy4 0
  push Not at h0
  obtain ⟨i0, j0, htr0⟩ := h0
  have ha : Transcendental ℚ (Complex.exp (x5 i0 * y4 j0)) :=
    Transcendental.of_tower_top ℚ htr0
  have h1 := gm_trdeg_two_five_four hx5 hy4 (Complex.exp (x5 i0 * y4 j0))
  push Not at h1
  obtain ⟨i1, j1, htr1⟩ := h1
  have hind : AlgebraicIndependent ℚ ![Complex.exp (x5 i0 * y4 j0), Complex.exp (x5 i1 * y4 j1)] :=
    algebraicIndependent_pair_of_transcendental ha htr1
  let w : Fin 2 → K :=
    ![⟨Complex.exp (x5 i0 * y4 j0), hxyK (Fin.castLE (by omega) i0) (Fin.castLE (by omega) j0)⟩,
      ⟨Complex.exp (x5 i1 * y4 j1), hxyK (Fin.castLE (by omega) i1) (Fin.castLE (by omega) j1)⟩]
  have hw : AlgebraicIndependent ℚ w := by
    rw [← AlgHom.algebraicIndependent_iff K.val Subtype.val_injective]
    convert hind using 1
    funext idx
    fin_cases idx <;> rfl
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    have hcard := hw.cardinalMk_le_trdeg
    rwa [Cardinal.mk_fin] at hcard
  refine three_le_trdeg_of_poly_measure_exp_and_bivar_engine K heK htr2
    cijsouw_e_transcendence_measure_exp (σ := 25) (E := 156) (by norm_num) (by norm_num) ?_
  intro β _ hindβ halg
  exact bivar_gm_13_12_exists_small_poly_seq hindβ hx hy fun i j => halg _ (hxyK i j)

/-- **Pure `13 × 12` `𝔾_m` `trdeg ≥ 3` Field Form with `e`:** -/
theorem three_le_trdeg_pure_gm_13_12_with_e
    {x : Fin 13 → ℂ} {y : Fin 12 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Complex.exp 1} ∪ {z : ℂ | ∃ (i : Fin 13) (j : Fin 12), z = Complex.exp (x i * y j)})) := by
  refine three_le_trdeg_pure_gm_13_12_with_e_of_mem _ hx hy ?_ ?_
  · exact IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)
  · intro i j
    exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, j, rfl⟩)

private theorem trdeg_adjoin_ofReal_le (T : Set ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Complex.ofReal '' T)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) := by
  let ιR : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let KR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ T
  let KC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Complex.ofReal '' T)
  have hle : KC ≤ KR.map ιR := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, IntermediateField.subset_adjoin ℚ T ht, rfl⟩
  let ψ : ↥KC →ₐ[ℚ] ↥KR :=
    (KR.equivMap ιR).symm.toAlgHom.comp (IntermediateField.inclusion hle)
  have hψ_inj : Function.Injective ψ :=
    (KR.equivMap ιR).symm.injective.comp (IntermediateField.inclusion_injective hle)
  exact trdeg_le_of_injective ψ hψ_inj

private theorem injective_fin_natCast_int (n : ℕ) :
    Function.Injective (fun i : Fin n => (i.1 : ℤ)) := fun _ _ h =>
  Fin.ext (Int.natCast_inj.mp h)

/-- **Master Real `13 × 12` `ℤ`-Sumset `trdeg ≥ 3` Bridge with `e` & Rational Drop-Outs:**
If `θ : ℝ` is transcendental over `ℚ`, `c ≠ 0`, `a : Fin 13 → ℤ` and `b : Fin 12 → ℤ` are injective,
`Real.exp 1 ∈ T`, and every `Real.exp (c * θ ^ (a i + b j))` is either rational or in `T`, then
`3 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T)`. -/
theorem three_le_trdeg_real_zpow_sumset_13_12_with_e
    {θ c : ℝ} (hθ : Transcendental ℚ θ) (hc : c ≠ 0)
    {a : Fin 13 → ℤ} {b : Fin 12 → ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (T : Set ℝ) (heT : Real.exp 1 ∈ T)
    (hT : ∀ (i : Fin 13) (j : Fin 12),
      (∃ q : ℚ, Real.exp (c * θ ^ (a i + b j)) = (q : ℝ)) ∨
        Real.exp (c * θ ^ (a i + b j)) ∈ T) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) := by
  have hθ0 : θ ≠ 0 := fun h0 => hθ (h0 ▸ isAlgebraic_zero)
  have hθC : Transcendental ℚ ((θ : ℝ) : ℂ) := transcendental_complex_of_real hθ
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let x : Fin 13 → ℂ := fun i => (1 : ℂ) * ((θ : ℝ) : ℂ) ^ (a i)
  let y : Fin 12 → ℂ := fun j => ((c : ℝ) : ℂ) * ((θ : ℝ) : ℂ) ^ (b j)
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental hθC one_ne_zero ha
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental hθC hcC hb
  let KC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Complex.ofReal '' T)
  have heKC : Complex.exp 1 ∈ KC := by
    have h1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by simp
    rw [h1]
    exact IntermediateField.subset_adjoin ℚ _ ⟨Real.exp 1, heT, rfl⟩
  have hxyKC : ∀ (i : Fin 13) (j : Fin 12), Complex.exp (x i * y j) ∈ KC := by
    intro i j
    have hexp : Complex.exp (x i * y j) =
        ((Real.exp (c * θ ^ (a i + b j)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      dsimp only [x, y]
      rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, one_mul, zpow_add₀ hθ0 (a i) (b j)]
      push_cast
      ring
    rw [hexp]
    rcases hT i j with ⟨q, hq⟩ | hmem
    · rw [hq]
      simp
    · exact IntermediateField.subset_adjoin ℚ _ ⟨_, hmem, rfl⟩
  exact (three_le_trdeg_pure_gm_13_12_with_e_of_mem KC hx hy heKC hxyKC).trans
    (trdeg_adjoin_ofReal_le T)

/-- **Corollary 1 (`24`-Number Exponential `e` Power Family):**
`3 ≤ trdeg_ℚ ℚ(e, e^e, e^(e^2), ..., e^(e^23))` (only `24` numbers total, `k = 0..23`,
including `e` at `k = 0`). -/
theorem three_le_trdeg_exp_e_powers_24_with_e :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {z : ℝ | ∃ k : Fin 24, z = Real.exp ((Real.exp 1) ^ (k : ℕ))}) := by
  let T : Set ℝ := {z : ℝ | ∃ k : Fin 24, z = Real.exp ((Real.exp 1) ^ (k : ℕ))}
  have heT : Real.exp 1 ∈ T := ⟨⟨0, by decide⟩, by simp⟩
  refine three_le_trdeg_real_zpow_sumset_13_12_with_e PiTower.transcendental_exp_one
    (one_ne_zero : (1 : ℝ) ≠ 0) (injective_fin_natCast_int 13) (injective_fin_natCast_int 12)
    T heT fun i j => ?_
  right
  refine ⟨⟨i.1 + j.1, by omega⟩, ?_⟩
  have hexp : ((i.1 : ℤ) + (j.1 : ℤ)) = ((i.1 + j.1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_natCast, one_mul]

/-- **Corollary 2 (`π^π` Power Family + `e`, `24` powers):**
`3 ≤ trdeg_ℚ ℚ(e, π^π, π^(π^2), ..., π^(π^24))`. -/
theorem three_le_trdeg_pi_pow_pi_powers_24_with_e :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪ {z : ℝ | ∃ k : Fin 24, z = Real.pi ^ (Real.pi ^ (k.1 + 1))})) := by
  let T : Set ℝ :=
    {Real.exp 1} ∪ {z : ℝ | ∃ k : Fin 24, z = Real.pi ^ (Real.pi ^ (k.1 + 1))}
  have ha : Function.Injective (fun i : Fin 13 => (i.1 : ℤ) + 1) := fun _ _ h =>
    injective_fin_natCast_int 13 (add_right_cancel h)
  refine three_le_trdeg_real_zpow_sumset_13_12_with_e PiTower.transcendental_pi
    PiTower.PiTowerTrdegTwo.log_pi_ne_zero ha (injective_fin_natCast_int 12) T (Or.inl rfl) fun i j => ?_
  right
  refine Or.inr ⟨⟨i.1 + j.1, by omega⟩, ?_⟩
  have hexp : ((i.1 : ℤ) + 1 + (j.1 : ℤ)) = ((i.1 + j.1 + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_natCast, Real.rpow_def_of_pos Real.pi_pos, mul_comm]

/-- **Corollary 3 (`2^(2^(k√2))` Power Family + `e`, `23` powers):**
`3 ≤ trdeg_ℚ ℚ(e, 2^(2^√2), 2^(2^(2√2)), ..., 2^(2^(23√2)))` (the `0`-th entry `2^1 = 2 ∈ ℚ`
drops out cleanly). -/
theorem three_le_trdeg_two_pow_two_sqrt2_23_with_e :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪
        {z : ℝ | ∃ k : Fin 23, z = (2 : ℝ) ^ ((2 : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) * Real.sqrt 2))})) := by
  let θ : ℝ := (2 : ℝ) ^ Real.sqrt 2
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine three_le_trdeg_real_zpow_sumset_13_12_with_e PiTower.transcendental_two_rpow_sqrt_two
    hlog2 (injective_fin_natCast_int 13) (injective_fin_natCast_int 12) _ (Or.inl rfl) fun i j => ?_
  by_cases h0 : i.1 + j.1 = 0
  · have hi0 : i.1 = 0 := by omega
    have hj0 : j.1 = 0 := by omega
    left
    refine ⟨2, ?_⟩
    simp only [hi0, hj0, Nat.cast_zero, add_zero, zpow_zero, mul_one, Real.exp_log h2pos,
      Rat.cast_ofNat]
  · right
    refine Or.inr ⟨⟨i.1 + j.1 - 1, by omega⟩, ?_⟩
    have hij : i.1 + j.1 - 1 + 1 = i.1 + j.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
    have hcast : ((i.1 : ℤ) + (j.1 : ℤ)) = ((i.1 + j.1 - 1 + 1 : ℕ) : ℤ) := by
      rw [hij]; push_cast; ring
    have hpow : θ ^ (i.1 + j.1 - 1 + 1 : ℕ) =
        (2 : ℝ) ^ (((i.1 + j.1 - 1 + 1 : ℕ) : ℝ) * Real.sqrt 2) := by
      dsimp only [θ]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ Real.sqrt 2),
        ← Real.rpow_mul h2pos.le, mul_comm (Real.sqrt 2) _]
    rw [hcast, zpow_natCast, hpow, ← Real.rpow_def_of_pos h2pos]

/-- **Corollary 4 (`^4 r = 2` Rational Tetration Family + `e`, ONLY `22` powers):**
When `r > 1` is rational with `r.den ≠ 1` and `tetration r 4 = 2`, BOTH the `0`-th entry (`r ∈ ℚ`)
AND the `1`-st entry (`^4 r = 2 ∈ ℚ`) drop out cleanly, leaving only `22` powers plus `e`. -/
theorem three_le_trdeg_tet4_rat_eq_two_22_with_e {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1)
    (htet : PiTower.tetration (r : ℝ) 4 = 2) :
    let θ : ℝ := PiTower.tetration (r : ℝ) 3
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp 1} ∪ {z : ℝ | ∃ k : Fin 22, z = (2 : ℝ) ^ (θ ^ (k.1 + 1))})) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0R : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlogr : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hθ_eq : PiTower.tetration (r : ℝ) 3 = Real.log 2 / Real.log (r : ℝ) := by
    have h4 : Real.exp (PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ)) = 2 := by
      rw [← PiTower.tetration_exp_log hr0R 3]
      exact htet
    have hlog := congrArg Real.log h4
    rw [Real.log_exp] at hlog
    exact eq_div_of_mul_eq hlogr hlog
  have hθ_tr : Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
    rw [hθ_eq]
    exact transcendental_log_two_div_log_rat hr hden
  have hlogr_mul_θ : Real.log (r : ℝ) * PiTower.tetration (r : ℝ) 3 = Real.log 2 := by
    rw [hθ_eq, mul_div_cancel₀ _ hlogr]
  dsimp only
  refine three_le_trdeg_real_zpow_sumset_13_12_with_e hθ_tr hlogr
    (injective_fin_natCast_int 13) (injective_fin_natCast_int 12) _ (Or.inl rfl) fun i j => ?_
  by_cases h0 : i.1 + j.1 = 0
  · have hi0 : i.1 = 0 := by omega
    have hj0 : j.1 = 0 := by omega
    left
    exact ⟨r, by simp only [hi0, hj0, Nat.cast_zero, add_zero, zpow_zero, mul_one, Real.exp_log hr0R]⟩
  · by_cases h1 : i.1 + j.1 = 1
    · left
      refine ⟨2, ?_⟩
      have hcast1 : ((i.1 : ℤ) + (j.1 : ℤ)) = 1 := by omega
      rw [hcast1, zpow_one, hlogr_mul_θ, Real.exp_log h2pos, Rat.cast_ofNat]
    · right
      refine Or.inr ⟨⟨i.1 + j.1 - 2, by omega⟩, ?_⟩
      have hij : i.1 + j.1 - 2 + 1 + 1 = i.1 + j.1 := by omega
      have hcast : ((i.1 : ℤ) + (j.1 : ℤ)) = ((i.1 + j.1 - 2 + 1 + 1 : ℕ) : ℤ) := by
        rw [hij]; push_cast; ring
      rw [hcast, zpow_natCast, pow_succ', ← mul_assoc, hlogr_mul_θ,
        ← Real.rpow_def_of_pos h2pos]

/-! ### O3 Controls for Sharp Cijsouw Measure & `13 × 12` Shrinkage -/

/-- **O3 Control 1 (Concrete Nonzero Lower Bound on `e - 2`):**
`cijsouw_e_transcendence_measure_exp` yields an explicit positive lower bound on `‖e - 2‖`
at `R(X) = X - 2` (`d = 1`, `A = 2`, `B = 1`). -/
theorem o3_cijsouw_e_concrete_linear :
    ∃ C : ℝ, 0 < C ∧
      let R : Polynomial ℤ := Polynomial.X - Polynomial.C 2
      let H : ℝ := (polyNorm R : ℝ)
      Real.exp (-C * Real.log (Real.log (H + 2) + 100) * (Real.log (H + 2) + 1)) ≤
        ‖Complex.exp 1 - 2‖ := by
  obtain ⟨C, hC, hmeas⟩ := cijsouw_e_transcendence_measure_exp
  let R : Polynomial ℤ := Polynomial.X - Polynomial.C 2
  have hR_ne : R ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
    simp [R] at hc
  have hR_deg : R.natDegree = 1 := Polynomial.natDegree_X_sub_C (2 : ℤ)
  have hbound := hmeas R hR_ne (by omega : 1 ≤ R.natDegree)
  dsimp only at hbound
  rw [hR_deg] at hbound
  have heval : Polynomial.aeval (Complex.exp 1) R = Complex.exp 1 - 2 := by
    simp [R, map_ofNat]
  rw [heval] at hbound
  have h1C : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1C] at hbound
  simp only [one_mul, mul_one, pow_one, one_pow] at hbound
  exact ⟨C, hC, hbound⟩

/-- **O3 Control 2 (Sharp Predicate Rejects Algebraic Targets):**
`HasPolyTranscendenceMeasureExp α 2 1` fails at `α = 2`. -/
theorem o3_cijsouw_fails_on_two :
    ¬ HasPolyTranscendenceMeasureExp (2 : ℂ) 2 1 :=
  o3_not_hasPolyTranscendenceMeasureExp_two 2 1

private theorem trdeg_adjoin_singleton_le_one (a : ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({a} : Set ℝ)) ≤ (1 : Cardinal) := by
  let K := IntermediateField.adjoin ℚ ({a} : Set ℝ)
  let aK : K := ⟨a, IntermediateField.subset_adjoin ℚ _ rfl⟩
  have hrange : (IntermediateField.adjoin ℚ ({aK} : Set K) : IntermediateField ℚ K) = ⊤ := by
    ext ⟨z, hz⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : K ≤ (IntermediateField.adjoin ℚ ({aK} : Set K)).map K.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y rfl
      exact ⟨aK, IntermediateField.subset_adjoin ℚ _ rfl, rfl⟩
    obtain ⟨⟨w, hw⟩, _, hw_eq⟩ := hsub hz
    have hzw : (⟨w, hw⟩ : K) = ⟨z, hz⟩ := Subtype.ext hw_eq
    rwa [← hzw]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ ({aK} : Set K)) K := by
    constructor
    intro z
    have hz_mem : z ∈ IntermediateField.adjoin ℚ ({aK} : Set K) := by rw [hrange]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hz_mem
    rcases hz_mem with ⟨u, hu, v, hv, rfl⟩
    by_cases hv0 : v = 0
    · simp [hv0, isAlgebraic_zero]
    · have hu_alg : IsAlgebraic (Algebra.adjoin ℚ ({aK} : Set K)) u :=
        isAlgebraic_algebraMap (R := Algebra.adjoin ℚ ({aK} : Set K)) (A := K) ⟨u, hu⟩
      have hvinv_alg : IsAlgebraic (Algebra.adjoin ℚ ({aK} : Set K)) v⁻¹ := by
        refine ⟨Polynomial.C ⟨v, hv⟩ * Polynomial.X - 1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin ℚ ({aK} : Set K)) => p.coeff 0) h0
          simp at h1
        · simp [hv0]
      simpa [div_eq_mul_inv] using hu_alg.mul hvinv_alg
  have hle : Algebra.trdeg ℚ K ≤ #({aK} : Set K) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ ({aK} : Set K)
  simpa using hle

/-- **O3 Control 3 (`13 × 12` Collapse at `θ = 2, c = log 2`):**
At `θ = 2` (which fails `Transcendental ℚ θ`) and `c = Real.log 2`, all `156` grid values
`exp(log 2 * 2^(i+j))` become integers `2^(2^(i+j))`, so `ℚ(e, grid) = ℚ(e)` with `trdeg ≤ 1 < 3`. -/
theorem o3_13_12_collapses_at_theta_two :
    let T : Set ℝ :=
      {Real.exp 1} ∪
        {z : ℝ | ∃ (i : Fin 13) (j : Fin 12),
          z = Real.exp (Real.log 2 * (2 : ℝ) ^ ((i : ℤ) + (j : ℤ)))}
    IntermediateField.adjoin ℚ T = IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ) ∧
      ¬ ((3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T)) := by
  dsimp only
  let T : Set ℝ :=
    {Real.exp 1} ∪
      {z : ℝ | ∃ (i : Fin 13) (j : Fin 12),
        z = Real.exp (Real.log 2 * (2 : ℝ) ^ ((i : ℤ) + (j : ℤ)))}
  let Ke : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ)
  have hval : ∀ (i : Fin 13) (j : Fin 12),
      Real.exp (Real.log 2 * (2 : ℝ) ^ ((i : ℤ) + (j : ℤ))) =
        (((2 ^ (2 ^ (i.1 + j.1)) : ℕ) : ℚ) : ℝ) := by
    intro i j
    have hij : ((i : ℤ) + (j : ℤ)) = ((i.1 + j.1 : ℕ) : ℤ) := by push_cast; ring
    have hexp : ((2 : ℝ) ^ (i.1 + j.1 : ℕ)) = ((2 ^ (i.1 + j.1) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hij, zpow_natCast, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hexp,
      Real.rpow_natCast]
    push_cast
    rfl
  have heq : IntermediateField.adjoin ℚ T = Ke := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | ⟨i, j, rfl⟩
      · exact IntermediateField.subset_adjoin ℚ _ rfl
      · rw [hval i j]
        exact Ke.algebraMap_mem (2 ^ (2 ^ (i.1 + j.1)) : ℕ)
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact IntermediateField.subset_adjoin ℚ T (Or.inl rfl)
  refine ⟨heq, fun htr3 => ?_⟩
  rw [heq] at htr3
  have hle1 : Algebra.trdeg ℚ Ke ≤ (1 : Cardinal) := trdeg_adjoin_singleton_le_one (Real.exp 1)
  have h31 : (3 : Cardinal) ≤ 1 := htr3.trans hle1
  norm_num at h31

end TrdegThreeShrinkage13x12

end
end PiTower.Staging.W11A2CijsouwSharpEMeasure


