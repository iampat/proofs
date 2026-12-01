import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.TijdemanZeroEstimate
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.Round8ElementaryEMeasure
import PiTower.Verified.Round8BivarSiegelGmGeneral
import PiTower.Verified.Round8ScaleSteppingTrdegThree
import PiTower.Verified.Round8PureGmTrdegTwo
import PiTower.Verified.MoonshotFourExpAndTowerReductions

/-!
# Unconditional Zero-Threshold Effective Transcendence Measure for `π` & `log 2` (`A = 2`)
# and First Zero-`e` `3 ≤ Algebra.trdeg ℚ K` Corollaries (`PiTower.Round8EffectivePiAndLogTwoMeasures`)

Formalizes unconditionally in Lean 4 (complete proofs, standard axioms only):

1. **Part 1 — Unified Zero-Threshold Effective Measure Engine (`effective_exp_int_log_measure_exp`):**
   For ANY `ω : ℂ` with `ω ≠ 0` and `Complex.exp ω = (m : ℂ)` (`m : ℤ`, `m ≠ 0`), proves
   `HasPolyTranscendenceMeasureExp ω 2 5` (and `HasPolyTranscendenceMeasureExp ω 2 B` for all `5 ≤ B`)
   via:
   - Exact `ω ^ t` derivative factoring `iteratedDeriv t F s = ω ^ t * aeval ω (derivEvalPoly m c t s)`
     keeping the `ω`-degree bounded by `K + d` (independent of `T`);
   - Re/Im Conjugate-Pigeonhole Thue–Siegel over `ℤ[α]` (`K * L = 3 * S * T`) eliminating `d` in
     the Mahler-measure exponent via Mathlib's `Polynomial.resultant_eq_prod_eval` and
     `Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots`;
   - `TijdemanZeroEstimate` + `approx_schwarz_interpolation_bound_mult` + differential annihilator
     `diffList` + Sylvester resultant elimination;
   - Additive Mahler-size (`polySizeInt`) strong induction from primitive irreducible polynomials
     to all nonzero integer polynomials `R : Polynomial ℤ` (`1 ≤ R.natDegree`).

2. **Part 2 — Unconditional Instantiations (`i * π`, `π`, `log 2`):**
   - `effective_I_pi_transcendence_measure_exp` (`m = -1`),
   - `effective_pi_transcendence_measure_exp` (plus `_measure` and `_real` forms via pure-algebra
     `piTransferPoly R = evenNegSq R ^ 2 + X ^ 2 * oddNegSq R ^ 2` transfer),
   - `effective_log_two_transcendence_measure_exp` (`m = 2`, plus `_measure` and `_real` forms).

3. **Part 3 — First Zero-`e` `3 ≤ Algebra.trdeg ℚ K` Corollaries:**
   - `three_le_trdeg_pure_gm_13_12_of_measure` & `three_le_trdeg_pure_gm_13_12_with_pi`,
   - `three_le_trdeg_zero_e_pi_pow_pi_powers_twenty_four` (`{π} ∪ {π^(π^k) | 1 ≤ k ≤ 24}`),
   - `tet4_int_three_le_trdeg_zero_e_N_pow_pi_twenty_three` (`^4 π = N ⇒ {π} ∪ {N^(π^k) | 1 ≤ k ≤ 23}`),
   - `three_le_trdeg_zero_e_exp_pi_powers_twenty_four` (`{π} ∪ {e^(π^k) | 1 ≤ k ≤ 24}`),
   - `three_le_trdeg_zero_e_log_two_and_two_pow_two_sqrt2` (`{log 2} ∪ {2^(2^(k√2)) | -11 ≤ k ≤ 12, k ≠ 0}`).

4. **Part 4 — O3 Hypothesis-Necessity Controls:**
   - `o3_pi_measure_concrete_22_7` (`0 < ‖aeval π (7 * X - 22)‖`),
   - `o3_log2_measure_concrete` (`0 < ‖aeval (log 2) (10 * X - 7)‖`),
   - `o3_zero_e_pi_grid_collapses_at_theta_two` (`θ = 2` collapses `{π} ∪ {2^(2^k)}` to `ℚ(π)` with `trdeg ≤ 1`).
-/

namespace PiTower.Round8EffectivePiAndLogTwoMeasures

open scoped Polynomial BigOperators Real Nat
open Polynomial Complex Finset Metric
open PiTower.Round8BivariateGelfondResultant
open PiTower.SylvesterResultantAndGelfond
open PiTower.SiegelAndSubharmonicBounds
open PiTower.TijdemanZeroEstimate
open PiTower.PiTowerTrdegTwo
open PiTower.Round8ElementaryEMeasure
open PiTower.Round8BivarSiegelGmGeneral
open PiTower.Round8ScaleSteppingTrdegThree
open PiTower.Round8PureGmTrdegTwo

noncomputable section

/-! ## Part 1: Unified Zero-Threshold Effective Measure Engine (`ω ≠ 0`, `exp ω = m ∈ ℤ \ {0}`) -/

section OmegaDerivAndBounds

/-- Integer polynomial `P_{k, l}(X) = ∑_{j < d} c_{k, l, j} X^j`. -/
def coeffPolyZ {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (k : Fin K) (l : Fin L) :
    Polynomial ℤ :=
  ∑ j : Fin d, C (c (k, l, j)) * X ^ j.1

theorem natDegree_coeffPolyZ_lt {K L d : ℕ} (hd : 1 ≤ d) (c : Fin K × Fin L × Fin d → ℤ)
    (k : Fin K) (l : Fin L) : (coeffPolyZ c k l).natDegree < d := by
  by_cases h0 : coeffPolyZ c k l = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact hd
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    unfold coeffPolyZ
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : n ≠ j.1 := by have := j.2; omega
    simp [hne]

theorem natDegree_coeffPolyZ_le {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (k : Fin K) (l : Fin L) : (coeffPolyZ c k l).natDegree ≤ d := by
  by_cases hd : 1 ≤ d
  · exact (natDegree_coeffPolyZ_lt hd c k l).le
  · have hd0 : d = 0 := by omega
    subst hd0
    simp [coeffPolyZ]

theorem coeff_coeffPolyZ {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (k : Fin K) (l : Fin L) (j : Fin d) :
    (coeffPolyZ c k l).coeff j.1 = c (k, l, j) := by
  unfold coeffPolyZ
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : j.1 ≠ j'.1 := fun h => hj' (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem coeffPolyZ_sub {K L d : ℕ} (c₁ c₂ : Fin K × Fin L × Fin d → ℤ)
    (k : Fin K) (l : Fin L) :
    coeffPolyZ (fun p => c₁ p - c₂ p) k l = coeffPolyZ c₁ k l - coeffPolyZ c₂ k l := by
  unfold coeffPolyZ
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib]

theorem polyLen_coeffPolyZ_le {K L d Hc : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (hc : ∀ p, (c p).natAbs ≤ Hc) (k : Fin K) (l : Fin L) :
    polyLen (coeffPolyZ c k l) ≤ d * Hc := by
  unfold coeffPolyZ
  refine (polyLen_sum_le _ _).trans ?_
  calc ∑ j : Fin d, polyLen (C (c (k, l, j)) * X ^ j.1)
      ≤ ∑ _j : Fin d, Hc := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [polyLen_C_mul_X_pow]
        exact hc (k, l, j)
    _ = d * Hc := by simp

theorem polyNorm_coeffPolyZ_le {K L d Hc : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (hc : ∀ p, (c p).natAbs ≤ Hc) (k : Fin K) (l : Fin L) :
    polyNorm (coeffPolyZ c k l) ≤ Hc := by
  refine Finset.sup_le fun i hi => ?_
  by_cases hid : i < d
  · rw [coeff_coeffPolyZ c k l ⟨i, hid⟩]
    exact hc (k, l, ⟨i, hid⟩)
  · have hcoeff0 : (coeffPolyZ c k l).coeff i = 0 := by
      unfold coeffPolyZ
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne : j.1 ≠ i := fun h => hid (h ▸ j.2)
      simp [Ne.symm hne]
    exact absurd hcoeff0 (Polynomial.mem_support_iff.mp hi)

/-- Complex coefficient polynomial `∑_{k < K} P_{k, l}(ω) * ω^k * z^k` for `auxOmegaFun`. -/
noncomputable def auxOmegaCoeffPoly (ω : ℂ) {K L d : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (l : Fin L) : Polynomial ℂ :=
  ∑ k : Fin K, C (Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) * X ^ k.1

theorem natDegree_auxOmegaCoeffPoly_le (ω : ℂ) {K L d : ℕ} (hK : 1 ≤ K)
    (c : Fin K × Fin L × Fin d → ℤ) (l : Fin L) :
    (auxOmegaCoeffPoly ω c l).natDegree ≤ K - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_auxOmegaCoeffPoly (ω : ℂ) {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (k : Fin K) (l : Fin L) :
    (auxOmegaCoeffPoly ω c l).coeff k.1 = Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1 := by
  unfold auxOmegaCoeffPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    have hne : k.1 ≠ k'.1 := fun h => hk' (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Auxiliary exponential polynomial `F(z) = ∑_{k < K, l < L} P_{k, l}(ω) (ω z)^k exp (l ω z)`. -/
noncomputable def auxOmegaFun (ω : ℂ) {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) : ℂ → ℂ :=
  expPoly (auxOmegaCoeffPoly ω c) (fun l : Fin L => (l.1 : ℂ) * ω)

theorem differentiable_auxOmegaFun (ω : ℂ) {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) :
    Differentiable ℂ (auxOmegaFun ω c) :=
  differentiable_expPoly _ _

theorem auxOmegaFun_eq_double_sum (ω : ℂ) {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (z : ℂ) :
    auxOmegaFun ω c z =
      ∑ l : Fin L, ∑ k : Fin K,
        Polynomial.aeval ω (coeffPolyZ c k l) * ((ω * z) ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z)) := by
  unfold auxOmegaFun expPoly auxOmegaCoeffPoly
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    mul_pow]
  ring

/-- Derivative polynomial factor for `(d/dz)^t ((ω z)^k exp (l ω z)) |_{z=s}` after factoring `ω^t`. -/
def derivTermPoly (m : ℤ) (t k s l : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (t + 1),
    C ((t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) * (l : ℤ) ^ (t - r) *
      m ^ (l * s)) * X ^ (k - r)

/-- Full integer polynomial `U_{t, s}(X) ∈ ℤ[X]` satisfying `F^{(t)}(s) = ω^t * U_{t, s}(ω)`. -/
def derivEvalPoly (m : ℤ) {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (t s : ℕ) :
    Polynomial ℤ :=
  ∑ l : Fin L, ∑ k : Fin K, coeffPolyZ c k l * derivTermPoly m t k.1 s l.1

theorem derivEvalPoly_sub (m : ℤ) {K L d : ℕ} (c₁ c₂ : Fin K × Fin L × Fin d → ℤ)
    (t s : ℕ) :
    derivEvalPoly m (fun p => c₁ p - c₂ p) t s =
      derivEvalPoly m c₁ t s - derivEvalPoly m c₂ t s := by
  unfold derivEvalPoly
  simp_rw [coeffPolyZ_sub, sub_mul, Finset.sum_sub_distrib]

theorem natDegree_derivTermPoly_le (m : ℤ) (t k s l : ℕ) :
    (derivTermPoly m t k s l).natDegree ≤ k := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le k r)

theorem natDegree_derivEvalPoly_le (m : ℤ) {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (t s : ℕ) :
    (derivEvalPoly m c t s).natDegree ≤ K + d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 := natDegree_coeffPolyZ_le c k l
  have h2 := (natDegree_derivTermPoly_le m t k.1 s l.1).trans k.2.le
  omega

theorem polyLen_derivTermPoly_le {m : ℤ} (hm : m ≠ 0) {t k s l T K S_bd L : ℕ}
    (ht : t < T) (hk : k < K) (hs : s ≤ S_bd) (hl : l < L)
    (hS : 1 ≤ S_bd) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    polyLen (derivTermPoly m t k s l) ≤
      (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) := by
  unfold derivTermPoly
  refine (polyLen_sum_le _ _).trans ?_
  have hm1 : 1 ≤ m.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm)
  have hterm : ∀ r ∈ Finset.range (t + 1),
      polyLen (C ((t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) *
        (l : ℤ) ^ (t - r) * m ^ (l * s)) * X ^ (k - r)) ≤
      2 ^ T * K ^ T * S_bd ^ K * L ^ T * m.natAbs ^ (L * S_bd) := by
    intro r hr
    have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [polyLen_C_mul_X_pow]
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have h1 : t.choose r ≤ 2 ^ T := by
      calc t.choose r ≤ ∑ j ∈ Finset.range (t + 1), t.choose j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le))
        _ = 2 ^ t := Nat.sum_range_choose t
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) ht.le
    have h2 : k.descFactorial r ≤ K ^ T := by
      calc k.descFactorial r ≤ k ^ r := Nat.descFactorial_le_pow k r
        _ ≤ K ^ r := Nat.pow_le_pow_left hk.le r
        _ ≤ K ^ T := Nat.pow_le_pow_right hK (hr_le.trans ht.le)
    have h3 : s ^ (k - r) ≤ S_bd ^ K := by
      calc s ^ (k - r) ≤ S_bd ^ (k - r) := Nat.pow_le_pow_left hs _
        _ ≤ S_bd ^ K := Nat.pow_le_pow_right hS ((Nat.sub_le k r).trans hk.le)
    have h4 : l ^ (t - r) ≤ L ^ T := by
      calc l ^ (t - r) ≤ L ^ (t - r) := Nat.pow_le_pow_left hl.le _
        _ ≤ L ^ T := Nat.pow_le_pow_right hL ((Nat.sub_le t r).trans ht.le)
    have h5 : m.natAbs ^ (l * s) ≤ m.natAbs ^ (L * S_bd) :=
      Nat.pow_le_pow_right hm1 (Nat.mul_le_mul hl.le hs)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  have hT_le_pow : t + 1 ≤ 2 ^ T := by
    calc t + 1 ≤ T := ht
      _ ≤ 2 ^ T := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  calc ∑ r ∈ Finset.range (t + 1),
        polyLen (C ((t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) *
          (l : ℤ) ^ (t - r) * m ^ (l * s)) * X ^ (k - r))
      ≤ ∑ _r ∈ Finset.range (t + 1),
          (2 ^ T * K ^ T * S_bd ^ K * L ^ T * m.natAbs ^ (L * S_bd)) :=
        Finset.sum_le_sum hterm
    _ = (t + 1) * (2 ^ T * K ^ T * S_bd ^ K * L ^ T * m.natAbs ^ (L * S_bd)) := by simp
    _ ≤ 2 ^ T * (2 ^ T * K ^ T * S_bd ^ K * L ^ T * m.natAbs ^ (L * S_bd)) :=
        Nat.mul_le_mul_right _ hT_le_pow
    _ = (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) := by
        rw [mul_pow, mul_pow, show (4 : ℕ) ^ T = (2 * 2) ^ T from rfl, mul_pow]
        ring

theorem polyLen_derivEvalPoly_le {m : ℤ} (hm : m ≠ 0) {K L d T S_bd Hc : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (hc : ∀ p, (c p).natAbs ≤ Hc)
    {t s : ℕ} (ht : t < T) (hs : s ≤ S_bd) (hS : 1 ≤ S_bd) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    polyLen (derivEvalPoly m c t s) ≤
      K * L * d * (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) * Hc := by
  unfold derivEvalPoly
  refine (polyLen_sum_le _ _).trans ?_
  have hinner : ∀ l : Fin L,
      polyLen (∑ k : Fin K, coeffPolyZ c k l * derivTermPoly m t k.1 s l.1) ≤
        K * d * (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) * Hc := by
    intro l
    refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin K, polyLen (coeffPolyZ c k l * derivTermPoly m t k.1 s l.1)
        ≤ ∑ k : Fin K, polyLen (coeffPolyZ c k l) * polyLen (derivTermPoly m t k.1 s l.1) :=
          Finset.sum_le_sum fun k _ => polyLen_mul_le _ _
      _ ≤ ∑ _k : Fin K, (d * Hc) * ((4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd)) := by
          refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul
            (polyLen_coeffPolyZ_le c hc k l)
            (polyLen_derivTermPoly_le hm ht k.2 hs l.2 hS hK hL)
      _ = K * ((d * Hc) * ((4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd))) := by simp
      _ = K * d * (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) * Hc := by ring
  calc ∑ l : Fin L, polyLen (∑ k : Fin K, coeffPolyZ c k l * derivTermPoly m t k.1 s l.1)
      ≤ ∑ _l : Fin L, (K * d * (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) * Hc) :=
        Finset.sum_le_sum fun l _ => hinner l
    _ = L * (K * d * (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) * Hc) := by simp
    _ = K * L * d * (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) * Hc := by ring

theorem polyNorm_derivEvalPoly_le {m : ℤ} (hm : m ≠ 0) {K L d T S_bd Hc : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (hc : ∀ p, (c p).natAbs ≤ Hc)
    {t s : ℕ} (ht : t < T) (hs : s ≤ S_bd) (hS : 1 ≤ S_bd) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    polyNorm (derivEvalPoly m c t s) ≤
      K * L * d * (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) * Hc :=
  (polyNorm_le_polyLen _).trans (polyLen_derivEvalPoly_le hm c hc ht hs hS hK hL)

private lemma omega_pow_mul_descFactorial_eq (ω : ℂ) {r t k l : ℕ} (hrt : r ≤ t) :
    ω ^ k * ((k.descFactorial r : ℂ) * ((l : ℂ) * ω) ^ (t - r)) =
      ω ^ t * ((k.descFactorial r : ℂ) * (l : ℂ) ^ (t - r) * ω ^ (k - r)) := by
  by_cases hrk : r ≤ k
  · rw [mul_pow]
    have hpow : ω ^ k * ω ^ (t - r) = ω ^ t * ω ^ (k - r) := by
      rw [← pow_add, ← pow_add, show k + (t - r) = t + (k - r) by omega]
    calc ω ^ k * ((k.descFactorial r : ℂ) * ((l : ℂ) ^ (t - r) * ω ^ (t - r)))
        = (k.descFactorial r : ℂ) * (l : ℂ) ^ (t - r) * (ω ^ k * ω ^ (t - r)) := by ring
      _ = (k.descFactorial r : ℂ) * (l : ℂ) ^ (t - r) * (ω ^ t * ω ^ (k - r)) := by rw [hpow]
      _ = ω ^ t * ((k.descFactorial r : ℂ) * (l : ℂ) ^ (t - r) * ω ^ (k - r)) := by ring
  · have hklt : k < r := Nat.lt_of_not_ge hrk
    simp [Nat.descFactorial_of_lt hklt]

private lemma aeval_derivTermPoly (ω : ℂ) (m : ℤ) (t k s l : ℕ) :
    Polynomial.aeval ω (derivTermPoly m t k s l) =
      ∑ r ∈ Finset.range (t + 1),
        (t.choose r : ℂ) * (k.descFactorial r : ℂ) * (s : ℂ) ^ (k - r) *
          (l : ℂ) ^ (t - r) * (m : ℂ) ^ (l * s) * ω ^ (k - r) := by
  unfold derivTermPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, Polynomial.aeval_C, eq_intCast, map_pow, Polynomial.aeval_X]
  push_cast
  ring

/-- Exact derivative identity with `ω ^ t` factored out:
`iteratedDeriv t (auxOmegaFun ω c) (s : ℂ) = ω ^ t * Polynomial.aeval ω (derivEvalPoly m c t s)`. -/
theorem iteratedDeriv_auxOmegaFun_nat {ω : ℂ} {m : ℤ} (hexp : Complex.exp ω = (m : ℂ))
    {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (t s : ℕ) :
    iteratedDeriv t (auxOmegaFun ω c) (s : ℂ) =
      ω ^ t * Polynomial.aeval ω (derivEvalPoly m c t s) := by
  have hfun : auxOmegaFun ω c = fun z : ℂ =>
      ∑ l : Fin L, ∑ k : Fin K,
        (Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z)) := by
    funext z
    rw [auxOmegaFun_eq_double_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  have hsmooth_inner : ∀ (l : Fin L) (k : Fin K),
      ContDiffAt ℂ t (fun z : ℂ =>
        (Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z))) (s : ℂ) := by
    intro l k
    have h1 : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) :=
      ((((analyticAt_id (𝕜 := ℂ)).pow k.1).mul
        ((analyticAt_const.mul (analyticAt_id (𝕜 := ℂ))).cexp)).contDiffAt).of_le le_top
    exact contDiffAt_const.mul h1
  have hsmooth_outer : ∀ l : Fin L,
      ContDiffAt ℂ t (fun z : ℂ => ∑ k : Fin K,
        (Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z))) (s : ℂ) := fun l =>
    ContDiffAt.sum fun k _ => hsmooth_inner l k
  rw [hfun, iteratedDeriv_fun_sum (fun l _ => hsmooth_outer l)]
  unfold derivEvalPoly
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_fun_sum (fun k _ => hsmooth_inner l k), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsm : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) :=
    ((((analyticAt_id (𝕜 := ℂ)).pow k.1).mul
      ((analyticAt_const.mul (analyticAt_id (𝕜 := ℂ))).cexp)).contDiffAt).of_le le_top
  rw [iteratedDeriv_const_mul _ hsm]
  have hf : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1) (s : ℂ) :=
    ((analyticAt_id (𝕜 := ℂ)).pow k.1).contDiffAt.of_le le_top
  have hg : ContDiffAt ℂ t (fun z : ℂ => Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) :=
    (((analyticAt_const (v := (l.1 : ℂ) * ω)).mul analyticAt_id).cexp).contDiffAt.of_le le_top
  have hmonom :
      iteratedDeriv t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) =
      ∑ r ∈ Finset.range (t + 1),
        (t.choose r : ℂ) * ((k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r)) *
          (((l.1 : ℂ) * ω) ^ (t - r) * ((m : ℂ) ^ (l.1 * s))) := by
    change iteratedDeriv t ((fun z : ℂ => z ^ k.1) * fun z : ℂ =>
      Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) = _
    rw [iteratedDeriv_mul (n := t) (x := (s : ℂ)) hf hg]
    have hpoly_eq : (fun z : ℂ => z ^ k.1) = fun z : ℂ => (Polynomial.X ^ k.1 : ℂ[X]).eval z := by
      funext z; simp
    have hderiv_pow : ∀ r : ℕ,
        iteratedDeriv r (fun z : ℂ => z ^ k.1) (s : ℂ) =
          (k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r) := by
      intro r
      rw [hpoly_eq, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval,
        Polynomial.iterate_derivative_X_pow_eq_C_mul]
      simp
    have hexp_mul : Complex.exp ((l.1 : ℂ) * ω * (s : ℂ)) = (m : ℂ) ^ (l.1 * s) := by
      have h1 : (l.1 : ℂ) * ω * (s : ℂ) = ((l.1 * s : ℕ) : ℂ) * ω := by push_cast; ring
      rw [h1, Complex.exp_nat_mul, hexp]
    have hderiv_exp : ∀ n : ℕ,
        iteratedDeriv n (fun z : ℂ => Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) =
          ((l.1 : ℂ) * ω) ^ n * (m : ℂ) ^ (l.1 * s) := by
      intro n
      rw [iteratedDeriv_cexp_const_mul]
      dsimp only
      rw [hexp_mul]
    simp_rw [hderiv_pow, hderiv_exp]
  rw [hmonom, map_mul, aeval_derivTermPoly, Finset.mul_sum, Finset.mul_sum]
  have hsum_eq :
      ∑ r ∈ Finset.range (t + 1),
        (Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) *
          ((t.choose r : ℂ) * ((k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r)) *
            (((l.1 : ℂ) * ω) ^ (t - r) * (m : ℂ) ^ (l.1 * s))) =
      ∑ r ∈ Finset.range (t + 1),
        ω ^ t * (Polynomial.aeval ω (coeffPolyZ c k l) *
          ((t.choose r : ℂ) * (k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r) *
            (l.1 : ℂ) ^ (t - r) * (m : ℂ) ^ (l.1 * s) * ω ^ (k.1 - r))) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hfac := omega_pow_mul_descFactorial_eq ω (k := k.1) (l := l.1) hrt
    calc (Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) *
          ((t.choose r : ℂ) * ((k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r)) *
            (((l.1 : ℂ) * ω) ^ (t - r) * (m : ℂ) ^ (l.1 * s)))
        = Polynomial.aeval ω (coeffPolyZ c k l) * (t.choose r : ℂ) * (s : ℂ) ^ (k.1 - r) *
            (m : ℂ) ^ (l.1 * s) *
            (ω ^ k.1 * ((k.1.descFactorial r : ℂ) * ((l.1 : ℂ) * ω) ^ (t - r))) := by ring
      _ = Polynomial.aeval ω (coeffPolyZ c k l) * (t.choose r : ℂ) * (s : ℂ) ^ (k.1 - r) *
            (m : ℂ) ^ (l.1 * s) *
            (ω ^ t * ((k.1.descFactorial r : ℂ) * (l.1 : ℂ) ^ (t - r) * ω ^ (k.1 - r))) := by
          rw [hfac]
      _ = ω ^ t * (Polynomial.aeval ω (coeffPolyZ c k l) *
            ((t.choose r : ℂ) * (k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r) *
              (l.1 : ℂ) ^ (t - r) * (m : ℂ) ^ (l.1 * s) * ω ^ (k.1 - r))) := by ring
  rw [hsum_eq, ← Finset.mul_sum]

end OmegaDerivAndBounds

section ConjugatePigeonholeAndDivisibility

private lemma multiset_prod_map_lt_of_nonneg_lt {α : Type*} (s : Multiset α) (hs : s ≠ 0)
    (f g : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a < g a) :
    (s.map f).prod < (s.map g).prod := by
  induction s using Multiset.induction with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha := hf a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht; simpa using ha.2
    · have ht_lt : (t.map f).prod < (t.map g).prod :=
        ih ht fun x hx => hf x (Multiset.mem_cons_of_mem hx)
      have htf_nn : 0 ≤ (t.map f).prod :=
        Multiset.prod_nonneg fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
          exact (hf x (Multiset.mem_cons_of_mem hx)).1
      have htg_pos : 0 < (t.map g).prod :=
        Multiset.prod_pos fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
          have hx' := hf x (Multiset.mem_cons_of_mem hx)
          exact lt_of_le_of_lt hx'.1 hx'.2
      calc f a * (t.map f).prod
          ≤ f a * (t.map g).prod := mul_le_mul_of_nonneg_left ht_lt.le ha.1
        _ < g a * (t.map g).prod := mul_lt_mul_of_pos_right ha.2 htg_pos

/-- **Conjugate Divisibility Criterion via Resultant & Mahler Measure:**
If `Q` is primitive and irreducible over `ℚ` of degree `d ≥ 1`, `U.natDegree ≤ N`, `d * q_deg = N`,
and for every complex root `a` of `Q`, `‖aeval a U‖ < ((polyMahlerInt Q) ^ q_deg)⁻¹ * (max 1 ‖a‖) ^ N`,
then `Q ∣ U` in `Polynomial ℤ`. -/
theorem dvd_of_eval_roots_small {Q U : Polynomial ℤ}
    (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) {N q_deg : ℕ} (hU_deg : U.natDegree ≤ N)
    (hNq : Q.natDegree * q_deg = N)
    (hsmall : ∀ a ∈ (Q.map (Int.castRingHom ℂ)).roots,
      ‖Polynomial.aeval a U‖ < ((polyMahlerInt Q) ^ q_deg)⁻¹ * (max 1 ‖a‖) ^ N) :
    Q ∣ U := by
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  let QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  let UC : Polynomial ℂ := U.map (Int.castRingHom ℂ)
  have hQC_splits : QC.Splits := IsAlgClosed.splits QC
  have hQC_deg : QC.natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
  have hUC_deg : UC.natDegree = U.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective U
  have hroots_card : QC.roots.card = Q.natDegree := by
    rw [← hQC_deg, hQC_splits.natDegree_eq_card_roots]
  have hroots_ne : QC.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hroots_card
    omega
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map (fun x => ‖x‖)).prod := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a xs ih => simp [ih]
  have hres_C : ((Q.resultant U : ℤ) : ℂ) =
      QC.leadingCoeff ^ U.natDegree * (QC.roots.map UC.eval).prod := by
    have hres_map : ((Q.resultant U : ℤ) : ℂ) = QC.resultant UC QC.natDegree UC.natDegree := by
      simp [QC, UC, hQC_deg, hUC_deg]
    rw [hres_map, hUC_deg]
    exact Polynomial.resultant_eq_prod_eval QC UC U.natDegree hUC_deg.le hQC_splits
  have hnorm_res : ‖((Q.resultant U : ℤ) : ℂ)‖ =
      ‖QC.leadingCoeff‖ ^ U.natDegree * (QC.roots.map (fun a => ‖UC.eval a‖)).prod := by
    rw [hres_C, norm_mul, norm_pow, hnorm_prod, Multiset.map_map]
    rfl
  have hlead_ge1 : (1 : ℝ) ≤ ‖QC.leadingCoeff‖ := by
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hlc_C : QC.leadingCoeff = ((Q.leadingCoeff : ℤ) : ℂ) := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hQC_deg, Polynomial.coeff_map]
      rfl
    rw [hlc_C, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hlc_ne
  have hlead_pow : ‖QC.leadingCoeff‖ ^ U.natDegree ≤ ‖QC.leadingCoeff‖ ^ N :=
    pow_le_pow_right₀ hlead_ge1 hU_deg
  have hprod_lt :
      (QC.roots.map (fun a => ‖UC.eval a‖)).prod <
      (QC.roots.map (fun a => ((polyMahlerInt Q) ^ q_deg)⁻¹ * (max 1 ‖a‖) ^ N)).prod := by
    refine multiset_prod_map_lt_of_nonneg_lt QC.roots hroots_ne _ _ fun a ha => ?_
    have hev : UC.eval a = Polynomial.aeval a U := by
      simp [UC, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hev]
    exact ⟨norm_nonneg _, hsmall a ha⟩
  have hprod_rhs :
      (QC.roots.map (fun a => ((polyMahlerInt Q) ^ q_deg)⁻¹ * (max 1 ‖a‖) ^ N)).prod =
      (((polyMahlerInt Q) ^ q_deg)⁻¹) ^ Q.natDegree *
        ((QC.roots.map (fun a => max 1 ‖a‖)).prod) ^ N := by
    let c : ℝ := ((polyMahlerInt Q) ^ q_deg)⁻¹
    have hmap_const : (QC.roots.map (fun _ : ℂ => c)).prod = c ^ Q.natDegree := by
      rw [Multiset.map_const', Multiset.prod_replicate, hroots_card]
    have hmap_pow : (QC.roots.map (fun a : ℂ => (max 1 ‖a‖) ^ N)).prod =
        ((QC.roots.map (fun a : ℂ => max 1 ‖a‖)).prod) ^ N :=
      Multiset.prod_map_pow
    calc (QC.roots.map (fun a => c * (max 1 ‖a‖) ^ N)).prod
        = (QC.roots.map (fun _ => c)).prod *
            (QC.roots.map (fun a => (max 1 ‖a‖) ^ N)).prod := by
          clear hprod_lt
          induction QC.roots using Multiset.induction with
          | empty => simp
          | cons x xs ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons]
            rw [ih]
            ring
      _ = c ^ Q.natDegree * ((QC.roots.map (fun a => max 1 ‖a‖)).prod) ^ N := by
          rw [hmap_const, hmap_pow]
  have hmahler_eq : ‖QC.leadingCoeff‖ * (QC.roots.map (fun a => max 1 ‖a‖)).prod = polyMahlerInt Q :=
    (Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots QC).symm
  have hmQ_pos : 0 < polyMahlerInt Q := polyMahlerInt_pos_of_ne_zero hQ_ne
  have hcancel : (((polyMahlerInt Q) ^ q_deg)⁻¹) ^ Q.natDegree * (polyMahlerInt Q) ^ N = 1 := by
    rw [← inv_pow, ← pow_mul, mul_comm q_deg Q.natDegree, hNq, ← mul_pow,
      inv_mul_cancel₀ hmQ_pos.ne', one_pow]
  have hlt1 : ‖((Q.resultant U : ℤ) : ℂ)‖ < 1 := by
    rw [hnorm_res]
    calc ‖QC.leadingCoeff‖ ^ U.natDegree * (QC.roots.map (fun a => ‖UC.eval a‖)).prod
        < ‖QC.leadingCoeff‖ ^ N *
            (QC.roots.map (fun a => ((polyMahlerInt Q) ^ q_deg)⁻¹ * (max 1 ‖a‖) ^ N)).prod := by
          have h0 : 0 ≤ (QC.roots.map (fun a => ‖UC.eval a‖)).prod :=
            Multiset.prod_nonneg fun y hy => by
              obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy
              exact norm_nonneg _
          have hpos : 0 < ‖QC.leadingCoeff‖ ^ N := pow_pos (lt_of_lt_of_le zero_lt_one hlead_ge1) N
          calc ‖QC.leadingCoeff‖ ^ U.natDegree * (QC.roots.map (fun a => ‖UC.eval a‖)).prod
              ≤ ‖QC.leadingCoeff‖ ^ N * (QC.roots.map (fun a => ‖UC.eval a‖)).prod :=
                mul_le_mul_of_nonneg_right hlead_pow h0
            _ < ‖QC.leadingCoeff‖ ^ N * _ := mul_lt_mul_of_pos_left hprod_lt hpos
      _ = (((polyMahlerInt Q) ^ q_deg)⁻¹) ^ Q.natDegree *
            (‖QC.leadingCoeff‖ * (QC.roots.map (fun a => max 1 ‖a‖)).prod) ^ N := by
          rw [hprod_rhs, mul_pow]; ring
      _ = (((polyMahlerInt Q) ^ q_deg)⁻¹) ^ Q.natDegree * (polyMahlerInt Q) ^ N := by
          rw [hmahler_eq]
      _ = 1 := hcancel
  have hnotcop := (not_isCoprime_of_norm_resultant_int_lt_one hlt1).2
  have hdvdQ : Q.map (Int.castRingHom ℚ) ∣ U.map (Int.castRingHom ℚ) := by
    by_contra hndvd
    exact hnotcop (hQ_irr.coprime_iff_not_dvd.mpr hndvd)
  exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q U hQ_prim).mpr hdvdQ

private lemma cellIndex_eq_imp_abs_sub_le {M : ℝ} (hM : 0 < M) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hcell : min (N₀ - 1) ⌊(u + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
      min (N₀ - 1) ⌊(v + M) * (N₀ : ℝ) / (2 * M)⌋₊) :
    |u - v| ≤ 2 * M / (N₀ : ℝ) := by
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  let idx := min (N₀ - 1) ⌊(u + M) * (N₀ : ℝ) / (2 * M)⌋₊
  have hub : ∀ x : ℝ, |x| ≤ M →
      min (N₀ - 1) ⌊(x + M) * (N₀ : ℝ) / (2 * M)⌋₊ = idx →
      (idx : ℝ) * (2 * M) / (N₀ : ℝ) ≤ x + M ∧
        x + M ≤ ((idx : ℝ) + 1) * (2 * M) / (N₀ : ℝ) := by
    intro x hx hix
    have hx_bounds := abs_le.mp hx
    have hxM : 0 ≤ x + M := by linarith [hx_bounds.1]
    have h0 : 0 ≤ (x + M) * (N₀ : ℝ) / (2 * M) := by positivity
    have htop : (x + M) * (N₀ : ℝ) / (2 * M) ≤ (N₀ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hx_bounds.2]
    let fx : ℕ := ⌊(x + M) * (N₀ : ℝ) / (2 * M)⌋₊
    have hfx_le : (fx : ℝ) ≤ (x + M) * (N₀ : ℝ) / (2 * M) := Nat.floor_le h0
    have hfx_lt : (x + M) * (N₀ : ℝ) / (2 * M) < (fx : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases hcap : fx ≤ N₀ - 1
    · have hid : idx = fx := by rw [← hix]; exact min_eq_right hcap
      rw [hid]
      constructor
      · rw [div_le_iff₀ hN₀_pos]
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * M)).mp hfx_le
        linarith
      · rw [le_div_iff₀ hN₀_pos]
        have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * M)).mp hfx_lt
        linarith
    · have hge : N₀ ≤ fx := by omega
      have hid : idx = N₀ - 1 := by rw [← hix]; exact min_eq_left (by omega)
      have hN_cast : ((N₀ - 1 : ℕ) : ℝ) + 1 = (N₀ : ℝ) := by
        rw [Nat.cast_sub hN₀, Nat.cast_one]; ring
      rw [hid]
      constructor
      · have hle_f : ((N₀ - 1 : ℕ) : ℝ) ≤ (fx : ℝ) := by exact_mod_cast (by omega : N₀ - 1 ≤ fx)
        have h1 : ((N₀ - 1 : ℕ) : ℝ) ≤ (x + M) * (N₀ : ℝ) / (2 * M) := hle_f.trans hfx_le
        rw [div_le_iff₀ hN₀_pos]
        exact (le_div_iff₀ (by positivity : 0 < 2 * M)).mp h1
      · rw [hN_cast, le_div_iff₀ hN₀_pos]
        nlinarith [hx_bounds.2]
  obtain ⟨hu1, hu2⟩ := hub u hu rfl
  obtain ⟨hv1, hv2⟩ := hub v hv hcell.symm
  have hspan : ((idx : ℝ) + 1) * (2 * M) / (N₀ : ℝ) - (idx : ℝ) * (2 * M) / (N₀ : ℝ) =
      2 * M / (N₀ : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- **Re/Im Conjugate-Pigeonhole Step (`K * L = 3 * S * T`):**
Constructs a nonzero integer coefficient tuple `c : Fin K × Fin L × Fin d → ℤ` bounded by
`Hc = (4 * M_coeff * M_Q + 1) ^ 2` such that `Q ∣ derivEvalPoly m c t s` for all `t < T, s < S`. -/
theorem exists_aux_coeffs_dvd {Q : Polynomial ℤ}
    (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) {m : ℤ} (hm : m ≠ 0)
    {K L S T q_deg : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hS : 1 ≤ S) (hT : 1 ≤ T)
    (hKL : K * L = 3 * S * T) (hNq : Q.natDegree * q_deg = K + Q.natDegree) :
    let d : ℕ := Q.natDegree
    let M_coeff : ℕ := K * L * d * (4 * K * L) ^ T * S ^ K * m.natAbs ^ (L * S)
    let M_Q : ℕ := ((d + 1) * polyNorm Q) ^ q_deg
    let C₀ : ℕ := 4 * M_coeff * M_Q + 1
    let Hc : ℕ := C₀ ^ 2
    ∃ c : Fin K × Fin L × Fin d → ℤ,
      (∃ p, c p ≠ 0) ∧ (∀ p, (c p).natAbs ≤ Hc) ∧
      ∀ t < T, ∀ s < S, Q ∣ derivEvalPoly m c t s := by
  classical
  intro d M_coeff M_Q C₀ Hc
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hm1 : 1 ≤ m.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm)
  have hH1 : 1 ≤ polyNorm Q := one_le_polyNorm_of_ne_zero hQ_ne
  have hMcoeff1 : 1 ≤ M_coeff := by
    dsimp only [M_coeff]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hL) hQ_deg)
      (Nat.pow_pos (by positivity))) (Nat.pow_pos hS)) (Nat.pow_pos hm1)
  have hMQ1 : 1 ≤ M_Q := by
    dsimp only [M_Q]
    exact Nat.pow_pos (Nat.mul_pos (Nat.succ_pos d) hH1)
  have hC₀_pos : 1 ≤ C₀ := by dsimp only [C₀]; omega
  have hHc1 : 1 ≤ Hc := by dsimp only [Hc]; exact Nat.pow_pos hC₀_pos
  let N₀ : ℕ := C₀ * Hc
  have hN₀1 : 1 ≤ N₀ := Nat.mul_pos hC₀_pos hHc1
  let QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hQC_deg : QC.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
  have hQC_splits : QC.Splits := IsAlgClosed.splits QC
  have hroots_card : QC.roots.card = d := by
    rw [← hQC_deg, hQC_splits.natDegree_eq_card_roots]
  let r_vec : Fin d → ℂ := fun i =>
    QC.roots.toList.get ⟨i.1, by simp [Multiset.length_toList, hroots_card, i.2]⟩
  have hr_vec_mem : ∀ a ∈ QC.roots, ∃ i : Fin d, r_vec i = a := by
    intro a ha
    have ha_list : a ∈ QC.roots.toList := Multiset.mem_toList.mpr ha
    obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp ha_list
    have hi : idx.1 < d := by simpa [Multiset.length_toList, hroots_card] using idx.2
    exact ⟨⟨idx.1, hi⟩, hidx_eq⟩
  let w : Fin d → ℝ := fun i => (max 1 ‖r_vec i‖) ^ (K + d)
  have hw1 : ∀ i : Fin d, 1 ≤ w i := fun i => one_le_pow₀ (le_max_left 1 _)
  have hw_pos : ∀ i : Fin d, 0 < w i := fun i => lt_of_lt_of_le one_pos (hw1 i)
  let M : ℝ := (M_coeff * Hc : ℕ)
  have hM_pos : 0 < M := by
    have : 1 ≤ M_coeff * Hc := Nat.mul_pos hMcoeff1 hHc1
    dsimp only [M]
    exact_mod_cast this
  let z_val : (Fin K × Fin L × Fin d → Fin (Hc + 1)) → Fin S × Fin T × Fin d → ℂ :=
    fun f ⟨s, t, i⟩ =>
      Polynomial.aeval (r_vec i) (derivEvalPoly m (fun p => ((f p : ℕ) : ℤ)) t.1 s.1) /
        (w i : ℂ)
  have hz_bound : ∀ f s t i, ‖z_val f (s, t, i)‖ ≤ M := by
    intro f s t i
    dsimp only [z_val]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos i),
      div_le_iff₀ (hw_pos i)]
    have hc_f : ∀ p, (((f p : ℕ) : ℤ)).natAbs ≤ Hc := fun p => by
      rw [Int.natAbs_natCast]
      exact Nat.lt_succ_iff.mp (f p).2
    have hlen := polyLen_derivEvalPoly_le hm (fun p => ((f p : ℕ) : ℤ)) hc_f t.2 s.2.le
      hS hK hL
    have hdeg := natDegree_derivEvalPoly_le m (fun p => ((f p : ℕ) : ℤ)) t.1 s.1
    have heval := norm_aeval_le_polyLen (r_vec i) (derivEvalPoly m (fun p => ((f p : ℕ) : ℤ)) t.1 s.1)
      (le_max_left 1 ‖r_vec i‖) (le_max_right 1 ‖r_vec i‖) hdeg
    refine heval.trans ?_
    have hcast : ((polyLen (derivEvalPoly m (fun p => ((f p : ℕ) : ℤ)) t.1 s.1) : ℕ) : ℝ) ≤ M := by
      dsimp only [M]
      exact_mod_cast hlen
    exact mul_le_mul_of_nonneg_right hcast (hw_pos i).le
  let box : (Fin K × Fin L × Fin d → Fin (Hc + 1)) →
      Fin S × Fin T × Fin d → Fin N₀ × Fin N₀ :=
    fun f q =>
      (⟨min (N₀ - 1) ⌊((z_val f q).re + M) * (N₀ : ℝ) / (2 * M)⌋₊, by omega⟩,
       ⟨min (N₀ - 1) ⌊((z_val f q).im + M) * (N₀ : ℝ) / (2 * M)⌋₊, by omega⟩)
  have hcard_lt :
      Fintype.card (Fin S × Fin T × Fin d → Fin N₀ × Fin N₀) <
      Fintype.card (Fin K × Fin L × Fin d → Fin (Hc + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hlhs : (N₀ * N₀) ^ (S * (T * d)) = (C₀ ^ 2) ^ (3 * S * T * d) := by
      have hN₀_eq : N₀ * N₀ = (C₀ ^ 2) ^ 3 := by dsimp only [N₀, Hc]; ring
      rw [hN₀_eq, ← pow_mul]
      congr 1
      ring
    have hrhs : (Hc + 1) ^ (K * (L * d)) = (C₀ ^ 2 + 1) ^ (3 * S * T * d) := by
      congr 1
      rw [← mul_assoc, hKL]
    rw [hlhs, hrhs]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by positivity)
  obtain ⟨f₁, f₂, hne, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
  let c : Fin K × Fin L × Fin d → ℤ := fun p => ((f₁ p : ℕ) : ℤ) - ((f₂ p : ℕ) : ℤ)
  refine ⟨c, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    refine ⟨p, ?_⟩
    have : (f₁ p : ℕ) ≠ (f₂ p : ℕ) := Fin.val_ne_of_ne hp
    dsimp only [c]
    omega
  · intro p
    have h1 := (f₁ p).isLt
    have h2 := (f₂ p).isLt
    dsimp only [c]
    omega
  · intro t ht s hs
    refine dvd_of_eval_roots_small hQ_prim hQ_irr hQ_deg
      (natDegree_derivEvalPoly_le m c t s) hNq fun a ha => ?_
    obtain ⟨i, rfl⟩ := hr_vec_mem a ha
    have hq_eq := congrFun hbox_eq (⟨s, hs⟩, ⟨t, ht⟩, i)
    have hre_cell :
        min (N₀ - 1) ⌊((z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).re + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
        min (N₀ - 1) ⌊((z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).re + M) * (N₀ : ℝ) / (2 * M)⌋₊ := by
      exact congrArg (fun p : Fin N₀ × Fin N₀ => p.1.1) hq_eq
    have him_cell :
        min (N₀ - 1) ⌊((z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).im + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
        min (N₀ - 1) ⌊((z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).im + M) * (N₀ : ℝ) / (2 * M)⌋₊ := by
      exact congrArg (fun p : Fin N₀ × Fin N₀ => p.2.1) hq_eq
    have hre1 : |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).re| ≤ M :=
      (Complex.abs_re_le_norm _).trans (hz_bound f₁ ⟨s, hs⟩ ⟨t, ht⟩ i)
    have hre2 : |(z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).re| ≤ M :=
      (Complex.abs_re_le_norm _).trans (hz_bound f₂ ⟨s, hs⟩ ⟨t, ht⟩ i)
    have him1 : |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).im| ≤ M :=
      (Complex.abs_im_le_norm _).trans (hz_bound f₁ ⟨s, hs⟩ ⟨t, ht⟩ i)
    have him2 : |(z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).im| ≤ M :=
      (Complex.abs_im_le_norm _).trans (hz_bound f₂ ⟨s, hs⟩ ⟨t, ht⟩ i)
    have hre_diff := cellIndex_eq_imp_abs_sub_le hM_pos hN₀1 hre1 hre2 hre_cell
    have him_diff := cellIndex_eq_imp_abs_sub_le hM_pos hN₀1 him1 him2 him_cell
    have hsub_z :
        Polynomial.aeval (r_vec i) (derivEvalPoly m c t s) / (w i : ℂ) =
        z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i) := by
      dsimp only [z_val, c]
      rw [derivEvalPoly_sub, map_sub, sub_div]
    have hnorm_z : ‖Polynomial.aeval (r_vec i) (derivEvalPoly m c t s)‖ / w i ≤
        4 * M / (N₀ : ℝ) := by
      have h1 : ‖Polynomial.aeval (r_vec i) (derivEvalPoly m c t s)‖ / w i =
          ‖z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)‖ := by
        rw [← hsub_z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos i)]
      rw [h1]
      calc ‖z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)‖
          ≤ |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).re| +
            |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).re - (z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).re| +
            |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).im - (z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).im| := by
            simp
        _ ≤ 2 * M / (N₀ : ℝ) + 2 * M / (N₀ : ℝ) := add_le_add hre_diff him_diff
        _ = 4 * M / (N₀ : ℝ) := by ring
    have hmQ_le : (polyMahlerInt Q) ^ q_deg ≤ (M_Q : ℝ) := by
      have h1 : polyMahlerInt Q ≤ Real.sqrt ((d : ℝ) + 1) * polySupNormInt Q := by
        have h := (Q.map (Int.castRingHom ℂ)).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
        rwa [hQC_deg] at h
      have hsq : Real.sqrt ((d : ℝ) + 1) ≤ (d : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
          (by norm_num)⟩
      have hsup : polySupNormInt Q = (polyNorm Q : ℝ) := polySupNormInt_eq_polyNorm Q
      have hm_le : polyMahlerInt Q ≤ (((d + 1) * polyNorm Q : ℕ) : ℝ) := by
        calc polyMahlerInt Q ≤ Real.sqrt ((d : ℝ) + 1) * polySupNormInt Q := h1
          _ ≤ ((d : ℝ) + 1) * (polyNorm Q : ℝ) := by
              rw [hsup]
              exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
          _ = (((d + 1) * polyNorm Q : ℕ) : ℝ) := by push_cast; ring
      exact (pow_le_pow_left₀ (polyMahlerInt_pos_of_ne_zero hQ_ne).le hm_le q_deg).trans_eq
        (by dsimp only [M_Q]; push_cast; rfl)
    have h4M_lt : 4 * M / (N₀ : ℝ) < ((polyMahlerInt Q) ^ q_deg)⁻¹ := by
      have hmQ_pow_pos : 0 < (polyMahlerInt Q) ^ q_deg := pow_pos (polyMahlerInt_pos_of_ne_zero hQ_ne) q_deg
      rw [← one_div, lt_div_iff₀ hmQ_pow_pos]
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀1
      rw [div_mul_eq_mul_div, div_lt_one hN₀_pos]
      have hnat_lt : 4 * (M_coeff * Hc) * M_Q < C₀ * Hc := by
        dsimp only [C₀]
        calc 4 * (M_coeff * Hc) * M_Q = (4 * M_coeff * M_Q) * Hc := by ring
          _ < (4 * M_coeff * M_Q + 1) * Hc := by
              nlinarith [hHc1]
      calc 4 * M * (polyMahlerInt Q) ^ q_deg
          ≤ 4 * M * (M_Q : ℝ) := mul_le_mul_of_nonneg_left hmQ_le (by positivity)
        _ = ((4 * (M_coeff * Hc) * M_Q : ℕ) : ℝ) := by dsimp only [M]; push_cast; ring
        _ < (N₀ : ℝ) := by exact_mod_cast hnat_lt
    have hlt_eval := lt_of_le_of_lt hnorm_z h4M_lt
    exact (div_lt_iff₀ (hw_pos i)).mp hlt_eval

private lemma cast_sup_nat_le' {α : Type*} (s : Finset α) (f : α → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a ∈ s, (f a : ℝ) ≤ M) : ((s.sup f : ℕ) : ℝ) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    change ((max (f a) (s.sup f) : ℕ) : ℝ) ≤ M
    rw [Nat.cast_max]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Divisibility evaluation transfer: if `Q ∣ U` in `ℤ[X]` (`Q ≠ 0`, `U.natDegree ≤ N`), then
`‖aeval ω U‖ ≤ (N + 1) ^ 2 * (2 * max 1 ‖ω‖) ^ N * polyNorm U * ‖aeval ω Q‖`. -/
theorem norm_aeval_le_of_dvd {Q U : Polynomial ℤ} (hQ : Q ≠ 0) {N : ℕ}
    (hU_deg : U.natDegree ≤ N) (hdvd : Q ∣ U) (ω : ℂ) :
    ‖Polynomial.aeval ω U‖ ≤
      (((N + 1) ^ 2 : ℕ) : ℝ) * (2 * max 1 ‖ω‖) ^ N * (polyNorm U : ℝ) *
        ‖Polynomial.aeval ω Q‖ := by
  by_cases hU0 : U = 0
  · subst hU0; simp
  rcases hdvd with ⟨Qu, rfl⟩
  have hQu0 : Qu ≠ 0 := right_ne_zero_of_mul hU0
  have hQu_deg : Qu.natDegree ≤ N := by
    have hmul := Polynomial.natDegree_mul hQ hQu0
    omega
  have hQu_mahler : polyMahlerInt Qu ≤ polyMahlerInt (Q * Qu) := by
    unfold polyMahlerInt
    rw [Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
    exact le_mul_of_one_le_left (Polynomial.mahlerMeasure_nonneg _)
      (one_le_mahlerMeasure_of_ne_zero hQ)
  have hU_mahler : polyMahlerInt (Q * Qu) ≤ ((N : ℝ) + 1) * (polyNorm (Q * Qu) : ℝ) := by
    have hQC_deg : ((Q * Qu).map (Int.castRingHom ℂ)).natDegree = (Q * Qu).natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    have hm := ((Q * Qu).map (Int.castRingHom ℂ)).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
    rw [hQC_deg] at hm
    have hsq : Real.sqrt (((Q * Qu).natDegree : ℝ) + 1) ≤ (N : ℝ) + 1 := by
      have h1 : Real.sqrt (((Q * Qu).natDegree : ℝ) + 1) ≤ ((Q * Qu).natDegree : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀
          (by linarith [Nat.cast_nonneg (α := ℝ) (Q * Qu).natDegree]) (by norm_num)⟩
      exact h1.trans (by exact_mod_cast Nat.succ_le_succ hU_deg)
    have hsup : ((Q * Qu).map (Int.castRingHom ℂ)).supNorm = (polyNorm (Q * Qu) : ℝ) :=
      polySupNormInt_eq_polyNorm (Q * Qu)
    rw [hsup] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
  have hQu_norm : (polyNorm Qu : ℝ) ≤ (2 : ℝ) ^ N * ((N : ℝ) + 1) * (polyNorm (Q * Qu) : ℝ) := by
    unfold polyNorm
    refine cast_sup_nat_le' Qu.support (fun k => (Qu.coeff k).natAbs) (by positivity) fun k hk => ?_
    have hk_le : k ≤ Qu.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    let QuC := Qu.map (Int.castRingHom ℂ)
    have hQuC_deg : QuC.natDegree = Qu.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective Qu
    have hnorm : ((Qu.coeff k).natAbs : ℝ) = ‖QuC.coeff k‖ := by
      rw [show QuC.coeff k = ((Qu.coeff k : ℤ) : ℂ) by simp [QuC],
        Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hm := QuC.norm_coeff_le_choose_mul_mahlerMeasure k
    rw [hQuC_deg] at hm
    have hch : (Qu.natDegree.choose k : ℝ) ≤ (2 : ℝ) ^ N := by
      have hch_nat : Qu.natDegree.choose k ≤ 2 ^ Qu.natDegree := by
        rw [← Nat.sum_range_choose Qu.natDegree]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
      exact (by exact_mod_cast hch_nat : (Qu.natDegree.choose k : ℝ) ≤ (2 : ℝ) ^ Qu.natDegree).trans
        (pow_le_pow_right₀ (by norm_num) hQu_deg)
    calc ((Qu.coeff k).natAbs : ℝ) = ‖QuC.coeff k‖ := hnorm
      _ ≤ (Qu.natDegree.choose k : ℝ) * polyMahlerInt Qu := hm
      _ ≤ (2 : ℝ) ^ N * polyMahlerInt Qu :=
          mul_le_mul_of_nonneg_right hch (Polynomial.mahlerMeasure_nonneg _)
      _ ≤ (2 : ℝ) ^ N * (((N : ℝ) + 1) * (polyNorm (Q * Qu) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hQu_mahler.trans hU_mahler) (by positivity)
      _ = (2 : ℝ) ^ N * ((N : ℝ) + 1) * (polyNorm (Q * Qu) : ℝ) := by ring
  have hQu_eval : ‖Polynomial.aeval ω Qu‖ ≤
      (((N + 1) ^ 2 : ℕ) : ℝ) * (2 * max 1 ‖ω‖) ^ N * (polyNorm (Q * Qu) : ℝ) := by
    have hev := norm_aeval_le_polyLen ω Qu (le_max_left 1 ‖ω‖) (le_max_right 1 ‖ω‖) hQu_deg
    have hlen : (polyLen Qu : ℝ) ≤ ((N : ℝ) + 1) * (polyNorm Qu : ℝ) := by
      have h1 : (polyLen Qu : ℝ) ≤ (((Qu.natDegree + 1) * polyNorm Qu : ℕ) : ℝ) := by
        exact_mod_cast polyLen_le_natDegree_add_one_mul_polyNorm Qu
      push_cast at h1
      have hdegR : (Qu.natDegree : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hQu_deg
      exact h1.trans (mul_le_mul_of_nonneg_right hdegR (Nat.cast_nonneg _))
    calc ‖Polynomial.aeval ω Qu‖
        ≤ (polyLen Qu : ℝ) * (max 1 ‖ω‖) ^ N := hev
      _ ≤ (((N : ℝ) + 1) * (polyNorm Qu : ℝ)) * (max 1 ‖ω‖) ^ N :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ ≤ (((N : ℝ) + 1) * ((2 : ℝ) ^ N * ((N : ℝ) + 1) * (polyNorm (Q * Qu) : ℝ))) *
            (max 1 ‖ω‖) ^ N := by gcongr
      _ = (((N + 1) ^ 2 : ℕ) : ℝ) * (2 * max 1 ‖ω‖) ^ N * (polyNorm (Q * Qu) : ℝ) := by
          push_cast; rw [mul_pow]; ring
  rw [map_mul, norm_mul, mul_comm ‖Polynomial.aeval ω Q‖]
  exact mul_le_mul_of_nonneg_right hQu_eval (norm_nonneg _)

end ConjugatePigeonholeAndDivisibility

section DifferentialAnnihilatorAndResultant

/-- Complex polynomial differential shift along a list of frequencies `bs : List ℂ`. -/
noncomputable def polyDiffListC (a : ℂ) : List ℂ → ℂ[X] → ℂ[X]
  | [], P => P
  | b :: bs, P => polyDiffListC a bs (polyDiffShift (a - b) P)

theorem diffList_poly_mul_exp_eq (a : ℂ) :
    ∀ (bs : List ℂ) (P : ℂ[X]),
      diffList bs (fun z => P.eval z * Complex.exp (a * z)) =
        fun z => (polyDiffListC a bs P).eval z * Complex.exp (a * z) := by
  intro bs
  induction bs with
  | nil => intro P; rfl
  | cons b bs ih =>
    intro P
    simp only [diffList, polyDiffListC, diffShift_poly_mul_exp_general]
    exact ih (polyDiffShift (a - b) P)

theorem natDegree_and_leadingCoeff_polyDiffShift {c : ℂ} (hc : c ≠ 0) {P : ℂ[X]} (hP : P ≠ 0) :
    polyDiffShift c P ≠ 0 ∧ (polyDiffShift c P).natDegree = P.natDegree ∧
      (polyDiffShift c P).leadingCoeff = c * P.leadingCoeff := by
  have hle : (polyDiffShift c P).natDegree ≤ P.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)
    · exact Polynomial.natDegree_C_mul_le c P
  have hcoeff : (polyDiffShift c P).coeff P.natDegree = c * P.leadingCoeff := by
    unfold polyDiffShift
    rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
    have htop : P.coeff (P.natDegree + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree)
    rw [htop, zero_mul, zero_add]
    rfl
  have hc_ne : (polyDiffShift c P).coeff P.natDegree ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero hc (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hne : polyDiffShift c P ≠ 0 := fun h0 => hc_ne (by simp [h0])
  have hdeg : (polyDiffShift c P).natDegree = P.natDegree :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc_ne)
  refine ⟨hne, hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff]

theorem natDegree_and_leadingCoeff_polyDiffListC (a : ℂ) :
    ∀ (bs : List ℂ), (∀ b ∈ bs, b ≠ a) → ∀ {P : ℂ[X]}, P ≠ 0 →
      polyDiffListC a bs P ≠ 0 ∧ (polyDiffListC a bs P).natDegree = P.natDegree ∧
        (polyDiffListC a bs P).leadingCoeff = (bs.map (fun b => a - b)).prod * P.leadingCoeff := by
  intro bs
  induction bs with
  | nil =>
    intro _ P hP
    exact ⟨hP, rfl, by simp [polyDiffListC]⟩
  | cons b bs ih =>
    intro hne P hP
    have hba : a - b ≠ 0 := sub_ne_zero.mpr (hne b (List.mem_cons_self ..)).symm
    have h1 := natDegree_and_leadingCoeff_polyDiffShift hba hP
    have ih' := ih (fun x hx => hne x (List.mem_cons_of_mem b hx)) h1.1
    refine ⟨ih'.1, ih'.2.1.trans h1.2.1, ?_⟩
    rw [polyDiffListC, ih'.2.2, h1.2.2, List.map_cons, List.prod_cons]
    ring

private lemma diffList_comm_list' (a b : List ℂ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    diffList b (diffList a g) = diffList a (diffList b g) := by
  induction a generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [diffList]
    rw [ih (diffShift_differentiable x hg), ← diffList_comm_shift b x hg]

theorem diffOp_auxOmegaFun_eq_zero (ω : ℂ) {K L d : ℕ} (hK : 1 ≤ K)
    (c : Fin K × Fin L × Fin d → ℤ) :
    diffOp (fun i => (expPolyOpList (fun l : Fin L => (l.1 : ℂ) * ω) (fun _ => K - 1)).getD i 0)
      (L * K) (auxOmegaFun ω c) = 0 := by
  let ω_op : Fin L → ℂ := fun l => (l.1 : ℂ) * ω
  let d_op : Fin L → ℕ := fun _ => K - 1
  have hsum_deg : ∑ _j : Fin L, (d_op _j + 1) = L * K := by
    simp [d_op, Nat.sub_add_cancel hK]
  change diffOp (fun i => (expPolyOpList ω_op d_op).getD i 0) (L * K)
    (expPoly (auxOmegaCoeffPoly ω c) ω_op) = 0
  rw [← hsum_deg]
  exact diffOp_expPoly_eq_zero _ ω_op d_op fun l => natDegree_auxOmegaCoeffPoly_le ω hK c l

private lemma list_prod_norm_ge_of_forall_ge {xs : List ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hxs : ∀ b ∈ xs, r ≤ ‖c - b‖) :
    r ^ xs.length ≤ ‖(xs.map (fun b => c - b)).prod‖ := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons, norm_mul]
    have hb := hxs b (by simp)
    have hbs := ih (fun x hx => hxs x (by simp [hx]))
    exact mul_le_mul hb hbs (by positivity) (hr.trans hb)

/-- Differential annihilator lower bound for `auxOmegaFun ω c` on `closedBall 0 r₀`:
if `l₀ : Fin L` has `auxOmegaCoeffPoly ω c l₀ ≠ 0`, then setting `k₀ := (auxOmegaCoeffPoly ω c l₀).natDegree`
(so `coeffPolyZ c ⟨k₀, _⟩ l₀ ≠ 0`), `max ‖auxOmegaFun ω c‖` on `closedBall 0 r₀` lower-bounds
`‖aeval ω (coeffPolyZ c ⟨k₀, _⟩ l₀)‖` explicitly. -/
theorem diffList_auxOmegaFun_lower_bound {ω : ℂ} (hω : ω ≠ 0) {K L d : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) {r₀ w : ℝ} (hr₀ : 1 ≤ r₀) (hw_inv : ‖ω‖⁻¹ ≤ w) (hw_norm : ‖ω‖ ≤ w)
    (c : Fin K × Fin L × Fin d → ℤ) (l₀ : Fin L) (hl₀_ne : auxOmegaCoeffPoly ω c l₀ ≠ 0) :
    let k₀ : ℕ := (auxOmegaCoeffPoly ω c l₀).natDegree
    ∃ (hk₀ : k₀ < K) (zStar : ℂ),
      zStar ∈ Metric.closedBall (0 : ℂ) r₀ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖auxOmegaFun ω c z‖ ≤ ‖auxOmegaFun ω c zStar‖) ∧
      Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀⟩ l₀) ≠ 0 ∧
      coeffPolyZ c ⟨k₀, hk₀⟩ l₀ ≠ 0 ∧
      ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀⟩ l₀)‖ ≤
        (2 * (L : ℝ) * w ^ 2) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxOmegaFun ω c zStar‖ := by
  intro k₀
  have hk₀_lt : k₀ < K := by
    have := natDegree_auxOmegaCoeffPoly_le ω hK c l₀
    omega
  have hlead_ne : (auxOmegaCoeffPoly ω c l₀).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hl₀_ne
  have hlead_eq : (auxOmegaCoeffPoly ω c l₀).leadingCoeff =
      Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀) * ω ^ k₀ := by
    rw [Polynomial.leadingCoeff]
    exact coeff_auxOmegaCoeffPoly ω c ⟨k₀, hk₀_lt⟩ l₀
  have haeval_ne : Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀) ≠ 0 := by
    intro h0
    apply hlead_ne
    rw [hlead_eq, h0, zero_mul]
  have hPZ_ne : coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀ ≠ 0 := by
    intro h0
    apply haeval_ne
    rw [h0, map_zero]
  let rest : List (Fin L) := (Finset.univ.erase l₀).toList
  have hrest_len : rest.length = L - 1 := by
    dsimp only [rest]
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_fin]
  let otherC : List ℂ := rest.flatMap (fun u => List.replicate K ((u.1 : ℂ) * ω))
  let ls : List ℂ := otherC ++ List.replicate k₀ ((l₀.1 : ℂ) * ω)
  have hls_len : ls.length ≤ K * L := by
    have hother_len : otherC.length = (L - 1) * K := by
      dsimp only [otherC]
      rw [List.length_flatMap]
      calc (rest.map (fun u => (List.replicate K ((u.1 : ℂ) * ω)).length)).sum
          = (rest.map (fun _ => K)).sum := by simp [List.length_replicate]
        _ = rest.length * K := by simp
        _ = (L - 1) * K := by rw [hrest_len]
    dsimp only [ls]
    rw [List.length_append, List.length_replicate, hother_len]
    calc (L - 1) * K + k₀ ≤ (L - 1) * K + K := Nat.add_le_add_left hk₀_lt.le _
      _ = (L - 1 + 1) * K := by rw [add_mul, one_mul]
      _ = L * K := by rw [Nat.sub_add_cancel hL]
      _ = K * L := Nat.mul_comm L K
  have hls_norm : ∀ α ∈ ls, ‖α‖ ≤ (L : ℝ) * w := by
    intro α hα
    dsimp only [ls] at hα
    rcases List.mem_append.mp hα with h1 | h2
    · dsimp only [otherC] at h1
      rw [List.mem_flatMap] at h1
      rcases h1 with ⟨u, _, hu⟩
      rw [(List.mem_replicate.mp hu).2, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast u.2.le) hw_norm (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [(List.mem_replicate.mp h2).2, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast l₀.2.le) hw_norm (norm_nonneg _) (Nat.cast_nonneg _)
  have hterm_diff : ∀ l : Fin L,
      Differentiable ℂ (fun z => (auxOmegaCoeffPoly ω c l).eval z * Complex.exp ((l.1 : ℂ) * ω * z)) :=
    fun l => (auxOmegaCoeffPoly ω c l).differentiable.mul
      ((differentiable_id.const_mul ((l.1 : ℂ) * ω)).cexp)
  have hother_zero : ∀ l ∈ Finset.univ.erase l₀,
      diffList ls (fun z => (auxOmegaCoeffPoly ω c l).eval z * Complex.exp ((l.1 : ℂ) * ω * z)) = 0 := by
    intro l hl
    have hl_rest : l ∈ rest := Finset.mem_toList.mpr hl
    obtain ⟨r₁, r₂, hr⟩ := List.mem_iff_append.mp hl_rest
    let pre : List ℂ := r₁.flatMap (fun u => List.replicate K ((u.1 : ℂ) * ω))
    let post : List ℂ := (r₂.flatMap (fun u => List.replicate K ((u.1 : ℂ) * ω))) ++
      List.replicate k₀ ((l₀.1 : ℂ) * ω)
    have hls_split : ls = pre ++ List.replicate K ((l.1 : ℂ) * ω) ++ post := by
      dsimp only [ls, otherC, pre, post]
      rw [hr, List.flatMap_append, List.flatMap_cons]
      simp only [List.append_assoc]
    have hdeg_l : (auxOmegaCoeffPoly ω c l).natDegree ≤ K - 1 :=
      natDegree_auxOmegaCoeffPoly_le ω hK c l
    have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
    have hrep0 : diffList (List.replicate K ((l.1 : ℂ) * ω))
        (fun z => (auxOmegaCoeffPoly ω c l).eval z * Complex.exp ((l.1 : ℂ) * ω * z)) = 0 := by
      have h0 := diffList_replicate_poly_mul_exp_eq_zero hdeg_l ((l.1 : ℂ) * ω)
      rwa [← hK_eq] at h0
    rw [hls_split, diffList_append, diffList_append, diffList_append,
      diffList_comm_list' pre (List.replicate K ((l.1 : ℂ) * ω)) (hterm_diff l),
      hrep0, diffList_zero, diffList_zero, diffList_zero]
  have hotherC_ne : ∀ b ∈ otherC, b ≠ (l₀.1 : ℂ) * ω := by
    intro b hb hbeq
    dsimp only [otherC] at hb
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨u, hu_rest, hu_rep⟩
    have hu_erase : u ∈ Finset.univ.erase l₀ := Finset.mem_toList.mp hu_rest
    have hu_ne : u ≠ l₀ := (Finset.mem_erase.mp hu_erase).1
    have hb_eq : b = (u.1 : ℂ) * ω := (List.mem_replicate.mp hu_rep).2
    have hmul_eq : (u.1 : ℂ) * ω = (l₀.1 : ℂ) * ω := hb_eq.symm.trans hbeq
    have hval_eq : u.1 = l₀.1 := Nat.cast_injective (mul_right_cancel₀ hω hmul_eq)
    exact hu_ne (Fin.ext hval_eq)
  let P₁ : Polynomial ℂ := polyDiffListC ((l₀.1 : ℂ) * ω) otherC (auxOmegaCoeffPoly ω c l₀)
  have hP₁ := natDegree_and_leadingCoeff_polyDiffListC ((l₀.1 : ℂ) * ω) otherC hotherC_ne hl₀_ne
  have hl₀_eq : diffList ls (fun z => (auxOmegaCoeffPoly ω c l₀).eval z *
        Complex.exp ((l₀.1 : ℂ) * ω * z)) =
      fun z => (Polynomial.derivative^[k₀] P₁).eval z * Complex.exp ((l₀.1 : ℂ) * ω * z) := by
    dsimp only [ls, P₁]
    rw [diffList_append, diffList_poly_mul_exp_eq, diffList_replicate_poly_mul_exp]
  have hls_at_zero : diffList ls (auxOmegaFun ω c) 0 =
      (k₀.factorial : ℂ) * (otherC.map (fun b => (l₀.1 : ℂ) * ω - b)).prod *
        Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀) * ω ^ k₀ := by
    have hsum_fn : auxOmegaFun ω c = fun z => ∑ l : Fin L,
        (auxOmegaCoeffPoly ω c l).eval z * Complex.exp ((l.1 : ℂ) * ω * z) := rfl
    rw [hsum_fn, diffList_finset_sum Finset.univ ls _ (fun l _ => hterm_diff l)]
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
    have hsum0 : ∑ x ∈ Finset.univ.erase l₀,
        diffList ls (fun z => (auxOmegaCoeffPoly ω c x).eval z *
          Complex.exp ((x.1 : ℂ) * ω * z)) 0 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hother_zero x hx]
      rfl
    rw [hsum0, add_zero, hl₀_eq]
    dsimp only
    have hderiv_coeff : (Polynomial.derivative^[k₀] P₁).coeff 0 =
        (k₀.factorial : ℂ) * P₁.leadingCoeff := by
      rw [Polynomial.coeff_iterate_derivative P₁ 0, zero_add, Nat.descFactorial_self,
        nsmul_eq_mul, Polynomial.leadingCoeff, hP₁.2.1]
    rw [mul_zero, Complex.exp_zero, mul_one, ← Polynomial.coeff_zero_eq_eval_zero,
      hderiv_coeff, hP₁.2.2, hlead_eq]
    ring
  have hprod_norm : ‖ω‖ ^ otherC.length ≤
      ‖(otherC.map (fun b => (l₀.1 : ℂ) * ω - b)).prod‖ := by
    have hle_all : ∀ b ∈ otherC, ‖ω‖ ≤ ‖(l₀.1 : ℂ) * ω - b‖ := by
      intro b hb
      dsimp only [otherC] at hb
      rw [List.mem_flatMap] at hb
      rcases hb with ⟨u, hu_rest, hu_rep⟩
      have hu_erase : u ∈ Finset.univ.erase l₀ := Finset.mem_toList.mp hu_rest
      have hu_ne : u ≠ l₀ := (Finset.mem_erase.mp hu_erase).1
      have hb_eq : b = (u.1 : ℂ) * ω := (List.mem_replicate.mp hu_rep).2
      rw [hb_eq]
      have hdiff : (l₀.1 : ℂ) * ω - (u.1 : ℂ) * ω = (((l₀.1 : ℤ) - (u.1 : ℤ) : ℤ) : ℂ) * ω := by
        push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_intCast]
      have hne_z : (l₀.1 : ℤ) - (u.1 : ℤ) ≠ 0 := by
        intro h0
        apply hu_ne
        ext
        omega
      have h1 : (1 : ℝ) ≤ |((l₀.1 : ℤ) - (u.1 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne_z
      exact le_mul_of_one_le_left (norm_nonneg _) (by simpa using h1)
    exact list_prod_norm_ge_of_forall_ge (norm_nonneg _) hle_all
  have hls_norm_pos : 0 < ‖diffList ls (auxOmegaFun ω c) 0‖ := by
    rw [hls_at_zero, norm_mul, norm_mul, norm_mul]
    have hfact_pos : (0 : ℝ) < ‖(k₀.factorial : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact Nat.cast_pos.mpr (Nat.factorial_pos k₀)
    have hprod_pos : 0 < ‖(otherC.map (fun b => (l₀.1 : ℂ) * ω - b)).prod‖ :=
      lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hω) _) hprod_norm
    have haev_pos : 0 < ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ :=
      norm_pos_iff.mpr haeval_ne
    have hω_pos : 0 < ‖ω ^ k₀‖ := by rw [norm_pow]; exact pow_pos (norm_pos_iff.mpr hω) _
    positivity
  have hF_ne_zero : ∃ z : ℂ, auxOmegaFun ω c z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hfun0 : auxOmegaFun ω c = 0 := funext hcon
    have h0 : diffList ls (auxOmegaFun ω c) 0 = 0 := by rw [hfun0, diffList_zero]; rfl
    rw [h0, norm_zero] at hls_norm_pos
    exact lt_irrefl 0 hls_norm_pos
  have hode := diffOp_auxOmegaFun_eq_zero ω hK c
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀
  obtain ⟨zStar, hzStar_mem, hzStar_max, _⟩ :=
    exists_pos_max_on_closedBall_of_diffOp_eq_zero (differentiable_auxOmegaFun ω c) hode hF_ne_zero
      hr₀_pos
  refine ⟨hk₀_lt, zStar, hzStar_mem, hzStar_max, haeval_ne, hPZ_ne, ?_⟩
  -- Lower bound `‖diffList ls (auxOmegaFun ω c) 0‖` in terms of `‖aeval ω P₀‖`.
  have hw_ge1 : 1 ≤ w := by
    by_cases h1 : 1 ≤ ‖ω‖
    · exact h1.trans hw_norm
    · have h2 : 1 ≤ ‖ω‖⁻¹ := one_le_inv₀ (norm_pos_iff.mpr hω) |>.mpr (not_le.mp h1).le
      exact h2.trans hw_inv
  have hω_inv_pow : ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ ≤
      w ^ (K * L) * ‖diffList ls (auxOmegaFun ω c) 0‖ := by
    have hlen_eq : otherC.length + k₀ = ls.length := by
      dsimp only [ls]; rw [List.length_append, List.length_replicate]
    have hω_pow_ge : (1 / w) ^ (K * L) ≤ ‖ω‖ ^ (otherC.length + k₀) := by
      have h1w : 1 / w ≤ ‖ω‖ := by
        have hw_mul : 1 ≤ w * ‖ω‖ := by
          have h1 : ‖ω‖⁻¹ * ‖ω‖ ≤ w * ‖ω‖ := mul_le_mul_of_nonneg_right hw_inv (norm_nonneg _)
          rwa [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hω)] at h1
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc (1 / w) ^ (K * L) ≤ (1 / w) ^ (otherC.length + k₀) :=
            pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hw_ge1 (by positivity))
              (hlen_eq ▸ hls_len)
        _ ≤ ‖ω‖ ^ (otherC.length + k₀) := pow_le_pow_left₀ (by positivity) h1w _
    have hfact1 : (1 : ℝ) ≤ ‖(k₀.factorial : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.factorial_pos k₀
    have hdiff_ge : (1 / w) ^ (K * L) * ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ ≤
        ‖diffList ls (auxOmegaFun ω c) 0‖ := by
      rw [hls_at_zero, norm_mul, norm_mul, norm_mul, norm_pow]
      calc (1 / w) ^ (K * L) * ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖
          ≤ ‖ω‖ ^ (otherC.length + k₀) * ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ :=
            mul_le_mul_of_nonneg_right hω_pow_ge (norm_nonneg _)
        _ = 1 * (‖ω‖ ^ otherC.length * ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ *
              ‖ω‖ ^ k₀) := by rw [pow_add]; ring
        _ ≤ ‖(k₀.factorial : ℂ)‖ * (‖(otherC.map (fun b => (l₀.1 : ℂ) * ω - b)).prod‖ *
              ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ * ‖ω‖ ^ k₀) := by
            gcongr
        _ = ‖(k₀.factorial : ℂ)‖ * ‖(otherC.map (fun b => (l₀.1 : ℂ) * ω - b)).prod‖ *
              ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ * ‖ω‖ ^ k₀ := by ring
    calc ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖
        = w ^ (K * L) * ((1 / w) ^ (K * L) * ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖) := by
          rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by linarith), one_pow, one_mul]
      _ ≤ w ^ (K * L) * ‖diffList ls (auxOmegaFun ω c) 0‖ :=
          mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
  -- Upper bound `‖diffList ls (auxOmegaFun ω c) 0‖` via Cauchy on `sphere 0 r₀`.
  let lam : ℕ → ℂ := fun i => ls.getD i 0
  let M : ℕ := ls.length
  have hlam_norm : ∀ i < M, ‖lam i‖ ≤ (L : ℝ) * w := by
    intro i hi
    have hmem : ls.getD i 0 ∈ ls := by
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact hls_norm _ hmem
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r₀, ‖auxOmegaFun ω c z‖ ≤ ‖auxOmegaFun ω c zStar‖ :=
    fun z hz => hzStar_max z (Metric.sphere_subset_closedBall hz)
  have hcauchy : ∀ s : ℕ, ‖iteratedDeriv s (auxOmegaFun ω c) 0‖ ≤
      (s.factorial : ℝ) * ‖auxOmegaFun ω c zStar‖ := by
    intro s
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s hr₀_pos
      (differentiable_auxOmegaFun ω c).differentiableOn.diffContOnCl hsphere
    exact hc.trans (div_le_self (by positivity) (one_le_pow₀ hr₀))
  have hdiff_upper : ‖diffList ls (auxOmegaFun ω c) 0‖ ≤
      (2 * (L : ℝ) * w) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxOmegaFun ω c zStar‖ := by
    rw [diffList_eq_diffOp, diffOp_eq_sum_iteratedDeriv lam (differentiable_auxOmegaFun ω c)]
    refine (norm_sum_le _ _).trans ?_
    have hLw1 : (1 : ℝ) ≤ (L : ℝ) * w := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hsum_bd : ∑ s ∈ Finset.range (M + 1), ‖diffOpCoeff lam M s * iteratedDeriv s (auxOmegaFun ω c) 0‖ ≤
        ∑ s ∈ Finset.range (M + 1),
          (M.choose s : ℝ) * ((L : ℝ) * w) ^ M * ((M.factorial : ℝ) * ‖auxOmegaFun ω c zStar‖) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [norm_mul]
      have h1 : ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * ((L : ℝ) * w) ^ M := by
        calc ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * ((L : ℝ) * w) ^ (M - s) :=
              norm_diffOpCoeff_le lam (by positivity) M hlam_norm s
          _ ≤ (M.choose s : ℝ) * ((L : ℝ) * w) ^ M := by
              gcongr
              exact Nat.sub_le M s
      have h2 : ‖iteratedDeriv s (auxOmegaFun ω c) 0‖ ≤ (M.factorial : ℝ) * ‖auxOmegaFun ω c zStar‖ :=
        (hcauchy s).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hsM)
          (norm_nonneg _))
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    refine hsum_bd.trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hchoose : ∑ s ∈ Finset.range (M + 1), (M.choose s : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    rw [hchoose]
    have h2Lw1 : (1 : ℝ) ≤ 2 * (L : ℝ) * w := by linarith
    calc (2 : ℝ) ^ M * ((L : ℝ) * w) ^ M * ((M.factorial : ℝ) * ‖auxOmegaFun ω c zStar‖)
        = (2 * (L : ℝ) * w) ^ M * (M.factorial : ℝ) * ‖auxOmegaFun ω c zStar‖ := by
            rw [mul_pow, mul_pow]; ring
      _ ≤ (2 * (L : ℝ) * w) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxOmegaFun ω c zStar‖ := by
          gcongr
  calc ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖
      ≤ w ^ (K * L) * ‖diffList ls (auxOmegaFun ω c) 0‖ := hω_inv_pow
    _ ≤ w ^ (K * L) * ((2 * (L : ℝ) * w) ^ (K * L) * ((K * L).factorial : ℝ) *
          ‖auxOmegaFun ω c zStar‖) := mul_le_mul_of_nonneg_left hdiff_upper (by positivity)
    _ = (2 * (L : ℝ) * w ^ 2) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxOmegaFun ω c zStar‖ := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
        ring

/-- Reusable resultant cofactor upper bound for `two_poly_elimination_not_isCoprime Q U` when
`U ≠ 0`, `U.natDegree ≤ K_bd`, `polyNorm U ≤ 2 ^ E_U`, `polyL2Int Q ≤ 2 ^ (3 * h_eff)`,
`max 1 ‖ω‖ ≤ w ≤ 2 ^ (2 * b)`, and `K_bd + 1 ≤ 2 ^ (25 * b)`. -/
private theorem resultant_cofactor_bounds {ω : ℂ} {Q U : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) (hU_ne : U ≠ 0)
    {d h_eff b w K_bd E_U : ℕ}
    (hd_eq : d = Q.natDegree) (hU_deg : U.natDegree ≤ K_bd)
    (_hK_bd1 : 1 ≤ K_bd) (_hd_le_K : d ≤ K_bd)
    (_hw_ge1 : (1 : ℝ) ≤ (w : ℝ)) (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ))
    (hw_2pow : w ≤ 2 ^ (2 * b)) (hd_2pow : d ≤ 2 ^ (2 * b))
    (hK_2pow : K_bd + 1 ≤ 2 ^ (25 * b))
    (hL2Q : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ (2 : ℝ) ^ (3 * h_eff))
    (hNormU : (polyNorm U : ℝ) ≤ (2 : ℝ) ^ E_U) :
    let W : ℝ := max 1 ‖ω‖
    let cofQ : ℝ := (U.natDegree : ℝ) * W ^ (U.natDegree - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (U.natDegree - 1) *
      (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ Q.natDegree
    let cofU : ℝ := (Q.natDegree : ℝ) * W ^ (Q.natDegree - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ U.natDegree *
      (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ (Q.natDegree - 1)
    cofQ ≤ (2 : ℝ) ^ (25 * b + 2 * K_bd * b + 3 * K_bd * h_eff + d * (25 * b + E_U)) ∧
    cofU ≤ (2 : ℝ) ^ (2 * b + 2 * d * b + 3 * K_bd * h_eff + d * (25 * b + E_U)) := by
  intro W cofQ cofU
  have hW1 : (1 : ℝ) ≤ W := le_max_left _ _
  have hW_2pow : W ≤ (2 : ℝ) ^ (2 * b) := hω_le_w.trans (by exact_mod_cast hw_2pow)
  have hL2U_2pow : polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree ≤ (2 : ℝ) ^ (25 * b + E_U) := by
    have h1 := polyL2_le_sqrt_mul_supNorm (U.map (Int.castRingHom ℂ)) U.natDegree
    have hsup : (U.map (Int.castRingHom ℂ)).supNorm = (polyNorm U : ℝ) := polySupNormInt_eq_polyNorm U
    have hsq : Real.sqrt ((U.natDegree : ℝ) + 1) ≤ (2 : ℝ) ^ (25 * b) := by
      have hle1 : (1 : ℝ) ≤ (U.natDegree : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) U.natDegree]
      have hsq1 : Real.sqrt ((U.natDegree : ℝ) + 1) ≤ (U.natDegree : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hle1 (by norm_num)⟩
      exact hsq1.trans (by exact_mod_cast (Nat.add_le_add_right hU_deg 1).trans hK_2pow)
    rw [hsup] at h1
    calc polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree
        ≤ Real.sqrt ((U.natDegree : ℝ) + 1) * (polyNorm U : ℝ) := h1
      _ ≤ (2 : ℝ) ^ (25 * b) * (2 : ℝ) ^ E_U :=
          mul_le_mul hsq hNormU (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (25 * b + E_U) := (pow_add 2 (25 * b) E_U).symm
  have hL2Q_ge1 : (1 : ℝ) ≤ polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree :=
    one_le_polyL2Int_of_ne_zero (fun h0 => by simp [h0] at hQ_deg)
  have hL2U_ge1 : (1 : ℝ) ≤ polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree :=
    one_le_polyL2Int_of_ne_zero hU_ne
  constructor
  · have hUdeg_R : (U.natDegree : ℝ) ≤ (2 : ℝ) ^ (25 * b) := by
      exact_mod_cast (hU_deg.trans (Nat.le_succ K_bd)).trans hK_2pow
    have hW_pow : W ^ (U.natDegree - 1) ≤ (2 : ℝ) ^ (2 * K_bd * b) := by
      calc W ^ (U.natDegree - 1) ≤ ((2 : ℝ) ^ (2 * b)) ^ (U.natDegree - 1) :=
            pow_le_pow_left₀ (by linarith) hW_2pow _
        _ ≤ ((2 : ℝ) ^ (2 * b)) ^ K_bd :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ((Nat.sub_le _ _).trans hU_deg)
        _ = (2 : ℝ) ^ (2 * K_bd * b) := by rw [← pow_mul]; congr 1; ring
    have hQ_pow : (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (U.natDegree - 1) ≤
        (2 : ℝ) ^ (3 * K_bd * h_eff) := by
      calc (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (U.natDegree - 1)
          ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ (U.natDegree - 1) :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hL2Q _
        _ ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ K_bd :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ((Nat.sub_le _ _).trans hU_deg)
        _ = (2 : ℝ) ^ (3 * K_bd * h_eff) := by rw [← pow_mul]; congr 1; ring
    have hU_pow : (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ Q.natDegree ≤
        (2 : ℝ) ^ (d * (25 * b + E_U)) := by
      rw [← hd_eq]
      calc (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ d
          ≤ ((2 : ℝ) ^ (25 * b + E_U)) ^ d := pow_le_pow_left₀ (polyL2_nonneg _ _) hL2U_2pow _
        _ = (2 : ℝ) ^ (d * (25 * b + E_U)) := by rw [← pow_mul]; congr 1; ring
    calc cofQ ≤ (2 : ℝ) ^ (25 * b) * (2 : ℝ) ^ (2 * K_bd * b) * (2 : ℝ) ^ (3 * K_bd * h_eff) *
            (2 : ℝ) ^ (d * (25 * b + E_U)) := by
          dsimp only [cofQ]
          refine mul_le_mul (mul_le_mul (mul_le_mul hUdeg_R hW_pow (by positivity) (by positivity))
            hQ_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity))
            hU_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
      _ = (2 : ℝ) ^ (25 * b + 2 * K_bd * b + 3 * K_bd * h_eff + d * (25 * b + E_U)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
  · have hd_R : (Q.natDegree : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by
      rw [← hd_eq]; exact_mod_cast hd_2pow
    have hW_pow : W ^ (Q.natDegree - 1) ≤ (2 : ℝ) ^ (2 * d * b) := by
      rw [← hd_eq]
      calc W ^ (d - 1) ≤ ((2 : ℝ) ^ (2 * b)) ^ (d - 1) :=
            pow_le_pow_left₀ (by linarith) hW_2pow _
        _ ≤ ((2 : ℝ) ^ (2 * b)) ^ d :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le d 1)
        _ = (2 : ℝ) ^ (2 * d * b) := by rw [← pow_mul]; congr 1; ring
    have hQ_pow : (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ U.natDegree ≤
        (2 : ℝ) ^ (3 * K_bd * h_eff) := by
      calc (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ U.natDegree
          ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ U.natDegree :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hL2Q _
        _ ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ K_bd :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hU_deg
        _ = (2 : ℝ) ^ (3 * K_bd * h_eff) := by rw [← pow_mul]; congr 1; ring
    have hU_pow : (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ (Q.natDegree - 1) ≤
        (2 : ℝ) ^ (d * (25 * b + E_U)) := by
      rw [← hd_eq]
      calc (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ (d - 1)
          ≤ ((2 : ℝ) ^ (25 * b + E_U)) ^ (d - 1) :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hL2U_2pow _
        _ ≤ ((2 : ℝ) ^ (25 * b + E_U)) ^ d :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le d 1)
        _ = (2 : ℝ) ^ (d * (25 * b + E_U)) := by rw [← pow_mul]; congr 1; ring
    calc cofU ≤ (2 : ℝ) ^ (2 * b) * (2 : ℝ) ^ (2 * d * b) * (2 : ℝ) ^ (3 * K_bd * h_eff) *
            (2 : ℝ) ^ (d * (25 * b + E_U)) := by
          dsimp only [cofU]
          refine mul_le_mul (mul_le_mul (mul_le_mul hd_R hW_pow (by positivity) (by positivity))
            hQ_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity))
            hU_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
      _ = (2 : ℝ) ^ (2 * b + 2 * d * b + 3 * K_bd * h_eff + d * (25 * b + E_U)) := by
          rw [← pow_add, ← pow_add, ← pow_add]

end DifferentialAnnihilatorAndResultant

section IrreducibleOmegaMeasure

private lemma polyL2_Q_le_two_pow {Q : Polynomial ℤ} {d h_eff : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hd_le_heff : d ≤ h_eff)
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff)) :
    polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ (2 : ℝ) ^ (3 * h_eff) := by
  have h1 := polyL2_le_sqrt_mul_supNorm (Q.map (Int.castRingHom ℂ)) Q.natDegree
  have hsup : (Q.map (Int.castRingHom ℂ)).supNorm = (polyNorm Q : ℝ) := polySupNormInt_eq_polyNorm Q
  have hd2 : d + 1 ≤ 2 ^ d := by
    refine Nat.le_induction (by norm_num) (fun k _ ih => ?_) d hd1
    calc k + 1 + 1 ≤ 2 ^ k + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left (Nat.one_le_pow _ 2 (by norm_num)) _
      _ = 2 ^ (k + 1) := by ring
  have hsq : Real.sqrt ((Q.natDegree : ℝ) + 1) ≤ (2 : ℝ) ^ d := by
    have hle1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Q.natDegree]
    have hsq1 : Real.sqrt ((Q.natDegree : ℝ) + 1) ≤ (Q.natDegree : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hle1 (by norm_num)⟩
    rw [← hd_eq] at hsq1 ⊢
    exact hsq1.trans (by exact_mod_cast hd2)
  rw [hsup] at h1
  calc polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree
      ≤ Real.sqrt ((Q.natDegree : ℝ) + 1) * (polyNorm Q : ℝ) := h1
    _ ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (2 * h_eff) := by
        gcongr; exact_mod_cast (Nat.le_add_right _ 2).trans hH2_le
    _ ≤ (2 : ℝ) ^ h_eff * (2 : ℝ) ^ (2 * h_eff) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd_le_heff) (by positivity)
    _ = (2 : ℝ) ^ (3 * h_eff) := by rw [← pow_add]; congr 1; ring

private lemma omega_two_pow_domination_helpers {b w d h_eff S L S₁ T K q_deg : ℕ}
    (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (_hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S)
    (_hq : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b)) :
    4 * K * L ≤ 2 ^ (25 * b) ∧
    K * L * d ≤ 2 ^ (25 * b) ∧
    5 * w * S₁ ≤ 2 ^ (25 * b) ∧
    16 * (S₁ + 1) ≤ 2 ^ (25 * b) ∧
    L * S₁ + 1 ≤ 2 ^ (25 * b) ∧
    K + d + 1 ≤ 2 ^ (25 * b) ∧
    2 * L * w ^ 2 ≤ 2 ^ (25 * b) ∧
    3 * (K * L) + 12 * S₁ * L * w + 1 ≤ S₁ * T := by
  have hb_pow : b ≤ 2 ^ b := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have h1 : 4 * K * L ≤ 2 ^ (25 * b) := by
    have hpow : 4 * K * L = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by
      rw [hK, hL, hS]; ring
    have hconst : 12 * 10 ^ 12 ≤ 2 ^ 44 := by norm_num
    have hw3 : w ^ 3 ≤ 2 ^ (6 * b) := (Nat.pow_le_pow_left hw_2pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have hd2 : d ^ 2 ≤ 2 ^ (4 * b) := (Nat.pow_le_pow_left hd_2pow 2).trans_eq (by rw [← pow_mul]; ring_nf)
    have hb3 : b ^ 3 ≤ 2 ^ (3 * b) := (Nat.pow_le_pow_left hb_pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    rw [hpow]
    calc 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3
        ≤ 2 ^ 44 * 2 ^ (6 * b) * 2 ^ (4 * b) * 2 ^ (3 * b) * 2 ^ (3 * b) := by
          gcongr
      _ = 2 ^ (44 + 6 * b + 4 * b + 3 * b + 3 * b) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (25 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : K * L * d ≤ 2 ^ (25 * b) := by
    have hpow : K * L * d = 3 * 10 ^ 12 * w ^ 3 * d ^ 3 * h_eff * b ^ 3 := by
      rw [hK, hL, hS]; ring
    have hconst : 3 * 10 ^ 12 ≤ 2 ^ 42 := by norm_num
    have hw3 : w ^ 3 ≤ 2 ^ (6 * b) := (Nat.pow_le_pow_left hw_2pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have hd3 : d ^ 3 ≤ 2 ^ (6 * b) := (Nat.pow_le_pow_left hd_2pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have hb3 : b ^ 3 ≤ 2 ^ (3 * b) := (Nat.pow_le_pow_left hb_pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    rw [hpow]
    calc 3 * 10 ^ 12 * w ^ 3 * d ^ 3 * h_eff * b ^ 3
        ≤ 2 ^ 42 * 2 ^ (6 * b) * 2 ^ (6 * b) * 2 ^ (3 * b) * 2 ^ (3 * b) := by
          gcongr
      _ = 2 ^ (42 + 6 * b + 6 * b + 3 * b + 3 * b) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (25 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb1 : 1 ≤ b := by omega
  have h3 : 5 * w * S₁ ≤ 2 ^ (25 * b) := by
    have hle : 5 * w * S₁ ≤ 4 * K * L := by
      have hKL_eq : 4 * K * L = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by
        rw [hK, hL, hS]; ring
      have h5_eq : 5 * w * S₁ = 5 * 10 ^ 6 * w ^ 2 * d * b ^ 2 := by rw [hS₁, hS]; ring
      rw [hKL_eq, h5_eq]
      have hc : 5 * 10 ^ 6 ≤ 12 * 10 ^ 12 := by norm_num
      have hw_pos : 1 ≤ w := by omega
      have hdb : 1 ≤ w * (d * h_eff * b) :=
        Nat.succ_le_of_lt (Nat.mul_pos hw_pos (Nat.mul_pos (Nat.mul_pos hd1 (by omega : 0 < h_eff)) hb1))
      calc 5 * 10 ^ 6 * w ^ 2 * d * b ^ 2
          = (5 * 10 ^ 6) * ((w ^ 2 * d * b ^ 2) * 1) := by ring
        _ ≤ (12 * 10 ^ 12) * ((w ^ 2 * d * b ^ 2) * (w * (d * h_eff * b))) :=
            Nat.mul_le_mul hc (Nat.mul_le_mul_left _ hdb)
        _ = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
    exact hle.trans h1
  have h4 : 16 * (S₁ + 1) ≤ 2 ^ (25 * b) := by
    have hle : 16 * (S₁ + 1) ≤ 4 * K * L := by
      have hS₁1 : 1 ≤ S₁ := Nat.succ_le_of_lt (by rw [hS₁, hS]; positivity)
      have h16 : 16 * (S₁ + 1) ≤ 32 * S₁ := by omega
      have hKL_eq : 4 * K * L = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by
        rw [hK, hL, hS]; ring
      have h32_eq : 32 * S₁ = 32 * 10 ^ 6 * w * d * b ^ 2 := by rw [hS₁, hS]; ring
      have hmul : 32 * S₁ ≤ 4 * K * L := by
        rw [hKL_eq, h32_eq]
        have hc : 32 * 10 ^ 6 ≤ 12 * 10 ^ 12 := by norm_num
        have hw2 : 1 ≤ w ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hrest : 1 ≤ w ^ 2 * d * h_eff * b :=
          Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hw2 hd1) (by omega : 0 < h_eff)) hb1)
        calc 32 * 10 ^ 6 * w * d * b ^ 2
            = (32 * 10 ^ 6) * ((w * d * b ^ 2) * 1) := by ring
          _ ≤ (12 * 10 ^ 12) * ((w * d * b ^ 2) * (w ^ 2 * d * h_eff * b)) :=
              Nat.mul_le_mul hc (Nat.mul_le_mul_left _ hrest)
          _ = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
      exact h16.trans hmul
    exact hle.trans h1
  have h5 : L * S₁ + 1 ≤ 2 ^ (25 * b) := by
    have hle : L * S₁ + 1 ≤ 4 * K * L := by
      have hLS1 : 1 ≤ L * S₁ := Nat.succ_le_of_lt (by rw [hL, hS₁, hS]; positivity)
      have h2LS : L * S₁ + 1 ≤ 2 * (L * S₁) := by omega
      have hKL_eq : 4 * K * L = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by
        rw [hK, hL, hS]; ring
      have hLS_eq : 2 * (L * S₁) = 2 * 10 ^ 9 * w ^ 2 * d * h_eff * b ^ 3 := by
        rw [hL, hS₁, hS]; ring
      have hmul : 2 * (L * S₁) ≤ 4 * K * L := by
        rw [hKL_eq, hLS_eq]
        have hc : 2 * 10 ^ 9 ≤ 12 * 10 ^ 12 := by norm_num
        have hwd : 1 ≤ w * d := Nat.mul_pos (by omega : 0 < w) hd1
        calc 2 * 10 ^ 9 * w ^ 2 * d * h_eff * b ^ 3
            = (2 * 10 ^ 9) * (w ^ 2 * d * h_eff * b ^ 3) * 1 := by ring
          _ ≤ (12 * 10 ^ 12) * (w ^ 2 * d * h_eff * b ^ 3) * (w * d) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hwd
          _ = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
      exact h2LS.trans hmul
    exact hle.trans h1
  have h6 : K + d + 1 ≤ 2 ^ (25 * b) := by
    have hle : K + d + 1 ≤ 4 * K * L := by
      have hL1 : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
      have hw_pos : 1 ≤ w := by omega
      have hwb : 0 < 1000 * w * b := Nat.mul_pos (Nat.mul_pos (by norm_num) hw_pos) hb1
      have hd_le_S : d ≤ S := by
        rw [hS, show 1000 * w * d * b = (1000 * w * b) * d by ring]
        exact Nat.le_mul_of_pos_left d hwb
      have hS_le_K : S ≤ K := by
        rw [hK]
        exact Nat.le_mul_of_pos_left S (by positivity)
      have hd_le_K : d ≤ K := hd_le_S.trans hS_le_K
      have hK1 : 1 ≤ K := hd1.trans hd_le_K
      have h3K : K + d + 1 ≤ 4 * K := by omega
      calc K + d + 1 ≤ 4 * K := h3K
        _ = (4 * K) * 1 := by ring
        _ ≤ (4 * K) * L := Nat.mul_le_mul_left _ hL1
    exact hle.trans h1
  have h7 : 2 * L * w ^ 2 ≤ 2 ^ (25 * b) := by
    have hpow : 2 * L * w ^ 2 = 2000 * w ^ 3 * h_eff * b := by rw [hL]; ring
    have hc : 2000 ≤ 2 ^ 11 := by norm_num
    have hw3 : w ^ 3 ≤ 2 ^ (6 * b) := (Nat.pow_le_pow_left hw_2pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    rw [hpow]
    calc 2000 * w ^ 3 * h_eff * b
        ≤ 2 ^ 11 * 2 ^ (6 * b) * 2 ^ (3 * b) * 2 ^ b := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hw3) hh_2pow) hb_pow
      _ = 2 ^ (11 + 6 * b + 3 * b + b) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (25 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : 3 * (K * L) + 12 * S₁ * L * w + 1 ≤ S₁ * T := by
    have hKL_ST : K * L = 3 * S * T := by rw [hK, hT]; ring
    have hKL_S1T : 3 * (K * L) = 9 * (S * T) := by rw [hKL_ST]; ring
    have hS1_eq : S₁ * T = 1000 * b * (S * T) := by rw [hS₁]; ring
    have h9ST : 9 * (S * T) ≤ 500 * b * (S * T) :=
      Nat.mul_le_mul_right _ (by omega : 9 ≤ 500 * b)
    have h12 : 12 * S₁ * L * w + 1 ≤ 500 * b * (S * T) := by
      have h500_eq : 500 * b * (S * T) = 500 * 10 ^ 6 * (S * b * L * w * (d * b)) := by
        rw [hT]; ring
      have hc : 12000 ≤ 500 * 10 ^ 6 := by norm_num
      have hdb : 1 ≤ d * b := Nat.mul_pos hd1 hb1
      have h12000 : 12 * S₁ * L * w ≤ 500 * 10 ^ 6 * (S * b * L * w * (d * b)) := by
        calc 12 * S₁ * L * w = 12000 * (S * b * L * w) * 1 := by rw [hS₁]; ring
          _ ≤ (500 * 10 ^ 6) * (S * b * L * w) * (d * b) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hdb
          _ = 500 * 10 ^ 6 * (S * b * L * w * (d * b)) := by ring
      have hpos : 1 ≤ 500 * b * (S * T) := Nat.succ_le_of_lt (by rw [hS, hT, hL]; positivity)
      have h12' : 12 * S₁ * L * w ≤ 500 * b * (S * T) := h12000.trans_eq h500_eq.symm
      rw [h500_eq] at hpos ⊢
      have hS_pos : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
      have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
      have hw_pos : 1 ≤ w := by omega
      have hmul_lt : 12 * S₁ * L * w < 500 * 10 ^ 6 * (S * b * L * w * (d * b)) := by
        have hposX : 0 < S * b * L * w :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS_pos hb1) hL_pos) hw_pos
        calc 12 * S₁ * L * w = 12000 * (S * b * L * w) := by rw [hS₁]; ring
          _ < 500 * 10 ^ 6 * (S * b * L * w) := by omega
          _ = 500 * 10 ^ 6 * (S * b * L * w) * 1 := by ring
          _ ≤ 500 * 10 ^ 6 * (S * b * L * w) * (d * b) := Nat.mul_le_mul_left _ hdb
          _ = 500 * 10 ^ 6 * (S * b * L * w * (d * b)) := by ring
      omega
    linarith only [hKL_S1T, hS1_eq, h9ST, h12]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma omega_exponent_arith_helpers {w d h_eff b S L S₁ T K q_deg E_Hc : ℕ}
    (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w) (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff) :
    let E_quot_S := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S + 6 * q_deg * h_eff
    let E_quot_S1 := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S₁ + 6 * q_deg * h_eff
    let E_cofQ := 25 * b + 2 * (K + d) * b + 3 * (K + d) * h_eff + d * (25 * b + E_quot_S1)
    let E_cofV := 2 * b + 2 * d * b + 3 * (K + d) * h_eff + d * (25 * b + E_quot_S1)
    let E_MR := 25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁
    let E_copQ := 25 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc)
    let E_copP := 2 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc)
    E_cofQ + 2 ≤ 300 * S₁ * T * b ∧
    E_cofV + 2 * T * b + 25 * T * b + E_MR + 2 ≤ S * T ∧
    E_cofV + 2 * T * b + 25 * T * b + 1 + 25 * b + 50 * S * T * b +
      (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S) + 2 ≤ 300 * S₁ * T * b ∧
    E_copQ + 2 ≤ 300 * S₁ * T * b ∧
    E_copP + 1 ≤ S * T ∧
    50 * b * (K * L) + E_MR + (S * T + 1) + 2 ≤ S₁ * T ∧
    50 * b * (K * L) + (S * T + 1) + 1 + 25 * b + 50 * S₁ * T * b +
      (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S1) + 2 ≤ 300 * S₁ * T * b := by
  intro E_quot_S E_quot_S1 E_cofQ E_cofV E_MR E_copQ E_copP
  let U : ℕ := w ^ 3 * d ^ 2 * h_eff * b ^ 3
  have hw1 : 1 ≤ w := by omega
  have hb1 : 1 ≤ b := by omega
  have hh1 : 1 ≤ h_eff := by omega
  have hU_pos : 1 ≤ U := Nat.succ_le_of_lt (by dsimp only [U]; positivity)
  have hST_eq : S * T = 10 ^ 12 * U := by
    dsimp only [U]; rw [hS, hT, hL]; ring
  have hT_eq : T = 10 ^ 9 * w ^ 2 * d * h_eff * b ^ 2 := by rw [hT, hL]; ring
  have hK_eq : K = 3 * 10 ^ 9 * w ^ 2 * d ^ 2 * b ^ 2 := by rw [hK, hS]; ring
  have hS1_eq : S₁ = 10 ^ 6 * w * d * b ^ 2 := by rw [hS₁, hS]; ring
  have hq_le : d * q_deg ≤ 2 * K := by
    rw [hq, hK]
    have hS1 : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
    have h3 : 1 ≤ 3 * 10 ^ 6 * w * b * S := Nat.succ_le_of_lt (by positivity)
    have h1 : d ≤ 3 * 10 ^ 6 * w * d * b * S := by
      rw [show 3 * 10 ^ 6 * w * d * b * S = (3 * 10 ^ 6 * w * b * S) * d by ring]
      exact Nat.le_mul_of_pos_left d h3
    have h2 : d * (3 * 10 ^ 6 * w * b * S + 1) ≤ (3 * 10 ^ 6 * w * d * b * S) + d := by
      rw [mul_add, mul_one]
      have hd_eq_mul : d * (3 * 10 ^ 6 * w * b * S) = 3 * 10 ^ 6 * w * d * b * S := by ring
      rw [hd_eq_mul]
    omega
  have hw3_ge1 : 1 ≤ w ^ 3 := Nat.one_le_pow 3 w hw1
  have hd2_ge1 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd1
  have hb2_ge1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb1
  have hb3_ge1 : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hb1
  have h_bU : b ≤ U := by
    dsimp only [U]
    have hwd : 1 ≤ w ^ 3 * d ^ 2 * h_eff := Nat.mul_pos (Nat.mul_pos hw3_ge1 hd2_ge1) hh1
    calc b = 1 * (b * 1) := by ring
      _ ≤ (w ^ 3 * d ^ 2 * h_eff) * (b * b ^ 2) :=
          Nat.mul_le_mul hwd (Nat.mul_le_mul_left b hb2_ge1)
      _ = w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
  have h_dbU : d * b ≤ U := by
    dsimp only [U]
    have hwh : 1 ≤ w ^ 3 * h_eff := Nat.mul_pos hw3_ge1 hh1
    calc d * b = 1 * (d * 1) * (b * 1) := by ring
      _ ≤ (w ^ 3 * h_eff) * (d * d) * (b * b ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hwh (Nat.mul_le_mul_left d hd1)) (Nat.mul_le_mul_left b hb2_ge1)
      _ = w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
  have h_dhU : d * h_eff ≤ U := by
    dsimp only [U]
    calc d * h_eff = 1 * (d * 1) * h_eff * 1 := by ring
      _ ≤ w ^ 3 * (d * d) * h_eff * b ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right h_eff (Nat.mul_le_mul hw3_ge1 (Nat.mul_le_mul_left d hd1))) hb3_ge1
      _ = w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
  have h_Tb : T * b ≤ 10 ^ 9 * U := by
    rw [hT_eq]; dsimp only [U]
    have hwd : 1 ≤ w * d := Nat.mul_pos hw1 hd1
    calc (10 ^ 9 * w ^ 2 * d * h_eff * b ^ 2) * b
        = 10 ^ 9 * (w ^ 2 * d * h_eff * b ^ 3) * 1 := by ring
      _ ≤ 10 ^ 9 * (w ^ 2 * d * h_eff * b ^ 3) * (w * d) := Nat.mul_le_mul_left _ hwd
      _ = 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_dTb : d * T * b ≤ 10 ^ 9 * U := by
    rw [hT_eq]; dsimp only [U]
    calc d * (10 ^ 9 * w ^ 2 * d * h_eff * b ^ 2) * b
        = 10 ^ 9 * (w ^ 2 * d ^ 2 * h_eff * b ^ 3) * 1 := by ring
      _ ≤ 10 ^ 9 * (w ^ 2 * d ^ 2 * h_eff * b ^ 3) * w := Nat.mul_le_mul_left _ hw1
      _ = 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_Kb : K * b ≤ 3 * 10 ^ 9 * U := by
    rw [hK_eq]; dsimp only [U]
    have hwh : 1 ≤ w * h_eff := Nat.mul_pos hw1 hh1
    calc (3 * 10 ^ 9 * w ^ 2 * d ^ 2 * b ^ 2) * b
        = 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * b ^ 3) * 1 := by ring
      _ ≤ 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * b ^ 3) * (w * h_eff) := Nat.mul_le_mul_left _ hwh
      _ = 3 * 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_dKb : d * K * b ≤ 3 * 10 ^ 9 * U := by
    rw [hK_eq]; dsimp only [U]
    calc d * (3 * 10 ^ 9 * w ^ 2 * d ^ 2 * b ^ 2) * b
        = 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * b ^ 3) * (1 * d) := by ring
      _ ≤ 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * b ^ 3) * (w * h_eff) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hw1 hd_le_heff)
      _ = 3 * 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_Kh : K * h_eff ≤ 3 * 10 ^ 9 * U := by
    rw [hK_eq]; dsimp only [U]
    have hwb : 1 ≤ w * b := Nat.mul_pos hw1 hb1
    calc (3 * 10 ^ 9 * w ^ 2 * d ^ 2 * b ^ 2) * h_eff
        = 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * h_eff * b ^ 2) * 1 := by ring
      _ ≤ 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * h_eff * b ^ 2) * (w * b) := Nat.mul_le_mul_left _ hwb
      _ = 3 * 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_wLS : w * L * S ≤ 10 ^ 6 * U := by
    rw [hL, hS]; dsimp only [U]
    have hdb : 1 ≤ d * b := Nat.mul_pos hd1 hb1
    calc w * (1000 * w * h_eff * b) * (1000 * w * d * b)
        = 10 ^ 6 * (w ^ 3 * d * h_eff * b ^ 2) * 1 := by ring
      _ ≤ 10 ^ 6 * (w ^ 3 * d * h_eff * b ^ 2) * (d * b) := Nat.mul_le_mul_left _ hdb
      _ = 10 ^ 6 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_dwLS : d * w * L * S ≤ 10 ^ 6 * U := by
    rw [hL, hS]; dsimp only [U]
    calc d * w * (1000 * w * h_eff * b) * (1000 * w * d * b)
        = 10 ^ 6 * (w ^ 3 * d ^ 2 * h_eff * b ^ 2) * 1 := by ring
      _ ≤ 10 ^ 6 * (w ^ 3 * d ^ 2 * h_eff * b ^ 2) * b := Nat.mul_le_mul_left _ hb1
      _ = 10 ^ 6 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_wLS1 : w * L * S₁ ≤ 10 ^ 9 * U := by
    rw [hL, hS1_eq]; dsimp only [U]
    calc w * (1000 * w * h_eff * b) * (10 ^ 6 * w * d * b ^ 2)
        = 10 ^ 9 * (w ^ 3 * d * h_eff * b ^ 3) * 1 := by ring
      _ ≤ 10 ^ 9 * (w ^ 3 * d * h_eff * b ^ 3) * d := Nat.mul_le_mul_left _ hd1
      _ = 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_dwLS1 : d * w * L * S₁ ≤ 10 ^ 9 * U := by
    rw [hL, hS1_eq]; dsimp only [U]; ring_nf; exact le_rfl
  have h_dqh : d * q_deg * h_eff ≤ 6 * 10 ^ 9 * U := by
    calc d * q_deg * h_eff ≤ (2 * K) * h_eff := Nat.mul_le_mul_right h_eff hq_le
      _ = 2 * (K * h_eff) := by ring
      _ ≤ 2 * (3 * 10 ^ 9 * U) := Nat.mul_le_mul_left 2 h_Kh
      _ = 6 * 10 ^ 9 * U := by ring
  have h_qh : q_deg * h_eff ≤ 6 * 10 ^ 9 * U :=
    (Nat.le_mul_of_pos_left _ hd1).trans (by simpa [mul_assoc] using h_dqh)
  have h_S_le_S1 : S ≤ S₁ := by
    rw [hS₁]
    have h1000b : 1 ≤ 1000 * b := by omega
    calc S = S * 1 := by ring
      _ ≤ S * (1000 * b) := Nat.mul_le_mul_left S h1000b
      _ = 1000 * S * b := by ring
  have h_EHc : E_Hc ≤ 280 * 10 ^ 9 * U := by
    rw [hE_Hc]
    linarith only [h_bU, h_Tb, h_Kb, h_wLS, h_qh]
  have h_dEHc : d * E_Hc ≤ 280 * 10 ^ 9 * U := by
    rw [hE_Hc]
    have hmul : d * (60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff) =
        60 * (d * b) + 60 * (d * T * b) + 60 * (d * K * b) + 2 * (d * w * L * S) + 6 * (d * q_deg * h_eff) := by ring
    rw [hmul]
    linarith only [h_dbU, h_dTb, h_dKb, h_dwLS, h_dqh]
  have h_dEquotS1 : d * E_quot_S1 ≤ 400 * 10 ^ 9 * U := by
    dsimp only [E_quot_S1]
    have hmul : d * (90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S₁ + 6 * q_deg * h_eff) =
        90 * (d * b) + 90 * (d * T * b) + 90 * (d * K * b) + 2 * (d * w * L * S) +
          (d * w * L * S₁) + 6 * (d * q_deg * h_eff) := by ring
    rw [hmul]
    linarith only [h_dbU, h_dTb, h_dKb, h_dwLS, h_dwLS1, h_dqh]
  have h_EquotS1 : E_quot_S1 ≤ 400 * 10 ^ 9 * U :=
    (Nat.le_mul_of_pos_left _ hd1).trans h_dEquotS1
  have h_EquotS : E_quot_S ≤ E_quot_S1 := by
    dsimp only [E_quot_S, E_quot_S1]
    have hle : w * L * S ≤ w * L * S₁ := Nat.mul_le_mul_left _ h_S_le_S1
    linarith only [hle]
  have h_cofQ_U : E_cofQ ≤ 420 * 10 ^ 9 * U := by
    dsimp only [E_cofQ]
    have h1 : 2 * (K + d) * b = 2 * (K * b) + 2 * (d * b) := by ring
    have h2 : 3 * (K + d) * h_eff = 3 * (K * h_eff) + 3 * (d * h_eff) := by ring
    have h3 : d * (25 * b + E_quot_S1) = 25 * (d * b) + d * E_quot_S1 := by ring
    rw [h1, h2, h3]
    linarith only [h_bU, h_dbU, h_dhU, h_Kb, h_Kh, h_dEquotS1]
  have h_cofV_U : E_cofV ≤ 420 * 10 ^ 9 * U := by
    dsimp only [E_cofV]
    have h2 : 3 * (K + d) * h_eff = 3 * (K * h_eff) + 3 * (d * h_eff) := by ring
    have h3 : d * (25 * b + E_quot_S1) = 25 * (d * b) + d * E_quot_S1 := by ring
    rw [h2, h3]
    linarith only [h_bU, h_dbU, h_dhU, h_Kh, h_dEquotS1]
  have h_MR_U : E_MR ≤ 370 * 10 ^ 9 * U := by
    dsimp only [E_MR]
    linarith only [h_bU, h_dbU, h_Kb, h_EHc, h_wLS1]
  have h_copQ_U : E_copQ ≤ 300 * 10 ^ 9 * U := by
    dsimp only [E_copQ]
    have h1 : d * (25 * b + E_Hc) = 25 * (d * b) + d * E_Hc := by ring
    rw [h1]
    linarith only [h_bU, h_dbU, h_dhU, h_dEHc]
  have h_copP_U : E_copP ≤ 300 * 10 ^ 9 * U := by
    have : E_copP ≤ E_copQ := by dsimp only [E_copP, E_copQ]; linarith only [h_bU]
    exact this.trans h_copQ_U
  let STb : ℕ := S * T * b
  let S1T : ℕ := S₁ * T
  let S1Tb : ℕ := S₁ * T * b
  have h_ST_le_S1Tb : S * T ≤ S1Tb := by
    have hS_S1 : S ≤ S₁ * b := by
      rw [hS₁]
      have h1000b2 : 1 ≤ 1000 * b * b := Nat.mul_pos (by omega) hb1
      calc S = S * 1 := by ring
        _ ≤ S * (1000 * b * b) := Nat.mul_le_mul_left S h1000b2
        _ = 1000 * S * b * b := by ring
    dsimp only [S1Tb]
    calc S * T ≤ (S₁ * b) * T := Nat.mul_le_mul_right T hS_S1
      _ = S₁ * T * b := by ring
  have h_KL : K * L = 3 * S * T := by rw [hK, hT]; ring
  have h_STb_S1T : 1000 * STb = S1T := by dsimp only [STb, S1T]; rw [hS₁]; ring
  have h_S1T_S1Tb : S1T ≤ S1Tb := by dsimp only [S1T, S1Tb]; exact Nat.le_mul_of_pos_right _ hb1
  have h2Tb : 2 * T * b ≤ 2 * 10 ^ 9 * U := by
    calc 2 * T * b = 2 * (T * b) := by ring
      _ ≤ 2 * (10 ^ 9 * U) := Nat.mul_le_mul_left 2 h_Tb
      _ = 2 * 10 ^ 9 * U := by ring
  have h25Tb : 25 * T * b ≤ 25 * 10 ^ 9 * U := by
    calc 25 * T * b = 25 * (T * b) := by ring
      _ ≤ 25 * (10 ^ 9 * U) := Nat.mul_le_mul_left 25 h_Tb
      _ = 25 * 10 ^ 9 * U := by ring
  have h50STb : 50 * S * T * b ≤ 50 * S1Tb := by
    dsimp only [S1Tb]
    calc 50 * S * T * b = S * (50 * T * b) := by ring
      _ ≤ S₁ * (50 * T * b) := Nat.mul_le_mul_right _ h_S_le_S1
      _ = 50 * (S₁ * T * b) := by ring
  have h50S1Tb : 50 * S₁ * T * b = 50 * S1Tb := by dsimp only [S1Tb]; ring
  have h300 : 300 * S₁ * T * b = 300 * S1Tb := by dsimp only [S1Tb]; ring
  have h150 : 50 * b * (K * L) = 150 * STb := by rw [h_KL]; dsimp only [STb]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h300]; linarith only [h_cofQ_U, hST_eq, h_ST_le_S1Tb, hU_pos]
  · linarith only [h_cofV_U, h2Tb, h25Tb, h_MR_U, hST_eq, hU_pos]
  · have h3Kb : 3 * (K + d) * b = 3 * (K * b) + 3 * (d * b) := by ring
    have hrest : E_cofV + 2 * T * b + 25 * T * b + 1 + 25 * b +
        (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S) + 2 ≤ S * T := by
      rw [h3Kb]
      linarith only [h_cofV_U, h2Tb, h25Tb, h_bU, h_Kb, h_dbU, h_EquotS, h_EquotS1, hST_eq, hU_pos]
    rw [h300]
    linarith only [hrest, h50STb, h_ST_le_S1Tb]
  · rw [h300]; linarith only [h_copQ_U, hST_eq, h_ST_le_S1Tb, hU_pos]
  · linarith only [h_copP_U, hST_eq, hU_pos]
  · have hMR_ST : E_MR ≤ S * T := by linarith only [h_MR_U, hST_eq]
    have hST_le_STb : S * T ≤ STb := by dsimp only [STb]; exact Nat.le_mul_of_pos_right _ hb1
    change 50 * b * (K * L) + E_MR + (S * T + 1) + 2 ≤ S1T
    rw [h150]
    linarith only [hMR_ST, hST_le_STb, h_STb_S1T, hU_pos, hST_eq]
  · have h3Kb : 3 * (K + d) * b = 3 * (K * b) + 3 * (d * b) := by ring
    have hrest : E_quot_S1 + 2 * T * b + 75 * b + 3 * (K + d) * b + 4 ≤ S * T := by
      rw [h3Kb]
      linarith only [h_EquotS1, h2Tb, h_bU, h_Kb, h_dbU, hST_eq, hU_pos]
    have h150_le : 150 * STb ≤ S1Tb := by linarith only [h_STb_S1T, h_S1T_S1Tb]
    have hST_small : 2 * (S * T) ≤ S1Tb := by
      calc 2 * (S * T) ≤ 1000 * (S * T * b) := by
            have h2 : 2 ≤ 1000 * b := by omega
            calc 2 * (S * T) ≤ (1000 * b) * (S * T) := Nat.mul_le_mul_right _ h2
              _ = 1000 * (S * T * b) := by ring
        _ = S1T := h_STb_S1T
        _ ≤ S1Tb := h_S1T_S1Tb
    rw [h150, h50S1Tb, h300]
    linarith only [hrest, h150_le, hST_small, hU_pos]

private lemma coprime_small_eval_lower_bound {ω : ℂ} {Q P : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hP_ne : P ≠ 0) (hP_lt : P.natDegree < Q.natDegree)
    {d h_eff b w S L S₁ T K q_deg Hc E_Hc : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (_hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b))
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff))
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ))
    (hP_norm : polyNorm P ≤ Hc) (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    (hQ_le : ‖Polynomial.aeval ω Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b)) :
    (1 / 2 : ℝ) ^ (S * T + 1) ≤ ‖Polynomial.aeval ω P‖ := by
  by_cases hP_deg0 : P.natDegree = 0
  · have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
    have hc_ne : P.coeff 0 ≠ 0 := by
      intro h0; apply hP_ne; rw [hPC, h0, Polynomial.C_0]
    have hge1 : (1 : ℝ) ≤ ‖Polynomial.aeval ω P‖ := by
      rw [hPC, Polynomial.aeval_C, eq_intCast, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hc_ne
    exact (pow_le_one₀ (by positivity) (by norm_num)).trans hge1
  · have hP_deg1 : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hP_deg0
    have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (P.map (Int.castRingHom ℚ)) := by
      refine hQ_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hPmap_ne : P.map (Int.castRingHom ℚ) ≠ 0 :=
        (Polynomial.map_eq_zero_iff Int.cast_injective).not.mpr hP_ne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hPmap_ne
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hle
      omega
    have hL2Q := polyL2_Q_le_two_pow hd_eq hd1 hd_le_heff hH2_le
    have hd_25b : d + 1 ≤ 2 ^ (25 * b) := by
      have hd2' : d + 1 ≤ 2 * d := by omega
      calc d + 1 ≤ 2 * 2 ^ (2 * b) := hd2'.trans (Nat.mul_le_mul_left 2 hd_2pow)
        _ = 2 ^ (2 * b + 1) := (pow_succ' 2 (2 * b)).symm
        _ ≤ 2 ^ (25 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hP_le : P.natDegree ≤ d := hd_eq ▸ hP_lt.le
    obtain ⟨hcofQ, hcofP⟩ := resultant_cofactor_bounds hQ_deg hP_ne hd_eq hP_le hd1 le_rfl
      (by exact_mod_cast (by omega : 1 ≤ w)) hω_le_w hw_2pow hd_2pow hd_25b hL2Q
      (by exact_mod_cast hP_norm.trans hHc_2pow)
    obtain ⟨_, _, _, hE_le, hE_le2, _, _⟩ :=
      omega_exponent_arith_helpers hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq hE_Hc
    have hE_le' : 25 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc) + 1 ≤ 300 * S₁ * T * b := by
      omega
    have hE_le2' : 2 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc) ≤ S * T := by
      omega
    have htermQ :
        (P.natDegree : ℝ) * (max 1 ‖ω‖) ^ (P.natDegree - 1) *
            (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P.natDegree - 1) *
            (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ Q.natDegree *
          ‖Polynomial.aeval ω Q‖ ≤ 1 / 2 := by
      calc _ ≤ (2 : ℝ) ^ (25 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc)) *
              (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ 1 := two_pow_mul_half_pow_le hE_le'
        _ = 1 / 2 := pow_one _
    have hnot_lt : ¬ (
        (P.natDegree : ℝ) * (max 1 ‖ω‖) ^ (P.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P.natDegree - 1) *
          (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ Q.natDegree *
          ‖Polynomial.aeval ω Q‖ +
        (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P.natDegree *
          (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (Q.natDegree - 1) *
          ‖Polynomial.aeval ω P‖ < 1) := by
      intro hlt
      exact two_poly_elimination_not_isCoprime (by omega) ω hlt hcop
    have hge1 : 1 / 2 ≤
        (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P.natDegree *
          (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (Q.natDegree - 1) *
          ‖Polynomial.aeval ω P‖ := by
      linarith [not_lt.mp hnot_lt, htermQ]
    have hpow_ge : 1 / 2 ≤ (2 : ℝ) ^ (S * T) * ‖Polynomial.aeval ω P‖ := by
      refine hge1.trans ?_
      have hcofP' : (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
            (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P.natDegree *
            (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (Q.natDegree - 1) ≤
          (2 : ℝ) ^ (S * T) :=
        hcofP.trans (pow_le_pow_right₀ (by norm_num) hE_le2')
      exact mul_le_mul_of_nonneg_right hcofP' (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hpow_ge (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S * T))
    have hcancel : (1 / 2 : ℝ) ^ (S * T) * (2 : ℝ) ^ (S * T) = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ (S * T + 1)
        = (1 / 2 : ℝ) ^ (S * T) * (1 / 2) := pow_succ _ _
      _ ≤ (1 / 2 : ℝ) ^ (S * T) * ((2 : ℝ) ^ (S * T) * ‖Polynomial.aeval ω P‖) := hmul
      _ = ((1 / 2 : ℝ) ^ (S * T) * (2 : ℝ) ^ (S * T)) * ‖Polynomial.aeval ω P‖ := by ring
      _ = ‖Polynomial.aeval ω P‖ := by rw [hcancel, one_mul]

/-- **Case 1** of the unified irreducible measure: `∃ t₀ < T, s₀ < S₁` with `¬ Q ∣ derivEvalPoly m c t₀ s₀`. -/
private lemma auxOmegaFun_circle_bound {ω : ℂ}
    {d b w L S₁ K Hc E_Hc : ℕ}
    (hw4 : 4 ≤ w) (hS₁_pos : 1 ≤ S₁)
    (hw_2pow : w ≤ 2 ^ (2 * b))
    (hKLd_2pow : K * L * d ≤ 2 ^ (25 * b)) (h5wS₁_2pow : 5 * w * S₁ ≤ 2 ^ (25 * b))
    (hω_norm : ‖ω‖ ≤ (w : ℝ))
    (c : Fin K × Fin L × Fin d → ℤ) (hc_bound : ∀ p, (c p).natAbs ≤ Hc)
    (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    {z : ℂ} (hz : ‖z‖ ≤ 5 * (S₁ : ℝ)) :
    ‖auxOmegaFun ω c z‖ ≤ (2 : ℝ) ^ (25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁) := by
  rw [auxOmegaFun_eq_double_sum]
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have h5wS₁_ge1 : (1 : ℝ) ≤ 5 * (w : ℝ) * (S₁ : ℝ) := by
    have : 1 ≤ 5 * w * S₁ := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hS₁_pos)
    exact_mod_cast this
  have hcoeff_bd : ∀ (k : Fin K) (l : Fin L),
      ‖Polynomial.aeval ω (coeffPolyZ c k l)‖ ≤ (d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d := by
    intro k l
    unfold coeffPolyZ
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        ‖Polynomial.aeval ω (Polynomial.C (c (k, l, j)) * Polynomial.X ^ j.1)‖ ≤
          (Hc : ℝ) * (w : ℝ) ^ d := by
      intro j _
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
        norm_mul, Complex.norm_intCast, norm_pow]
      have hcj : (|(c (k, l, j) : ℝ)| : ℝ) ≤ (Hc : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hc_bound (k, l, j)
      have hωj : ‖ω‖ ^ j.1 ≤ (w : ℝ) ^ d := by
        calc ‖ω‖ ^ j.1 ≤ (w : ℝ) ^ j.1 := pow_le_pow_left₀ (norm_nonneg _) hω_norm _
          _ ≤ (w : ℝ) ^ d := pow_le_pow_right₀ hw_ge1 j.2.le
      exact mul_le_mul hcj hωj (by positivity) (by positivity)
    calc ∑ j : Fin d, ‖Polynomial.aeval ω (Polynomial.C (c (k, l, j)) * Polynomial.X ^ j.1)‖
        ≤ ∑ _j : Fin d, (Hc : ℝ) * (w : ℝ) ^ d := Finset.sum_le_sum hterm
      _ = (d : ℝ) * ((Hc : ℝ) * (w : ℝ) ^ d) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d := by ring
  have hdouble :
      ∀ l ∈ (Finset.univ : Finset (Fin L)), ∀ k ∈ (Finset.univ : Finset (Fin K)),
        ‖Polynomial.aeval ω (coeffPolyZ c k l) * ((ω * z) ^ k.1 *
          Complex.exp ((l.1 : ℂ) * ω * z))‖ ≤
          (d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d * (5 * (w : ℝ) * (S₁ : ℝ)) ^ K *
            (2 : ℝ) ^ (10 * w * L * S₁) := by
    intro l _ k _
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_exp]
    have h1 := hcoeff_bd k l
    have h2 : (‖ω‖ * ‖z‖) ^ k.1 ≤ (5 * (w : ℝ) * (S₁ : ℝ)) ^ K := by
      have hle : ‖ω‖ * ‖z‖ ≤ 5 * (w : ℝ) * (S₁ : ℝ) := by
        calc ‖ω‖ * ‖z‖ ≤ (w : ℝ) * (5 * (S₁ : ℝ)) :=
              mul_le_mul hω_norm hz (norm_nonneg _) (by positivity)
          _ = 5 * (w : ℝ) * (S₁ : ℝ) := by ring
      calc (‖ω‖ * ‖z‖) ^ k.1 ≤ (5 * (w : ℝ) * (S₁ : ℝ)) ^ k.1 :=
            pow_le_pow_left₀ (by positivity) hle _
        _ ≤ (5 * (w : ℝ) * (S₁ : ℝ)) ^ K := pow_le_pow_right₀ h5wS₁_ge1 k.2.le
    have h3 : Real.exp ((↑l.1 * ω * z).re) ≤ (2 : ℝ) ^ (10 * w * L * S₁) := by
      have hre : ((↑l.1 * ω * z).re) ≤ ((5 * w * L * S₁ : ℕ) : ℝ) := by
        calc ((↑l.1 * ω * z).re) ≤ ‖↑l.1 * ω * z‖ := Complex.re_le_norm _
          _ = (l.1 : ℝ) * ‖ω‖ * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_natCast]
          _ ≤ (L : ℝ) * (w : ℝ) * (5 * (S₁ : ℝ)) := by
              gcongr
              exact_mod_cast l.2.le
          _ = ((5 * w * L * S₁ : ℕ) : ℝ) := by push_cast; ring
      exact (exp_real_le_two_pow hre).trans_eq (by congr 1; ring)
    calc ‖Polynomial.aeval ω (coeffPolyZ c k l)‖ *
          ((‖ω‖ * ‖z‖) ^ k.1 * Real.exp ((↑l.1 * ω * z).re))
        = ‖Polynomial.aeval ω (coeffPolyZ c k l)‖ * (‖ω‖ * ‖z‖) ^ k.1 *
            Real.exp ((↑l.1 * ω * z).re) := by ring
      _ ≤ (d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d * (5 * (w : ℝ) * (S₁ : ℝ)) ^ K *
            (2 : ℝ) ^ (10 * w * L * S₁) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
  calc ‖∑ l : Fin L, ∑ k : Fin K, Polynomial.aeval ω (coeffPolyZ c k l) * ((ω * z) ^ k.1 *
          Complex.exp ((l.1 : ℂ) * ω * z))‖
      ≤ ∑ l : Fin L, ‖∑ k : Fin K, Polynomial.aeval ω (coeffPolyZ c k l) * ((ω * z) ^ k.1 *
          Complex.exp ((l.1 : ℂ) * ω * z))‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin L, ∑ k : Fin K, ‖Polynomial.aeval ω (coeffPolyZ c k l) * ((ω * z) ^ k.1 *
          Complex.exp ((l.1 : ℂ) * ω * z))‖ :=
        Finset.sum_le_sum fun l _ => norm_sum_le _ _
    _ ≤ ∑ _l : Fin L, ∑ _k : Fin K,
          ((d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d * (5 * (w : ℝ) * (S₁ : ℝ)) ^ K *
            (2 : ℝ) ^ (10 * w * L * S₁)) :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun k hk => hdouble l hl k hk
    _ = ((K * L * d : ℕ) : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d *
          ((5 * w * S₁ : ℕ) : ℝ) ^ K * (2 : ℝ) ^ (10 * w * L * S₁) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) ^ (25 * b) * (2 : ℝ) ^ E_Hc * ((2 : ℝ) ^ (2 * b)) ^ d *
          ((2 : ℝ) ^ (25 * b)) ^ K * (2 : ℝ) ^ (10 * w * L * S₁) := by
        gcongr
        · exact_mod_cast hKLd_2pow
        · exact_mod_cast hHc_2pow
        · exact_mod_cast hw_2pow
        · exact_mod_cast h5wS₁_2pow
    _ = (2 : ℝ) ^ (25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁) := by
        rw [← pow_mul, ← pow_mul]
        calc (2 : ℝ) ^ (25 * b) * (2 : ℝ) ^ E_Hc * (2 : ℝ) ^ (2 * b * d) *
              (2 : ℝ) ^ (25 * b * K) * (2 : ℝ) ^ (10 * w * L * S₁)
            = (2 : ℝ) ^ (25 * b + E_Hc + 2 * b * d + 25 * b * K + 10 * w * L * S₁) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          _ = (2 : ℝ) ^ (25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁) := by
              congr 1; ring

private lemma auxOmegaFun_deriv_bound {ω : ℂ} {m : ℤ} (hm : m ≠ 0) {Q : Polynomial ℤ}
    (hQ_ne : Q ≠ 0) {d h_eff b w S L S₁ T K q_deg Hc E_Hc S_bd : ℕ}
    (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hw4 : 4 ≤ w)
    (hS₁_pos : 1 ≤ S₁) (hL_pos : 1 ≤ L) (hK_pos : 1 ≤ K) (hS_bd1 : 1 ≤ S_bd) (hS_bd_le : S_bd ≤ S₁)
    (h4KL_2pow : 4 * K * L ≤ 2 ^ (25 * b)) (hKLd_2pow : K * L * d ≤ 2 ^ (25 * b))
    (h16S₁_2pow : 16 * (S₁ + 1) ≤ 2 ^ (25 * b)) (hKd_2pow : K + d + 1 ≤ 2 ^ (25 * b))
    (hw_2pow : w ≤ 2 ^ (2 * b)) (hm_le_w : m.natAbs ≤ w)
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ)) (hHex : Complex.exp ω = (m : ℂ))
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff)
    (c : Fin K × Fin L × Fin d → ℤ) (hc_bound : ∀ p, (c p).natAbs ≤ Hc)
    (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    (hdvd : ∀ t < T, ∀ s < S_bd, Q ∣ derivEvalPoly m c t s) :
    let E_quot := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S_bd + 6 * q_deg * h_eff
    ∀ s < S_bd, ∀ t < T,
      ‖iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖ ≤
        (2 : ℝ) ^ (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot) * ‖Polynomial.aeval ω Q‖ := by
  intro E_quot s hs t ht
  rw [iteratedDeriv_auxOmegaFun_nat hHex c t s, norm_mul, norm_pow]
  have hω_le : ‖ω‖ ≤ (w : ℝ) := (le_max_right _ _).trans hω_le_w
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := (le_max_left _ _).trans hω_le_w
  have hω_t : ‖ω‖ ^ t ≤ (2 : ℝ) ^ (2 * T * b) := by
    calc ‖ω‖ ^ t ≤ (w : ℝ) ^ t := pow_le_pow_left₀ (norm_nonneg _) hω_le _
      _ ≤ (w : ℝ) ^ T := pow_le_pow_right₀ hw_ge1 ht.le
      _ ≤ ((2 : ℝ) ^ (2 * b)) ^ T := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw_2pow) _
      _ = (2 : ℝ) ^ (2 * T * b) := by rw [← pow_mul]; congr 1; ring
  have hdvd_st := hdvd t ht s hs
  have htransfer := norm_aeval_le_of_dvd hQ_ne (natDegree_derivEvalPoly_le m c t s) hdvd_st ω
  have hKd_sq : (((K + d + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (50 * b) := by
    have h1 : (K + d + 1) ^ 2 ≤ (2 ^ (25 * b)) ^ 2 := Nat.pow_le_pow_left hKd_2pow 2
    rw [← pow_mul, show 25 * b * 2 = 50 * b by ring] at h1
    exact_mod_cast h1
  have h2W_pow : (2 * max 1 ‖ω‖) ^ (K + d) ≤ (2 : ℝ) ^ (3 * (K + d) * b) := by
    have h2w : 2 * max 1 ‖ω‖ ≤ (2 : ℝ) ^ (3 * b) := by
      have h1 : 2 * max 1 ‖ω‖ ≤ 2 * (w : ℝ) := by gcongr
      have h2 : 2 * (w : ℝ) ≤ (2 : ℝ) ^ (2 * b + 1) := by
        calc 2 * (w : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * b) := by gcongr; exact_mod_cast hw_2pow
          _ = (2 : ℝ) ^ (2 * b + 1) := (pow_succ' 2 (2 * b)).symm
      exact h1.trans (h2.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    calc (2 * max 1 ‖ω‖) ^ (K + d) ≤ ((2 : ℝ) ^ (3 * b)) ^ (K + d) :=
          pow_le_pow_left₀ (by positivity) h2w _
      _ = (2 : ℝ) ^ (3 * (K + d) * b) := by rw [← pow_mul]; congr 1; ring
  have hm_2pow : m.natAbs ≤ 2 ^ w := hm_le_w.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hS_bd_2pow : S_bd ≤ 2 ^ (25 * b) := (hS_bd_le.trans (by omega : S₁ ≤ 16 * (S₁ + 1))).trans h16S₁_2pow
  have hpolyNorm_bd : (polyNorm (derivEvalPoly m c t s) : ℝ) ≤ (2 : ℝ) ^ E_quot := by
    have hnat := polyNorm_derivEvalPoly_le hm c hc_bound ht hs.le hS_bd1 hK_pos hL_pos
    have hmLS : m.natAbs ^ (L * S_bd) ≤ 2 ^ (w * L * S_bd) :=
      (Nat.pow_le_pow_left hm_2pow (L * S_bd)).trans_eq (by rw [← pow_mul, mul_assoc])
    have h4KLT : (4 * K * L) ^ T ≤ 2 ^ (25 * T * b) :=
      (Nat.pow_le_pow_left h4KL_2pow T).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hSbdK : S_bd ^ K ≤ 2 ^ (25 * K * b) :=
      (Nat.pow_le_pow_left hS_bd_2pow K).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hnat2 : polyNorm (derivEvalPoly m c t s) ≤
        2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S_bd + E_Hc) := by
      calc polyNorm (derivEvalPoly m c t s)
          ≤ K * L * d * (4 * K * L) ^ T * S_bd ^ K * m.natAbs ^ (L * S_bd) * Hc := hnat
        _ ≤ 2 ^ (25 * b) * 2 ^ (25 * T * b) * 2 ^ (25 * K * b) * 2 ^ (w * L * S_bd) * 2 ^ E_Hc := by
            gcongr
        _ = 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S_bd + E_Hc) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have hE : 25 * b + 25 * T * b + 25 * K * b + w * L * S_bd + E_Hc ≤ E_quot := by
      have hTb : 25 * T * b + 60 * T * b ≤ 90 * T * b := by
        calc 25 * T * b + 60 * T * b = 85 * (T * b) := by ring
          _ ≤ 90 * (T * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 90 * T * b := by ring
      have hKb : 25 * K * b + 60 * K * b ≤ 90 * K * b := by
        calc 25 * K * b + 60 * K * b = 85 * (K * b) := by ring
          _ ≤ 90 * (K * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 90 * K * b := by ring
      dsimp only [E_quot]; rw [hE_Hc]; linarith only [hTb, hKb]
    exact_mod_cast hnat2.trans (Nat.pow_le_pow_right (by norm_num) hE)
  calc ‖ω‖ ^ t * ‖Polynomial.aeval ω (derivEvalPoly m c t s)‖
      ≤ ‖ω‖ ^ t * ((((K + d + 1) ^ 2 : ℕ) : ℝ) * (2 * max 1 ‖ω‖) ^ (K + d) *
          (polyNorm (derivEvalPoly m c t s) : ℝ) * ‖Polynomial.aeval ω Q‖) :=
        mul_le_mul_of_nonneg_left htransfer (by positivity)
    _ ≤ (2 : ℝ) ^ (2 * T * b) * ((2 : ℝ) ^ (50 * b) * (2 : ℝ) ^ (3 * (K + d) * b) *
          (2 : ℝ) ^ E_quot * ‖Polynomial.aeval ω Q‖) := by gcongr
    _ = (2 : ℝ) ^ (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot) * ‖Polynomial.aeval ω Q‖ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]

/-- **Case 1** of the unified irreducible measure: `∃ t₀ < T, s₀ < S₁` with `¬ Q ∣ derivEvalPoly m c t₀ s₀`. -/
private theorem irreducible_omega_measure_case1 {ω : ℂ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 0)
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    {d h_eff b w S L S₁ T K q_deg Hc E_Hc : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b))
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff))
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ)) (hw_inv : ‖ω‖⁻¹ ≤ (w : ℝ)) (hm_le_w : m.natAbs ≤ w)
    (hHex : Complex.exp ω = (m : ℂ))
    (c : Fin K × Fin L × Fin d → ℤ) (hc_bound : ∀ p, (c p).natAbs ≤ Hc)
    (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    (hdvd_S : ∀ t < T, ∀ s < S, Q ∣ derivEvalPoly m c t s)
    (hQ_le : ‖Polynomial.aeval ω Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b))
    (t₀ : ℕ) (ht₀ : t₀ < T) (s₀ : ℕ) (hs₀ : s₀ < S₁)
    (hndvd : ¬ Q ∣ derivEvalPoly m c t₀ s₀) : False := by
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hS_pos : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
  have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
  have hS₁_pos : 1 ≤ S₁ := Nat.succ_le_of_lt (by rw [hS₁]; positivity)
  have hT_pos : 1 ≤ T := Nat.succ_le_of_lt (by rw [hT]; positivity)
  have hK_pos : 1 ≤ K := Nat.succ_le_of_lt (by rw [hK]; positivity)
  have hS_le_S₁ : S ≤ S₁ := by
    rw [hS₁]
    have h1000b : 1 ≤ 1000 * b := by omega
    calc S = S * 1 := by ring
      _ ≤ S * (1000 * b) := Nat.mul_le_mul_left S h1000b
      _ = 1000 * S * b := by ring
  obtain ⟨h4KL_2pow, hKLd_2pow, h5wS₁_2pow, h16S₁_2pow, _, hKd_2pow, _, _⟩ :=
    omega_two_pow_domination_helpers hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq
      hd_2pow hh_2pow hw_2pow
  obtain ⟨hEcofQ, hEMR_ST, hEeps1, _, _, _, _⟩ :=
    omega_exponent_arith_helpers hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq hE_Hc
  let V : Polynomial ℤ := derivEvalPoly m c t₀ s₀
  have hV_ne : V ≠ 0 := fun h0 => hndvd (by dsimp only [V] at h0; rw [h0]; exact dvd_zero Q)
  have hV_deg : V.natDegree ≤ K + d := natDegree_derivEvalPoly_le m c t₀ s₀
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) := by
    refine hQ_irr.coprime_iff_not_dvd.mpr fun hdvdQ => hndvd ?_
    exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q V hQ_prim).mpr hdvdQ
  have hm_2pow : m.natAbs ≤ 2 ^ w := hm_le_w.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  let E_quot_S : ℕ := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S + 6 * q_deg * h_eff
  let E_quot_S₁ : ℕ := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S₁ + 6 * q_deg * h_eff
  have hS₁_2pow : S₁ ≤ 2 ^ (25 * b) := (by omega : S₁ ≤ 16 * (S₁ + 1)).trans h16S₁_2pow
  have hV_norm_2pow : (polyNorm V : ℝ) ≤ (2 : ℝ) ^ E_quot_S₁ := by
    have hnat := polyNorm_derivEvalPoly_le hm c hc_bound ht₀ hs₀.le hS₁_pos hK_pos hL_pos
    have hmLS₁ : m.natAbs ^ (L * S₁) ≤ 2 ^ (w * L * S₁) :=
      (Nat.pow_le_pow_left hm_2pow (L * S₁)).trans_eq (by rw [← pow_mul, mul_assoc])
    have h4KLT : (4 * K * L) ^ T ≤ 2 ^ (25 * T * b) :=
      (Nat.pow_le_pow_left h4KL_2pow T).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hS₁K : S₁ ^ K ≤ 2 ^ (25 * K * b) :=
      (Nat.pow_le_pow_left hS₁_2pow K).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hnat2 : polyNorm V ≤ 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S₁ + E_Hc) := by
      calc polyNorm V ≤ K * L * d * (4 * K * L) ^ T * S₁ ^ K * m.natAbs ^ (L * S₁) * Hc := hnat
        _ ≤ 2 ^ (25 * b) * 2 ^ (25 * T * b) * 2 ^ (25 * K * b) * 2 ^ (w * L * S₁) * 2 ^ E_Hc := by
            gcongr
        _ = 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S₁ + E_Hc) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have hE_V : 25 * b + 25 * T * b + 25 * K * b + w * L * S₁ + E_Hc ≤ E_quot_S₁ := by
      have hTb : 25 * T * b + 60 * T * b ≤ 90 * T * b := by
        calc 25 * T * b + 60 * T * b = 85 * (T * b) := by ring
          _ ≤ 90 * (T * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 90 * T * b := by ring
      have hKb : 25 * K * b + 60 * K * b ≤ 90 * K * b := by
        calc 25 * K * b + 60 * K * b = 85 * (K * b) := by ring
          _ ≤ 90 * (K * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 90 * K * b := by ring
      dsimp only [E_quot_S₁]; rw [hE_Hc]; linarith only [hTb, hKb]
    exact_mod_cast hnat2.trans (Nat.pow_le_pow_right (by norm_num) hE_V)
  have hL2Q := polyL2_Q_le_two_pow hd_eq hd1 hd_le_heff hH2_le
  have hd_le_Kd : d ≤ K + d := Nat.le_add_left d K
  have hKd_pos : 1 ≤ K + d := le_trans hd1 hd_le_Kd
  obtain ⟨hcofQ, hcofV⟩ := resultant_cofactor_bounds hQ_deg hV_ne hd_eq hV_deg hKd_pos hd_le_Kd
    (by exact_mod_cast (by omega : 1 ≤ w)) hω_le_w hw_2pow hd_2pow hKd_2pow hL2Q hV_norm_2pow
  have hnot_lt : ¬ (
      (V.natDegree : ℝ) * (max 1 ‖ω‖) ^ (V.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (V.natDegree - 1) *
        (polyL2 (V.map (Int.castRingHom ℂ)) V.natDegree) ^ Q.natDegree *
        ‖Polynomial.aeval ω Q‖ +
      (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ V.natDegree *
        (polyL2 (V.map (Int.castRingHom ℂ)) V.natDegree) ^ (Q.natDegree - 1) *
        ‖Polynomial.aeval ω V‖ < 1) := by
    intro hlt
    exact two_poly_elimination_not_isCoprime (by omega) ω hlt hcop
  have htermQ :
      (V.natDegree : ℝ) * (max 1 ‖ω‖) ^ (V.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (V.natDegree - 1) *
        (polyL2 (V.map (Int.castRingHom ℂ)) V.natDegree) ^ Q.natDegree *
        ‖Polynomial.aeval ω Q‖ ≤ 1 / 4 := by
    calc _ ≤ (2 : ℝ) ^ (25 * b + 2 * (K + d) * b + 3 * (K + d) * h_eff + d * (25 * b + E_quot_S₁)) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le hEcofQ
      _ = 1 / 4 := by norm_num
  have hV_deriv : ‖Polynomial.aeval ω V‖ ≤
      (2 : ℝ) ^ (2 * T * b) * ‖iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)‖ := by
    have hiter := iteratedDeriv_auxOmegaFun_nat hHex c t₀ s₀
    have hω_pow_ne : ω ^ t₀ ≠ 0 := pow_ne_zero t₀ hω
    have hveq : Polynomial.aeval ω V = (ω ^ t₀)⁻¹ * iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ) := by
      dsimp only [V]
      rw [hiter, ← mul_assoc, inv_mul_cancel₀ hω_pow_ne, one_mul]
    rw [hveq, norm_mul, norm_inv, norm_pow, ← inv_pow]
    have hω_inv_pow : (‖ω‖⁻¹) ^ t₀ ≤ (2 : ℝ) ^ (2 * T * b) := by
      have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := (le_max_left _ _).trans hω_le_w
      calc (‖ω‖⁻¹) ^ t₀ ≤ (w : ℝ) ^ t₀ := pow_le_pow_left₀ (by positivity) hw_inv _
        _ ≤ (w : ℝ) ^ T := pow_le_pow_right₀ hw_ge1 ht₀.le
        _ ≤ ((2 : ℝ) ^ (2 * b)) ^ T := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw_2pow) _
        _ = (2 : ℝ) ^ (2 * T * b) := by rw [← pow_mul]; congr 1; ring
    exact mul_le_mul_of_nonneg_right hω_inv_pow (norm_nonneg _)
  let E_MR : ℕ := 25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁
  let M_R : ℝ := (2 : ℝ) ^ E_MR
  let E_ε : ℕ := 2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S
  let ε : ℝ := (2 : ℝ) ^ E_ε * (1 / 2 : ℝ) ^ (300 * S₁ * T * b)
  have hω_norm : ‖ω‖ ≤ (w : ℝ) := (le_max_right _ _).trans hω_le_w
  have hderiv_S : ∀ s < S, ∀ t < T, ‖iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖ ≤ ε := by
    intro s hs t ht
    have hbnd := auxOmegaFun_deriv_bound hm hQ_ne hd1 hb25 hw4 hS₁_pos hL_pos hK_pos hS_pos hS_le_S₁
      h4KL_2pow hKLd_2pow h16S₁_2pow hKd_2pow hw_2pow hm_le_w hω_le_w hHex hE_Hc c hc_bound hHc_2pow
      hdvd_S s hs t ht
    exact hbnd.trans (mul_le_mul_of_nonneg_left hQ_le (by positivity))
  have hcircle : ∀ z : ℂ, ‖z‖ = 5 * (S₁ : ℝ) → ‖auxOmegaFun ω c z‖ ≤ M_R := fun z hz =>
    auxOmegaFun_circle_bound hw4 hS₁_pos hw_2pow hKLd_2pow h5wS₁_2pow
      hω_norm c hc_bound hHc_2pow hz.le
  have hsphere_bd : ∀ z ∈ Metric.sphere (s₀ : ℂ) 1,
      ‖auxOmegaFun ω c z‖ ≤ M_R * (1 / 2 : ℝ) ^ (S * T) +
        2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T) := by
    intro z hz
    have hz_dist : dist z (s₀ : ℂ) = 1 := Metric.mem_sphere.mp hz
    have hz_norm : ‖z‖ ≤ (S₁ : ℝ) := by
      calc ‖z‖ = ‖(z - (s₀ : ℂ)) + (s₀ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := norm_add_le _ _
        _ = dist z (s₀ : ℂ) + (s₀ : ℝ) := by rw [← dist_eq_norm, Complex.norm_natCast]
        _ = 1 + (s₀ : ℝ) := by rw [hz_dist]
        _ ≤ (S₁ : ℝ) := by exact_mod_cast (by omega : 1 + s₀ ≤ S₁)
    exact approx_schwarz_interpolation_bound_mult (differentiable_auxOmegaFun ω c)
      hS_pos hT_pos (by exact_mod_cast hS_le_S₁) (by positivity) (by positivity) hderiv_S hcircle hz_norm
  have hiter_bound : ‖iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)‖ ≤
      (2 : ℝ) ^ (25 * T * b) * (M_R * (1 / 2 : ℝ) ^ (S * T) +
        2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)) := by
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t₀ zero_lt_one
      (differentiable_auxOmegaFun ω c).differentiableOn.diffContOnCl hsphere_bd
    simp only [one_pow, div_one] at hcauchy
    have hKL_eq : K * L = 3 * S * T := by rw [hK, hT]; ring
    have hT_le_KL : T ≤ K * L := by rw [hKL_eq]; exact Nat.le_mul_of_pos_left T (by positivity)
    have hT_2pow : T ≤ 2 ^ (25 * b) := hT_le_KL.trans ((Nat.le_mul_of_pos_right _ hd1).trans hKLd_2pow)
    have ht0_fac : (t₀.factorial : ℝ) ≤ (2 : ℝ) ^ (25 * T * b) := by
      have h1 : t₀.factorial ≤ T.factorial := Nat.factorial_le ht₀.le
      have h2 : T.factorial ≤ T ^ T := factorial_le_pow_self T
      have h3 : T ^ T ≤ (2 ^ (25 * b)) ^ T := Nat.pow_le_pow_left hT_2pow T
      rw [← pow_mul, show 25 * b * T = 25 * T * b by ring] at h3
      exact_mod_cast (h1.trans h2).trans h3
    exact hcauchy.trans (mul_le_mul_of_nonneg_right ht0_fac (by positivity))
  let cofV : ℝ := (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
    (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ V.natDegree *
    (polyL2 (V.map (Int.castRingHom ℂ)) V.natDegree) ^ (Q.natDegree - 1)
  let E_cofV : ℕ := 2 * b + 2 * d * b + 3 * (K + d) * h_eff + d * (25 * b + E_quot_S₁)
  have hcofV_bound : cofV ≤ (2 : ℝ) ^ E_cofV := hcofV
  have hS_2pow : 2 * (S : ℝ) ≤ (2 : ℝ) ^ (25 * b) := by
    have h2 : 2 ≤ 1000 * b := by omega
    have hle : 2 * S ≤ 16 * (S₁ + 1) := by
      calc 2 * S ≤ (1000 * b) * S := Nat.mul_le_mul_right S h2
        _ = S₁ := by rw [hS₁]; ring
        _ ≤ 16 * (S₁ + 1) := by omega
    exact_mod_cast hle.trans h16S₁_2pow
  have h12S₁_2pow : (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T) ≤
      (2 : ℝ) ^ (50 * S * T * b) := by
    have h12 : 2 * (6 * (S₁ : ℝ)) ≤ (2 : ℝ) ^ (25 * b) := by
      have : 12 * S₁ ≤ 16 * (S₁ + 1) := by omega
      have h12' : (12 * (S₁ : ℝ)) ≤ (2 : ℝ) ^ (25 * b) := by exact_mod_cast this.trans h16S₁_2pow
      linarith
    have hST_bd : (S + 2) * T ≤ 2 * S * T := by
      have hS2 : 2 ≤ S := by
        have hpos : 1 ≤ w * d * b := Nat.succ_le_of_lt (by positivity)
        rw [hS]
        calc 2 ≤ 1000 * 1 := by norm_num
          _ ≤ 1000 * (w * d * b) := Nat.mul_le_mul_left _ hpos
          _ = 1000 * w * d * b := by ring
      calc (S + 2) * T ≤ (S + S) * T := Nat.mul_le_mul_right T (by omega)
        _ = 2 * S * T := by ring
    rw [← mul_pow]
    calc (2 * (6 * (S₁ : ℝ))) ^ ((S + 2) * T)
        ≤ ((2 : ℝ) ^ (25 * b)) ^ ((S + 2) * T) := pow_le_pow_left₀ (by positivity) h12 _
      _ ≤ ((2 : ℝ) ^ (25 * b)) ^ (2 * S * T) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hST_bd
      _ = (2 : ℝ) ^ (50 * S * T * b) := by rw [← pow_mul]; congr 1; ring
  have hterm1 : cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) *
      (M_R * (1 / 2 : ℝ) ^ (S * T)) ≤ 1 / 4 := by
    calc cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) * (M_R * (1 / 2 : ℝ) ^ (S * T))
        = (cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) * M_R) *
            (1 / 2 : ℝ) ^ (S * T) := by ring
      _ ≤ ((2 : ℝ) ^ E_cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) * (2 : ℝ) ^ E_MR) *
            (1 / 2 : ℝ) ^ (S * T) := by gcongr
      _ = (2 : ℝ) ^ (E_cofV + 2 * T * b + 25 * T * b + E_MR) * (1 / 2 : ℝ) ^ (S * T) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le hEMR_ST
      _ = 1 / 4 := by norm_num
  have hterm2 : cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) *
      (2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)) ≤ 1 / 4 := by
    calc cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) *
          (2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T))
        = (cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) * (2 * (S : ℝ)) *
            ((2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)) * (2 : ℝ) ^ E_ε) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by dsimp only [ε]; ring
      _ ≤ ((2 : ℝ) ^ E_cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) * (2 : ℝ) ^ (25 * b) *
            (2 : ℝ) ^ (50 * S * T * b) * (2 : ℝ) ^ E_ε) * (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by gcongr
      _ = (2 : ℝ) ^ (E_cofV + 2 * T * b + 25 * T * b + 25 * b + 50 * S * T * b + E_ε) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le
          (by dsimp only [E_cofV, E_ε, E_quot_S, E_quot_S₁]; linarith only [hEeps1])
      _ = 1 / 4 := by norm_num
  have hcofV_nn : 0 ≤ cofV := by
    dsimp only [cofV]
    have hq0 := polyL2_nonneg (Q.map (Int.castRingHom ℂ)) Q.natDegree
    have hv0 := polyL2_nonneg (V.map (Int.castRingHom ℂ)) V.natDegree
    positivity
  have htermV : cofV * ‖Polynomial.aeval ω V‖ ≤ 1 / 2 := by
    calc cofV * ‖Polynomial.aeval ω V‖
        ≤ cofV * ((2 : ℝ) ^ (2 * T * b) * ‖iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)‖) :=
          mul_le_mul_of_nonneg_left hV_deriv hcofV_nn
      _ ≤ cofV * ((2 : ℝ) ^ (2 * T * b) * ((2 : ℝ) ^ (25 * T * b) *
            (M_R * (1 / 2 : ℝ) ^ (S * T) +
              2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)))) := by
          have h2T_nn : 0 ≤ (2 : ℝ) ^ (2 * T * b) := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hiter_bound h2T_nn) hcofV_nn
      _ = cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) * (M_R * (1 / 2 : ℝ) ^ (S * T)) +
          cofV * (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (25 * T * b) *
            (2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)) := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hterm1 hterm2
      _ = 1 / 2 := by norm_num
  linarith [not_lt.mp hnot_lt, htermQ, htermV]

/-- **Case 2** of the unified irreducible measure: `∀ t < T, ∀ s < S₁, Q ∣ derivEvalPoly m c t s`. -/
private theorem irreducible_omega_measure_case2 {ω : ℂ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 0)
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    {d h_eff b w S L S₁ T K q_deg Hc E_Hc : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b))
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff))
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ)) (hw_inv : ‖ω‖⁻¹ ≤ (w : ℝ)) (hm_le_w : m.natAbs ≤ w)
    (hHex : Complex.exp ω = (m : ℂ))
    (c : Fin K × Fin L × Fin d → ℤ) (hc_ne : ∃ p, c p ≠ 0) (hc_bound : ∀ p, (c p).natAbs ≤ Hc)
    (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    (hdvd_S₁ : ∀ t < T, ∀ s < S₁, Q ∣ derivEvalPoly m c t s)
    (hQ_le : ‖Polynomial.aeval ω Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b)) : False := by
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hS_pos : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
  have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
  have hS₁_pos : 1 ≤ S₁ := Nat.succ_le_of_lt (by rw [hS₁]; positivity)
  have hT_pos : 1 ≤ T := Nat.succ_le_of_lt (by rw [hT]; positivity)
  have hK_pos : 1 ≤ K := Nat.succ_le_of_lt (by rw [hK]; positivity)
  obtain ⟨h4KL_2pow, hKLd_2pow, h5wS₁_2pow, h16S₁_2pow, _, hKd_2pow, h2Lw2_2pow, _⟩ :=
    omega_two_pow_domination_helpers hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq
      hd_2pow hh_2pow hw_2pow
  obtain ⟨_, _, _, _, _, hEc2_t1, hEc2_t2⟩ :=
    omega_exponent_arith_helpers hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq hE_Hc
  -- Pick nonzero `c (k₀', l₀, j₀)` to deduce `auxOmegaCoeffPoly ω c l₀ ≠ 0`.
  rcases hc_ne with ⟨⟨k₀', l₀, j₀⟩, hc_nz⟩
  have hP0_ne : coeffPolyZ c k₀' l₀ ≠ 0 := by
    intro h0
    have hc0 : (coeffPolyZ c k₀' l₀).coeff j₀.1 = 0 := by simp [h0]
    rw [coeff_coeffPolyZ c k₀' l₀ j₀] at hc0
    exact hc_nz hc0
  have hP0_lt : (coeffPolyZ c k₀' l₀).natDegree < Q.natDegree := by
    rw [← hd_eq]; exact natDegree_coeffPolyZ_lt hd1 c k₀' l₀
  have hP0_norm : polyNorm (coeffPolyZ c k₀' l₀) ≤ Hc := polyNorm_coeffPolyZ_le c hc_bound k₀' l₀
  have haeval_P0_lb : (1 / 2 : ℝ) ^ (S * T + 1) ≤ ‖Polynomial.aeval ω (coeffPolyZ c k₀' l₀)‖ :=
    coprime_small_eval_lower_bound hQ_deg hQ_irr hP0_ne hP0_lt hd_eq hd1 hb25 hh5 hw4 hd_le_heff
      hS hL hS₁ hT hK hq hE_Hc hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hP0_norm hHc_2pow hQ_le
  have haeval_P0_ne : Polynomial.aeval ω (coeffPolyZ c k₀' l₀) ≠ 0 := by
    intro h0
    have : (1 / 2 : ℝ) ^ (S * T + 1) ≤ 0 := by simpa [h0] using haeval_P0_lb
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (S * T + 1) by positivity]
  have hl₀_ne : auxOmegaCoeffPoly ω c l₀ ≠ 0 := by
    intro h0
    have hcoeff : (auxOmegaCoeffPoly ω c l₀).coeff k₀'.1 = 0 := by simp [h0]
    rw [coeff_auxOmegaCoeffPoly ω c k₀' l₀] at hcoeff
    exact haeval_P0_ne (mul_eq_zero.mp hcoeff |>.resolve_right (pow_ne_zero _ hω))
  -- Apply differential annihilator lower bound on `closedBall 0 1`.
  have hω_norm : ‖ω‖ ≤ (w : ℝ) := (le_max_right _ _).trans hω_le_w
  obtain ⟨hk₀_lt, zStar, hzStar_mem, _, _, hPk₀_ne, hdiff_lb⟩ :=
    diffList_auxOmegaFun_lower_bound hω hK_pos hL_pos le_rfl hw_inv hω_norm c l₀ hl₀_ne
  let k₀ : ℕ := (auxOmegaCoeffPoly ω c l₀).natDegree
  have hPk₀_lt : (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀).natDegree < Q.natDegree := by
    rw [← hd_eq]; exact natDegree_coeffPolyZ_lt hd1 c ⟨k₀, hk₀_lt⟩ l₀
  have hPk₀_norm : polyNorm (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀) ≤ Hc :=
    polyNorm_coeffPolyZ_le c hc_bound ⟨k₀, hk₀_lt⟩ l₀
  have hPk₀_lb : (1 / 2 : ℝ) ^ (S * T + 1) ≤
      ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ :=
    coprime_small_eval_lower_bound hQ_deg hQ_irr hPk₀_ne hPk₀_lt hd_eq hd1 hb25 hh5 hw4 hd_le_heff
      hS hL hS₁ hT hK hq hE_Hc hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hPk₀_norm hHc_2pow hQ_le
  -- Apply `approx_schwarz_interpolation_bound_mult` on `S₁ × T` with `r = S₁`, circle `5 * S₁`.
  let E_MR : ℕ := 25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁
  let M_R : ℝ := (2 : ℝ) ^ E_MR
  let E_quot_S₁ : ℕ := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S₁ + 6 * q_deg * h_eff
  let E_ε : ℕ := 2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S₁
  let ε : ℝ := (2 : ℝ) ^ E_ε * (1 / 2 : ℝ) ^ (300 * S₁ * T * b)
  have hderiv_S₁ : ∀ s < S₁, ∀ t < T, ‖iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖ ≤ ε := by
    intro s hs t ht
    have hbnd := auxOmegaFun_deriv_bound hm hQ_ne hd1 hb25 hw4 hS₁_pos hL_pos hK_pos hS₁_pos le_rfl
      h4KL_2pow hKLd_2pow h16S₁_2pow hKd_2pow hw_2pow hm_le_w hω_le_w hHex hE_Hc c hc_bound hHc_2pow
      hdvd_S₁ s hs t ht
    exact hbnd.trans (mul_le_mul_of_nonneg_left hQ_le (by positivity))
  have hcircle : ∀ z : ℂ, ‖z‖ = 5 * (S₁ : ℝ) → ‖auxOmegaFun ω c z‖ ≤ M_R := fun z hz =>
    auxOmegaFun_circle_bound hw4 hS₁_pos hw_2pow hKLd_2pow h5wS₁_2pow
      hω_norm c hc_bound hHc_2pow hz.le
  have hzStar_norm : ‖zStar‖ ≤ (S₁ : ℝ) :=
    (mem_closedBall_zero_iff.mp hzStar_mem).trans (by exact_mod_cast hS₁_pos)
  have hsch := approx_schwarz_interpolation_bound_mult (differentiable_auxOmegaFun ω c)
    hS₁_pos hT_pos le_rfl (by positivity) (by positivity) hderiv_S₁ hcircle hzStar_norm
  -- Bound `(2 * L * w ^ 2) ^ (K * L) * (K * L)! ≤ 2 ^ (50 * b * (K * L))`.
  have hdiff_factor_2pow :
      (2 * (L : ℝ) * (w : ℝ) ^ 2) ^ (K * L) * ((K * L).factorial : ℝ) ≤
        (2 : ℝ) ^ (50 * b * (K * L)) := by
    have hKL_2pow : K * L ≤ 2 ^ (25 * b) := (Nat.le_mul_of_pos_right (K * L) hd1).trans hKLd_2pow
    have h1 : 2 * (L : ℝ) * (w : ℝ) ^ 2 ≤ (2 : ℝ) ^ (25 * b) := by exact_mod_cast h2Lw2_2pow
    have h2 : ((K * L).factorial : ℝ) ≤ ((2 : ℝ) ^ (25 * b)) ^ (K * L) := by
      have hnat : (K * L).factorial ≤ (K * L) ^ (K * L) := factorial_le_pow_self (K * L)
      have hpow : (K * L) ^ (K * L) ≤ (2 ^ (25 * b)) ^ (K * L) := Nat.pow_le_pow_left hKL_2pow _
      exact_mod_cast hnat.trans hpow
    calc (2 * (L : ℝ) * (w : ℝ) ^ 2) ^ (K * L) * ((K * L).factorial : ℝ)
        ≤ ((2 : ℝ) ^ (25 * b)) ^ (K * L) * ((2 : ℝ) ^ (25 * b)) ^ (K * L) := by gcongr
      _ = (2 : ℝ) ^ (25 * b * (K * L)) * (2 : ℝ) ^ (25 * b * (K * L)) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (50 * b * (K * L)) := by rw [← pow_add]; congr 1; ring
  have h12S₁_2pow : (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T) ≤
      (2 : ℝ) ^ (50 * S₁ * T * b) := by
    have h12 : 2 * (6 * (S₁ : ℝ)) ≤ (2 : ℝ) ^ (25 * b) := by
      have : 12 * S₁ ≤ 16 * (S₁ + 1) := by omega
      have h12' : (12 * (S₁ : ℝ)) ≤ (2 : ℝ) ^ (25 * b) := by exact_mod_cast this.trans h16S₁_2pow
      linarith
    have hST_bd : (S₁ + 2) * T ≤ 2 * S₁ * T := by
      have hS₁2 : 2 ≤ S₁ := by
        have hpos : 1 ≤ w * d * b * b := Nat.succ_le_of_lt (by positivity)
        rw [hS₁, hS]
        calc 2 ≤ 10 ^ 6 * 1 := by norm_num
          _ ≤ 10 ^ 6 * (w * d * b * b) := Nat.mul_le_mul_left _ hpos
          _ = 1000 * (1000 * w * d * b) * b := by ring
      calc (S₁ + 2) * T ≤ (S₁ + S₁) * T := Nat.mul_le_mul_right T (by omega)
        _ = 2 * S₁ * T := by ring
    rw [← mul_pow]
    calc (2 * (6 * (S₁ : ℝ))) ^ ((S₁ + 2) * T)
        ≤ ((2 : ℝ) ^ (25 * b)) ^ ((S₁ + 2) * T) := pow_le_pow_left₀ (by positivity) h12 _
      _ ≤ ((2 : ℝ) ^ (25 * b)) ^ (2 * S₁ * T) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hST_bd
      _ = (2 : ℝ) ^ (50 * S₁ * T * b) := by rw [← pow_mul]; congr 1; ring
  have hS₁_bd : 2 * (S₁ : ℝ) ≤ (2 : ℝ) ^ (25 * b) := by
    have : 2 * S₁ ≤ 16 * (S₁ + 1) := by omega
    exact_mod_cast this.trans h16S₁_2pow
  have h_inv_cancel : (1 / 2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (S * T + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hterm1 :
      (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) * (M_R * (1 / 2 : ℝ) ^ (S₁ * T)) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) * (M_R * (1 / 2 : ℝ) ^ (S₁ * T))
        ≤ (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) *
            ((2 : ℝ) ^ E_MR * (1 / 2 : ℝ) ^ (S₁ * T)) := by gcongr
      _ = (2 : ℝ) ^ (50 * b * (K * L) + E_MR + (S * T + 1)) * (1 / 2 : ℝ) ^ (S₁ * T) := by
          rw [← mul_assoc, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le hEc2_t1
      _ = 1 / 4 := by norm_num
  have hterm2 :
      (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) *
        (2 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T)) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) *
          (2 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T))
        = ((2 : ℝ) ^ (50 * b * (K * L)) * (2 : ℝ) ^ (S * T + 1) * (2 * (S₁ : ℝ)) *
            ((2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T)) * (2 : ℝ) ^ E_ε) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by dsimp only [ε]; ring
      _ ≤ ((2 : ℝ) ^ (50 * b * (K * L)) * (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (25 * b) *
            (2 : ℝ) ^ (50 * S₁ * T * b) * (2 : ℝ) ^ E_ε) * (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
          gcongr
      _ = (2 : ℝ) ^ (50 * b * (K * L) + (S * T + 1) + 25 * b + 50 * S₁ * T * b + E_ε) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le
          (by dsimp only [E_ε, E_quot_S₁]; linarith only [hEc2_t2])
      _ = 1 / 4 := by norm_num
  have h1_le : (1 : ℝ) ≤ 1 / 4 + 1 / 4 := by
    calc (1 : ℝ) = (2 : ℝ) ^ (S * T + 1) * (1 / 2 : ℝ) ^ (S * T + 1) := by linarith [h_inv_cancel]
      _ ≤ (2 : ℝ) ^ (S * T + 1) * ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ :=
          mul_le_mul_of_nonneg_left hPk₀_lb (by positivity)
      _ ≤ (2 : ℝ) ^ (S * T + 1) * ((2 * (L : ℝ) * (w : ℝ) ^ 2) ^ (K * L) * ((K * L).factorial : ℝ) *
            ‖auxOmegaFun ω c zStar‖) := mul_le_mul_of_nonneg_left hdiff_lb (by positivity)
      _ ≤ (2 : ℝ) ^ (S * T + 1) * ((2 : ℝ) ^ (50 * b * (K * L)) * ‖auxOmegaFun ω c zStar‖) := by
          gcongr
      _ ≤ (2 : ℝ) ^ (S * T + 1) * ((2 : ℝ) ^ (50 * b * (K * L)) *
            (M_R * (1 / 2 : ℝ) ^ (S₁ * T) +
              2 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T))) := by
          gcongr
      _ = (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) * (M_R * (1 / 2 : ℝ) ^ (S₁ * T)) +
          (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) *
            (2 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T)) := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hterm1 hterm2
  linarith

private theorem irreducible_omega_measure_core {ω : ℂ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 0)
    (hHex : Complex.exp ω = (m : ℂ))
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    {d h_eff b w S L S₁ T K q_deg : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b))
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff))
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ)) (hw_inv : ‖ω‖⁻¹ ≤ (w : ℝ)) (hm_le_w : m.natAbs ≤ w) :
    (1 / 2 : ℝ) ^ (300 * S₁ * T * b) ≤ ‖Polynomial.aeval ω Q‖ := by
  by_contra hlt
  push Not at hlt
  have hQ_le : ‖Polynomial.aeval ω Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := hlt.le
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hS_pos : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
  have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
  have hS₁_pos : 1 ≤ S₁ := Nat.succ_le_of_lt (by rw [hS₁]; positivity)
  have hT_pos : 1 ≤ T := Nat.succ_le_of_lt (by rw [hT]; positivity)
  have hK_pos : 1 ≤ K := Nat.succ_le_of_lt (by rw [hK]; positivity)
  have hKL_eq : K * L = 3 * S * T := by rw [hK, hT]; ring
  have hNq_eq : Q.natDegree * q_deg = K + Q.natDegree := by rw [← hd_eq, hq, hK]; ring
  let M_coeff : ℕ := K * L * d * (4 * K * L) ^ T * S ^ K * m.natAbs ^ (L * S)
  let M_Q : ℕ := ((d + 1) * polyNorm Q) ^ q_deg
  let C₀ : ℕ := 4 * M_coeff * M_Q + 1
  let Hc : ℕ := C₀ ^ 2
  let E_Hc : ℕ := 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff
  obtain ⟨h4KL_2pow, hKLd_2pow, _, h16S₁_2pow, _, _, _, _⟩ :=
    omega_two_pow_domination_helpers hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq
      hd_2pow hh_2pow hw_2pow
  have hHc_2pow : Hc ≤ 2 ^ E_Hc := by
    have hm_2pow : m.natAbs ≤ 2 ^ w := hm_le_w.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have hS_2pow : S ≤ 2 ^ (25 * b) := by
      have h1000b : 1 ≤ 1000 * b := by omega
      have hle : S ≤ 16 * (S₁ + 1) := by
        have hS_S1 : S ≤ S₁ := by
          rw [hS₁]
          calc S = S * 1 := by ring
            _ ≤ S * (1000 * b) := Nat.mul_le_mul_left S h1000b
            _ = 1000 * S * b := by ring
        omega
      exact hle.trans h16S₁_2pow
    have hMcoeff : M_coeff ≤ 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S) := by
      have h4KLT : (4 * K * L) ^ T ≤ 2 ^ (25 * T * b) :=
        (Nat.pow_le_pow_left h4KL_2pow T).trans_eq (by rw [← pow_mul]; congr 1; ring)
      have hSK : S ^ K ≤ 2 ^ (25 * K * b) :=
        (Nat.pow_le_pow_left hS_2pow K).trans_eq (by rw [← pow_mul]; congr 1; ring)
      have hmLS : m.natAbs ^ (L * S) ≤ 2 ^ (w * L * S) :=
        (Nat.pow_le_pow_left hm_2pow (L * S)).trans_eq (by rw [← pow_mul, mul_assoc])
      dsimp only [M_coeff]
      calc K * L * d * (4 * K * L) ^ T * S ^ K * m.natAbs ^ (L * S)
          ≤ 2 ^ (25 * b) * 2 ^ (25 * T * b) * 2 ^ (25 * K * b) * 2 ^ (w * L * S) := by gcongr
        _ = 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S) := by
            rw [← pow_add, ← pow_add, ← pow_add]
    have hMQ : M_Q ≤ 2 ^ (3 * q_deg * h_eff) := by
      have hd2 : d + 1 ≤ 2 ^ h_eff := by
        have h1 : d + 1 ≤ 2 ^ d := by
          refine Nat.le_induction (by norm_num) (fun k _ ih => ?_) d hd1
          calc k + 1 + 1 ≤ 2 ^ k + 1 := by omega
            _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left (Nat.one_le_pow _ 2 (by norm_num)) _
            _ = 2 ^ (k + 1) := by ring
        exact h1.trans (Nat.pow_le_pow_right (by norm_num) hd_le_heff)
      have hQ2 : polyNorm Q ≤ 2 ^ (2 * h_eff) := (Nat.le_add_right _ 2).trans hH2_le
      dsimp only [M_Q]
      calc ((d + 1) * polyNorm Q) ^ q_deg
          ≤ (2 ^ h_eff * 2 ^ (2 * h_eff)) ^ q_deg := Nat.pow_le_pow_left (Nat.mul_le_mul hd2 hQ2) _
        _ = (2 ^ (3 * h_eff)) ^ q_deg := by rw [← pow_add]; congr 2; ring
        _ = 2 ^ (3 * q_deg * h_eff) := by rw [← pow_mul]; congr 1; ring
    have hC0 : C₀ ≤ 2 ^ (3 + 25 * b + 25 * T * b + 25 * K * b + w * L * S + 3 * q_deg * h_eff) := by
      have hm1 : 1 ≤ m.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm)
      have h4KL_pos : 0 < 4 * K * L := by positivity
      have hprod1 : 1 ≤ M_coeff * M_Q := Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK_pos hL_pos) hd1)
          (Nat.pow_pos h4KL_pos)) (Nat.pow_pos hS_pos)) (Nat.pow_pos hm1))
        (Nat.pow_pos (Nat.mul_pos (Nat.succ_pos d) (one_le_polyNorm_of_ne_zero hQ_ne)))
      have h8 : (8 : ℕ) ≤ 2 ^ 3 := by norm_num
      calc C₀ = 4 * M_coeff * M_Q + 1 := rfl
        _ ≤ 8 * (M_coeff * M_Q) := by linarith only [hprod1]
        _ ≤ 2 ^ 3 * (2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S) * 2 ^ (3 * q_deg * h_eff)) :=
            Nat.mul_le_mul h8 (Nat.mul_le_mul hMcoeff hMQ)
        _ = 2 ^ (3 + 25 * b + 25 * T * b + 25 * K * b + w * L * S + 3 * q_deg * h_eff) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
    have hsq : Hc ≤ 2 ^ (6 + 50 * b + 50 * T * b + 50 * K * b + 2 * w * L * S + 6 * q_deg * h_eff) := by
      dsimp only [Hc]
      calc C₀ ^ 2 ≤ (2 ^ (3 + 25 * b + 25 * T * b + 25 * K * b + w * L * S + 3 * q_deg * h_eff)) ^ 2 :=
            Nat.pow_le_pow_left hC0 2
        _ = 2 ^ (6 + 50 * b + 50 * T * b + 50 * K * b + 2 * w * L * S + 6 * q_deg * h_eff) := by
            rw [← pow_mul]; congr 1; ring
    have hE_Hc : 6 + 50 * b + 50 * T * b + 50 * K * b + 2 * w * L * S + 6 * q_deg * h_eff ≤ E_Hc := by
      have hhb : 6 + 50 * b ≤ 60 * b := by omega
      have hTb : 50 * T * b ≤ 60 * T * b := by
        calc 50 * T * b = 50 * (T * b) := by ring
          _ ≤ 60 * (T * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 60 * T * b := by ring
      have hKb : 50 * K * b ≤ 60 * K * b := by
        calc 50 * K * b = 50 * (K * b) := by ring
          _ ≤ 60 * (K * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 60 * K * b := by ring
      dsimp only [E_Hc]; linarith only [hhb, hTb, hKb]
    exact hsq.trans (Nat.pow_le_pow_right (by norm_num) hE_Hc)
  obtain ⟨c0, hc0_ne, hc0_bound, hdvd_S⟩ :=
    exists_aux_coeffs_dvd hQ_prim hQ_irr hQ_deg hm hK_pos hL_pos hS_pos hT_pos hKL_eq hNq_eq
  let c : Fin K × Fin L × Fin d → ℤ := fun p => c0 (p.1, p.2.1, ⟨p.2.2.1, hd_eq ▸ p.2.2.2⟩)
  have hc_ne : ∃ p, c p ≠ 0 := by
    rcases hc0_ne with ⟨⟨k, l, j⟩, hj⟩
    exact ⟨(k, l, ⟨j.1, hd_eq.symm ▸ j.2⟩), hj⟩
  have hc_bound : ∀ p, (c p).natAbs ≤ Hc := fun p =>
    (hc0_bound _).trans_eq (by dsimp only [Hc, C₀, M_coeff, M_Q]; rw [hd_eq])
  have hc_eq : ∀ t s, derivEvalPoly m c t s = derivEvalPoly m c0 t s := by
    intro t s
    unfold derivEvalPoly coeffPolyZ
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_equiv ⟨fun j => ⟨j.1, hd_eq ▸ j.2⟩, fun j => ⟨j.1, hd_eq.symm ▸ j.2⟩,
      fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩ ?_ ?_
    · intro j; simp
    · intro j _; rfl
  have hdvd_S' : ∀ t < T, ∀ s < S, Q ∣ derivEvalPoly m c t s := fun t ht s hs => by
    rw [hc_eq t s]; exact hdvd_S t ht s hs
  by_cases hcase2 : ∀ t < T, ∀ s < S₁, Q ∣ derivEvalPoly m c t s
  · exact irreducible_omega_measure_case2 hω hm hQ_prim hQ_irr hQ_deg hd_eq hd1 hb25 hh5 hw4
      hd_le_heff hS hL hS₁ hT hK hq rfl hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hw_inv hm_le_w hHex
      c hc_ne hc_bound hHc_2pow hcase2 hQ_le
  · push Not at hcase2
    rcases hcase2 with ⟨t₀, ht₀, s₀, hs₀, hndvd⟩
    exact irreducible_omega_measure_case1 hω hm hQ_prim hQ_irr hQ_deg hd_eq hd1 hb25 hh5 hw4
      hd_le_heff hS hL hS₁ hT hK hq rfl hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hw_inv hm_le_w hHex
      c hc_bound hHc_2pow hdvd_S' hQ_le t₀ ht₀ s₀ hs₀ hndvd

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
  have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  calc Real.exp (-1) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; norm_num

private lemma polyNorm_add_two_add_natDegree_le_four_polySizeInt {Q : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) :
    Real.log ((polyNorm Q : ℝ) + 2) + (Q.natDegree : ℝ) ≤ 4 * polySizeInt Q := by
  have hQ_ne : Q ≠ 0 := fun h0 => by simp [h0] at hQ_deg
  have ht1 : (1 : ℝ) ≤ polySizeInt Q := one_le_polySizeInt_of_pos_deg hQ_deg
  have hd_le_t : (Q.natDegree : ℝ) ≤ polySizeInt Q := natDegree_le_polySizeInt_of_ne_zero hQ_ne
  have hH_exp : (polyNorm Q : ℝ) ≤ Real.exp (polySizeInt Q) := polyNorm_le_exp_polySizeInt hQ_ne
  have h3_exp : (polyNorm Q : ℝ) + 2 ≤ Real.exp (2 + polySizeInt Q) := by
    have h1 : (1 : ℝ) ≤ (polyNorm Q : ℝ) := by exact_mod_cast one_le_polyNorm_of_ne_zero hQ_ne
    have h3 : (polyNorm Q : ℝ) + 2 ≤ 3 * (polyNorm Q : ℝ) := by linarith
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith only [h]
    calc (polyNorm Q : ℝ) + 2 ≤ 3 * (polyNorm Q : ℝ) := h3
      _ ≤ Real.exp 2 * Real.exp (polySizeInt Q) :=
          mul_le_mul he2 hH_exp (by positivity) (by positivity)
      _ = Real.exp (2 + polySizeInt Q) := (Real.exp_add 2 (polySizeInt Q)).symm
  have hlog : Real.log ((polyNorm Q : ℝ) + 2) ≤ 2 + polySizeInt Q := by
    calc Real.log ((polyNorm Q : ℝ) + 2) ≤ Real.log (Real.exp (2 + polySizeInt Q)) :=
          Real.log_le_log (by positivity) h3_exp
      _ = 2 + polySizeInt Q := Real.log_exp _
  linarith

theorem irreducible_omega_measure_polySizeInt {ω : ℂ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 0)
    (hHex : Complex.exp ω = (m : ℂ)) :
    let w : ℕ := Nat.ceil ‖ω‖ + Nat.ceil (‖ω‖⁻¹) + m.natAbs + 4
    let C_irr : ℝ := (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (10 + Real.log (w : ℝ)) ^ 5 * 20
    ∀ Q : Polynomial ℤ, Q.IsPrimitive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      1 ≤ Q.natDegree →
      Real.exp (-C_irr * (Q.natDegree : ℝ) ^ 2 *
        (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 5 * polySizeInt Q) ≤
        ‖Polynomial.aeval ω Q‖ := by
  intro w C_irr Q hQ_prim hQ_irr hQ_deg
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  let d : ℕ := Q.natDegree
  have hd1 : 1 ≤ d := hQ_deg
  let H : ℕ := polyNorm Q
  have hH1 : 1 ≤ H := one_le_polyNorm_of_ne_zero hQ_ne
  let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 5
  have hh5 : 5 ≤ h_eff := by dsimp only [h_eff]; omega
  let B_real : ℝ := Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)
  let b : ℕ := Nat.ceil B_real + Nat.ceil (Real.log (w : ℝ)) + 25
  have hb25 : 25 ≤ b := by dsimp only [b]; omega
  have hw4 : 4 ≤ w := by dsimp only [w]; omega
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ) := by
    refine max_le hw_ge1 ?_
    calc ‖ω‖ ≤ (Nat.ceil ‖ω‖ : ℝ) := Nat.le_ceil _
      _ ≤ (w : ℝ) := by exact_mod_cast (by dsimp only [w]; omega : Nat.ceil ‖ω‖ ≤ w)
  have hw_inv : ‖ω‖⁻¹ ≤ (w : ℝ) := by
    calc ‖ω‖⁻¹ ≤ (Nat.ceil (‖ω‖⁻¹) : ℝ) := Nat.le_ceil _
      _ ≤ (w : ℝ) := by exact_mod_cast (by dsimp only [w]; omega : Nat.ceil (‖ω‖⁻¹) ≤ w)
  have hm_le_w : m.natAbs ≤ w := by dsimp only [w]; omega
  have hlogH_ge1 : 1 ≤ Real.log ((H : ℝ) + 2) := by
    have he1 : Real.exp 1 ≤ (H : ℝ) + 2 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h3 : (3 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ H + 2)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((H : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) he1
  have hd_le_heff : d ≤ h_eff := by
    have hle : (d : ℝ) ≤ (h_eff : ℝ) := by
      calc (d : ℝ) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by linarith
        _ ≤ (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) := Nat.le_ceil _
        _ ≤ (h_eff : ℝ) := by dsimp only [h_eff]; push_cast; linarith
    exact_mod_cast hle
  have hH2_le : H + 2 ≤ 2 ^ (2 * h_eff) := by
    have hlog_le : Real.log ((H : ℝ) + 2) ≤ (h_eff : ℝ) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      calc Real.log ((H : ℝ) + 2) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by linarith
        _ ≤ (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) := Nat.le_ceil _
        _ ≤ (h_eff : ℝ) := by dsimp only [h_eff]; push_cast; linarith
    have hR : ((H + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * h_eff) := by
      calc ((H + 2 : ℕ) : ℝ) = (H : ℝ) + 2 := by push_cast; rfl
        _ = Real.exp (Real.log ((H : ℝ) + 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (h_eff : ℝ) := Real.exp_le_exp.mpr hlog_le
        _ ≤ (2 : ℝ) ^ (2 * h_eff) := exp_nat_le_two_pow h_eff
    exact_mod_cast hR
  have hb_ge_B : B_real ≤ (b : ℝ) := by
    calc B_real ≤ (Nat.ceil B_real : ℝ) := Nat.le_ceil _
      _ ≤ (b : ℝ) := by dsimp only [b]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (Real.log (w : ℝ)))]
  have hb_ge_logw : Real.log (w : ℝ) ≤ (b : ℝ) := by
    calc Real.log (w : ℝ) ≤ (Nat.ceil (Real.log (w : ℝ)) : ℝ) := Nat.le_ceil _
      _ ≤ (b : ℝ) := by dsimp only [b]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil B_real)]
  have hw_2pow : w ≤ 2 ^ (2 * b) := by
    have hR : (w : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by
      calc (w : ℝ) = Real.exp (Real.log (w : ℝ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr hb_ge_logw
        _ ≤ (2 : ℝ) ^ (2 * b) := exp_nat_le_two_pow b
    exact_mod_cast hR
  have hd_2pow : d ≤ 2 ^ (2 * b) := by
    have hleB : (d : ℝ) ≤ Real.exp B_real := by
      rw [Real.exp_log (by positivity)]
      have : (d : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) := le_mul_of_one_le_right (by positivity) hlogH_ge1
      linarith
    have hR : (d : ℝ) ≤ (2 : ℝ) ^ (2 * b) :=
      hleB.trans ((Real.exp_le_exp.mpr hb_ge_B).trans (exp_nat_le_two_pow b))
    exact_mod_cast hR
  have hh_2pow : h_eff ≤ 2 ^ (3 * b) := by
    have hsum_le : Real.log ((H : ℝ) + 2) + (d : ℝ) + 6 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith only [hd_ge1, hlogH_ge1]
    have hheff_R : (h_eff : ℝ) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) + 6 := by
      dsimp only [h_eff]; push_cast
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ))]
    have hB_pos : 0 < (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by positivity
    have hR : (h_eff : ℝ) ≤ (2 : ℝ) ^ (3 * b) := by
      have hexp1 : Real.exp B_real = (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := Real.exp_log hB_pos
      have hexp2 : Real.exp B_real ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr hb_ge_B
      have hexp3 : Real.exp (b : ℝ) ≤ (2 : ℝ) ^ (2 * b) := exp_nat_le_two_pow b
      have hexp4 : (2 : ℝ) ^ (2 * b) ≤ (2 : ℝ) ^ (3 * b) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [hheff_R, hsum_le, hexp1, hexp2, hexp3, hexp4]
    exact_mod_cast hR
  let S : ℕ := 1000 * w * d * b
  let L : ℕ := 1000 * w * h_eff * b
  let S₁ : ℕ := 1000 * S * b
  let T : ℕ := 10 ^ 6 * w * d * b * L
  let K : ℕ := 3 * 10 ^ 6 * w * d * b * S
  let q_deg : ℕ := 3 * 10 ^ 6 * w * b * S + 1
  have h2pow_lb := irreducible_omega_measure_core hω hm hHex hQ_prim hQ_irr hQ_deg rfl hd1 hb25 hh5 hw4
    hd_le_heff rfl rfl rfl rfl rfl rfl hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hw_inv hm_le_w
  -- Convert `300 * S₁ * T * b` into `C_irr * d^2 * (log (d * t + 100))^5 * t`.
  let t : ℝ := polySizeInt Q
  have ht1 : (1 : ℝ) ≤ t := one_le_polySizeInt_of_pos_deg hQ_deg
  have h4t := polyNorm_add_two_add_natDegree_le_four_polySizeInt hQ_deg
  have hheff_le_t : (h_eff : ℝ) ≤ 20 * t := by
    have : (h_eff : ℝ) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) + 6 := by
      dsimp only [h_eff]; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ))]
    linarith
  let L_t : ℝ := Real.log ((d : ℝ) * t + 100)
  have hLt_ge4 : 4 ≤ L_t := by
    have he4 : Real.exp 4 ≤ (d : ℝ) * t + 100 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h4 : Real.exp 4 < 81 := by
        calc Real.exp 4 = Real.exp ((4 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
          _ < 3 ^ 4 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
          _ = 81 := by norm_num
      have hdt0 : (0 : ℝ) ≤ (d : ℝ) * t := by positivity
      linarith
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ L_t := Real.log_le_log (Real.exp_pos 4) he4
  have hB_le_2Lt : B_real ≤ 2 * L_t := by
    have hlog_le : Real.log ((H : ℝ) + 2) ≤ 4 * t := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hmul : (d : ℝ) * Real.log ((H : ℝ) + 2) ≤ (d : ℝ) * (4 * t) :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
    have hprod_le : (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 ≤ 4 * ((d : ℝ) * t + 100) := by
      linarith only [hmul]
    have hdt0 : (0 : ℝ) ≤ (d : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one ht1)
    have h4_le : (4 : ℝ) ≤ (d : ℝ) * t + 100 := by linarith only [hdt0]
    have hsq : 4 * ((d : ℝ) * t + 100) ≤ ((d : ℝ) * t + 100) ^ 2 := by
      calc 4 * ((d : ℝ) * t + 100) ≤ ((d : ℝ) * t + 100) * ((d : ℝ) * t + 100) :=
            mul_le_mul_of_nonneg_right h4_le (by linarith only [hdt0])
        _ = ((d : ℝ) * t + 100) ^ 2 := (sq _).symm
    have hB_arg_pos : 0 < (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      have hdl : 0 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) :=
        mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one hlogH_ge1)
      linarith only [hdl]
    calc B_real ≤ Real.log (((d : ℝ) * t + 100) ^ 2) :=
          Real.log_le_log hB_arg_pos (hprod_le.trans hsq)
      _ = 2 * L_t := by dsimp only [L_t]; rw [Real.log_pow]; norm_num
  have hB_nonneg : 0 ≤ B_real := by
    have : 1 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      have : (0 : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) := by positivity
      linarith
    exact Real.log_nonneg this
  have hlogw_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw_ge1
  have hb_le : (b : ℝ) ≤ (10 + Real.log (w : ℝ)) * L_t := by
    have hcB : (Nat.ceil B_real : ℝ) ≤ B_real + 1 := (Nat.ceil_lt_add_one hB_nonneg).le
    have hcw : (Nat.ceil (Real.log (w : ℝ)) : ℝ) ≤ Real.log (w : ℝ) + 1 :=
      (Nat.ceil_lt_add_one hlogw_nn).le
    have hlogw_Lt : Real.log (w : ℝ) ≤ Real.log (w : ℝ) * L_t :=
      le_mul_of_one_le_right hlogw_nn (by linarith)
    dsimp only [b]
    push_cast
    linarith
  have hprod_eq : ((300 * S₁ * T * b : ℕ) : ℝ) =
      (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (d : ℝ) ^ 2 * (b : ℝ) ^ 5 * (h_eff : ℝ) := by
    dsimp only [S₁, T, L, S]; push_cast; ring
  have hN_le : ((300 * S₁ * T * b : ℕ) : ℝ) ≤ C_irr * (d : ℝ) ^ 2 * L_t ^ 5 * t := by
    rw [hprod_eq]
    have hpow5 : (b : ℝ) ^ 5 ≤ ((10 + Real.log (w : ℝ)) * L_t) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hb_le 5
    calc (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (d : ℝ) ^ 2 * (b : ℝ) ^ 5 * (h_eff : ℝ)
        ≤ (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (d : ℝ) ^ 2 *
            (((10 + Real.log (w : ℝ)) * L_t) ^ 5) * (20 * t) := by gcongr
      _ = C_irr * (d : ℝ) ^ 2 * L_t ^ 5 * t := by dsimp only [C_irr]; ring
  have hexp_le : Real.exp (-C_irr * (d : ℝ) ^ 2 * L_t ^ 5 * t) ≤
      (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
    calc Real.exp (-C_irr * (d : ℝ) ^ 2 * L_t ^ 5 * t)
        ≤ Real.exp (-((300 * S₁ * T * b : ℕ) : ℝ)) := by
          exact Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-1)) ^ (300 * S₁ * T * b) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b) :=
          pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half _
  exact hexp_le.trans h2pow_lb

private lemma prim_polySize_factor_mono {F G : Polynomial ℤ}
    (hdeg : G.natDegree ≤ F.natDegree) (hsz : polySizeInt G ≤ polySizeInt F) (hsz_nn : 0 ≤ polySizeInt G) :
    (G.natDegree : ℝ) ^ 2 * (Real.log ((G.natDegree : ℝ) * polySizeInt G + 100)) ^ 5 ≤
      (F.natDegree : ℝ) ^ 2 * (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 5 := by
  have h100_G : 1 ≤ (G.natDegree : ℝ) * polySizeInt G + 100 := by
    have : 0 ≤ (G.natDegree : ℝ) * polySizeInt G := by positivity
    linarith
  have hlogG : 0 ≤ Real.log ((G.natDegree : ℝ) * polySizeInt G + 100) := Real.log_nonneg h100_G
  have harg : (G.natDegree : ℝ) * polySizeInt G + 100 ≤ (F.natDegree : ℝ) * polySizeInt F + 100 := by
    have hdegR : (G.natDegree : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hdeg
    nlinarith [show 0 ≤ (G.natDegree : ℝ) from Nat.cast_nonneg _]
  have hlog : Real.log ((G.natDegree : ℝ) * polySizeInt G + 100) ≤
      Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) := Real.log_le_log (by linarith) harg
  gcongr

private theorem primitive_omega_measure_polySizeInt {ω : ℂ} (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hirr : ∀ Q : Polynomial ℤ, Q.IsPrimitive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      1 ≤ Q.natDegree →
      Real.exp (-C₀ * (Q.natDegree : ℝ) ^ 2 *
        (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 5 * polySizeInt Q) ≤
        ‖Polynomial.aeval ω Q‖) :
    ∀ (n : ℕ) (F : Polynomial ℤ), F.natDegree = n → F.IsPrimitive → 1 ≤ F.natDegree →
      Real.exp (-C₀ * (F.natDegree : ℝ) ^ 2 *
        (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 5 * polySizeInt F) ≤
        ‖Polynomial.aeval ω F‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hFn hF_prim hF_deg
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hFB, _⟩ :=
      exists_primitive_irreducible_primary_split hF_prim hF_deg
    have hQ0 : Q ≠ 0 := hQ_prim.ne_zero
    have hB0 : B ≠ 0 := hB_prim.ne_zero
    have hQe0 : Q ^ e ≠ 0 := pow_ne_zero e hQ0
    have hdeg_split : F.natDegree = e * Q.natDegree + B.natDegree := by
      rw [hFB, Polynomial.natDegree_mul hQe0 hB0, Polynomial.natDegree_pow]
    have hQ_deg_le : Q.natDegree ≤ F.natDegree := by
      have : Q.natDegree ≤ e * Q.natDegree := Nat.le_mul_of_pos_left Q.natDegree he1
      omega
    have hB_deg_lt : B.natDegree < F.natDegree := by
      have : 1 ≤ e * Q.natDegree := Nat.mul_pos he1 hQ_deg
      omega
    have hQ_sz_nn : 0 ≤ polySizeInt Q := polySizeInt_nonneg_of_ne_zero hQ0
    have hB_sz_nn : 0 ≤ polySizeInt B := polySizeInt_nonneg_of_ne_zero hB0
    have hQe_sz : polySizeInt (Q ^ e) = (e : ℝ) * polySizeInt Q := polySizeInt_pow hQ0 e
    have hF_sz : polySizeInt F = (e : ℝ) * polySizeInt Q + polySizeInt B := by
      rw [hFB, polySizeInt_mul hQe0 hB0, hQe_sz]
    have hQ_sz_le : polySizeInt Q ≤ polySizeInt F := by
      have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      have heQ : polySizeInt Q ≤ (e : ℝ) * polySizeInt Q := le_mul_of_one_le_left hQ_sz_nn he1R
      linarith only [hF_sz, heQ, hB_sz_nn]
    have hB_sz_le : polySizeInt B ≤ polySizeInt F := by
      have heQ0 : 0 ≤ (e : ℝ) * polySizeInt Q := mul_nonneg (Nat.cast_nonneg _) hQ_sz_nn
      linarith only [hF_sz, heQ0]
    let M : Polynomial ℤ → ℝ := fun G =>
      C₀ * (G.natDegree : ℝ) ^ 2 * (Real.log ((G.natDegree : ℝ) * polySizeInt G + 100)) ^ 5
    have hMQ_le : M Q ≤ M F := by
      dsimp only [M]; rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (prim_polySize_factor_mono hQ_deg_le hQ_sz_le hQ_sz_nn) hC₀
    have hQ_lb : Real.exp (-M F * polySizeInt Q) ≤ ‖Polynomial.aeval ω Q‖ := by
      have hmul : M Q * polySizeInt Q ≤ M F * polySizeInt Q := mul_le_mul_of_nonneg_right hMQ_le hQ_sz_nn
      have h1 : Real.exp (-M F * polySizeInt Q) ≤ Real.exp (-M Q * polySizeInt Q) :=
        Real.exp_le_exp.mpr (by linarith only [hmul])
      have hQ_base : Real.exp (-M Q * polySizeInt Q) ≤ ‖Polynomial.aeval ω Q‖ := by
        have hQ_eq : -M Q * polySizeInt Q =
            -C₀ * (Q.natDegree : ℝ) ^ 2 *
              (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 5 * polySizeInt Q := by
          dsimp only [M]; ring
        rw [hQ_eq]
        exact hirr Q hQ_prim hQ_irr hQ_deg
      exact h1.trans hQ_base
    have hQe_lb : Real.exp (-M F * ((e : ℝ) * polySizeInt Q)) ≤ ‖Polynomial.aeval ω (Q ^ e)‖ := by
      calc Real.exp (-M F * ((e : ℝ) * polySizeInt Q))
          = Real.exp ((e : ℝ) * (-M F * polySizeInt Q)) := by ring_nf
        _ = (Real.exp (-M F * polySizeInt Q)) ^ e := by rw [Real.exp_nat_mul]
        _ ≤ ‖Polynomial.aeval ω Q‖ ^ e := pow_le_pow_left₀ (Real.exp_pos _).le hQ_lb e
        _ = ‖Polynomial.aeval ω (Q ^ e)‖ := by rw [map_pow, norm_pow]
    have hB_lb : Real.exp (-M F * polySizeInt B) ≤ ‖Polynomial.aeval ω B‖ := by
      by_cases hB0_deg : B.natDegree = 0
      · have hBC : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB0_deg
        have hc0 : B.coeff 0 ≠ 0 := fun h0 => hB0 (by rw [hBC, h0, Polynomial.C_0])
        have hge1 : (1 : ℝ) ≤ ‖Polynomial.aeval ω B‖ := by
          rw [hBC, Polynomial.aeval_C, eq_intCast, Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs hc0
        have hMF_nn : 0 ≤ M F := by
          have h100 : 1 ≤ (F.natDegree : ℝ) * polySizeInt F + 100 := by
            have hfn : 0 ≤ polySizeInt F := polySizeInt_nonneg_of_ne_zero hF_prim.ne_zero
            have hfm : 0 ≤ (F.natDegree : ℝ) * polySizeInt F := mul_nonneg (Nat.cast_nonneg _) hfn
            linarith only [hfm]
          have hlog_F : 0 ≤ Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) := Real.log_nonneg h100
          dsimp only [M]; positivity
        have hexp_le1 : Real.exp (-M F * polySizeInt B) ≤ 1 := by
          have hmul : 0 ≤ M F * polySizeInt B := mul_nonneg hMF_nn hB_sz_nn
          exact Real.exp_le_one_iff.mpr (by linarith only [hmul])
        exact hexp_le1.trans hge1
      · have hB_deg1 : 1 ≤ B.natDegree := Nat.pos_of_ne_zero hB0_deg
        have hMB_le : M B ≤ M F := by
          dsimp only [M]; rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (prim_polySize_factor_mono hB_deg_lt.le hB_sz_le hB_sz_nn) hC₀
        have hmul : M B * polySizeInt B ≤ M F * polySizeInt B := mul_le_mul_of_nonneg_right hMB_le hB_sz_nn
        have h1 : Real.exp (-M F * polySizeInt B) ≤ Real.exp (-M B * polySizeInt B) :=
          Real.exp_le_exp.mpr (by linarith only [hmul])
        have hB_base : Real.exp (-M B * polySizeInt B) ≤ ‖Polynomial.aeval ω B‖ := by
          have hB_eq : -M B * polySizeInt B =
              -C₀ * (B.natDegree : ℝ) ^ 2 *
                (Real.log ((B.natDegree : ℝ) * polySizeInt B + 100)) ^ 5 * polySizeInt B := by
            dsimp only [M]; ring
          rw [hB_eq]
          exact ih B.natDegree (hFn ▸ hB_deg_lt) B rfl hB_prim hB_deg1
        exact h1.trans hB_base
    calc Real.exp (-C₀ * (F.natDegree : ℝ) ^ 2 *
            (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 5 * polySizeInt F)
        = Real.exp (-M F * ((e : ℝ) * polySizeInt Q + polySizeInt B)) := by
          congr 1; dsimp only [M]; rw [hF_sz]; ring
      _ = Real.exp (-M F * ((e : ℝ) * polySizeInt Q) + (-M F * polySizeInt B)) := by
          congr 1; ring
      _ = Real.exp (-M F * ((e : ℝ) * polySizeInt Q)) * Real.exp (-M F * polySizeInt B) :=
          Real.exp_add _ _
      _ ≤ ‖Polynomial.aeval ω (Q ^ e)‖ * ‖Polynomial.aeval ω B‖ :=
          mul_le_mul hQe_lb hB_lb (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖Polynomial.aeval ω F‖ := by rw [hFB, map_mul, norm_mul]

theorem general_omega_measure_polySizeInt {ω : ℂ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 0)
    (hHex : Complex.exp ω = (m : ℂ)) :
    let w : ℕ := Nat.ceil ‖ω‖ + Nat.ceil (‖ω‖⁻¹) + m.natAbs + 4
    let C_irr : ℝ := (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (10 + Real.log (w : ℝ)) ^ 5 * 20
    ∀ R : Polynomial ℤ, R ≠ 0 → 1 ≤ R.natDegree →
      Real.exp (-C_irr * (R.natDegree : ℝ) ^ 2 *
        (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 5 * polySizeInt R) ≤
        ‖Polynomial.aeval ω R‖ := by
  intro w C_irr R hR_ne hR_deg
  have hirr := irreducible_omega_measure_polySizeInt hω hm hHex
  dsimp only at hirr
  have hC_nn : 0 ≤ C_irr := by
    have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by dsimp only [w]; omega : 1 ≤ w)
    have : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw_ge1
    dsimp only [C_irr]; positivity
  have hprim := primitive_omega_measure_polySizeInt C_irr hC_nn hirr R.natDegree R.primPart
    R.natDegree_primPart R.isPrimitive_primPart (by rw [R.natDegree_primPart]; exact hR_deg)
  have hR_eq : Polynomial.C R.content * R.primPart = R := R.eq_C_content_mul_primPart.symm
  have hcont_ne : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR_ne
  have hcont_ge1 : (1 : ℝ) ≤ ‖Polynomial.aeval ω (Polynomial.C R.content)‖ := by
    rw [Polynomial.aeval_C, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hcont_ne
  have hle_R : ‖Polynomial.aeval ω R.primPart‖ ≤ ‖Polynomial.aeval ω R‖ := by
    calc ‖Polynomial.aeval ω R.primPart‖
        = 1 * ‖Polynomial.aeval ω R.primPart‖ := (one_mul _).symm
      _ ≤ ‖Polynomial.aeval ω (Polynomial.C R.content)‖ * ‖Polynomial.aeval ω R.primPart‖ :=
          mul_le_mul_of_nonneg_right hcont_ge1 (norm_nonneg _)
      _ = ‖Polynomial.aeval ω R‖ := by rw [← norm_mul, ← map_mul, hR_eq]
  have hsz_le : polySizeInt R.primPart ≤ polySizeInt R := polySizeInt_primPart_le hR_ne
  have hsz_nn : 0 ≤ polySizeInt R.primPart := polySizeInt_nonneg_of_ne_zero R.isPrimitive_primPart.ne_zero
  have hmono : -C_irr * (R.natDegree : ℝ) ^ 2 *
      (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 5 * polySizeInt R ≤
      -C_irr * (R.primPart.natDegree : ℝ) ^ 2 *
      (Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 5 *
        polySizeInt R.primPart := by
    have hf := prim_polySize_factor_mono R.natDegree_primPart.le hsz_le hsz_nn
    have hsz_R_nn : 0 ≤ polySizeInt R := polySizeInt_nonneg_of_ne_zero hR_ne
    have h100_R : 1 ≤ (R.natDegree : ℝ) * polySizeInt R + 100 := by
      have : 0 ≤ (R.natDegree : ℝ) * polySizeInt R := by positivity
      linarith
    have hlogR_nn : 0 ≤ Real.log ((R.natDegree : ℝ) * polySizeInt R + 100) := Real.log_nonneg h100_R
    have hF_ge : (R.primPart.natDegree : ℝ) ^ 2 *
        (Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 5 ≤
        (R.natDegree : ℝ) ^ 2 * (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 5 := hf
    have h100_prim : 1 ≤ (R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100 := by
      have : 0 ≤ (R.primPart.natDegree : ℝ) * polySizeInt R.primPart := by positivity
      linarith
    have hlog_prim_nn : 0 ≤ Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100) :=
      Real.log_nonneg h100_prim
    have hF_nn : 0 ≤ (R.primPart.natDegree : ℝ) ^ 2 *
        (Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 5 := by positivity
    have hprod_le : C_irr * (R.primPart.natDegree : ℝ) ^ 2 *
        (Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 5 *
          polySizeInt R.primPart ≤
        C_irr * (R.natDegree : ℝ) ^ 2 *
        (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 5 * polySizeInt R := by
      have hmul1 :
          C_irr * ((R.primPart.natDegree : ℝ) ^ 2 *
            (Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 5) *
            polySizeInt R.primPart ≤
          C_irr * ((R.natDegree : ℝ) ^ 2 *
            (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 5) * polySizeInt R :=
        mul_le_mul (mul_le_mul_of_nonneg_left hF_ge hC_nn) hsz_le hsz_nn (by positivity)
      linarith only [hmul1]
    linarith only [hprod_le]
  exact ((Real.exp_le_exp.mpr hmono).trans hprim).trans hle_R

/-- Unconditional zero-threshold polynomial transcendence measure in `HasPolyTranscendenceMeasureExp`
form (`A = 2`, `B = 5`, and any `5 ≤ B`) for ANY nonzero `ω : ℂ` with `Complex.exp ω = (m : ℂ)`
(`m : ℤ`, `m ≠ 0`). -/
theorem effective_exp_int_log_measure_exp {ω : ℂ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 0)
    (hHex : Complex.exp ω = (m : ℂ)) (B : ℕ) (hB : 5 ≤ B) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp ω 2 B := by
  let w : ℕ := Nat.ceil ‖ω‖ + Nat.ceil (‖ω‖⁻¹) + m.natAbs + 4
  let C_irr : ℝ := (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (10 + Real.log (w : ℝ)) ^ 5 * 20
  let C : ℝ := 500 * C_irr
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by dsimp only [w]; omega : 1 ≤ w)
  have hC_pos : 0 < C := by
    have : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw_ge1
    dsimp only [C, C_irr]; positivity
  refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
  have hgen := general_omega_measure_polySizeInt hω hm hHex R hR_ne hR_deg
  let d : ℝ := (R.natDegree : ℝ)
  let H : ℝ := (polyNorm R : ℝ)
  let L_H : ℝ := Real.log (H + 2)
  have hd1 : (1 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hR_deg
  have hH1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hLH1 : 1 ≤ L_H := by
    have he1 : Real.exp 1 ≤ H + 2 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L_H := Real.log_le_log (Real.exp_pos 1) he1
  have hsup_eq : polySupNormInt R = H := polySupNormInt_eq_polyNorm R
  have hsz_le_naive : polySizeInt R ≤ (3 / 2 : ℝ) * (L_H + d) := by
    have h32 := polySizeInt_le_three_halves_polyNaiveSizeInt hR_ne
    have hlog_sup : Real.log (polySupNormInt R) ≤ L_H := by
      rw [hsup_eq]
      exact Real.log_le_log (by linarith) (by linarith)
    have hnaive : polyNaiveSizeInt R ≤ L_H + d := by
      unfold polyNaiveSizeInt
      dsimp only [d]
      linarith
    linarith
  have hsz_nn : 0 ≤ polySizeInt R := polySizeInt_nonneg_of_ne_zero hR_ne
  have harg_cube : d * polySizeInt R + 100 ≤ (d * L_H + 100) ^ 3 := by
    have hsum_prod : L_H + d ≤ 2 * (d * L_H) := by nlinarith
    have hmul_prod : d * polySizeInt R ≤ 3 * (d * L_H) ^ 2 := by
      calc d * polySizeInt R ≤ d * ((3 / 2 : ℝ) * (L_H + d)) := by gcongr
        _ ≤ d * ((3 / 2 : ℝ) * (2 * (d * L_H))) := by gcongr
        _ = 3 * (d ^ 2 * L_H) := by ring
        _ ≤ 3 * (d * L_H) ^ 2 := by nlinarith [show 0 ≤ d ^ 2 * L_H by positivity]
    have h3_le : (3 : ℝ) ≤ d * L_H + 100 := by
      have : 0 ≤ d * L_H := by positivity
      linarith
    calc d * polySizeInt R + 100 ≤ 3 * (d * L_H) ^ 2 + 100 := by linarith
      _ ≤ 3 * (d * L_H + 100) ^ 2 := by nlinarith [show 0 ≤ d * L_H by positivity]
      _ ≤ (d * L_H + 100) * (d * L_H + 100) ^ 2 := mul_le_mul_of_nonneg_right h3_le (by positivity)
      _ = (d * L_H + 100) ^ 3 := by ring
  have hlog_cube : Real.log (d * polySizeInt R + 100) ≤ 3 * Real.log (d * L_H + 100) := by
    have hpos : 0 < d * polySizeInt R + 100 := by positivity
    calc Real.log (d * polySizeInt R + 100)
        ≤ Real.log ((d * L_H + 100) ^ 3) := Real.log_le_log hpos harg_cube
      _ = 3 * Real.log (d * L_H + 100) := by rw [Real.log_pow]; norm_num
  have hlog_ge1 : 1 ≤ Real.log (d * L_H + 100) := by
    have he1 : Real.exp 1 ≤ d * L_H + 100 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : 0 ≤ d * L_H := by positivity
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (d * L_H + 100) := Real.log_le_log (Real.exp_pos 1) he1
  have hlog5_B : (Real.log (d * polySizeInt R + 100)) ^ 5 ≤
      243 * (Real.log (d * L_H + 100)) ^ B := by
    have harg_ge1 : 1 ≤ d * polySizeInt R + 100 := by
      have hdm : 0 ≤ d * polySizeInt R := mul_nonneg (le_trans zero_le_one hd1) hsz_nn
      linarith only [hdm]
    have h1 : (Real.log (d * polySizeInt R + 100)) ^ 5 ≤
        (3 * Real.log (d * L_H + 100)) ^ 5 :=
      pow_le_pow_left₀ (Real.log_nonneg harg_ge1) hlog_cube 5
    have h2 : (3 * Real.log (d * L_H + 100)) ^ 5 = 243 * (Real.log (d * L_H + 100)) ^ 5 := by ring
    have h3 : (Real.log (d * L_H + 100)) ^ 5 ≤ (Real.log (d * L_H + 100)) ^ B :=
      pow_le_pow_right₀ hlog_ge1 hB
    linarith
  have hC_nn : 0 ≤ C_irr := by positivity
  have hexp_cmp : -C * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) ≤
      -C_irr * d ^ 2 * (Real.log (d * polySizeInt R + 100)) ^ 5 * polySizeInt R := by
    have hmul1 : C_irr * d ^ 2 * (Real.log (d * polySizeInt R + 100)) ^ 5 * polySizeInt R ≤
        C_irr * d ^ 2 * (243 * (Real.log (d * L_H + 100)) ^ B) * ((3 / 2 : ℝ) * (L_H + d)) := by
      gcongr
    have hmul2 : C_irr * d ^ 2 * (243 * (Real.log (d * L_H + 100)) ^ B) * ((3 / 2 : ℝ) * (L_H + d)) =
        (364.5 : ℝ) * C_irr * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by ring
    have hmul3 : (364.5 : ℝ) * C_irr * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) ≤
        C * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by
      have : (364.5 : ℝ) * C_irr ≤ C := by dsimp only [C]; linarith
      have hrest : 0 ≤ d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by positivity
      calc (364.5 : ℝ) * C_irr * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d)
          = (364.5 * C_irr) * (d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d)) := by ring
        _ ≤ C * (d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d)) := mul_le_mul_of_nonneg_right this hrest
        _ = C * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by ring
    linarith
  exact (Real.exp_le_exp.mpr hexp_cmp).trans hgen

theorem effective_exp_int_log_measure {ω : ℂ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 0)
    (hHex : Complex.exp ω = (m : ℂ)) (B : ℕ) (hB : 5 ≤ B) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasure ω 2 B :=
  (PiTower.Round8ScaleSteppingTrdegThree.hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure.mp
    (effective_exp_int_log_measure_exp hω hm hHex B hB)).2

end IrreducibleOmegaMeasure

/-! ## Part 2: Unconditional Effective Measures for `i * π`, `π`, and `log 2` -/

section PiAndLogTwoMeasures

/-- Unconditional zero-threshold effective transcendence measure for `i * π` (`A = 2`, `B ≥ 5`),
applying Part 1 with `ω = Complex.I * Real.pi` and `m = -1`. -/
theorem effective_I_pi_transcendence_measure_exp (B : ℕ) (hB : 5 ≤ B) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp
      (Complex.I * (Real.pi : ℂ)) 2 B := by
  have hω : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = ((-1 : ℤ) : ℂ) := by
    rw [mul_comm, Complex.exp_pi_mul_I]
    norm_num
  exact effective_exp_int_log_measure_exp hω (by norm_num) hexp B hB

/-- Even-indexed part of `R : ℤ[X]` evaluated at `-X^2`:
`evenNegSq R = ∑ k ≤ ⌊deg R / 2⌋, C (R.coeff (2 * k) * (-1)^k) * X^(2 * k)`. -/
noncomputable def evenNegSq (R : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (R.natDegree / 2 + 1),
    Polynomial.C (R.coeff (2 * k) * (-1 : ℤ) ^ k) * Polynomial.X ^ (2 * k)

/-- Odd-indexed part of `R : ℤ[X]` evaluated at `-X^2` (without the outer `X` factor):
`oddNegSq R = ∑ k < ⌊(deg R + 1) / 2⌋, C (R.coeff (2 * k + 1) * (-1)^k) * X^(2 * k)`. -/
noncomputable def oddNegSq (R : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range ((R.natDegree + 1) / 2),
    Polynomial.C (R.coeff (2 * k + 1) * (-1 : ℤ) ^ k) * Polynomial.X ^ (2 * k)

/-- Pure-algebraic elimination polynomial `(evenNegSq R)^2 + X^2 * (oddNegSq R)^2 ∈ ℤ[X]`
satisfying `aeval (i * x) (piTransferPoly R) = aeval x R * aeval (-x) R`. -/
noncomputable def piTransferPoly (R : Polynomial ℤ) : Polynomial ℤ :=
  evenNegSq R ^ 2 + Polynomial.X ^ 2 * oddNegSq R ^ 2

private lemma coeff_evenNegSq (R : Polynomial ℤ) (m : ℕ) :
    (evenNegSq R).coeff m =
      if Even m ∧ m ≤ R.natDegree then R.coeff m * (-1 : ℤ) ^ (m / 2) else 0 := by
  unfold evenNegSq
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hm
  · rcases hm with ⟨⟨r, hr⟩, hle⟩
    have hm_eq : m = 2 * r := by omega
    have hr_lt : r < R.natDegree / 2 + 1 := by omega
    rw [Finset.sum_eq_single r]
    · simp [hm_eq]
    · intro k _ hk
      have hne : m ≠ 2 * k := by omega
      simp [hne]
    · intro hr_not
      exact absurd (Finset.mem_range.mpr hr_lt) hr_not
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < R.natDegree / 2 + 1 := Finset.mem_range.mp hk
    have hne : m ≠ 2 * k := by
      intro heq
      apply hm
      refine ⟨⟨k, by omega⟩, by omega⟩
    simp [hne]

private lemma coeff_oddNegSq (R : Polynomial ℤ) (m : ℕ) :
    (oddNegSq R).coeff m =
      if Even m ∧ m + 1 ≤ R.natDegree then R.coeff (m + 1) * (-1 : ℤ) ^ (m / 2) else 0 := by
  unfold oddNegSq
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hm
  · rcases hm with ⟨⟨r, hr⟩, hle⟩
    have hm_eq : m = 2 * r := by omega
    have hr_lt : r < (R.natDegree + 1) / 2 := by omega
    rw [Finset.sum_eq_single r]
    · simp [hm_eq]
    · intro k _ hk
      have hne : m ≠ 2 * k := by omega
      simp [hne]
    · intro hr_not
      exact absurd (Finset.mem_range.mpr hr_lt) hr_not
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < (R.natDegree + 1) / 2 := Finset.mem_range.mp hk
    have hne : m ≠ 2 * k := by
      intro heq
      apply hm
      refine ⟨⟨k, by omega⟩, by omega⟩
    simp [hne]

private lemma natDegree_evenNegSq_le (R : Polynomial ℤ) :
    (evenNegSq R).natDegree ≤ R.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [coeff_evenNegSq]
  have hnot : ¬(m ≤ R.natDegree) := by omega
  simp [hnot]

private lemma natDegree_oddNegSq_le (R : Polynomial ℤ) (hR : 1 ≤ R.natDegree) :
    (oddNegSq R).natDegree ≤ R.natDegree - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [coeff_oddNegSq]
  have hnot : ¬(m + 1 ≤ R.natDegree) := by omega
  simp [hnot]

private lemma coeff_sq_at_two_mul {A : Polynomial ℤ} {d : ℕ} (hdeg : A.natDegree ≤ d) :
    (A ^ 2).coeff (2 * d) = (A.coeff d) ^ 2 := by
  rw [sq, Polynomial.coeff_mul]
  have hsub : (d, d) ∈ Finset.antidiagonal (2 * d) := Finset.mem_antidiagonal.mpr (by ring)
  rw [Finset.sum_eq_single (d, d)]
  · rw [sq]
  · intro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hlt : d < a ∨ d < b := by
      by_contra hle
      push Not at hle
      apply hne
      ext <;> omega
    rcases hlt with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt ha)]; ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hb)]; ring
  · intro h
    exact absurd hsub h

private lemma natDegree_piTransferPoly_eq {R : Polynomial ℤ} (hR_ne : R ≠ 0)
    (hR_deg : 1 ≤ R.natDegree) :
    (piTransferPoly R).natDegree = 2 * R.natDegree ∧ piTransferPoly R ≠ 0 := by
  let d := R.natDegree
  have hd_even_deg : (evenNegSq R ^ 2).natDegree ≤ 2 * d := by
    calc (evenNegSq R ^ 2).natDegree ≤ 2 * (evenNegSq R).natDegree := by
          rw [sq]; exact (Polynomial.natDegree_mul_le).trans (by ring_nf; exact le_rfl)
      _ ≤ 2 * d := Nat.mul_le_mul_left 2 (natDegree_evenNegSq_le R)
  have hd_odd_deg : (Polynomial.X ^ 2 * oddNegSq R ^ 2).natDegree ≤ 2 * d := by
    calc (Polynomial.X ^ 2 * oddNegSq R ^ 2).natDegree
          ≤ (Polynomial.X ^ 2).natDegree + (oddNegSq R ^ 2).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 2 + 2 * (oddNegSq R).natDegree := by
          gcongr
          · simp
          · rw [sq]; exact (Polynomial.natDegree_mul_le).trans (by ring_nf; exact le_rfl)
      _ ≤ 2 + 2 * (d - 1) := by gcongr; exact natDegree_oddNegSq_le R hR_deg
      _ = 2 * d := by omega
  have hdeg_le : (piTransferPoly R).natDegree ≤ 2 * d :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hd_even_deg hd_odd_deg)
  have hlead_sq : 0 < R.leadingCoeff ^ 2 := sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
  have hcoeff_2d : (piTransferPoly R).coeff (2 * d) = R.leadingCoeff ^ 2 := by
    rw [piTransferPoly, Polynomial.coeff_add]
    by_cases heven : Even d
    · have hE : (evenNegSq R ^ 2).coeff (2 * d) = R.leadingCoeff ^ 2 := by
        rw [coeff_sq_at_two_mul (natDegree_evenNegSq_le R), coeff_evenNegSq]
        split_ifs with hc
        · rw [Polynomial.leadingCoeff, mul_pow, ← pow_mul,
            show (R.natDegree / 2) * 2 = 2 * (R.natDegree / 2) by ring,
            pow_mul, neg_one_sq, one_pow, mul_one]
        · exact absurd ⟨heven, le_rfl⟩ hc
      have hO_deg : (oddNegSq R).natDegree ≤ d - 2 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        rw [coeff_oddNegSq]
        split_ifs with h
        · exfalso
          rcases heven with ⟨r, hr⟩
          rcases h.1 with ⟨k, hk⟩
          omega
        · rfl
      have hO_lt : (Polynomial.X ^ 2 * oddNegSq R ^ 2).natDegree < 2 * d := by
        rcases heven with ⟨r, hr⟩
        have hr1 : 1 ≤ r := by omega
        have h1 : (oddNegSq R ^ 2).natDegree ≤ 2 * (d - 2) := by
          calc (oddNegSq R ^ 2).natDegree ≤ 2 * (oddNegSq R).natDegree := by
                rw [sq]; exact (Polynomial.natDegree_mul_le).trans (by ring_nf; exact le_rfl)
            _ ≤ 2 * (d - 2) := Nat.mul_le_mul_left 2 hO_deg
        calc (Polynomial.X ^ 2 * oddNegSq R ^ 2).natDegree
              ≤ 2 + (oddNegSq R ^ 2).natDegree :=
                (Polynomial.natDegree_mul_le).trans (by simp)
          _ ≤ 2 + 2 * (d - 2) := Nat.add_le_add_left h1 2
          _ < 2 * d := by omega
      rw [hE, Polynomial.coeff_eq_zero_of_natDegree_lt hO_lt, add_zero]
    · have hE_deg : (evenNegSq R).natDegree ≤ d - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        rw [coeff_evenNegSq]
        split_ifs with h
        · exfalso
          have : m = d := by omega
          subst this
          exact heven h.1
        · rfl
      have hE_lt : (evenNegSq R ^ 2).natDegree < 2 * d := by
        calc (evenNegSq R ^ 2).natDegree ≤ 2 * (evenNegSq R).natDegree := by
              rw [sq]; exact (Polynomial.natDegree_mul_le).trans (by ring_nf; exact le_rfl)
          _ ≤ 2 * (d - 1) := Nat.mul_le_mul_left 2 hE_deg
          _ < 2 * d := by omega
      have hO : (Polynomial.X ^ 2 * oddNegSq R ^ 2).coeff (2 * d) = R.leadingCoeff ^ 2 := by
        have h2d : 2 * d = (2 * d - 2) + 2 := by omega
        rw [h2d, mul_comm (Polynomial.X ^ 2), Polynomial.coeff_mul_X_pow]
        have heq : 2 * d - 2 = 2 * (d - 1) := by omega
        rw [heq, coeff_sq_at_two_mul (natDegree_oddNegSq_le R hR_deg), coeff_oddNegSq]
        have heven1 : Even (R.natDegree - 1) := by
          rw [Nat.even_sub (by omega)]
          exact iff_of_false heven (by decide)
        have hleR : R.natDegree - 1 + 1 ≤ R.natDegree := by omega
        split_ifs with hc
        · rw [show R.natDegree - 1 + 1 = R.natDegree by omega, Polynomial.leadingCoeff,
            mul_pow, ← pow_mul, show ((R.natDegree - 1) / 2) * 2 = 2 * ((R.natDegree - 1) / 2) by ring,
            pow_mul, neg_one_sq, one_pow, mul_one]
        · exact absurd ⟨heven1, hleR⟩ hc
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hE_lt, zero_add, hO]
  have hP_ne : piTransferPoly R ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_2d
    exact hlead_sq.ne' hcoeff_2d.symm
  have hdeg_ge : 2 * d ≤ (piTransferPoly R).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_2d]; exact hlead_sq.ne')
  exact ⟨le_antisymm hdeg_le hdeg_ge, hP_ne⟩

theorem natDegree_piTransferPoly {R : Polynomial ℤ} (hR_ne : R ≠ 0) (hR_deg : 1 ≤ R.natDegree) :
    (piTransferPoly R).natDegree = 2 * R.natDegree :=
  (natDegree_piTransferPoly_eq hR_ne hR_deg).1

private lemma polyNorm_sq_le_of_natDegree_le {A : Polynomial ℤ} {d H : ℕ}
    (hdeg : A.natDegree ≤ d) (hH : ∀ m, (A.coeff m).natAbs ≤ H) :
    ∀ i, ((A ^ 2).coeff i).natAbs ≤ (d + 1) * H ^ 2 := by
  intro i
  rw [sq, Polynomial.coeff_mul]
  have hsub : (Finset.antidiagonal i).filter (fun x => x.1 ≤ d ∧ x.2 ≤ d) ⊆
      Finset.image (fun a => (a, i - a)) (Finset.range (d + 1)) := by
    intro ⟨a, b⟩ hab
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le hab.2.1), by ext <;> omega⟩
  have hsum_filter :
      ∑ x ∈ Finset.antidiagonal i, A.coeff x.1 * A.coeff x.2 =
      ∑ x ∈ (Finset.antidiagonal i).filter (fun x => x.1 ≤ d ∧ x.2 ≤ d),
        A.coeff x.1 * A.coeff x.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal i) (fun x => x.1 ≤ d ∧ x.2 ≤ d)]
    have h0 : ∑ x ∈ (Finset.antidiagonal i).filter (fun x => ¬(x.1 ≤ d ∧ x.2 ≤ d)),
        A.coeff x.1 * A.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hx => ?_
      rw [Finset.mem_filter] at hx
      have hgt : d < a ∨ d < b := by omega
      rcases hgt with ha | hb
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt ha)]; ring
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hb)]; ring
    rw [h0, add_zero]
  rw [hsum_filter]
  have hnatAbs_sum : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℤ),
      (∑ x ∈ s, g x).natAbs ≤ ∑ x ∈ s, (g x).natAbs := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  calc (∑ x ∈ (Finset.antidiagonal i).filter (fun x => x.1 ≤ d ∧ x.2 ≤ d),
          A.coeff x.1 * A.coeff x.2).natAbs
      ≤ ∑ x ∈ (Finset.antidiagonal i).filter (fun x => x.1 ≤ d ∧ x.2 ≤ d),
          (A.coeff x.1 * A.coeff x.2).natAbs := hnatAbs_sum _ _
    _ ≤ ∑ _x ∈ (Finset.antidiagonal i).filter (fun x => x.1 ≤ d ∧ x.2 ≤ d), H ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Int.natAbs_mul, sq]
        exact Nat.mul_le_mul (hH x.1) (hH x.2)
    _ = ((Finset.antidiagonal i).filter (fun x => x.1 ≤ d ∧ x.2 ≤ d)).card * H ^ 2 := by simp
    _ ≤ (d + 1) * H ^ 2 := by
        refine Nat.mul_le_mul_right _ ?_
        calc ((Finset.antidiagonal i).filter (fun x => x.1 ≤ d ∧ x.2 ≤ d)).card
            ≤ (Finset.image (fun a => (a, i - a)) (Finset.range (d + 1))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.range (d + 1)).card := Finset.card_image_le
          _ = d + 1 := Finset.card_range (d + 1)

theorem polyNorm_piTransferPoly_le (R : Polynomial ℤ) :
    polyNorm (piTransferPoly R) ≤ 2 * (R.natDegree + 1) * polyNorm R ^ 2 := by
  have hcoeff_le : ∀ A : Polynomial ℤ, ∀ m, (A.coeff m).natAbs ≤ polyNorm A := by
    intro A m
    by_cases hm : m ∈ A.support
    · exact Finset.le_sup (f := fun i => (A.coeff i).natAbs) hm
    · rw [Polynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
      exact Nat.zero_le _
  have hE_H : ∀ m, ((evenNegSq R).coeff m).natAbs ≤ polyNorm R := by
    intro m
    rw [coeff_evenNegSq]
    split_ifs
    · rw [Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by decide, one_pow, mul_one]
      exact hcoeff_le R m
    · exact Nat.zero_le _
  have hO_H : ∀ m, ((oddNegSq R).coeff m).natAbs ≤ polyNorm R := by
    intro m
    rw [coeff_oddNegSq]
    split_ifs
    · rw [Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by decide, one_pow, mul_one]
      exact hcoeff_le R (m + 1)
    · exact Nat.zero_le _
  have hE_sq := polyNorm_sq_le_of_natDegree_le (natDegree_evenNegSq_le R) hE_H
  have hO_deg : (oddNegSq R).natDegree ≤ R.natDegree := by
    by_cases h1 : 1 ≤ R.natDegree
    · exact (natDegree_oddNegSq_le R h1).trans (Nat.sub_le _ _)
    · have h0 : R.natDegree = 0 := by omega
      have hodd0 : oddNegSq R = 0 := by
        unfold oddNegSq
        rw [h0]
        norm_num
      rw [hodd0, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hO_sq := polyNorm_sq_le_of_natDegree_le hO_deg hO_H
  refine Finset.sup_le fun i _ => ?_
  rw [piTransferPoly, Polynomial.coeff_add]
  have hX2O : ((Polynomial.X ^ 2 * oddNegSq R ^ 2).coeff i).natAbs ≤
      (R.natDegree + 1) * polyNorm R ^ 2 := by
    by_cases hi2 : i < 2
    · rw [mul_comm (Polynomial.X ^ 2), Polynomial.coeff_mul_X_pow']
      have hnot2 : ¬(2 ≤ i) := by omega
      simp [hnot2]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      rw [mul_comm (Polynomial.X ^ 2), Polynomial.coeff_mul_X_pow]
      exact hO_sq j
  calc (((evenNegSq R ^ 2).coeff i + (Polynomial.X ^ 2 * oddNegSq R ^ 2).coeff i).natAbs)
      ≤ ((evenNegSq R ^ 2).coeff i).natAbs + ((Polynomial.X ^ 2 * oddNegSq R ^ 2).coeff i).natAbs :=
        Int.natAbs_add_le _ _
    _ ≤ (R.natDegree + 1) * polyNorm R ^ 2 + (R.natDegree + 1) * polyNorm R ^ 2 :=
        Nat.add_le_add (hE_sq i) hX2O
    _ = 2 * (R.natDegree + 1) * polyNorm R ^ 2 := by ring

private lemma sum_range_split_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), f i =
      ∑ k ∈ Finset.range (d / 2 + 1), f (2 * k) + ∑ k ∈ Finset.range ((d + 1) / 2), f (2 * k + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h1 : d / 2 = r := by omega
      have h2 : (d + 1) / 2 = r := by omega
      have h3 : (d + 1 + 1) / 2 = r + 1 := by omega
      rw [h1, h2, h3]
      conv_rhs => rhs; rw [Finset.sum_range_succ, show 2 * r + 1 = d + 1 by omega]
      abel
    · have h1 : d / 2 = r := by omega
      have h2 : (d + 1) / 2 = r + 1 := by omega
      have h3 : (d + 1 + 1) / 2 = r + 1 := by omega
      rw [h1, h2, h3]
      conv_rhs => lhs; rw [Finset.sum_range_succ, show 2 * (r + 1) = d + 1 by omega]
      abel

theorem aeval_I_mul_piTransferPoly (R : Polynomial ℤ) (x : ℂ) :
    Polynomial.aeval (Complex.I * x) (piTransferPoly R) =
      Polynomial.aeval x R * Polynomial.aeval (-x) R := by
  let E : ℂ := ∑ k ∈ Finset.range (R.natDegree / 2 + 1), (R.coeff (2 * k) : ℂ) * x ^ (2 * k)
  let O : ℂ := ∑ k ∈ Finset.range ((R.natDegree + 1) / 2),
    (R.coeff (2 * k + 1) : ℂ) * x ^ (2 * k + 1)
  have hE : Polynomial.aeval (Complex.I * x) (evenNegSq R) = E := by
    unfold evenNegSq E
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, eq_intCast, map_pow, Polynomial.aeval_X]
    push_cast
    calc ((R.coeff (2 * k) : ℂ) * (-1 : ℂ) ^ k) * (Complex.I * x) ^ (2 * k)
        = (R.coeff (2 * k) : ℂ) * (((-1 : ℂ) ^ k * ((Complex.I ^ 2) ^ k)) * x ^ (2 * k)) := by
          rw [mul_pow, pow_mul]; ring
      _ = (R.coeff (2 * k) : ℂ) * x ^ (2 * k) := by
          rw [Complex.I_sq, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]
  have hO : Complex.I * x * Polynomial.aeval (Complex.I * x) (oddNegSq R) = Complex.I * O := by
    unfold oddNegSq O
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, eq_intCast, map_pow, Polynomial.aeval_X]
    push_cast
    calc Complex.I * x * ((R.coeff (2 * k + 1) : ℂ) * (-1 : ℂ) ^ k * (Complex.I * x) ^ (2 * k))
        = Complex.I * ((R.coeff (2 * k + 1) : ℂ) *
            (((-1 : ℂ) ^ k * (Complex.I ^ 2) ^ k) * (x ^ (2 * k) * x))) := by
          rw [mul_pow, pow_mul]; ring
      _ = Complex.I * ((R.coeff (2 * k + 1) : ℂ) * x ^ (2 * k + 1)) := by
          rw [Complex.I_sq, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul, pow_succ]
  have hRx : Polynomial.aeval x R = E + O := by
    have hsum : R = ∑ i ∈ Finset.range (R.natDegree + 1), Polynomial.C (R.coeff i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow R
    conv_lhs => rw [hsum, map_sum]
    simp_rw [map_mul, Polynomial.aeval_C, eq_intCast, map_pow, Polynomial.aeval_X]
    exact sum_range_split_even_odd (fun i => (R.coeff i : ℂ) * x ^ i) R.natDegree
  have hRnx : Polynomial.aeval (-x) R = E - O := by
    have hsum : R = ∑ i ∈ Finset.range (R.natDegree + 1), Polynomial.C (R.coeff i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow R
    conv_lhs => rw [hsum, map_sum]
    simp_rw [map_mul, Polynomial.aeval_C, eq_intCast, map_pow, Polynomial.aeval_X]
    rw [sum_range_split_even_odd (fun i => (R.coeff i : ℂ) * (-x) ^ i) R.natDegree]
    have h1 : ∑ k ∈ Finset.range (R.natDegree / 2 + 1), (R.coeff (2 * k) : ℂ) * (-x) ^ (2 * k) = E := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_mul, neg_sq, ← pow_mul]
    have h2 : ∑ k ∈ Finset.range ((R.natDegree + 1) / 2),
        (R.coeff (2 * k + 1) : ℂ) * (-x) ^ (2 * k + 1) = -O := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
    rw [h1, h2]; ring
  rw [piTransferPoly, map_add, map_pow, map_mul, map_pow, map_pow, Polynomial.aeval_X, hE]
  calc E ^ 2 + (Complex.I * x) ^ 2 * (Polynomial.aeval (Complex.I * x) (oddNegSq R)) ^ 2
      = E ^ 2 + (Complex.I * x * Polynomial.aeval (Complex.I * x) (oddNegSq R)) ^ 2 := by ring
    _ = E ^ 2 + (Complex.I * O) ^ 2 := by rw [hO]
    _ = E ^ 2 + Complex.I ^ 2 * O ^ 2 := by ring
    _ = E ^ 2 - O ^ 2 := by rw [Complex.I_sq]; ring
    _ = (E + O) * (E - O) := by ring
    _ = Polynomial.aeval x R * Polynomial.aeval (-x) R := by rw [hRx, hRnx]

/-- **Unconditional Zero-Threshold Effective Transcendence Measure for `π` (`A = 2`, `5 ≤ B`)**:
derived in 15 lines of pure algebra from `effective_I_pi_transcendence_measure_exp` via `piTransferPoly`. -/
theorem effective_pi_transcendence_measure_exp (B : ℕ) (hB : 5 ≤ B) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp (Real.pi : ℂ) 2 B := by
  obtain ⟨C₀, hC₀_pos, hI⟩ := effective_I_pi_transcendence_measure_exp B hB
  let C : ℝ := 40 * (3 : ℝ) ^ B * C₀ + 10
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
  let P : Polynomial ℤ := piTransferPoly R
  obtain ⟨hP_deg_eq, hP_ne⟩ := natDegree_piTransferPoly_eq hR_ne hR_deg
  have hP_deg1 : 1 ≤ P.natDegree := by rw [hP_deg_eq]; omega
  have hI_P := hI P hP_ne hP_deg1
  dsimp only at hI_P
  let d : ℝ := (R.natDegree : ℝ)
  let H : ℝ := (polyNorm R : ℝ)
  let L_H : ℝ := Real.log (H + 2)
  let dP : ℝ := (P.natDegree : ℝ)
  let HP : ℝ := (polyNorm P : ℝ)
  let L_HP : ℝ := Real.log (HP + 2)
  have hd1 : (1 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hR_deg
  have hH1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hLH1 : 1 ≤ L_H := by
    have he1 : Real.exp 1 ≤ H + 2 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L_H := Real.log_le_log (Real.exp_pos 1) he1
  have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hdP_eq : dP = 2 * d := by dsimp only [dP, d]; rw [hP_deg_eq]; push_cast; ring
  have hHP_le : HP + 2 ≤ 4 * d * (H + 2) ^ 2 := by
    have hnat : polyNorm P + 2 ≤ 4 * R.natDegree * (polyNorm R + 2) ^ 2 := by
      have h1 := polyNorm_piTransferPoly_le R
      have hd_plus : R.natDegree + 1 ≤ 2 * R.natDegree := by omega
      have h2 : 2 * (R.natDegree + 1) * polyNorm R ^ 2 ≤ 4 * R.natDegree * polyNorm R ^ 2 := by
        calc 2 * (R.natDegree + 1) * polyNorm R ^ 2
            ≤ 2 * (2 * R.natDegree) * polyNorm R ^ 2 := by gcongr
          _ = 4 * R.natDegree * polyNorm R ^ 2 := by ring
      have hH_sq : polyNorm R ^ 2 ≤ (polyNorm R + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2_le : 2 ≤ 2 * (polyNorm R + 2) := by omega
      have hd1_mul : 1 ≤ R.natDegree := hR_deg
      nlinarith
    dsimp only [HP, d, H]; exact_mod_cast hnat
  have hLHP_le : L_HP ≤ d + 2 + 2 * L_H := by
    have hexp_bound : 4 * d * (H + 2) ^ 2 ≤ Real.exp (d + 2 + 2 * L_H) := by
      have hd_exp : d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
      have hH_exp : (H + 2) ^ 2 = Real.exp (2 * L_H) := by
        calc (H + 2) ^ 2 = (Real.exp L_H) ^ 2 := by rw [Real.exp_log (by linarith)]
          _ = Real.exp ((2 : ℕ) * L_H) := (Real.exp_nat_mul L_H 2).symm
          _ = Real.exp (2 * L_H) := by norm_num
      rw [hH_exp]
      calc 4 * d * Real.exp (2 * L_H)
          ≤ Real.exp 2 * Real.exp d * Real.exp (2 * L_H) := by gcongr
        _ = Real.exp (d + 2 + 2 * L_H) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hHP_pos : (0 : ℝ) < HP + 2 := by positivity
    calc L_HP ≤ Real.log (4 * d * (H + 2) ^ 2) := Real.log_le_log hHP_pos hHP_le
      _ ≤ Real.log (Real.exp (d + 2 + 2 * L_H)) := Real.log_le_log (by positivity) hexp_bound
      _ = d + 2 + 2 * L_H := Real.log_exp _
  have hLHP_dP : L_HP + dP ≤ 5 * (L_H + d) := by
    rw [hdP_eq]
    linarith
  have hlogP_cube : Real.log (dP * L_HP + 100) ≤ 3 * Real.log (d * L_H + 100) := by
    have hLHP_dP' : L_HP ≤ 3 * (L_H + d) := by linarith
    have hmul : dP * L_HP ≤ 6 * (d * L_H + d ^ 2) := by
      have h1 : dP * L_HP ≤ (2 * d) * (3 * (L_H + d)) := by
        refine mul_le_mul (by rw [hdP_eq]) hLHP_dP' ?_ (by positivity)
        have : (1 : ℝ) ≤ HP + 2 := by linarith [show 0 ≤ HP from Nat.cast_nonneg _]
        exact Real.log_nonneg this
      linarith
    have harg_le : dP * L_HP + 100 ≤ (d * L_H + 100) ^ 3 := by
      have hd_le_u : d ≤ d * L_H := le_mul_of_one_le_right (by positivity) hLH1
      have hd2_le_u2 : d ^ 2 ≤ (d * L_H) ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_u 2
      have hu0 : 0 ≤ d * L_H := by positivity
      have hpoly : 6 * (d * L_H) + 6 * (d * L_H) ^ 2 + 100 ≤ (d * L_H + 100) ^ 3 := by
        nlinarith [sq_nonneg (d * L_H)]
      linarith
    have hpos : 0 < dP * L_HP + 100 := by
      have : 0 ≤ L_HP := Real.log_nonneg (by linarith [show 0 ≤ HP from Nat.cast_nonneg _])
      positivity
    calc Real.log (dP * L_HP + 100)
        ≤ Real.log ((d * L_H + 100) ^ 3) := Real.log_le_log hpos harg_le
      _ = 3 * Real.log (d * L_H + 100) := by rw [Real.log_pow]; norm_num
  have hlog_ge1 : 1 ≤ Real.log (d * L_H + 100) := by
    have he1 : Real.exp 1 ≤ d * L_H + 100 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : 0 ≤ d * L_H := by positivity
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (d * L_H + 100) := Real.log_le_log (Real.exp_pos 1) he1
  have hlogB_le : (Real.log (dP * L_HP + 100)) ^ B ≤
      (3 : ℝ) ^ B * (Real.log (d * L_H + 100)) ^ B := by
    have hnn : 0 ≤ Real.log (dP * L_HP + 100) :=
      Real.log_nonneg (by
        have : 0 ≤ L_HP := Real.log_nonneg (by linarith [show 0 ≤ HP from Nat.cast_nonneg _])
        have : 0 ≤ dP * L_HP := by positivity
        linarith)
    calc (Real.log (dP * L_HP + 100)) ^ B
        ≤ (3 * Real.log (d * L_H + 100)) ^ B := pow_le_pow_left₀ hnn hlogP_cube B
      _ = (3 : ℝ) ^ B * (Real.log (d * L_H + 100)) ^ B := mul_pow _ _ _
  have hI_exp_cmp : -20 * (3 : ℝ) ^ B * C₀ * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) ≤
      -C₀ * dP ^ 2 * (Real.log (dP * L_HP + 100)) ^ B * (L_HP + dP) := by
    have hmul : C₀ * dP ^ 2 * (Real.log (dP * L_HP + 100)) ^ B * (L_HP + dP) ≤
        20 * (3 : ℝ) ^ B * C₀ * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by
      have hdP2 : dP ^ 2 = 4 * d ^ 2 := by rw [hdP_eq]; ring
      have h1 : C₀ * dP ^ 2 * (Real.log (dP * L_HP + 100)) ^ B * (L_HP + dP) ≤
          C₀ * (4 * d ^ 2) * ((3 : ℝ) ^ B * (Real.log (d * L_H + 100)) ^ B) * (5 * (L_H + d)) := by
        have hnn1 : 0 ≤ Real.log (dP * L_HP + 100) :=
          Real.log_nonneg (by
            have : 0 ≤ L_HP := Real.log_nonneg (by linarith [show 0 ≤ HP from Nat.cast_nonneg _])
            have : 0 ≤ dP * L_HP := by positivity
            linarith)
        have hnn2 : 0 ≤ L_HP + dP := by
          have : 0 ≤ L_HP := Real.log_nonneg (by linarith [show 0 ≤ HP from Nat.cast_nonneg _])
          positivity
        rw [hdP2]
        gcongr
      linarith
    linarith
  have hneg_pi_ub : ‖Polynomial.aeval (-(Real.pi : ℂ)) R‖ ≤ (d + 1) * H * (4 : ℝ) ^ R.natDegree := by
    have hsum : R = ∑ i ∈ Finset.range (R.natDegree + 1), Polynomial.C (R.coeff i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow R
    conv_lhs => rw [hsum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (R.natDegree + 1),
        ‖Polynomial.aeval (-(Real.pi : ℂ)) (Polynomial.C (R.coeff i) * Polynomial.X ^ i)‖ ≤
          H * (4 : ℝ) ^ R.natDegree := by
      intro i hi
      rw [map_mul, Polynomial.aeval_C, eq_intCast, map_pow, Polynomial.aeval_X,
        norm_mul, Complex.norm_intCast, norm_pow, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hci : (|(R.coeff i : ℝ)| : ℝ) ≤ H := by
        dsimp only [H]
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast (by
          by_cases hmem : i ∈ R.support
          · exact Finset.le_sup (f := fun j => (R.coeff j).natAbs) hmem
          · rw [Polynomial.notMem_support_iff.mp hmem, Int.natAbs_zero]; exact Nat.zero_le _ :
          (R.coeff i).natAbs ≤ polyNorm R)
      have hpi : Real.pi ^ i ≤ (4 : ℝ) ^ R.natDegree := by
        have h4 := Real.pi_lt_four.le
        calc Real.pi ^ i ≤ (4 : ℝ) ^ i := pow_le_pow_left₀ Real.pi_pos.le h4 i
          _ ≤ (4 : ℝ) ^ R.natDegree := pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      exact mul_le_mul hci hpi (by positivity) (by positivity)
    calc ∑ i ∈ Finset.range (R.natDegree + 1),
            ‖Polynomial.aeval (-(Real.pi : ℂ)) (Polynomial.C (R.coeff i) * Polynomial.X ^ i)‖
        ≤ ∑ _i ∈ Finset.range (R.natDegree + 1), (H * (4 : ℝ) ^ R.natDegree) := Finset.sum_le_sum hterm
      _ = (d + 1) * H * (4 : ℝ) ^ R.natDegree := by simp [d]; ring
  have hneg_exp_ub : (d + 1) * H * (4 : ℝ) ^ R.natDegree ≤
      Real.exp (4 * (L_H + d)) := by
    have hd_plus_exp : d + 1 ≤ Real.exp d := Real.add_one_le_exp d
    have h4pow_exp : (4 : ℝ) ^ R.natDegree ≤ Real.exp (2 * d) := by
      have h2 : (2 : ℝ) * d = (R.natDegree : ℝ) * 2 := by ring
      calc (4 : ℝ) ^ R.natDegree ≤ (Real.exp 2) ^ R.natDegree :=
            pow_le_pow_left₀ (by norm_num) h4_le_exp2 _
        _ = Real.exp ((R.natDegree : ℝ) * 2) := (Real.exp_nat_mul 2 R.natDegree).symm
        _ = Real.exp (2 * d) := by congr 1; ring
    have hH_exp : H ≤ Real.exp L_H := by
      calc H ≤ H + 2 := by linarith
        _ = Real.exp L_H := (Real.exp_log (by linarith)).symm
    calc (d + 1) * H * (4 : ℝ) ^ R.natDegree
        ≤ Real.exp d * Real.exp L_H * Real.exp (2 * d) := by gcongr
      _ = Real.exp (3 * d + L_H) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (4 * (L_H + d)) := Real.exp_le_exp.mpr (by linarith)
  have hfactor_pos : 0 < Real.exp (4 * (L_H + d)) := Real.exp_pos _
  have hprod_le : ‖Polynomial.aeval (Complex.I * (Real.pi : ℂ)) P‖ ≤
      Real.exp (4 * (L_H + d)) * ‖Polynomial.aeval (Real.pi : ℂ) R‖ := by
    dsimp only [P]
    rw [aeval_I_mul_piTransferPoly, norm_mul, mul_comm ‖Polynomial.aeval (Real.pi : ℂ) R‖]
    exact mul_le_mul_of_nonneg_right (hneg_pi_ub.trans hneg_exp_ub) (norm_nonneg _)
  have hmain_div :
      Real.exp (-20 * (3 : ℝ) ^ B * C₀ * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) -
          4 * (L_H + d)) ≤ ‖Polynomial.aeval (Real.pi : ℂ) R‖ := by
    have h1 := (Real.exp_le_exp.mpr hI_exp_cmp).trans hI_P
    have h2 := h1.trans hprod_le
    have hdiv := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-4 * (L_H + d))).le
    calc Real.exp (-20 * (3 : ℝ) ^ B * C₀ * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) -
            4 * (L_H + d))
        = Real.exp (-4 * (L_H + d)) *
            Real.exp (-20 * (3 : ℝ) ^ B * C₀ * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-4 * (L_H + d)) * (Real.exp (4 * (L_H + d)) * ‖Polynomial.aeval (Real.pi : ℂ) R‖) := hdiv
      _ = (Real.exp (-4 * (L_H + d)) * Real.exp (4 * (L_H + d))) * ‖Polynomial.aeval (Real.pi : ℂ) R‖ := by ring
      _ = ‖Polynomial.aeval (Real.pi : ℂ) R‖ := by
          rw [← Real.exp_add, show -4 * (L_H + d) + 4 * (L_H + d) = 0 by ring, Real.exp_zero, one_mul]
  have hcmp_C : -C * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) ≤
      -20 * (3 : ℝ) ^ B * C₀ * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) - 4 * (L_H + d) := by
    have hd2_ge1 : 1 ≤ d ^ 2 := by nlinarith
    have hlogB_ge1 : 1 ≤ (Real.log (d * L_H + 100)) ^ B := one_le_pow₀ hlog_ge1
    have h4_le : 4 * (L_H + d) ≤ 4 * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by
      have hmul : 1 ≤ d ^ 2 * (Real.log (d * L_H + 100)) ^ B := one_le_mul_of_one_le_of_one_le hd2_ge1 hlogB_ge1
      calc 4 * (L_H + d) = 4 * 1 * (L_H + d) := by ring
        _ ≤ 4 * (d ^ 2 * (Real.log (d * L_H + 100)) ^ B) * (L_H + d) := by gcongr
        _ = 4 * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by ring
    have hrest : 0 ≤ d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by positivity
    have hC_sub : (20 * (3 : ℝ) ^ B * C₀ + 4) ≤ C := by dsimp only [C]; linarith
    have hmul : (20 * (3 : ℝ) ^ B * C₀ + 4) * (d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d)) ≤
        C * (d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d)) :=
      mul_le_mul_of_nonneg_right hC_sub hrest
    linarith
  exact (Real.exp_le_exp.mpr hcmp_C).trans hmain_div

/-- `HasPolyTranscendenceMeasure (Real.pi : ℂ) 2 B` for all `5 ≤ B`. -/
theorem effective_pi_transcendence_measure (B : ℕ) (hB : 5 ≤ B) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasure (Real.pi : ℂ) 2 B :=
  (PiTower.Round8ScaleSteppingTrdegThree.hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure.mp
    (effective_pi_transcendence_measure_exp B hB)).2

/-- Real-valued effective transcendence measure for `Real.pi` (`A = 2`, `5 ≤ B`). -/
theorem effective_pi_transcendence_measure_real (B : ℕ) (hB : 5 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
        let d : ℝ := (R.natDegree : ℝ)
        let H : ℝ := (polyNorm R : ℝ)
        Real.exp (-C * d ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + d)) ≤
          |Polynomial.aeval Real.pi R| := by
  obtain ⟨C, hC_pos, hmeas⟩ := effective_pi_transcendence_measure_exp B hB
  refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
  have h := hmeas R hR_ne hR_deg
  have hcomp : Polynomial.aeval (Real.pi : ℂ) R = ((Polynomial.aeval Real.pi R : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) Real.pi R)
  rwa [hcomp, Complex.norm_real, Real.norm_eq_abs] at h

/-- **Unconditional Zero-Threshold Effective Transcendence Measure for `log 2` (`A = 2`, `5 ≤ B`)**:
direct 3-line instantiation of Part 1 with `ω = (Real.log 2 : ℂ)` and `m = 2`. -/
theorem effective_log_two_transcendence_measure_exp (B : ℕ) (hB : 5 ≤ B) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp (Real.log 2 : ℂ) 2 B := by
  have hω : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hexp : Complex.exp (Real.log 2 : ℂ) = ((2 : ℤ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  exact effective_exp_int_log_measure_exp hω (by norm_num) hexp B hB

/-- `HasPolyTranscendenceMeasure (Real.log 2 : ℂ) 2 B` for all `5 ≤ B`. -/
theorem effective_log_two_transcendence_measure (B : ℕ) (hB : 5 ≤ B) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasure (Real.log 2 : ℂ) 2 B :=
  (PiTower.Round8ScaleSteppingTrdegThree.hasPolyTranscendenceMeasureExp_iff_transcendental_and_measure.mp
    (effective_log_two_transcendence_measure_exp B hB)).2

/-- Real-valued effective transcendence measure for `Real.log 2` (`A = 2`, `5 ≤ B`). -/
theorem effective_log_two_transcendence_measure_real (B : ℕ) (hB : 5 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
        let d : ℝ := (R.natDegree : ℝ)
        let H : ℝ := (polyNorm R : ℝ)
        Real.exp (-C * d ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + d)) ≤
          |Polynomial.aeval (Real.log 2) R| := by
  obtain ⟨C, hC_pos, hmeas⟩ := effective_log_two_transcendence_measure_exp B hB
  refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
  have h := hmeas R hR_ne hR_deg
  have hcomp : Polynomial.aeval (Real.log 2 : ℂ) R = ((Polynomial.aeval (Real.log 2) R : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) (Real.log 2) R)
  rwa [hcomp, Complex.norm_real, Real.norm_eq_abs] at h

end PiAndLogTwoMeasures

/-! ## Part 3: First Zero-`e` `3 ≤ Algebra.trdeg ℚ K` Corollaries -/

section ZeroETrdegThree

private lemma inj_natCast_shift {n : ℕ} (k : ℤ) :
    Function.Injective (fun i : Fin n => (i.1 : ℤ) + k) := fun a b hab => by
  dsimp only at hab
  exact Fin.ext (Int.natCast_inj.mp (by omega))

/-- Transporting `3 ≤ Algebra.trdeg ℚ (LR.map ι)` back to `LR : IntermediateField ℚ ℝ` via the
`ℚ`-algebra equivalence `LR.equivMap ι`. -/
theorem three_le_trdeg_real_of_complex_map (LR : IntermediateField ℚ ℝ)
    (htrC : (3 : Cardinal) ≤ Algebra.trdeg ℚ (LR.map (IsScalarTower.toAlgHom ℚ ℝ ℂ))) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let ψ : ↥(LR.map ι) →ₐ[ℚ] ↥LR := (LR.equivMap ι).symm.toAlgHom
  have hψ_inj : Function.Injective ψ := (LR.equivMap ι).symm.injective
  exact htrC.trans (trdeg_le_of_injective ψ hψ_inj)

/-- Unified `13 × 12` zero-`e` `3 ≤ Algebra.trdeg ℚ LR` engine over `ℝ`: combines an unconditional
`HasPolyTranscendenceMeasureExp (α : ℂ) 2 5` (`2 * (2 + 1) * 25 = 150 < 156`), `2 ≤ trdeg_ℚ LR`,
and a `13 × 12` exponential grid in `LR` via `bivar_gm_13_12_exists_small_poly_seq` and
`three_le_trdeg_of_poly_measure_exp_and_bivar_engine`. -/
theorem three_le_trdeg_pure_gm_13_12_of_measure (LR : IntermediateField ℚ ℝ)
    {α : ℝ} (hα : α ∈ LR) (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR)
    (hmeas : PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp (α : ℂ) 2 5)
    {x : Fin 13 → ℂ} {y : Fin 12 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hgrid : ∀ (i : Fin 13) (j : Fin 12), ∃ r ∈ LR, Complex.exp (x i * y j) = (r : ℂ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let LC : IntermediateField ℚ ℂ := LR.map ι
  have hαC : (α : ℂ) ∈ LC := ⟨α, hα, rfl⟩
  have htr2C : (2 : Cardinal) ≤ Algebra.trdeg ℚ LC :=
    htr2.trans (trdeg_le_of_injective (LR.equivMap ι).toAlgHom (LR.equivMap ι).injective)
  have htr3C : (3 : Cardinal) ≤ Algebra.trdeg ℚ LC := by
    refine three_le_trdeg_of_poly_measure_exp_and_bivar_engine LC hαC htr2C hmeas
      (σ := 25) (E := 156) (by norm_num) (by norm_num) ?_
    intro β _hβK hαβ halgK
    refine bivar_gm_13_12_exists_small_poly_seq hαβ hx hy fun i j => ?_
    obtain ⟨r, hr, hrexp⟩ := hgrid i j
    rw [hrexp]
    exact halgK (r : ℂ) ⟨r, hr, rfl⟩
  exact three_le_trdeg_real_of_complex_map LR htr3C

/-- Unified zero-`e` `3 ≤ Algebra.trdeg ℚ LR` engine anchored at `α = Real.pi`. -/
theorem three_le_trdeg_pure_gm_13_12_with_pi (LR : IntermediateField ℚ ℝ)
    (hpi : Real.pi ∈ LR) (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR)
    {x : Fin 13 → ℂ} {y : Fin 12 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hgrid : ∀ (i : Fin 13) (j : Fin 12), ∃ r ∈ LR, Complex.exp (x i * y j) = (r : ℂ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ LR :=
  three_le_trdeg_pure_gm_13_12_of_measure LR hpi htr2
    (effective_pi_transcendence_measure_exp 5 le_rfl) hx hy hgrid

/-- Unified zero-`e` `3 ≤ Algebra.trdeg ℚ LR` engine anchored at `α = Real.log 2`. -/
theorem three_le_trdeg_pure_gm_13_12_with_log_two (LR : IntermediateField ℚ ℝ)
    (hlog2 : Real.log 2 ∈ LR) (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR)
    {x : Fin 13 → ℂ} {y : Fin 12 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hgrid : ∀ (i : Fin 13) (j : Fin 12), ∃ r ∈ LR, Complex.exp (x i * y j) = (r : ℂ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ LR :=
  three_le_trdeg_pure_gm_13_12_of_measure LR hlog2 htr2
    (effective_log_two_transcendence_measure_exp 5 le_rfl) hx hy hgrid

/-- **First Zero-`e` `trdeg ≥ 3` Corollary for `π^π`:**
`3 ≤ Algebra.trdeg ℚ ℚ(π, π^π, π^(π^2), ..., π^(π^24))` unconditionally without `e`. -/
theorem three_le_trdeg_zero_e_pi_pow_pi_powers_twenty_four :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 24 ∧ r = Real.pi ^ (Real.pi ^ k)})) := by
  let S : Set ℝ := {Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 24 ∧ r = Real.pi ^ (Real.pi ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have hpi : Real.pi ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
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
    exact two_le_trdeg_pure_pi_pow_pi_powers_eight.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  let x : Fin 13 → ℂ := fun i => (1 : ℂ) * (Real.pi : ℂ) ^ ((i.1 : ℤ) + 1)
  let y : Fin 12 → ℂ := fun j => (Real.log Real.pi : ℂ) * (Real.pi : ℂ) ^ ((j.1 : ℤ) + 0)
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental transcendental_pi_complex one_ne_zero (inj_natCast_shift 1)
  have hlogpi_ne : (Real.log Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr PiTower.PiTowerTrdegTwo.log_pi_ne_zero
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental transcendental_pi_complex hlogpi_ne (inj_natCast_shift 0)
  refine three_le_trdeg_pure_gm_13_12_with_pi LR hpi htr2 hx hy fun i j => ?_
  let k : ℕ := i.1 + 1 + j.1
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hk24 : k ≤ 24 := by dsimp only [k]; have := i.2; have := j.2; omega
  refine ⟨Real.pi ^ (Real.pi ^ k),
    IntermediateField.subset_adjoin ℚ S (Set.mem_union_right _ ⟨k, hk1, hk24, rfl⟩), ?_⟩
  have hxy : x i * y j = (((Real.pi ^ k) * Real.log Real.pi : ℝ) : ℂ) := by
    dsimp only [x, y, k]
    rw [one_mul, add_zero]
    have hpow : (Real.pi : ℂ) ^ ((i.1 : ℤ) + 1) * (Real.pi : ℂ) ^ (j.1 : ℤ) =
        (Real.pi : ℂ) ^ (i.1 + 1 + j.1) := by
      have hi : ((i.1 : ℤ) + 1) = (((i.1 + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [hi, zpow_natCast, zpow_natCast, ← pow_add]
    calc (Real.pi : ℂ) ^ ((i.1 : ℤ) + 1) * ((Real.log Real.pi : ℂ) * (Real.pi : ℂ) ^ (j.1 : ℤ))
        = ((Real.pi : ℂ) ^ ((i.1 : ℤ) + 1) * (Real.pi : ℂ) ^ (j.1 : ℤ)) * (Real.log Real.pi : ℂ) := by ring
      _ = (Real.pi : ℂ) ^ (i.1 + 1 + j.1) * (Real.log Real.pi : ℂ) := by rw [hpow]
      _ = (((Real.pi ^ (i.1 + 1 + j.1)) * Real.log Real.pi : ℝ) : ℂ) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hxy, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos Real.pi_pos]

/-- **First Zero-`e` `trdeg ≥ 3` Corollary for `^4 π = N` (`N ∈ ℤ`):**
if `PiTower.tetration Real.pi 4 = (N : ℝ)`, then `3 ≤ Algebra.trdeg ℚ ℚ(π, N^π, ..., N^(π^23))`. -/
theorem tet4_int_three_le_trdeg_zero_e_N_pow_pi_twenty_three {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = (N : ℝ) ^ (Real.pi ^ k)})) := by
  let S : Set ℝ := {Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = (N : ℝ) ^ (Real.pi ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have hpi : Real.pi ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have hN1 : (1 : ℝ) < (N : ℝ) := hN ▸ PiTower.one_lt_tetration_pi (by decide : 1 ≤ 4)
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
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
    exact (tet4_int_two_le_trdeg_pure_N_pow_pi_seven hN).trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  let x : Fin 13 → ℂ := fun i => (1 : ℂ) * (Real.pi : ℂ) ^ ((i.1 : ℤ) + 0)
  let y : Fin 12 → ℂ := fun j => (Real.log (N : ℝ) : ℂ) * (Real.pi : ℂ) ^ ((j.1 : ℤ) + 0)
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental transcendental_pi_complex one_ne_zero (inj_natCast_shift 0)
  have hlogN_ne : (Real.log (N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hN1).ne'
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental transcendental_pi_complex hlogN_ne (inj_natCast_shift 0)
  refine three_le_trdeg_pure_gm_13_12_with_pi LR hpi htr2 hx hy fun i j => ?_
  let k : ℕ := i.1 + j.1
  have hk23 : k ≤ 23 := by dsimp only [k]; have := i.2; have := j.2; omega
  have hxy : x i * y j = (((Real.pi ^ k) * Real.log (N : ℝ) : ℝ) : ℂ) := by
    dsimp only [x, y, k]
    rw [one_mul, add_zero, add_zero, zpow_natCast, zpow_natCast]
    calc (Real.pi : ℂ) ^ i.1 * ((Real.log (N : ℝ) : ℂ) * (Real.pi : ℂ) ^ j.1)
        = ((Real.pi : ℂ) ^ i.1 * (Real.pi : ℂ) ^ j.1) * (Real.log (N : ℝ) : ℂ) := by ring
      _ = (Real.pi : ℂ) ^ (i.1 + j.1) * (Real.log (N : ℝ) : ℂ) := by rw [← pow_add]
      _ = (((Real.pi ^ (i.1 + j.1)) * Real.log (N : ℝ) : ℝ) : ℂ) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  by_cases hk0 : k = 0
  · refine ⟨(N : ℝ), LR.intCast_mem N, ?_⟩
    rw [hxy, hk0, pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log hN0]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    refine ⟨(N : ℝ) ^ (Real.pi ^ k),
      IntermediateField.subset_adjoin ℚ S (Set.mem_union_right _ ⟨k, hk1, hk23, rfl⟩), ?_⟩
    rw [hxy, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hN0]

/-- **First Zero-`e` `trdeg ≥ 3` Corollary for `e^(π^k)` (`1 ≤ k ≤ 24`, excluding `e`):**
`3 ≤ Algebra.trdeg ℚ ℚ(π, e^π, e^(π^2), ..., e^(π^24))`. -/
theorem three_le_trdeg_zero_e_exp_pi_powers_twenty_four :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 24 ∧ r = Real.exp (Real.pi ^ k)})) := by
  let S : Set ℝ := {Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 24 ∧ r = Real.exp (Real.pi ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have hpi : Real.pi ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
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
    exact two_le_trdeg_pure_exp_pi_powers_eight.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  let x : Fin 13 → ℂ := fun i => (1 : ℂ) * (Real.pi : ℂ) ^ ((i.1 : ℤ) + 1)
  let y : Fin 12 → ℂ := fun j => (1 : ℂ) * (Real.pi : ℂ) ^ ((j.1 : ℤ) + 0)
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental transcendental_pi_complex one_ne_zero (inj_natCast_shift 1)
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental transcendental_pi_complex one_ne_zero (inj_natCast_shift 0)
  refine three_le_trdeg_pure_gm_13_12_with_pi LR hpi htr2 hx hy fun i j => ?_
  let k : ℕ := i.1 + 1 + j.1
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hk24 : k ≤ 24 := by dsimp only [k]; have := i.2; have := j.2; omega
  refine ⟨Real.exp (Real.pi ^ k),
    IntermediateField.subset_adjoin ℚ S (Set.mem_union_right _ ⟨k, hk1, hk24, rfl⟩), ?_⟩
  have hxy : x i * y j = ((Real.pi ^ k : ℝ) : ℂ) := by
    dsimp only [x, y, k]
    rw [one_mul, one_mul, add_zero]
    have hi : ((i.1 : ℤ) + 1) = (((i.1 + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hi, zpow_natCast, zpow_natCast, ← pow_add, Complex.ofReal_pow]
  rw [hxy, ← Complex.ofReal_exp]

/-- **First Zero-`e` `trdeg ≥ 3` Corollary for `log 2` & `2^(2^(k√2))`:**
`3 ≤ Algebra.trdeg ℚ ℚ(log 2, 2^(2^(-11√2)), ..., 2^(2^(12√2)))` (excluding `k = 0`). -/
theorem three_le_trdeg_zero_e_log_two_and_two_pow_two_sqrt2 :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.log 2} ∪
        {r : ℝ | ∃ k : ℤ, -11 ≤ k ∧ k ≤ 12 ∧ k ≠ 0 ∧ r = (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2))})) := by
  let S : Set ℝ := {Real.log 2} ∪
    {r : ℝ | ∃ k : ℤ, -11 ≤ k ∧ k ≤ 12 ∧ k ≠ 0 ∧ r = (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2))}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have hlog2 : Real.log 2 ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S₇ : Set ℝ :=
      {(2 : ℝ) ^ ((2 : ℝ) ^ (-3 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-2 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (3 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (4 * ((1 : ℤ) : ℝ) * Real.sqrt 2))}
    have hsub : IntermediateField.adjoin ℚ S₇ ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨-3, by omega, by omega, by omega, by congr 2; push_cast; ring⟩
      · exact ⟨-2, by omega, by omega, by omega, by congr 2; push_cast; ring⟩
      · exact ⟨-1, by omega, by omega, by omega, by congr 2⟩
      · exact ⟨1, by omega, by omega, by omega, by congr 2⟩
      · exact ⟨2, by omega, by omega, by omega, by congr 2; push_cast; ring⟩
      · exact ⟨3, by omega, by omega, by omega, by congr 2; push_cast; ring⟩
      · exact ⟨4, by omega, by omega, by omega, by congr 2; push_cast; ring⟩
    exact (two_le_trdeg_pure_two_pow_two_sqrt2_scaled_seven 1 one_ne_zero).trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  let t : ℝ := (2 : ℝ) ^ Real.sqrt 2
  let tC : ℂ := (t : ℂ)
  have ht_pos : (0 : ℝ) < t := Real.rpow_pos_of_pos (by norm_num) _
  have htC_tr : Transcendental ℚ tC :=
    PiTower.MoonshotFourExpAndTowerReductions.transcendental_two_rpow_sqrt_two_C
  let x : Fin 13 → ℂ := fun i => (1 : ℂ) * tC ^ ((i.1 : ℤ) + (-6 : ℤ))
  let y : Fin 12 → ℂ := fun j => (Real.log 2 : ℂ) * tC ^ ((j.1 : ℤ) + (-5 : ℤ))
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental htC_tr one_ne_zero (inj_natCast_shift (-6))
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental htC_tr hlog2_ne (inj_natCast_shift (-5))
  refine three_le_trdeg_pure_gm_13_12_with_log_two LR hlog2 htr2 hx hy fun i j => ?_
  let k : ℤ := (i.1 : ℤ) + (j.1 : ℤ) - 11
  have hk_lb : -11 ≤ k := by dsimp only [k]; omega
  have hk_ub : k ≤ 12 := by dsimp only [k]; have := i.2; have := j.2; omega
  have ht_zpow : ∀ n : ℤ, t ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.sqrt 2) := fun n => by
    dsimp only [t]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hxy : x i * y j = (((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) * Real.log 2 : ℝ) : ℂ) := by
    dsimp only [x, y]
    rw [one_mul]
    have hmul_zpow : tC ^ ((i.1 : ℤ) + (-6 : ℤ)) * tC ^ ((j.1 : ℤ) + (-5 : ℤ)) = tC ^ k := by
      have htC0 : tC ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      rw [← zpow_add₀ htC0]
      congr 1
      dsimp only [k]; omega
    calc tC ^ ((i.1 : ℤ) + (-6 : ℤ)) * ((Real.log 2 : ℂ) * tC ^ ((j.1 : ℤ) + (-5 : ℤ)))
        = (tC ^ ((i.1 : ℤ) + (-6 : ℤ)) * tC ^ ((j.1 : ℤ) + (-5 : ℤ))) * (Real.log 2 : ℂ) := by ring
      _ = tC ^ k * (Real.log 2 : ℂ) := by rw [hmul_zpow]
      _ = ((t ^ k * Real.log 2 : ℝ) : ℂ) := by
          dsimp only [tC]; rw [Complex.ofReal_mul, Complex.ofReal_zpow]
      _ = (((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) * Real.log 2 : ℝ) : ℂ) := by rw [ht_zpow k]
  by_cases hk0 : k = 0
  · refine ⟨(2 : ℝ), LR.natCast_mem 2, ?_⟩
    rw [hxy, hk0, Int.cast_zero, zero_mul, Real.rpow_zero, one_mul, ← Complex.ofReal_exp,
      Real.exp_log (by norm_num)]
  · refine ⟨(2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2)),
      IntermediateField.subset_adjoin ℚ S (Set.mem_union_right _ ⟨k, hk_lb, hk_ub, hk0, rfl⟩), ?_⟩
    rw [hxy, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

end ZeroETrdegThree

/-! ## Part 4: O3 Hypothesis-Necessity Controls -/

section O3Controls

/-- **O3 Control 1 (`π` measure sanity):** `7 * X - 22` does not vanish at `Real.pi`, with explicit
positive norm `0 < ‖Polynomial.aeval (Real.pi : ℂ) (7 * Polynomial.X - 22 : Polynomial ℤ)‖`. -/
theorem o3_pi_measure_concrete_22_7 :
    0 < ‖Polynomial.aeval (Real.pi : ℂ) (7 * Polynomial.X - 22 : Polynomial ℤ)‖ := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hneR : 7 * Real.pi - 22 ≠ 0 := by linarith
  have hval : Polynomial.aeval (Real.pi : ℂ) (7 * Polynomial.X - 22 : Polynomial ℤ) =
      ((7 * Real.pi - 22 : ℝ) : ℂ) := by
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X]
    push_cast
    rfl
  rw [hval, norm_pos_iff, Complex.ofReal_ne_zero]
  exact hneR

/-- **O3 Control 2 (`log 2` measure sanity):** `10 * X - 7` does not vanish at `Real.log 2`, with
`0 < ‖Polynomial.aeval (Real.log 2 : ℂ) (10 * Polynomial.X - 7 : Polynomial ℤ)‖`. -/
theorem o3_log2_measure_concrete :
    0 < ‖Polynomial.aeval (Real.log 2 : ℂ) (10 * Polynomial.X - 7 : Polynomial ℤ)‖ := by
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hneR : 10 * Real.log 2 - 7 ≠ 0 := by linarith
  have hval : Polynomial.aeval (Real.log 2 : ℂ) (10 * Polynomial.X - 7 : Polynomial ℤ) =
      ((10 * Real.log 2 - 7 : ℝ) : ℂ) := by
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X]
    push_cast
    rfl
  rw [hval, norm_pos_iff, Complex.ofReal_ne_zero]
  exact hneR

/-- **O3 Control 3 (Hypothesis Failure at `θ = 2`):** replacing the transcendental tower exponent
`π` by rational `θ = 2` collapses `{π} ∪ {2^(2^k) | 1 ≤ k ≤ 24}` to `ℚ(π)` of `trdeg_ℚ ≤ 1`,
refuting `3 ≤ Algebra.trdeg ℚ`. -/
theorem o3_zero_e_pi_grid_collapses_at_theta_two :
    let K₂ := IntermediateField.adjoin ℚ
      ({Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 24 ∧ r = (2 : ℝ) ^ ((2 : ℝ) ^ k)})
    Algebra.trdeg ℚ K₂ ≤ 1 ∧ ¬ ((3 : Cardinal) ≤ Algebra.trdeg ℚ K₂) := by
  let S₂ : Set ℝ := {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 24 ∧ r = (2 : ℝ) ^ ((2 : ℝ) ^ k)}
  have hrat : ∀ r ∈ S₂, ∃ q : ℚ, r = (q : ℝ) := by
    rintro r ⟨k, _, _, rfl⟩
    refine ⟨((2 : ℕ) ^ (2 ^ k) : ℚ), ?_⟩
    have h1 : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
      have : ((k : ℝ)) = ((k : ℕ) : ℝ) := rfl
      rw [Real.rpow_natCast]
      norm_cast
    have h2 : (2 : ℝ) ^ ((2 : ℝ) ^ (k : ℝ)) = (((2 : ℕ) ^ (2 ^ k) : ℕ) : ℝ) := by
      rw [h1, Real.rpow_natCast]
      norm_cast
    simpa [Rat.cast_natCast] using h2
  have h0 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) = 0 :=
    (adjoin_eq_bot_and_trdeg_zero_of_forall_ratCast hrat).2.1
  have h1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi} ∪ S₂)) ≤ 1 := by
    rw [Set.singleton_union]
    have hstep := PiTower.MoonshotFourExpAndTowerReductions.trdeg_adjoin_insert_le_add_one Real.pi S₂
    rw [h0, zero_add] at hstep
    exact hstep
  refine ⟨h1, fun h3 => ?_⟩
  have hcontra : (3 : Cardinal) ≤ 1 := h3.trans h1
  norm_num at hcontra

end O3Controls

end

end PiTower.Round8EffectivePiAndLogTwoMeasures
