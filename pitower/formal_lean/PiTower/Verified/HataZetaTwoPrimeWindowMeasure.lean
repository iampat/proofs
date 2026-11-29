import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PiTower.Verified.BeukersZetaTwoIrrationality
import PiTower.Verified.IrrationalityMeasureCertificate
import PiTower.Verified.MatsuokaFourierFreeBasel
import PiTower.Verified.RiemannZetaThreeAndDstepMeasure
import PiTower.Verified.SzzbAndHansonPntFreeSharp
import PiTower.Verified.WeakPntSzzbAndPrimeWindow

/-!
# PNT-Free Sharp `ζ(2)` Measure (`< 41 / 2`) and Asymmetric `S_5` Prime-Window `ζ(2)` Measures (`< 8`, `< 38 / 5`, `< 6`, `< 28 / 5`)
(`PiTower.Verified.HataZetaTwoPrimeWindowMeasure`)

Round 5 Wave-13 Lean 4 formalization (`R5.16c`, 90th `PiTower/Verified/` module), strictly
`C1`-clean (`0` `Real.irrational_pi` / `Lindemann` / `HermiteLindemann` / `PiTranscendental`),
strictly `C2`-clean (`0` `hasSum_zeta_two` / `zetaTwo_eq_pi_sq_div_six` — bridging to
`Real.pi ^ 2 / 6` and `Real.pi ^ 2` exclusively via `MatsuokaFourierFreeBasel.hasSum_zeta_two_matsuoka`),
and strictly `C4`-clean (`0` named open conjectures in any theorem type). Moreover, **Part 1** is
100% **`C3`-clean (PNT-free)**, referencing zero constants from `WeakPNT` or `WeakPnt*`:

1. **Part 1 — 100% PNT-Free Sharp Beukers `(1, 1, 1, 1, 1)` Measures (`< 41 / 2 = 20.5`):**
   - Combines `SzzbAndHansonPntFreeSharp.lcmUpto_cast_le_74_div_25_pow` (`C = 1`, `(74/25)^n = 2.96^n`)
     with Beukers's shifted-Legendre double integral (`BeukersZetaTwoIrrationality`) to tighten the
     PNT-free irrationality measure of `ζ(2)` and `π²` from `< 22` (`21.66`) down to
     **`< 41 / 2` (`20.418 < 20.5`)**, and of `π` via `ζ(2)` from `< 434 / 10` down to **`< 41`**.
   - Proves `beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo`,
     `beukers_pntFree_not_liouvilleWith_41_div_2_re_riemannZeta_two`,
     `beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq_div_six`,
     `beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq`, and
     `beukers_pntFree_not_liouvilleWith_41_pi` (`100%` `C1`+`C2`+`C3`+`C3b`+`C4`-clean).

2. **Part 2 — General Euler–Beukers `S_5` Group Engine & `WeakPNT` Prime-Window Measures for `ζ(2)` (`< 8`, `< 38 / 5`, `< 6`, `< 28 / 5`):**
   - Defines the general 5-parameter Euler–Beukers integral
     `eulerZeta2Integral h i j k e := ∫_0^1 ∫_0^1 x^h (1 - x)^i y^j (1 - y)^k / (1 - xy)^(e + 1) dy dx`,
     proves the elementary Beta integral and Tonelli series representation, and establishes the
     complete set of Rhin–Viola `S_5` symmetry generators (`tau`, `sigma` via 1D substitution
     `x = (1 - u) / (1 - u * y)`, and the `S_3 × S_2` series permutations `swap_eh`, `swap_ej`,
     `swap_hj`, `swap_sum`) plus pure `e`-fold IBP extraction of exact `lcmUpto(M)^2`-cleared
     linear forms `eulerRawB * ζ(2) - eulerClearedP / lcmUpto(M)^2 = eulerZeta2Integral`.
   - Proves a universal Legendre `p`-adic prime-power divisibility theorem (`s5_prime_pow_dvd_cleared_pair`):
     any `S_5` factorial identity `D_f * I_0 = N_f * I_1` forces `p^r ∣ P_0` and `p^r ∣ Q_0` for
     every prime `p` with `p ≤ M_0 n`, `M_1 n < p^2`, and `v_p(N_f) - v_p(D_f) ≥ r`, using only
     `beukers_irrational_zeta_two` and an 8-line proof of `v_p(m!) = m / p` for `m < p^2`.
   - Specializes to the `S_5`-optimal asymmetric `(6, 8, 7, 8, 5)` integral (pairwise-sum tuple
     `(2, 3, 4, 5, 6)`, where our `<60s` falsification audit showed Hata's `(8, 6, 7, 7, 8)`
     asymptotically stalls at `8.137 > 8` whereas `(6, 8, 7, 8, 5)` descends to `5.506`!):
     * 5-line `D = 2` SOS/AM-GM kernel bound `rvI n ≤ zetaTwo * (27 / 3276800000)^n` (`c_0 ≈ 18.6143`);
     * 5-line integer binomial bound `rvB n ≤ (7n + 1) * (2^14 * 3^8)^n = (7n + 1) * 107495424^n`
       (`c_1 ≈ 18.4930`);
     * 6-line monotonicity Wronskian `det !![P_n, Q_n; P_{n+1}, Q_{n+1}] ≠ 0` for all `n`
       (`0 < rvB n ≤ rvB (n + 1)` and `0 < rvI (n + 1) < rvI n` — zero creative telescoping!);
     * 7 active `S_5` orbit identities (`st1`–`st7`) yielding 22 pairwise-disjoint `ω`-windows on
       `[0, 1)` with exact `p^1` and `p^2` removals, piped into `WeakPntSzzbAndPrimeWindow`
       for `K = 0` (`< 31/5 = 6.2 < 38/5 < 8`), `K = 1` (`< 6`), and `K = 100` (`< 28/5 = 5.6`).
   - Slashes Lean's `WeakPNT` `ζ(2)` and `π²` measure by more than half (`11.86 → 5.6`):
     `rv_not_liouvilleWith_28_div_5_zetaTwo`, `rv_not_liouvilleWith_6_zetaTwo`,
     `rv_not_liouvilleWith_38_div_5_zetaTwo`, `rv_not_liouvilleWith_8_zetaTwo`, plus
     `Real.pi ^ 2 / 6`, `Real.pi ^ 2`, `(riemannZeta 2).re`, and `Real.pi` (`< 56 / 5 = 11.2`).

3. **Part 3 — `O3` Concrete Evaluations, Sharpness & Hypothesis-Necessity Witnesses:**
   - Exact `n = 1` evaluations of BOTH Hata's `(8, 6, 7, 7, 8)` via `sigma` (`B_1 = -353248`,
     `A_1.den = 5040`) and `(6, 8, 7, 8, 5)` (`B_1 = 4555320`, `A_1.den = 3240`).
   - Necessity witnesses proving `(74/25)^n` is necessary for Part 1 `< 41/2`, `S_5` prime windows
     are necessary for `(6, 8, 7, 8, 5)` to even converge, `K ≥ 1` is necessary to break `6`,
     `K ≥ 2` is necessary to break `28/5 = 5.6`, and Hata's `(8, 6, 7, 7, 8)` asymptotic ceiling
     stays strictly above `8`.

## O5 Novelty, Effectivity & Literature Check (`2026-11-29`)
- **Effectivity:** Part 1 (`beukers_pntFree_not_liouvilleWith_41_div_2_*` and `*_41_pi`) is **100%
  effective and PNT-free**. Part 2 (`rv_not_liouvilleWith_*`) is **ineffective** because it consumes
  Mathlib's `WeakPNT` through `WeakPntSzzbAndPrimeWindow`. All `S_5` integral identities, AM-GM and
  binomial bounds, Legendre prime-power divisibility theorems, and `O3` evaluations are themselves
  100% explicit and PNT-free.
- **Novelty tag:** `re-formalization` as a mathematical bound on `μ(ζ(2))` (prior classical records:
  Apéry 1978 / Beukers 1979 `11.85`, Dvornicich–Viola 1987 `10.03`, Hata 1990 `7.53`, Hata 1993
  `5.69`, Rhin–Viola 1996 `5.441243`, Zudilin 2014 `5.0954`), and **`first formalization`** in
  Lean 4 of the Rhin–Viola `S_5` Euler–Beukers group action, Legendre `p`-adic prime-window
  divisibility for `ζ(2)`, PNT-free `¬ LiouvilleWith (41 / 2) zetaTwo`, and `WeakPNT`
  `¬ LiouvilleWith (28 / 5) zetaTwo` / `¬ LiouvilleWith (28 / 5) (Real.pi ^ 2)` (`C1`+`C2`+`C4`-clean).
- **Evidence class:** `Lean kernel`
- **External / Human Gate:** `no`
-/

namespace PiTower.HataZetaTwoPrimeWindowMeasure

open Finset Filter MeasureTheory Topology
open scoped ENNReal
open PiTower.ArcsinDenominatorAndS6
open PiTower.BeukersZetaTwoIrrationality
open PiTower.IrrationalityMeasureCertificate
open PiTower.MatsuokaFourierFreeBasel
open PiTower.RiemannZetaThreeAndDstepMeasure
open PiTower.SzzbAndHansonPntFreeSharp

/-! ## Section 1 (Part 1): 100% PNT-Free Sharp Beukers `(1, 1, 1, 1, 1)` Measure (`< 41 / 2`) -/

/-- Certified 5-digit enclosure `0.39204 < log (37 / 25) < 0.39205` (PNT-free, via Taylor bounds). -/
theorem log_37_div_25_mem :
    (39204 : ℝ) / 100000 < Real.log ((37 : ℝ) / 25) ∧
      Real.log ((37 : ℝ) / 25) < (39205 : ℝ) / 100000 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := (exp_mem_of_bound ((39204 : ℝ) / 100000)
      (by rw [abs_le]; constructor <;> norm_num) 9 (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 39205 / 100000) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

/-- Certified enclosure for `Real.log (74 / 25) = Real.log 2 + Real.log (37 / 25)` (PNT-free). -/
theorem log_74_div_25_mem :
    (108518 : ℝ) / 100000 < Real.log ((74 : ℝ) / 25) ∧
      Real.log ((74 : ℝ) / 25) < (108520 : ℝ) / 100000 := by
  have heq : Real.log ((74 : ℝ) / 25) = Real.log 2 + Real.log ((37 : ℝ) / 25) := by
    rw [show (74 : ℝ) / 25 = 2 * ((37 : ℝ) / 25) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [heq]
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  obtain ⟨h37lo, h37hi⟩ := log_37_div_25_mem
  constructor <;> linarith

/-- PNT-free sharp Beukers growth exponent `σ_74 = 5 log φ + 2 log (74 / 25)`. -/
noncomputable def beukersSharpSigma : ℝ :=
  5 * Real.log ((1 + Real.sqrt 5) / 2) + 2 * Real.log ((74 : ℝ) / 25)

/-- PNT-free sharp Beukers decay exponent `τ_74 = 5 log φ - 2 log (74 / 25) > 0`. -/
noncomputable def beukersSharpTau : ℝ :=
  5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log ((74 : ℝ) / 25)

/-- PNT-free sharp Beukers irrationality exponent `1 + σ_74 / τ_74 ≈ 20.41797 < 41 / 2`. -/
noncomputable def beukersSharpPntFreeExponent : ℝ :=
  1 + beukersSharpSigma / beukersSharpTau

theorem beukersSharpTau_pos : 0 < beukersSharpTau := by
  unfold beukersSharpTau
  have hφ := log_goldenRatio_mem.1
  have hφ_eq : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hφ_eq] at hφ
  have h74 := log_74_div_25_mem.2
  linarith

theorem beukersSharpSigma_pos : 0 < beukersSharpSigma := by
  unfold beukersSharpSigma
  have hφ := log_goldenRatio_mem.1
  have hφ_eq : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hφ_eq] at hφ
  have h74 := log_74_div_25_mem.1
  linarith

/-- Certified enclosure `20 < beukersSharpPntFreeExponent < 41 / 2` (`20.418 ∈ (20, 20.5)`). -/
theorem beukersSharpPntFreeExponent_mem :
    (20 : ℝ) < beukersSharpPntFreeExponent ∧ beukersSharpPntFreeExponent < (41 : ℝ) / 2 := by
  obtain ⟨hφlo, hφhi⟩ := log_goldenRatio_mem
  have hφ_eq : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hφ_eq] at hφlo hφhi
  obtain ⟨h74lo, h74hi⟩ := log_74_div_25_mem
  have hτ : 0 < beukersSharpTau := beukersSharpTau_pos
  unfold beukersSharpTau at hτ
  unfold beukersSharpPntFreeExponent beukersSharpSigma beukersSharpTau
  constructor
  · rw [show (20 : ℝ) = 1 + 19 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
    linarith
  · rw [show (41 : ℝ) / 2 = 1 + 39 / 2 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
    linarith

theorem beukersSharpPntFreeExponent_lt_41_div_2 :
    beukersSharpPntFreeExponent < (41 : ℝ) / 2 :=
  beukersSharpPntFreeExponent_mem.2

/-- Constant-free (`C = 1`) denominator bound for Beukers `ζ(2)` using `lcmUpto n ≤ (74 / 25)^n`. -/
theorem beukersZeta2Denom_sharp_exp_bound (n : ℕ) :
    |(beukersZeta2Denom n : ℝ)| ≤ Real.exp (beukersSharpSigma * (n : ℝ)) := by
  have hpos : (0 : ℝ) < (beukersZeta2Denom n : ℝ) := by exact_mod_cast beukersZeta2Denom_pos n
  rw [abs_of_pos hpos]
  have hlcm := lcmUpto_cast_le_74_div_25_pow n
  have hlcm_sq : (lcmUpto n : ℝ) ^ 2 ≤ (((74 : ℝ) / 25) ^ (2 : ℕ)) ^ n := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hlcm 2
    rw [← pow_mul, mul_comm n 2, pow_mul] at h
    exact h
  have hb := aperyZeta2B_cast_le_phi_pow_five n
  have hexp : Real.exp (beukersSharpSigma * (n : ℝ)) =
      (((1 + Real.sqrt 5) / 2) ^ (5 : ℕ)) ^ n * (((74 : ℝ) / 25) ^ (2 : ℕ)) ^ n := by
    unfold beukersSharpSigma
    have hφ_pos : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by positivity
    rw [add_mul, Real.exp_add]
    have h1 : Real.exp (5 * Real.log ((1 + Real.sqrt 5) / 2) * (n : ℝ)) =
        (((1 + Real.sqrt 5) / 2) ^ (5 : ℕ)) ^ n := by
      rw [show 5 * Real.log ((1 + Real.sqrt 5) / 2) * (n : ℝ) =
          (n : ℝ) * ((5 : ℕ) * Real.log ((1 + Real.sqrt 5) / 2)) by push_cast; ring,
        ← Real.log_pow, Real.exp_nat_mul, Real.exp_log (pow_pos hφ_pos 5)]
    have h2 : Real.exp (2 * Real.log ((74 : ℝ) / 25) * (n : ℝ)) =
        (((74 : ℝ) / 25) ^ (2 : ℕ)) ^ n := by
      rw [show 2 * Real.log ((74 : ℝ) / 25) * (n : ℝ) =
          (n : ℝ) * ((2 : ℕ) * Real.log ((74 : ℝ) / 25)) by push_cast; ring,
        ← Real.log_pow, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h1, h2]
  rw [hexp]
  unfold beukersZeta2Denom
  push_cast
  have hmul := mul_le_mul hlcm_sq hb (Nat.cast_nonneg _) (by positivity)
  linarith

/-- Constant-free (`C = 1`) remainder bound for Beukers `ζ(2)` using `lcmUpto n ≤ (74 / 25)^n`. -/
theorem beukers_rem_sharp_exp_bound (n : ℕ) :
    |(beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ)| ≤
      zetaTwo * Real.exp (-beukersSharpTau * (n : ℝ)) := by
  rw [beukers_linear_form_abs_eq]
  have hlcm := lcmUpto_cast_le_74_div_25_pow n
  have hlcm_sq : (lcmUpto n : ℝ) ^ 2 ≤ (((74 : ℝ) / 25) ^ (2 : ℕ)) ^ n := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hlcm 2
    rw [← pow_mul, mul_comm n 2, pow_mul] at h
    exact h
  have hint := beukersZeta2Integral_le_phiInv_pow n
  rw [beukersZeta2Integral_zero] at hint
  have hexp : Real.exp (-beukersSharpTau * (n : ℝ)) =
      (((74 : ℝ) / 25) ^ (2 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n := by
    unfold beukersSharpTau
    have hφ_pos : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by positivity
    have hinv_eq : ((Real.sqrt 5 - 1) / 2) = ((1 + Real.sqrt 5) / 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left phiInv_mul_phi
    have hbase : ((74 : ℝ) / 25) ^ (2 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) =
        Real.exp (-(5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log ((74 : ℝ) / 25))) := by
      rw [neg_sub, Real.exp_sub,
        show 2 * Real.log ((74 : ℝ) / 25) = ((2 : ℕ) : ℝ) * Real.log ((74 : ℝ) / 25) by norm_num,
        show 5 * Real.log ((1 + Real.sqrt 5) / 2) =
          ((5 : ℕ) : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) by norm_num,
        ← Real.log_pow, ← Real.log_pow, Real.exp_log (by norm_num),
        Real.exp_log (pow_pos hφ_pos 5), hinv_eq, inv_pow, div_eq_mul_inv]
      ring
    rw [hbase, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp, mul_pow]
  have hmul := mul_le_mul hlcm_sq hint (beukersZeta2Integral_pos n).le (by positivity)
  linarith

/-- **Part 1 Effective PNT-Free Irrationality Measure for `ζ(2)` (`≤ 1 + σ_74 / τ_74`):**
100% `C1`+`C2`+`C3`+`C3b`+`C4`-clean. -/
theorem beukers_sharp_zeta_two_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |zetaTwo - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(beukersSharpPntFreeExponent + ε)) →
        (b : ℝ) ≤ B := by
  have hexp1 : (1 : ℝ) ≤ Real.exp beukersSharpSigma :=
    Real.one_le_exp beukersSharpSigma_pos.le
  refine cmf_irrationality_measure_le zetaTwo beukersMatrix beukersSharpSigma beukersSharpTau
    (Real.exp beukersSharpSigma) zetaTwo beukersSharpSigma_pos beukersSharpTau_pos
    hexp1 zetaTwo_pos beukersMatrix_det_ne_zero ?_ ?_ ε hε
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, beukersMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (beukersZeta2Denom_sharp_exp_bound n).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hexp1)
    · simp only [Fin.mk_one, beukersMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := beukersZeta2Denom_sharp_exp_bound (n + 1)
      have heq : Real.exp (beukersSharpSigma * ((n + 1 : ℕ) : ℝ)) =
          Real.exp beukersSharpSigma * Real.exp (beukersSharpSigma * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rwa [heq] at h1
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, beukersMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact beukers_rem_sharp_exp_bound n
    · simp only [Fin.mk_one, beukersMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := beukers_rem_sharp_exp_bound (n + 1)
      have hle : Real.exp (-beukersSharpTau * ((n + 1 : ℕ) : ℝ)) ≤
          Real.exp (-beukersSharpTau * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr; push_cast; linarith [beukersSharpTau_pos]
      exact h1.trans (mul_le_mul_of_nonneg_left hle zetaTwo_pos.le)

/-- **Part 1 Headline (`100%` `C1`+`C2`+`C3`+`C3b`+`C4`-Clean):**
PNT-free sharp `¬ LiouvilleWith (41 / 2) zetaTwo` (`20.418 < 20.5`), beating `22` in
`BeukersZetaTwoIrrationality`. -/
theorem beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo :
    ¬ LiouvilleWith ((41 : ℝ) / 2) zetaTwo :=
  not_liouvilleWith_of_forall_pos beukersSharpPntFreeExponent_lt_41_div_2
    beukers_sharp_zeta_two_irrationality_measure_le

/-- **Part 1 Canonical `riemannZeta 2` Corollary (`100%` PNT-Free, `C1`+`C2`+`C3`+`C4`-Clean):** -/
theorem beukers_pntFree_not_liouvilleWith_41_div_2_re_riemannZeta_two :
    ¬ LiouvilleWith ((41 : ℝ) / 2) (riemannZeta 2).re := by
  rw [re_riemannZeta_two_eq_zetaTwo]
  exact beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo

/-- **Part 1 Fourier-Free `π² / 6` Corollary via Matsuoka (`100%` `C1`+`C2`+`C3`+`C4`-Clean):** -/
theorem beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq_div_six :
    ¬ LiouvilleWith ((41 : ℝ) / 2) (Real.pi ^ 2 / 6) := by
  rw [← zetaTwo_eq_pi_sq_div_six_matsuoka]
  exact beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo

/-- **Part 1 Fourier-Free `π²` Corollary (`100%` `C1`+`C2`+`C3`+`C4`-Clean):** -/
theorem beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq :
    ¬ LiouvilleWith ((41 : ℝ) / 2) (Real.pi ^ 2) := by
  have heq : Real.pi ^ 2 = ((6 : ℚ) : ℝ) * zetaTwo := by
    rw [zetaTwo_eq_pi_sq_div_six_matsuoka]; push_cast; ring
  rw [heq, LiouvilleWith.rat_mul_iff (by norm_num : (6 : ℚ) ≠ 0)]
  exact beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo

/-- **Part 1 Fourier-Free `π` Corollary via `π²` (`100%` `C1`+`C2`+`C3`+`C4`-Clean):**
Tightens `MatsuokaFourierFreeBasel.matsuoka_not_liouvilleWith_434_div_10_pi` from `43.4` to `41`. -/
theorem beukers_pntFree_not_liouvilleWith_41_pi :
    ¬ LiouvilleWith (41 : ℝ) Real.pi := by
  have h := not_liouvilleWith_of_sq (p := (41 : ℝ) / 2) (by norm_num) Real.pi_ne_zero
    beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq
  norm_num at h
  exact h

/-! ## Section 2: General 5-Parameter Euler–Beukers Integral, Beta Integral, Tonelli Series & `S_5` Symmetries -/

/-- The general 5-parameter Euler–Beukers double integral on `[0, 1]²`:
`I(h, i, j, k, e) = ∫_0^1 ∫_0^1 x^h (1 - x)^i y^j (1 - y)^k / (1 - xy)^(e + 1) dy dx`. -/
noncomputable def eulerZeta2Integral (h i j k e : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    x ^ h * (1 - x) ^ i * y ^ j * (1 - y) ^ k / (1 - x * y) ^ (e + 1)

/-- Elementary 1D Euler Beta integral on `[0, 1]`:
`∫_0^1 x^a (1 - x)^b dx = a! * b! / (a + b + 1)!`, proved directly by induction + 1D IBP. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow_zero_one, Nat.factorial_succ]
    push_cast
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ha, ha1]
  | succ b ih =>
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1))
          (-(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      have h2 := h1.pow (b + 1)
      convert h2 using 1
      simp only [Nat.add_sub_cancel]
      ring
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ (a + 1) / ((a : ℝ) + 1)) (x ^ a) x := by
      intro x _
      have h1 := (hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)
      have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
      convert h1 using 1
      push_cast
      field_simp [ha1]
    have hu'_int : IntervalIntegrable (fun x : ℝ => -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)).intervalIntegrable 0 1
    have hv'_int : IntervalIntegrable (fun x : ℝ => x ^ a) volume 0 1 :=
      (continuous_pow a).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hcomm : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (b + 1) * x ^ a :=
      intervalIntegral.integral_congr fun x _ => mul_comm _ _
    rw [hcomm, hibp]
    have hbdry : (1 - (1 : ℝ)) ^ (b + 1) * ((1 : ℝ) ^ (a + 1) / ((a : ℝ) + 1)) -
        (1 - (0 : ℝ)) ^ (b + 1) * ((0 : ℝ) ^ (a + 1) / ((a : ℝ) + 1)) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
    rw [hbdry, zero_sub]
    have hrew : ∫ x in (0 : ℝ)..1, -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b) *
          (x ^ (a + 1) / ((a : ℝ) + 1)) =
        -(((b + 1 : ℕ) : ℝ) / ((a : ℝ) + 1)) *
          ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hrew, neg_mul, neg_neg, ih (a + 1)]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hden : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [ha1, hden]

/-- Lebesgue `lintegral` form of the Euler Beta integral on `Set.Ioc 0 1`. -/
theorem lintegral_pow_mul_one_sub_pow_Ioc (a b : ℕ) :
    ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ a * (1 - x) ^ b) =
      ENNReal.ofReal ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (fun x : ℝ => x ^ a * (1 - x) ^ b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (pow_nonneg hx.1.le a) (pow_nonneg (sub_nonneg.mpr hx.2) b)
  have hint : IntegrableOn (fun x : ℝ => x ^ a * (1 - x) ^ b) (Set.Ioc (0 : ℝ) 1) :=
    ((by fun_prop : Continuous fun x : ℝ => x ^ a * (1 - x) ^ b).intervalIntegrable 0 1).1
  have hboch : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ a * (1 - x) ^ b =
      (∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ a * (1 - x) ^ b)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable
  have hfin : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ a * (1 - x) ^ b) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal hnonneg).mp hint.hasFiniteIntegral).ne
  have heval : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_pow_mul_one_sub_pow a b
  rw [heval] at hboch
  rw [← ENNReal.ofReal_toReal hfin, ← hboch]

/-- The `m`-th positive rational term in the symmetric series expansion of `eulerZeta2Integral`:
`((m + e)! * (m + h)! * (m + j)!) / (m! * (m + h + i + 1)! * (m + j + k + 1)!)`. -/
noncomputable def eulerSeriesTerm (h i j k e m : ℕ) : ℝ :=
  (((m + e).factorial : ℝ) * ((m + h).factorial : ℝ) * ((m + j).factorial : ℝ)) /
    (((m.factorial : ℝ) * ((m + h + i + 1).factorial : ℝ) * ((m + j + k + 1).factorial : ℝ)))

theorem eulerSeriesTerm_pos (h i j k e m : ℕ) : 0 < eulerSeriesTerm h i j k e m := by
  unfold eulerSeriesTerm
  positivity

/-- Elementary rising-factorial upper bound `(m + e)! / m! ≤ e! * (m + 1)^e`. -/
theorem factorial_add_le_factorial_mul_pow (m e : ℕ) :
    (m + e).factorial ≤ m.factorial * e.factorial * (m + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show m + (e + 1) = (m + e) + 1 by omega, Nat.factorial_succ (m + e),
      Nat.factorial_succ e, pow_succ]
    have hstep : m + e + 1 ≤ (e + 1) * (m + 1) := by nlinarith
    calc (m + e + 1) * (m + e).factorial
        ≤ ((e + 1) * (m + 1)) * (m.factorial * e.factorial * (m + 1) ^ e) :=
          Nat.mul_le_mul hstep ih
      _ = m.factorial * ((e + 1) * e.factorial) * ((m + 1) ^ e * (m + 1)) := by ring

/-- Elementary rising-factorial lower bound `a! * (m + 1)^d ≤ (a + d)!` whenever `m ≤ a`. -/
theorem factorial_mul_pow_le_factorial_add {m a : ℕ} (hma : m ≤ a) (d : ℕ) :
    a.factorial * (m + 1) ^ d ≤ (a + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, Nat.factorial_succ (a + d), pow_succ]
    have hstep : m + 1 ≤ a + d + 1 := by omega
    calc a.factorial * ((m + 1) ^ d * (m + 1))
        = (m + 1) * (a.factorial * (m + 1) ^ d) := by ring
      _ ≤ (a + d + 1) * (a + d).factorial := Nat.mul_le_mul hstep ih

/-- Elementary `ζ(2)`-dominated summability of `eulerSeriesTerm h i j k e` whenever `e ≤ i + k`. -/
theorem summable_eulerSeriesTerm {h i j k e : ℕ} (hconv : e ≤ i + k) :
    Summable (eulerSeriesTerm h i j k e) := by
  refine Summable.of_nonneg_of_le (fun m => (eulerSeriesTerm_pos h i j k e m).le) (fun m => ?_)
    (summable_zetaTwo.mul_left (e.factorial : ℝ))
  unfold eulerSeriesTerm
  have h1 : ((m + e).factorial : ℝ) ≤ (m.factorial : ℝ) * (e.factorial : ℝ) * ((m : ℝ) + 1) ^ e := by
    exact_mod_cast factorial_add_le_factorial_mul_pow m e
  have h2 : ((m + h).factorial : ℝ) * ((m : ℝ) + 1) ^ (i + 1) ≤ ((m + h + i + 1).factorial : ℝ) := by
    have hstep2 := factorial_mul_pow_le_factorial_add (m := m) (a := m + h) (by omega) (i + 1)
    rw [show m + h + (i + 1) = m + h + i + 1 by omega] at hstep2
    exact_mod_cast hstep2
  have h3 : ((m + j).factorial : ℝ) * ((m : ℝ) + 1) ^ (k + 1) ≤ ((m + j + k + 1).factorial : ℝ) := by
    have hstep3 := factorial_mul_pow_le_factorial_add (m := m) (a := m + j) (by omega) (k + 1)
    rw [show m + j + (k + 1) = m + j + k + 1 by omega] at hstep3
    exact_mod_cast hstep3
  have hpow_le : ((m : ℝ) + 1) ^ (e + 2) ≤ ((m : ℝ) + 1) ^ (i + 1 + (k + 1)) := by
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by omega)
  have hden_pos : (0 : ℝ) <
      (m.factorial : ℝ) * ((m + h + i + 1).factorial : ℝ) * ((m + j + k + 1).factorial : ℝ) := by
    positivity
  rw [div_le_iff₀ hden_pos]
  have hprod_den :
      (m.factorial : ℝ) * ((m + h).factorial : ℝ) * ((m + j).factorial : ℝ) *
        ((m : ℝ) + 1) ^ (e + 2) ≤
      (m.factorial : ℝ) * ((m + h + i + 1).factorial : ℝ) * ((m + j + k + 1).factorial : ℝ) := by
    calc (m.factorial : ℝ) * ((m + h).factorial : ℝ) * ((m + j).factorial : ℝ) *
            ((m : ℝ) + 1) ^ (e + 2)
        ≤ (m.factorial : ℝ) * ((m + h).factorial : ℝ) * ((m + j).factorial : ℝ) *
            ((m : ℝ) + 1) ^ (i + 1 + (k + 1)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (m.factorial : ℝ) *
            (((m + h).factorial : ℝ) * ((m : ℝ) + 1) ^ (i + 1)) *
            (((m + j).factorial : ℝ) * ((m : ℝ) + 1) ^ (k + 1)) := by rw [pow_add]; ring
      _ ≤ (m.factorial : ℝ) * ((m + h + i + 1).factorial : ℝ) * ((m + j + k + 1).factorial : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (by positivity) (by positivity)
  have hcancel : (e.factorial : ℝ) * (1 / ((m : ℝ) + 1) ^ 2) *
        ((m.factorial : ℝ) * ((m + h).factorial : ℝ) * ((m + j).factorial : ℝ) *
          ((m : ℝ) + 1) ^ (e + 2)) =
      ((m.factorial : ℝ) * (e.factorial : ℝ) * ((m : ℝ) + 1) ^ e) *
        ((m + h).factorial : ℝ) * ((m + j).factorial : ℝ) := by
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_add]
    field_simp [hm1]
  calc ((m + e).factorial : ℝ) * ((m + h).factorial : ℝ) * ((m + j).factorial : ℝ)
      ≤ ((m.factorial : ℝ) * (e.factorial : ℝ) * ((m : ℝ) + 1) ^ e) *
          ((m + h).factorial : ℝ) * ((m + j).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    _ = (e.factorial : ℝ) * (1 / ((m : ℝ) + 1) ^ 2) *
          ((m.factorial : ℝ) * ((m + h).factorial : ℝ) * ((m + j).factorial : ℝ) *
            ((m : ℝ) + 1) ^ (e + 2)) := hcancel.symm
    _ ≤ (e.factorial : ℝ) * (1 / ((m : ℝ) + 1) ^ 2) *
          ((m.factorial : ℝ) * ((m + h + i + 1).factorial : ℝ) * ((m + j + k + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_den (by positivity)

/-- Real negative-binomial power series `∑' m, C(m + e, e) * r^m = (1 - r)⁻¹ ^ (e + 1)`
on `[0, 1)`, extracted cleanly from `SzzbAndHansonPntFreeSharp.summable_and_tsum_choose_mul_pow`. -/
theorem hasSum_choose_add_mul_pow_real (e : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => (Nat.choose (m + e) e : ℝ) * r ^ m) ((1 - r)⁻¹ ^ (e + 1)) := by
  have hz : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  obtain ⟨hsnorm, htsum⟩ := summable_and_tsum_choose_mul_pow e hz
  have hsC : HasSum (fun m : ℕ => (Nat.choose (e + m) m : ℂ) * (r : ℂ) ^ m)
      ((1 - (r : ℂ))⁻¹ ^ (e + 1)) := by
    rw [← htsum]; exact hsnorm.of_norm.hasSum
  have hre := Complex.reCLM.hasSum hsC
  have hre1 : HasSum (fun m : ℕ => (Nat.choose (m + e) e : ℝ) * r ^ m)
      (Complex.reCLM ((1 - (r : ℂ))⁻¹ ^ (e + 1))) := by
    refine hre.congr_fun fun m => ?_
    simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Nat.add_comm e m, Nat.choose_symm_add]
  have hlim : Complex.reCLM ((1 - (r : ℂ))⁻¹ ^ (e + 1)) = (1 - r)⁻¹ ^ (e + 1) := by
    simp only [Complex.reCLM_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re]
  rwa [hlim] at hre1

/-- Tonelli `lintegral` evaluation of the general Euler–Beukers kernel over `unitSquare`. -/
theorem lintegral_eulerIntegrand_unitSquare {h i j k e : ℕ} (hconv : e ≤ i + k) :
    ∫⁻ p in unitSquare,
        ENNReal.ofReal (p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k /
          (1 - p.1 * p.2) ^ (e + 1)) =
      ENNReal.ofReal (((i.factorial * k.factorial : ℝ) / (e.factorial : ℝ)) *
        ∑' m : ℕ, eulerSeriesTerm h i j k e m) := by
  rw [← volume_restrict_openUnitSquare_eq]
  have hae : (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k /
          (1 - p.1 * p.2) ^ (e + 1))) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict openUnitSquare]
      (fun p : ℝ × ℝ =>
        ∑' m : ℕ, ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) *
          (p.1 ^ (h + m) * (1 - p.1) ^ i * (p.2 ^ (j + m) * (1 - p.2) ^ k)))) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hxy0 : 0 ≤ p.1 * p.2 := mul_nonneg hx0.le hy0.le
    have hxy1 : p.1 * p.2 < 1 := by nlinarith
    have hnb := hasSum_choose_add_mul_pow_real e hxy0 hxy1
    have hmul := hnb.mul_left (p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k)
    have hterm : (fun m : ℕ => p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k *
          ((Nat.choose (m + e) e : ℝ) * (p.1 * p.2) ^ m)) =
        (fun m : ℕ => (Nat.choose (m + e) e : ℝ) *
          (p.1 ^ (h + m) * (1 - p.1) ^ i * (p.2 ^ (j + m) * (1 - p.2) ^ k))) := by
      funext m; rw [mul_pow, pow_add, pow_add]; ring
    have hlim : p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k *
          (1 - p.1 * p.2)⁻¹ ^ (e + 1) =
        p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k / (1 - p.1 * p.2) ^ (e + 1) := by
      rw [inv_pow, div_eq_mul_inv]
    rw [hterm, hlim] at hmul
    rw [← hmul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m => by
      have : 0 ≤ 1 - p.1 := by linarith
      have : 0 ≤ 1 - p.2 := by linarith
      positivity) hmul.summable]
  rw [lintegral_congr_ae hae]
  rw [lintegral_tsum fun m => (by fun_prop : Measurable fun p : ℝ × ℝ =>
    ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) *
      (p.1 ^ (h + m) * (1 - p.1) ^ i * (p.2 ^ (j + m) * (1 - p.2) ^ k)))).aemeasurable]
  have hterm_eq : ∀ m : ℕ,
      ∫⁻ p in openUnitSquare,
        ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) *
          (p.1 ^ (h + m) * (1 - p.1) ^ i * (p.2 ^ (j + m) * (1 - p.2) ^ k))) =
      ENNReal.ofReal (((i.factorial * k.factorial : ℝ) / (e.factorial : ℝ)) *
        eulerSeriesTerm h i j k e m) := by
    intro m
    rw [volume_restrict_openUnitSquare_eq]
    unfold unitSquare
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) *
        (p.1 ^ (h + m) * (1 - p.1) ^ i * (p.2 ^ (j + m) * (1 - p.2) ^ k)))).aemeasurable]
    have hinner : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        ∫⁻ y in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) *
            (x ^ (h + m) * (1 - x) ^ i * (y ^ (j + m) * (1 - y) ^ k))) =
        ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) * (x ^ (h + m) * (1 - x) ^ i)) *
          ENNReal.ofReal ((((j + m).factorial * k.factorial : ℝ) /
            ((j + m + k + 1).factorial : ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have hc_nn : 0 ≤ (Nat.choose (m + e) e : ℝ) * (x ^ (h + m) * (1 - x) ^ i) := by
        have := hx.1.le; positivity
      have hre : ∀ y : ℝ,
          ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) *
            (x ^ (h + m) * (1 - x) ^ i * (y ^ (j + m) * (1 - y) ^ k))) =
          ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) * (x ^ (h + m) * (1 - x) ^ i)) *
            ENNReal.ofReal (y ^ (j + m) * (1 - y) ^ k) := fun y => by
        rw [← mul_assoc, ENNReal.ofReal_mul hc_nn]
      simp_rw [hre]
      rw [lintegral_const_mul _ (by fun_prop : Measurable fun y : ℝ =>
        ENNReal.ofReal (y ^ (j + m) * (1 - y) ^ k)),
        lintegral_pow_mul_one_sub_pow_Ioc (j + m) k]
    rw [lintegral_congr_ae hinner,
      lintegral_mul_const _ (by fun_prop : Measurable fun x : ℝ =>
        ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) * (x ^ (h + m) * (1 - x) ^ i)))]
    have houter : ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((Nat.choose (m + e) e : ℝ) * (x ^ (h + m) * (1 - x) ^ i)) =
        ENNReal.ofReal (Nat.choose (m + e) e : ℝ) *
          ENNReal.ofReal ((((h + m).factorial * i.factorial : ℝ) /
            ((h + m + i + 1).factorial : ℝ))) := by
      simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg (Nat.choose (m + e) e))]
      rw [lintegral_const_mul _ (by fun_prop : Measurable fun x : ℝ =>
        ENNReal.ofReal (x ^ (h + m) * (1 - x) ^ i)),
        lintegral_pow_mul_one_sub_pow_Ioc (h + m) i]
    rw [houter, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold eulerSeriesTerm
    have hch : ((Nat.choose (m + e) e : ℕ) : ℝ) * (e.factorial : ℝ) * (m.factorial : ℝ) =
        ((m + e).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show e ≤ m + e by omega)
      rw [show m + e - e = m by omega] at hnat
      exact_mod_cast hnat
    have he_ne : (e.factorial : ℝ) ≠ 0 := by positivity
    have hm_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    have hch_eq : (Nat.choose (m + e) e : ℝ) =
        ((m + e).factorial : ℝ) / ((e.factorial : ℝ) * (m.factorial : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero he_ne hm_ne)]; linarith
    rw [hch_eq, show h + m = m + h by omega, show j + m = m + j by omega,
      show m + h + i + 1 = m + h + i + 1 from rfl, show m + j + k + 1 = m + j + k + 1 from rfl]
    have hd1 : ((m + h + i + 1).factorial : ℝ) ≠ 0 := by positivity
    have hd2 : ((m + j + k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [he_ne, hm_ne, hd1, hd2]
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (by positivity)
    (eulerSeriesTerm_pos h i j k e m).le) ((summable_eulerSeriesTerm hconv).mul_left _),
    tsum_mul_left]

/-- Every convergent Euler–Beukers kernel (`e ≤ i + k`) is integrable on `unitSquare`. -/
theorem integrableOn_eulerIntegrand {h i j k e : ℕ} (hconv : e ≤ i + k) :
    IntegrableOn (fun p : ℝ × ℝ =>
      p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k / (1 - p.1 * p.2) ^ (e + 1)) unitSquare := by
  unfold IntegrableOn
  refine ⟨(by fun_prop : Measurable fun p : ℝ × ℝ =>
    p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k / (1 - p.1 * p.2) ^ (e + 1)).aestronglyMeasurable, ?_⟩
  have hnonneg : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ)).restrict unitSquare]
      (fun p : ℝ × ℝ =>
        p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k / (1 - p.1 * p.2) ^ (e + 1)) := by
    rw [← volume_restrict_openUnitSquare_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have h1 : 0 ≤ 1 - p.1 := by linarith
    have h2 : 0 ≤ 1 - p.2 := by linarith
    have h3 : 0 < 1 - p.1 * p.2 := by nlinarith
    positivity
  rw [hasFiniteIntegral_iff_ofReal hnonneg, lintegral_eulerIntegrand_unitSquare hconv]
  exact ENNReal.ofReal_lt_top

/-- Set-integral representation of `eulerZeta2Integral`. -/
theorem eulerZeta2Integral_eq_setIntegral {h i j k e : ℕ} (hconv : e ≤ i + k) :
    eulerZeta2Integral h i j k e =
      ∫ p in unitSquare,
        p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k / (1 - p.1 * p.2) ^ (e + 1) := by
  unfold eulerZeta2Integral
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hle]
  unfold unitSquare
  rw [Measure.volume_eq_prod]
  exact (setIntegral_prod
    (fun p : ℝ × ℝ => p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k / (1 - p.1 * p.2) ^ (e + 1))
    (by rw [← Measure.volume_eq_prod]; exact integrableOn_eulerIntegrand hconv)).symm

/-- **Exact Symmetric Series Representation of `eulerZeta2Integral`:**
`I(h, i, j, k, e) = (i! * k! / e!) * ∑' m, (m+e)! (m+h)! (m+j)! / (m! (m+h+i+1)! (m+j+k+1)!)`. -/
theorem eulerZeta2Integral_eq_tsum {h i j k e : ℕ} (hconv : e ≤ i + k) :
    eulerZeta2Integral h i j k e =
      ((i.factorial * k.factorial : ℝ) / (e.factorial : ℝ)) *
        ∑' m : ℕ, eulerSeriesTerm h i j k e m := by
  rw [eulerZeta2Integral_eq_setIntegral hconv]
  have hnonneg : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ)).restrict unitSquare]
      (fun p : ℝ × ℝ =>
        p.1 ^ h * (1 - p.1) ^ i * p.2 ^ j * (1 - p.2) ^ k / (1 - p.1 * p.2) ^ (e + 1)) := by
    rw [← volume_restrict_openUnitSquare_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have h1 : 0 ≤ 1 - p.1 := by linarith
    have h2 : 0 ≤ 1 - p.2 := by linarith
    have h3 : 0 < 1 - p.1 * p.2 := by nlinarith
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg (integrableOn_eulerIntegrand hconv).aestronglyMeasurable,
    lintegral_eulerIntegrand_unitSquare hconv,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (tsum_nonneg fun m => (eulerSeriesTerm_pos h i j k e m).le))]

/-- **Strict Positivity of Every Convergent Euler–Beukers Integral:** `0 < eulerZeta2Integral h i j k e`. -/
theorem eulerZeta2Integral_pos {h i j k e : ℕ} (hconv : e ≤ i + k) :
    0 < eulerZeta2Integral h i j k e := by
  rw [eulerZeta2Integral_eq_tsum hconv]
  refine mul_pos (by positivity) ?_
  have h0 : 0 < eulerSeriesTerm h i j k e 0 := eulerSeriesTerm_pos h i j k e 0
  have hle : eulerSeriesTerm h i j k e 0 ≤ ∑' m : ℕ, eulerSeriesTerm h i j k e m :=
    (summable_eulerSeriesTerm hconv).le_tsum 0 (fun m _ => (eulerSeriesTerm_pos h i j k e m).le)
  linarith

/-! ### The `S_5` Group Transformations of `eulerZeta2Integral` -/

/-- `S_5` generator `τ` (`x ↔ y`): `I(h, i, j, k, e) = I(j, k, h, i, e)`. -/
theorem eulerZeta2Integral_tau {h i j k e : ℕ} (hconv : e ≤ i + k) :
    eulerZeta2Integral h i j k e = eulerZeta2Integral j k h i e := by
  have hconv' : e ≤ k + i := by omega
  rw [eulerZeta2Integral_eq_tsum hconv, eulerZeta2Integral_eq_tsum hconv']
  congr 1
  · ring
  · refine tsum_congr fun m => ?_
    unfold eulerSeriesTerm
    ring

/-- `S_5` series generator (`e ↔ h`):
`(e! * (h + i - e)!) * I(h, i, j, k, e) = (i! * h!) * I(e, h + i - e, j, k, h)`. -/
theorem eulerZeta2Integral_swap_eh {h i j k e : ℕ}
    (h1 : e ≤ h + i) (hconv : e ≤ i + k) :
    (e.factorial * (h + i - e).factorial : ℝ) * eulerZeta2Integral h i j k e =
      (i.factorial * h.factorial : ℝ) * eulerZeta2Integral e (h + i - e) j k h := by
  have hconv' : h ≤ (h + i - e) + k := by omega
  rw [eulerZeta2Integral_eq_tsum hconv, eulerZeta2Integral_eq_tsum hconv']
  have hsum : ∑' m : ℕ, eulerSeriesTerm h i j k e m =
      ∑' m : ℕ, eulerSeriesTerm e (h + i - e) j k h m := by
    refine tsum_congr fun m => ?_
    unfold eulerSeriesTerm
    rw [show m + e + (h + i - e) + 1 = m + h + i + 1 by omega]
    ring
  rw [hsum]
  have he : (e.factorial : ℝ) ≠ 0 := by positivity
  have hh : (h.factorial : ℝ) ≠ 0 := by positivity
  field_simp [he, hh]

/-- `S_5` series generator (`e ↔ j`):
`(e! * (j + k - e)!) * I(h, i, j, k, e) = (k! * j!) * I(h, i, e, j + k - e, j)`. -/
theorem eulerZeta2Integral_swap_ej {h i j k e : ℕ}
    (h1 : e ≤ j + k) (hconv : e ≤ i + k) :
    (e.factorial * (j + k - e).factorial : ℝ) * eulerZeta2Integral h i j k e =
      (k.factorial * j.factorial : ℝ) * eulerZeta2Integral h i e (j + k - e) j := by
  rw [eulerZeta2Integral_tau hconv]
  have h := eulerZeta2Integral_swap_eh (h := j) (i := k) (j := h) (k := i) (e := e) h1 (by omega)
  rw [h, eulerZeta2Integral_tau (by omega)]

/-- `S_5` series generator (`h ↔ j`):
`((h + i - j)! * (j + k - h)!) * I(h, i, j, k, e) = (i! * k!) * I(j, h + i - j, h, j + k - h, e)`. -/
theorem eulerZeta2Integral_swap_hj {h i j k e : ℕ}
    (h1 : j ≤ h + i) (h2 : h ≤ j + k) (hconv : e ≤ i + k) :
    ((h + i - j).factorial * (j + k - h).factorial : ℝ) * eulerZeta2Integral h i j k e =
      (i.factorial * k.factorial : ℝ) * eulerZeta2Integral j (h + i - j) h (j + k - h) e := by
  have hconv' : e ≤ (h + i - j) + (j + k - h) := by omega
  rw [eulerZeta2Integral_eq_tsum hconv, eulerZeta2Integral_eq_tsum hconv']
  have hsum : ∑' m : ℕ, eulerSeriesTerm h i j k e m =
      ∑' m : ℕ, eulerSeriesTerm j (h + i - j) h (j + k - h) e m := by
    refine tsum_congr fun m => ?_
    unfold eulerSeriesTerm
    rw [show m + j + (h + i - j) + 1 = m + h + i + 1 by omega,
      show m + h + (j + k - h) + 1 = m + j + k + 1 by omega]
    ring
  rw [hsum]
  ring

/-- `S_5` series generator (`(h + i) ↔ (j + k)`):
`((j + k - h)! * (h + i - j)!) * I(h, i, j, k, e) = (i! * k!) * I(h, j + k - h, j, h + i - j, e)`. -/
theorem eulerZeta2Integral_swap_sum {h i j k e : ℕ}
    (h1 : h ≤ j + k) (h2 : j ≤ h + i) (hconv : e ≤ i + k) :
    ((j + k - h).factorial * (h + i - j).factorial : ℝ) * eulerZeta2Integral h i j k e =
      (i.factorial * k.factorial : ℝ) * eulerZeta2Integral h (j + k - h) j (h + i - j) e := by
  have hconv' : e ≤ (j + k - h) + (h + i - j) := by omega
  rw [eulerZeta2Integral_eq_tsum hconv, eulerZeta2Integral_eq_tsum hconv']
  have hsum : ∑' m : ℕ, eulerSeriesTerm h i j k e m =
      ∑' m : ℕ, eulerSeriesTerm h (j + k - h) j (h + i - j) e m := by
    refine tsum_congr fun m => ?_
    unfold eulerSeriesTerm
    rw [show m + h + (j + k - h) + 1 = m + j + k + 1 by omega,
      show m + j + (h + i - j) + 1 = m + h + i + 1 by omega]
    ring
  rw [hsum]
  ring

/-- 1D birational substitution `x = (1 - u) / (1 - u * y)` for fixed `y ∈ (0, 1)`. -/
theorem inner_integral_sigma (h i j k e : ℕ) (h1 : e ≤ h + i) (h2 : e ≤ i + k)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∫ x in (0 : ℝ)..1,
        x ^ h * (1 - x) ^ i * y ^ j * (1 - y) ^ k / (1 - x * y) ^ (e + 1) =
      ∫ u in (0 : ℝ)..1,
        u ^ i * (1 - u) ^ h * y ^ j * (1 - y) ^ (i + k - e) / (1 - u * y) ^ (h + i - e + 1) := by
  let φ : ℝ → ℝ := fun u => (1 - u) / (1 - u * y)
  let φ' : ℝ → ℝ := fun u => -(1 - y) / (1 - u * y) ^ 2
  let g : ℝ → ℝ := fun x =>
    x ^ h * (1 - x) ^ i * y ^ j * (1 - y) ^ k / (1 - x * y) ^ (e + 1)
  have hden_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - u * y := by
    intro u hu; nlinarith [hu.1, hu.2]
  have hφ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' u) u := by
    intro u hu
    have hd := hden_pos u hu
    have hnum : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
    have hden : HasDerivAt (fun t : ℝ => (1 : ℝ) - t * y) (-y) u := by
      simpa only [one_mul] using ((hasDerivAt_id' u).mul_const y).const_sub (1 : ℝ)
    have hq := hnum.div hden hd.ne'
    convert hq using 1
    simp only [φ']
    field_simp [hd.ne']
    ring
  have hφ_cont : ContinuousOn φ (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun u hu => (hden_pos u hu).ne'
  have hφ'_cont : ContinuousOn φ' (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).pow 2)
      fun u hu => pow_ne_zero 2 (hden_pos u hu).ne'
  have hφ_maps : φ '' Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨u, hu, rfl⟩
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hd := hden_pos u hu
    constructor
    · exact div_nonneg (sub_nonneg.mpr hu.2) hd.le
    · rw [div_le_one hd]; nlinarith [hu.1, hu.2]
  have hg_cont : ContinuousOn g (φ '' Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.mono ?_ hφ_maps
    refine ContinuousOn.div
      ((((continuousOn_id.pow h).mul ((continuousOn_const.sub continuousOn_id).pow i)).mul
        continuousOn_const).mul continuousOn_const)
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).pow (e + 1))
      fun x hx => pow_ne_zero (e + 1) (hden_pos x hx).ne'
  have hcomp := intervalIntegral.integral_comp_mul_deriv'' (a := (0 : ℝ)) (b := 1)
    hφ_cont (fun u hu => by
      simp only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact (hφ_deriv u ⟨hu.1.le, hu.2.le⟩).hasDerivWithinAt)
    hφ'_cont hg_cont
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ1 : φ 1 = 0 := by simp [φ]
  rw [hφ0, hφ1, intervalIntegral.integral_symm 0 1] at hcomp
  have hsimp : ∫ u in (0 : ℝ)..1, (g ∘ φ) u * φ' u =
      -∫ u in (0 : ℝ)..1,
        u ^ i * (1 - u) ^ h * y ^ j * (1 - y) ^ (i + k - e) / (1 - u * y) ^ (h + i - e + 1) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    set D : ℝ := 1 - u * y with hD_def
    have hD_pos : 0 < D := hden_pos u hu
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have h1my_pos : 0 < 1 - y := by linarith
    have h1my_ne : 1 - y ≠ 0 := h1my_pos.ne'
    have hφ_eq : φ u = (1 - u) / D := rfl
    have h1mφ : 1 - φ u = u * (1 - y) / D := by
      rw [hφ_eq]; field_simp [hD_ne]; rw [hD_def]; ring
    have h1mφy : 1 - φ u * y = (1 - y) / D := by
      rw [hφ_eq]; field_simp [hD_ne]; rw [hD_def]; ring
    simp only [Function.comp_apply, g, φ', h1mφ, h1mφy]
    rw [hφ_eq, show 1 - u * y = D from rfl]
    rw [div_pow, div_pow, mul_pow, div_pow]
    have hpow_y1 : (1 - y) ^ i * (1 - y) ^ k * (1 - y) =
        (1 - y) ^ (i + k - e) * (1 - y) ^ (e + 1) := by
      rw [← pow_add, ← pow_succ, ← pow_add, show i + k - e + (e + 1) = i + k + 1 by omega]
    have hpow_D1 : D ^ (e + 1) * D ^ (h + i - e + 1) = D ^ h * D ^ i * D ^ 2 := by
      rw [← pow_add, ← pow_add, ← pow_add, show e + 1 + (h + i - e + 1) = h + i + 2 by omega]
    have hD_e1_ne : D ^ (e + 1) ≠ 0 := pow_ne_zero (e + 1) hD_ne
    have h1my_e1_ne : (1 - y) ^ (e + 1) ≠ 0 := pow_ne_zero (e + 1) h1my_ne
    have hD_hi_ne : D ^ (h + i - e + 1) ≠ 0 := pow_ne_zero _ hD_ne
    have hD_h_ne : D ^ h ≠ 0 := pow_ne_zero h hD_ne
    have hD_i_ne : D ^ i ≠ 0 := pow_ne_zero i hD_ne
    have hD_2_ne : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
    field_simp [hD_ne, h1my_ne, hD_e1_ne, h1my_e1_ne, hD_hi_ne, hD_h_ne, hD_i_ne, hD_2_ne]
    linear_combination
      -(1 - u) ^ h * u ^ i * D ^ (e + 1) * D ^ (h + i - e + 1) * hpow_y1 -
      (1 - u) ^ h * u ^ i * (1 - y) ^ (i + k - e) * (1 - y) ^ (e + 1) * hpow_D1
  linarith

/-- **`S_5` Birational Generator `σ` (`x = (1 - u) / (1 - u * y)`, Jacobian-Preserving):**
`I(h, i, j, k, e) = I(i, h, j, i + k - e, h + i - e)` whenever `e ≤ h + i` and `e ≤ i + k`. -/
theorem eulerZeta2Integral_sigma {h i j k e : ℕ} (h1 : e ≤ h + i) (h2 : e ≤ i + k) :
    eulerZeta2Integral h i j k e = eulerZeta2Integral i h j (i + k - e) (h + i - e) := by
  have hconv' : h + i - e ≤ h + (i + k - e) := by omega
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  have hswap1 : eulerZeta2Integral h i j k e =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        x ^ h * (1 - x) ^ i * y ^ j * (1 - y) ^ k / (1 - x * y) ^ (e + 1) := by
    unfold eulerZeta2Integral
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    rw [Set.uIoc_of_le hle]
    exact integrableOn_eulerIntegrand h2
  have hswap2 : eulerZeta2Integral i h j (i + k - e) (h + i - e) =
      ∫ y in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        u ^ i * (1 - u) ^ h * y ^ j * (1 - y) ^ (i + k - e) / (1 - u * y) ^ (h + i - e + 1) := by
    unfold eulerZeta2Integral
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    rw [Set.uIoc_of_le hle]
    exact integrableOn_eulerIntegrand hconv'
  rw [hswap1, hswap2, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards with y hy
  exact inner_integral_sigma h i j k e h1 h2 hy.1 hy.2

/-! ## Section 3: Pure `e`-Fold IBP Linear Form Extraction (`e ≤ h ∧ e ≤ i ∧ e ≤ j`) -/

/-- General asymmetric Rodrigues polynomial `t ↦ t^h * (1 - t)^i`. -/
def eulerPoly (h i : ℕ) (t : ℝ) : ℝ :=
  t ^ h * (1 - t) ^ i

theorem eulerPoly_expand (h i : ℕ) (t : ℝ) :
    eulerPoly h i t =
      ∑ a ∈ Finset.range (i + 1), (-1 : ℝ) ^ a * (i.choose a : ℝ) * t ^ (h + a) := by
  unfold eulerPoly
  have h1 : (1 - t) ^ i =
      ∑ a ∈ Finset.range (i + 1), (-t) ^ a * (1 : ℝ) ^ (i - a) * (i.choose a : ℝ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
  ring

theorem eulerPoly_contDiff (h i m : ℕ) : ContDiff ℝ m (eulerPoly h i) := by
  unfold eulerPoly; fun_prop

/-- Exact integer coefficient `(-1)^a * C(i, a) * C(h + a, e)` of `(1/e!) d^e/dt^e [t^h (1 - t)^i]`. -/
def eulerDerivCoeff (h i e a : ℕ) : ℤ :=
  (-1 : ℤ) ^ a * (i.choose a : ℤ) * ((h + a).choose e : ℤ)

/-- **General Asymmetric Rodrigues Formula:**
For `e ≤ h`, `(e! : ℝ) * ∑_{a=0}^i eulerDerivCoeff h i e a * x^(h - e + a) = iteratedDeriv e (eulerPoly h i) x`. -/
theorem factorial_mul_eulerDeriv_eval {h i e : ℕ} (he : e ≤ h) (x : ℝ) :
    (e.factorial : ℝ) *
        ∑ a ∈ Finset.range (i + 1), (eulerDerivCoeff h i e a : ℝ) * x ^ (h - e + a) =
      iteratedDeriv e (eulerPoly h i) x := by
  have hfun : eulerPoly h i =
      (fun t : ℝ => ∑ a ∈ Finset.range (i + 1), (-1 : ℝ) ^ a * (i.choose a : ℝ) * t ^ (h + a)) := by
    funext t; exact eulerPoly_expand h i t
  rw [hfun, Finset.mul_sum, iteratedDeriv_fun_sum (fun a _ => by fun_prop)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  have hsub : h + a - e = h - e + a := by omega
  rw [hsub]
  have hdesc : (h + a).descFactorial e = e.factorial * (h + a).choose e :=
    Nat.descFactorial_eq_factorial_mul_choose (h + a) e
  have hdescR : ((h + a).descFactorial e : ℝ) = (e.factorial : ℝ) * ((h + a).choose e : ℝ) := by
    exact_mod_cast hdesc
  rw [hdescR]
  unfold eulerDerivCoeff
  push_cast
  ring

theorem iteratedDeriv_eulerPoly_zero {h i m : ℕ} (hm : m < h) :
    iteratedDeriv m (eulerPoly h i) 0 = 0 := by
  have hmul : eulerPoly h i = (fun t : ℝ => t ^ h) * (fun t : ℝ => (1 - t) ^ i) := rfl
  rw [hmul, iteratedDeriv_mul (by fun_prop) (by fun_prop)]
  refine Finset.sum_eq_zero fun a ha => ?_
  have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hne : h - a ≠ 0 := by omega
  rw [iteratedDeriv_pow, zero_pow hne]
  ring

theorem iteratedDeriv_eulerPoly_one {h i m : ℕ} (hm : m < i) :
    iteratedDeriv m (eulerPoly h i) 1 = 0 := by
  have hsym : iteratedDeriv m (fun t : ℝ => eulerPoly h i (1 - t)) 0 =
      (-1 : ℝ) ^ m • iteratedDeriv m (eulerPoly h i) (1 - 0) :=
    congrFun (iteratedDeriv_comp_const_sub m (eulerPoly h i) 1) 0
  have heq : (fun t : ℝ => eulerPoly h i (1 - t)) = eulerPoly i h := by
    funext t; unfold eulerPoly; ring
  rw [heq, sub_zero, smul_eq_mul, iteratedDeriv_eulerPoly_zero hm] at hsym
  exact (mul_eq_zero.mp hsym.symm).resolve_left (pow_ne_zero m (by norm_num))

/-- `m`-fold integration by parts in `x` on `[0, 1]` for `eulerPoly h i` (`m ≤ e ≤ min(h, i)`). -/
theorem ibp_eulerPoly_step {h i e : ℕ} (heh : e ≤ h) (hei : e ≤ i)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∀ m : ℕ, m ≤ e →
      ∫ x in (0 : ℝ)..1, iteratedDeriv e (eulerPoly h i) x * invKernelDeriv y 0 x =
        (-1 : ℝ) ^ m *
          ∫ x in (0 : ℝ)..1, iteratedDeriv (e - m) (eulerPoly h i) x * invKernelDeriv y m x := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_le : m ≤ e := Nat.le_of_succ_le hm
    have hsub_lt : e - (m + 1) < e := by omega
    have hsub_succ : e - m = (e - (m + 1)) + 1 := by omega
    rw [ih hm_le]
    let u : ℝ → ℝ := iteratedDeriv (e - (m + 1)) (eulerPoly h i)
    let u' : ℝ → ℝ := iteratedDeriv (e - m) (eulerPoly h i)
    have hu_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
      intro x _
      have hcd : ContDiff ℝ (e - (m + 1) + 1) (eulerPoly h i) :=
        eulerPoly_contDiff h i (e - (m + 1) + 1)
      have hdiff : DifferentiableAt ℝ u x :=
        (hcd.differentiable_iteratedDeriv' (e - (m + 1))).differentiableAt
      have hd := hdiff.hasDerivAt
      have hdu : deriv u x = u' x := by simp only [u, u', hsub_succ, iteratedDeriv_succ]
      rwa [hdu] at hd
    have hv_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (invKernelDeriv y m) (invKernelDeriv y (m + 1) x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact hasDerivAt_invKernelDeriv y m (by nlinarith [hx.1, hx.2] : 1 - x * y ≠ 0)
    have hu'_int : IntervalIntegrable u' volume 0 1 :=
      ((eulerPoly_contDiff h i (e - m)).continuous_iteratedDeriv' (e - m)).intervalIntegrable 0 1
    have hv'_int : IntervalIntegrable (invKernelDeriv y (m + 1)) volume 0 1 :=
      (continuousOn_invKernelDeriv hy0 hy1 (m + 1)).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_deriv hu_deriv hv'_int hu'_int
    have hu1 : u 1 = 0 := iteratedDeriv_eulerPoly_one (by omega)
    have hu0 : u 0 = 0 := iteratedDeriv_eulerPoly_zero (by omega)
    have hcomm1 : ∫ x in (0 : ℝ)..1, u' x * invKernelDeriv y m x =
        ∫ x in (0 : ℝ)..1, invKernelDeriv y m x * u' x :=
      intervalIntegral.integral_congr fun x _ => mul_comm _ _
    have hcomm2 : ∫ x in (0 : ℝ)..1, invKernelDeriv y (m + 1) x * u x =
        ∫ x in (0 : ℝ)..1, u x * invKernelDeriv y (m + 1) x :=
      intervalIntegral.integral_congr fun x _ => mul_comm _ _
    rw [hcomm1, hibp, hu1, hu0, mul_zero, mul_zero, sub_zero, zero_sub, hcomm2, pow_succ]
    ring

/-- Full `e`-fold IBP identity in `x` for fixed `y ∈ [0, 1)`. -/
theorem integral_eulerDeriv_div_eq {h i e : ℕ} (heh : e ≤ h) (hei : e ≤ i)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∫ x in (0 : ℝ)..1,
        (∑ a ∈ Finset.range (i + 1), (eulerDerivCoeff h i e a : ℝ) * x ^ (h - e + a)) /
          (1 - x * y) =
      (-1 : ℝ) ^ e *
        ∫ x in (0 : ℝ)..1, x ^ h * (1 - x) ^ i * y ^ e / (1 - x * y) ^ (e + 1) := by
  have hibp := ibp_eulerPoly_step heh hei hy0 hy1 e le_rfl
  simp only [Nat.sub_self, iteratedDeriv_zero] at hibp
  have hfac_ne : (e.factorial : ℝ) ≠ 0 := by positivity
  have hlhs : ∫ x in (0 : ℝ)..1, iteratedDeriv e (eulerPoly h i) x * invKernelDeriv y 0 x =
      (e.factorial : ℝ) *
        ∫ x in (0 : ℝ)..1,
          (∑ a ∈ Finset.range (i + 1), (eulerDerivCoeff h i e a : ℝ) * x ^ (h - e + a)) /
            (1 - x * y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold invKernelDeriv
    rw [← factorial_mul_eulerDeriv_eval heh x]
    simp only [Nat.factorial_zero, pow_zero, zero_add, pow_one, Nat.cast_one, mul_one]
    ring
  have hrhs : ∫ x in (0 : ℝ)..1, eulerPoly h i x * invKernelDeriv y e x =
      (e.factorial : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ h * (1 - x) ^ i * y ^ e / (1 - x * y) ^ (e + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold eulerPoly invKernelDeriv
    ring
  rw [hlhs, hrhs] at hibp
  apply mul_left_cancel₀ hfac_ne
  linarith

/-- Pair weight `eulerDerivCoeff h i e a * (-1)^b * C(k, b)` in the IBP polynomial product. -/
def eulerPairWeight (h i _j k e a b : ℕ) : ℤ :=
  eulerDerivCoeff h i e a * ((-1 : ℤ) ^ b * (k.choose b : ℤ))

/-- Exact integer `ζ(2)`-coefficient `B(h, i, j, k, e)` for pure-IBP parameters (`e ≤ min(h, i, j)`). -/
def eulerRawB (h i j k e : ℕ) : ℤ :=
  (-1 : ℤ) ^ e *
    ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (k + 1),
      if h - e + a = j - e + b then eulerPairWeight h i j k e a b else 0

/-- Exact `lcmUpto(M)^2`-cleared integer numerator `P(h, i, j, k, e)` for `M = max (h+i-e) (j+k-e)`. -/
def eulerClearedP (h i j k e : ℕ) : ℤ :=
  -((-1 : ℤ) ^ e *
    ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (k + 1),
      eulerPairWeight h i j k e a b *
        clearedMonomialRatPart (max (h + i - e) (j + k - e)) (h - e + a) (j - e + b))

/-- **Pure-IBP Exact Linear Form Theorem (`e ≤ h`, `e ≤ i`, `e ≤ j`):**
With `M = max (h + i - e) (j + k - e)`,
`((lcmUpto M)^2 * eulerRawB) * zetaTwo - eulerClearedP = (lcmUpto M)^2 * eulerZeta2Integral`. -/
theorem euler_cleared_linear_form {h i j k e : ℕ} (heh : e ≤ h) (hei : e ≤ i) (hej : e ≤ j) :
    let M : ℕ := max (h + i - e) (j + k - e)
    (((lcmUpto M : ℤ) ^ 2 * eulerRawB h i j k e : ℤ) : ℝ) * zetaTwo -
        (eulerClearedP h i j k e : ℝ) =
      (lcmUpto M : ℝ) ^ 2 * eulerZeta2Integral h i j k e := by
  intro M
  have hconv : e ≤ i + k := by omega
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  let polyProd : ℝ × ℝ → ℝ := fun p =>
    (∑ a ∈ Finset.range (i + 1), (eulerDerivCoeff h i e a : ℝ) * p.1 ^ (h - e + a)) *
      (p.2 ^ (j - e) * (1 - p.2) ^ k) / (1 - p.1 * p.2)
  have hexpand : polyProd = fun p : ℝ × ℝ =>
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (k + 1),
        (eulerPairWeight h i j k e a b : ℝ) *
          (p.1 ^ (h - e + a) * p.2 ^ (j - e + b) / (1 - p.1 * p.2)) := by
    funext p
    simp only [polyProd]
    have h1y : (1 - p.2) ^ k =
        ∑ b ∈ Finset.range (k + 1), (-1 : ℝ) ^ b * (k.choose b : ℝ) * p.2 ^ b := by
      have h' := add_pow (-p.2) (1 : ℝ) k
      rw [add_comm, ← sub_eq_add_neg] at h'
      rw [h']
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    rw [h1y, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold eulerPairWeight
    push_cast
    rw [pow_add]
    ring
  have hint_poly : IntegrableOn polyProd unitSquare := by
    rw [hexpand]
    exact integrableOn_finset_sum _ fun a _ =>
      integrableOn_finset_sum _ fun b _ => (integrableOn_monomial_div_unitSquare _ _).const_mul _
  -- Step 1: `(-1)^e * eulerZeta2Integral = ∫ x, ∫ y, polyProd (x, y)`
  have hibp2d : (-1 : ℝ) ^ e * eulerZeta2Integral h i j k e =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, polyProd (x, y) := by
    have hswap1 : eulerZeta2Integral h i j k e =
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
          x ^ h * (1 - x) ^ i * y ^ j * (1 - y) ^ k / (1 - x * y) ^ (e + 1) := by
      unfold eulerZeta2Integral
      refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
      rw [Set.uIoc_of_le hle]
      exact integrableOn_eulerIntegrand hconv
    have hswap2 : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, polyProd (x, y) =
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, polyProd (x, y) := by
      refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
      rw [Set.uIoc_of_le hle]
      exact hint_poly
    rw [hswap1, hswap2, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with y hy
    have hleft : (-1 : ℝ) ^ e *
        ∫ x in (0 : ℝ)..1, x ^ h * (1 - x) ^ i * y ^ j * (1 - y) ^ k / (1 - x * y) ^ (e + 1) =
        (y ^ (j - e) * (1 - y) ^ k) *
          ((-1 : ℝ) ^ e *
            ∫ x in (0 : ℝ)..1, x ^ h * (1 - x) ^ i * y ^ e / (1 - x * y) ^ (e + 1)) := by
      rw [← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ e),
        ← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ e),
        ← intervalIntegral.integral_const_mul (y ^ (j - e) * (1 - y) ^ k)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hyj : y ^ (j - e) * y ^ e = y ^ j := by rw [← pow_add, Nat.sub_add_cancel hej]
      calc (-1 : ℝ) ^ e * (x ^ h * (1 - x) ^ i * y ^ j * (1 - y) ^ k / (1 - x * y) ^ (e + 1))
          = (-1 : ℝ) ^ e * (x ^ h * (1 - x) ^ i * (y ^ (j - e) * y ^ e) * (1 - y) ^ k /
              (1 - x * y) ^ (e + 1)) := by rw [hyj]
        _ = y ^ (j - e) * (1 - y) ^ k *
              ((-1 : ℝ) ^ e * (x ^ h * (1 - x) ^ i * y ^ e / (1 - x * y) ^ (e + 1))) := by ring
    have hright : ∫ x in (0 : ℝ)..1, polyProd (x, y) =
        (y ^ (j - e) * (1 - y) ^ k) *
          ∫ x in (0 : ℝ)..1,
            (∑ a ∈ Finset.range (i + 1), (eulerDerivCoeff h i e a : ℝ) * x ^ (h - e + a)) /
              (1 - x * y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [polyProd]; ring
    rw [hleft, hright, integral_eulerDeriv_div_eq heh hei hy.1.le hy.2]
  -- Step 2: Expand `∫ x, ∫ y, polyProd (x, y)` into monomial double integrals
  have hsum_int : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, polyProd (x, y) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (k + 1),
        (eulerPairWeight h i j k e a b : ℝ) *
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            x ^ (h - e + a) * y ^ (j - e + b) / (1 - x * y)) := by
    have hset_lhs : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, polyProd (x, y) =
        ∫ p in unitSquare, polyProd p := by
      simp_rw [intervalIntegral.integral_of_le hle]
      unfold unitSquare; rw [Measure.volume_eq_prod]
      exact (setIntegral_prod polyProd
        (by rw [← Measure.volume_eq_prod]; exact hint_poly)).symm
    have hset_mon : ∀ r s : ℕ,
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y) =
        ∫ p in unitSquare, p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2) := fun r s => by
      simp_rw [intervalIntegral.integral_of_le hle]
      unfold unitSquare; rw [Measure.volume_eq_prod]
      exact (setIntegral_prod (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2))
        (by rw [← Measure.volume_eq_prod]; exact integrableOn_monomial_div_unitSquare r s)).symm
    rw [hset_lhs, hexpand]
    simp_rw [hset_mon]
    rw [setIntegral_finset_sum _ fun a _ =>
      integrableOn_finset_sum _ fun b _ => (integrableOn_monomial_div_unitSquare _ _).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [setIntegral_finset_sum _ fun b _ => (integrableOn_monomial_div_unitSquare _ _).const_mul _]
    refine Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  -- Step 3: Clear with `(-1)^e * (lcmUpto M)^2`
  have hsign_sq : (-1 : ℝ) ^ e * (-1 : ℝ) ^ e = 1 := by rw [← mul_pow]; norm_num
  have hmul := congrArg (fun t : ℝ => (-1 : ℝ) ^ e * (lcmUpto M : ℝ) ^ 2 * t) (hibp2d.trans hsum_int)
  have hlhs_simp : (-1 : ℝ) ^ e * (lcmUpto M : ℝ) ^ 2 *
      ((-1 : ℝ) ^ e * eulerZeta2Integral h i j k e) =
      (lcmUpto M : ℝ) ^ 2 * eulerZeta2Integral h i j k e := by
    calc (-1 : ℝ) ^ e * (lcmUpto M : ℝ) ^ 2 * ((-1 : ℝ) ^ e * eulerZeta2Integral h i j k e)
        = ((-1 : ℝ) ^ e * (-1 : ℝ) ^ e) * ((lcmUpto M : ℝ) ^ 2 * eulerZeta2Integral h i j k e) := by
          ring
      _ = (lcmUpto M : ℝ) ^ 2 * eulerZeta2Integral h i j k e := by rw [hsign_sq, one_mul]
  rw [hlhs_simp] at hmul
  rw [hmul, mul_assoc, Finset.mul_sum]
  have hclear_sum :
      ∑ a ∈ Finset.range (i + 1), (lcmUpto M : ℝ) ^ 2 *
        ∑ b ∈ Finset.range (k + 1),
          (eulerPairWeight h i j k e a b : ℝ) *
            (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
              x ^ (h - e + a) * y ^ (j - e + b) / (1 - x * y)) =
      (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (k + 1),
        (if h - e + a = j - e + b then (eulerPairWeight h i j k e a b : ℝ) else 0)) *
          ((lcmUpto M : ℝ) ^ 2 * zetaTwo) +
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (k + 1),
        (eulerPairWeight h i j k e a b : ℝ) *
          (clearedMonomialRatPart M (h - e + a) (j - e + b) : ℝ) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hrM : h - e + a ≤ M := le_trans (by omega) (le_max_left _ _)
    have hsM : j - e + b ≤ M := le_trans (by omega) (le_max_right _ _)
    have hcl := lcmUpto_sq_mul_monomial_integral hrM hsM
    calc (lcmUpto M : ℝ) ^ 2 *
          ((eulerPairWeight h i j k e a b : ℝ) *
            (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
              x ^ (h - e + a) * y ^ (j - e + b) / (1 - x * y)))
        = (eulerPairWeight h i j k e a b : ℝ) *
          ((lcmUpto M : ℝ) ^ 2 *
            (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
              x ^ (h - e + a) * y ^ (j - e + b) / (1 - x * y))) := by ring
      _ = (eulerPairWeight h i j k e a b : ℝ) *
          ((if h - e + a = j - e + b then (lcmUpto M : ℝ) ^ 2 * zetaTwo else 0) +
            (clearedMonomialRatPart M (h - e + a) (j - e + b) : ℝ)) := by rw [hcl]
      _ = (if h - e + a = j - e + b then (eulerPairWeight h i j k e a b : ℝ) else 0) *
            ((lcmUpto M : ℝ) ^ 2 * zetaTwo) +
          (eulerPairWeight h i j k e a b : ℝ) *
            (clearedMonomialRatPart M (h - e + a) (j - e + b) : ℝ) := by
          split_ifs <;> ring
  rw [hclear_sum]
  unfold eulerRawB eulerClearedP
  push_cast
  have hite : ∀ a b : ℕ,
      (if h - e + a = j - e + b then (eulerPairWeight h i j k e a b : ℝ) else 0) =
      (((if h - e + a = j - e + b then eulerPairWeight h i j k e a b else 0 : ℤ)) : ℝ) := by
    intro a b; split_ifs <;> simp
  simp_rw [hite]
  ring

/-- **Single-Sign Binomial Formula for `eulerRawB` (`e ≤ h ≤ j`):**
`eulerRawB h i j k e = (-1)^(e + j - h) * ∑ b ∈ range (k + 1), C(i, j - h + b) * C(j + b, e) * C(k, b)`. -/
theorem eulerRawB_eq_single_sum {h i j k e : ℕ} (heh : e ≤ h) (hhj : h ≤ j) :
    eulerRawB h i j k e =
      (-1 : ℤ) ^ (e + (j - h)) *
        ∑ b ∈ Finset.range (k + 1),
          ((i.choose (j - h + b) * (j + b).choose e * k.choose b : ℕ) : ℤ) := by
  unfold eulerRawB
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcond : ∀ a : ℕ, (h - e + a = j - e + b) ↔ a = j - h + b := fun a => by omega
  simp_rw [hcond]
  rw [Finset.sum_ite_eq' (Finset.range (i + 1)) (j - h + b)]
  by_cases hmem : j - h + b ∈ Finset.range (i + 1)
  · simp only [hmem, ↓reduceIte]
    unfold eulerPairWeight eulerDerivCoeff
    have hidx : h + (j - h + b) = j + b := by omega
    rw [hidx]
    have hsign : (-1 : ℤ) ^ e * ((-1 : ℤ) ^ (j - h + b) * (-1 : ℤ) ^ b) =
        (-1 : ℤ) ^ (e + (j - h)) := by
      rw [pow_add (-1 : ℤ) (j - h) b, mul_assoc ((-1 : ℤ) ^ (j - h)), ← mul_pow,
        show (-1 : ℤ) * (-1 : ℤ) = 1 by norm_num, one_pow, mul_one, ← pow_add]
    push_cast
    calc (-1 : ℤ) ^ e *
          ((-1 : ℤ) ^ (j - h + b) * (i.choose (j - h + b) : ℤ) * ((j + b).choose e : ℤ) *
            ((-1 : ℤ) ^ b * (k.choose b : ℤ)))
        = ((-1 : ℤ) ^ e * ((-1 : ℤ) ^ (j - h + b) * (-1 : ℤ) ^ b)) *
            ((i.choose (j - h + b) : ℤ) * ((j + b).choose e : ℤ) * (k.choose b : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (e + (j - h)) *
            ((i.choose (j - h + b) : ℤ) * ((j + b).choose e : ℤ) * (k.choose b : ℤ)) := by
          rw [hsign]
  · simp only [hmem, ↓reduceIte, mul_zero]
    rw [Finset.mem_range] at hmem
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-! ## Section 4: Universal Legendre `p`-Adic Prime-Window Divisibility from `S_5` Identities -/

/-- **Elementary Legendre Valuation Below `p²`:**
If `p` is prime and `m < p²`, then `m.factorial.factorization p = m / p`. -/
theorem factorization_factorial_of_lt_sq {p m : ℕ} (hp : Nat.Prime p) (hm : m < p ^ 2) :
    m.factorial.factorization p = m / p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, ih (by omega)]
    by_cases hd : p ∣ m + 1
    · have hnot2 : ¬ (p ^ 2 ∣ m + 1) := fun h2 => by
        have := Nat.le_of_dvd (Nat.succ_pos m) h2; omega
      have hfac1 : (m + 1).factorization p = 1 := by
        have hge : 1 ≤ (m + 1).factorization p := by
          have := (Nat.factorization_le_iff_dvd hp.ne_zero (Nat.succ_ne_zero m)).mpr hd p
          rwa [hp.factorization_self] at this
        have hlt : (m + 1).factorization p < 2 := by
          by_contra h2
          push Not at h2
          exact hnot2 ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)).mpr h2)
        omega
      have hdiv : (m + 1) / p = m / p + 1 := by
        obtain ⟨q, hq⟩ := hd
        have hqpos : 1 ≤ q := by
          rcases q with _ | q
          · simp at hq
          · omega
        have hm_eq : m = p * (q - 1) + (p - 1) := by
          have hp1 : 1 ≤ p := hp.one_le
          zify [hp1, hqpos] at hq ⊢; linarith
        have hdiv1 : (m + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp.pos]
        have hdiv2 : m / p = q - 1 := by
          conv_lhs => rw [hm_eq]
          rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega : p - 1 < p), add_zero]
        omega
      rw [hfac1, hdiv]
      omega
    · have hfac0 : (m + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
      have hdiv : m / p = (m + 1) / p := by
        have hrem : (m + 1) % p ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
        have h1 : m + 1 = p * ((m + 1) / p) + (m + 1) % p := (Nat.div_add_mod (m + 1) p).symm
        have hm_eq : m = p * ((m + 1) / p) + ((m + 1) % p - 1) := by omega
        have hlt : (m + 1) % p - 1 < p := by
          have := Nat.mod_lt (m + 1) hp.pos; omega
        conv_lhs => rw [hm_eq]
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
      rw [hfac0, zero_add, hdiv]

/-- Exact `lcmUpto` valuation `= 1` for every prime `p` with `p ≤ M < p²` (PNT-free). -/
theorem factorization_lcmUpto_of_le_of_lt_sq {p M : ℕ} (hp : Nat.Prime p)
    (hpM : p ≤ M) (hsq : M < p ^ 2) :
    (lcmUpto M).factorization p = 1 := by
  change (Nat.lcmUpto M).factorization p = 1
  rw [Nat.factorization_lcmUpto M hp]
  have hMne : M ≠ 0 := (lt_of_lt_of_le hp.pos hpM).ne'
  have h1 : 1 ≤ Nat.log p M := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpM)
  have h2 : Nat.log p M < 2 := Nat.log_lt_of_lt_pow hMne hsq
  omega

/-- **Universal `S_5` Prime-Power Divisibility Theorem:**
Given two cleared `ζ(2)` linear forms linked by an exact factorial identity `D_f * I_0 = N_f * I_1`,
any prime `p` with `p ≤ M_0`, `M_1 < p²`, and `v_p(D_f) + r ≤ v_p(N_f)` satisfies
`p^r ∣ P_0` and `p^r ∣ (lcmUpto M_0)^2 * B_0`! -/
theorem s5_prime_pow_dvd_cleared_pair {M0 M1 D_f N_f p r : ℕ} {B0 P0 B1 P1 : ℤ} {I0 I1 : ℝ}
    (hM : M0 ≤ M1)
    (hDf : 0 < D_f)
    (hNf : 0 < N_f)
    (hform0 : (((lcmUpto M0 : ℤ) ^ 2 * B0 : ℤ) : ℝ) * zetaTwo - (P0 : ℝ) =
      (lcmUpto M0 : ℝ) ^ 2 * I0)
    (hform1 : (((lcmUpto M1 : ℤ) ^ 2 * B1 : ℤ) : ℝ) * zetaTwo - (P1 : ℝ) =
      (lcmUpto M1 : ℝ) ^ 2 * I1)
    (hrel : (D_f : ℝ) * I0 = (N_f : ℝ) * I1)
    (hp : Nat.Prime p)
    (hpM0 : p ≤ M0)
    (hsqM1 : M1 < p ^ 2)
    (hval : D_f.factorization p + r ≤ N_f.factorization p) :
    ((p ^ r : ℕ) : ℤ) ∣ P0 ∧ ((p ^ r : ℕ) : ℤ) ∣ ((lcmUpto M0 : ℤ) ^ 2 * B0) := by
  -- Step 1: Extract exact integer identities via `beukers_irrational_zeta_two`
  have hlin :
      (((D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * ((lcmUpto M0 : ℤ) ^ 2 * B0) -
        (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * ((lcmUpto M1 : ℤ) ^ 2 * B1) : ℤ) : ℝ) * zetaTwo =
      (((D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * P0 -
        (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * P1 : ℤ) : ℝ) := by
    push_cast at hform0 hform1 ⊢
    linear_combination (D_f : ℝ) * (lcmUpto M1 : ℝ) ^ 2 * hform0 -
      (N_f : ℝ) * (lcmUpto M0 : ℝ) ^ 2 * hform1 +
      (lcmUpto M0 : ℝ) ^ 2 * (lcmUpto M1 : ℝ) ^ 2 * hrel
  have hB_eq_scaled :
      (D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * ((lcmUpto M0 : ℤ) ^ 2 * B0) =
        (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * ((lcmUpto M1 : ℤ) ^ 2 * B1) := by
    by_contra hne
    have hsub_ne : (D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * ((lcmUpto M0 : ℤ) ^ 2 * B0) -
        (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * ((lcmUpto M1 : ℤ) ^ 2 * B1) ≠ 0 := sub_ne_zero.mpr hne
    have hsub_neR :
        (((D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * ((lcmUpto M0 : ℤ) ^ 2 * B0) -
          (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * ((lcmUpto M1 : ℤ) ^ 2 * B1) : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast hsub_ne
    refine beukers_irrational_zeta_two
      ⟨(((D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * P0 - (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * P1 : ℤ) : ℚ) /
        (((D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * ((lcmUpto M0 : ℤ) ^ 2 * B0) -
          (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * ((lcmUpto M1 : ℤ) ^ 2 * B1) : ℤ) : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hsub_neR]
    linarith
  have hP_eq :
      (D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * P0 = (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * P1 := by
    rw [hB_eq_scaled, sub_self, Int.cast_zero, zero_mul] at hlin
    have h0 : ((D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * P0 -
        (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * P1 : ℤ) = 0 := by
      exact_mod_cast hlin.symm
    linarith
  -- Step 2: `lcmUpto M0` and `lcmUpto M1` have the same `p`-adic valuation `= 1`
  have hL0_pos : 0 < lcmUpto M0 := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos M0
  have hL1_pos : 0 < lcmUpto M1 := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos M1
  have hL0_fac : (lcmUpto M0).factorization p = 1 :=
    factorization_lcmUpto_of_le_of_lt_sq hp hpM0 (lt_of_le_of_lt hM hsqM1)
  have hL1_fac : (lcmUpto M1).factorization p = 1 :=
    factorization_lcmUpto_of_le_of_lt_sq hp (le_trans hpM0 hM) hsqM1
  -- Step 3: Helper deducing `p^r ∣ z` from `D_f * L1^2 * z = N_f * L0^2 * w`
  have hdvd_of_rel : ∀ z w : ℤ,
      (D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 * z = (N_f : ℤ) * (lcmUpto M0 : ℤ) ^ 2 * w →
      ((p ^ r : ℕ) : ℤ) ∣ z := by
    intro z w heq
    by_cases hz : z = 0
    · subst hz; exact dvd_zero _
    · have hw : w ≠ 0 := by
        intro hw0
        rw [hw0, mul_zero] at heq
        have hpos_coef : (D_f : ℤ) * (lcmUpto M1 : ℤ) ^ 2 ≠ 0 := by positivity
        exact hz ((mul_eq_zero.mp heq).resolve_left hpos_coef)
      have hnat : D_f * (lcmUpto M1) ^ 2 * z.natAbs = N_f * (lcmUpto M0) ^ 2 * w.natAbs := by
        have h := congrArg Int.natAbs heq
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h
      have hfac := congrArg (fun t : ℕ => t.factorization p) hnat
      rw [Nat.factorization_mul (by positivity) (Int.natAbs_ne_zero.mpr hz),
        Nat.factorization_mul hDf.ne' (by positivity),
        Nat.factorization_mul (by positivity) (Int.natAbs_ne_zero.mpr hw),
        Nat.factorization_mul hNf.ne' (by positivity),
        Nat.factorization_pow, Nat.factorization_pow] at hfac
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hL0_fac, hL1_fac] at hfac
      have hrle : r ≤ z.natAbs.factorization p := by omega
      have hndvd : p ^ r ∣ z.natAbs :=
        (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)).mpr hrle
      exact Int.natCast_dvd.mpr hndvd
  exact ⟨hdvd_of_rel P0 P1 hP_eq,
    hdvd_of_rel ((lcmUpto M0 : ℤ) ^ 2 * B0) ((lcmUpto M1 : ℤ) ^ 2 * B1) hB_eq_scaled⟩

/-! ## Section 5: The `S_5`-Optimal `(6, 8, 7, 8, 5)` Integral, 7 Orbit Identities, Kernel & Binomial Bounds, and Monotonicity Wronskian -/

/-- Base asymmetric Euler–Beukers integral for the Rhin–Viola `S_5` pairwise-sum tuple
`(2, 3, 4, 5, 6)`, namely `(h, i, j, k, e) = (6n, 8n, 7n, 8n, 5n)`. -/
noncomputable def rvI (n : ℕ) : ℝ :=
  eulerZeta2Integral (6 * n) (8 * n) (7 * n) (8 * n) (5 * n)

/-- Raw integer `ζ(2)` coefficient of `rvI n`. -/
def rvB (n : ℕ) : ℤ :=
  eulerRawB (6 * n) (8 * n) (7 * n) (8 * n) (5 * n)

/-- Explicit positive `ℕ` binomial sum for `rvB n`. -/
def rvBNat (n : ℕ) : ℕ :=
  ∑ b ∈ Finset.range (7 * n + 1),
    (8 * n).choose (n + b) * (7 * n + b).choose (5 * n) * (8 * n).choose b

/-- Base `lcmUpto (10n)^2`-cleared numerator `P_0(n)` of `rvI n`. -/
def rvP0 (n : ℕ) : ℤ :=
  eulerClearedP (6 * n) (8 * n) (7 * n) (8 * n) (5 * n)

/-- Base `lcmUpto (10n)^2`-cleared denominator `Q_0(n) = lcmUpto(10n)^2 * rvB(n)` of `rvI n`. -/
def rvQ0 (n : ℕ) : ℤ :=
  (lcmUpto (10 * n) : ℤ) ^ 2 * rvB n

theorem rvI_pos (n : ℕ) : 0 < rvI n :=
  eulerZeta2Integral_pos (by omega)

theorem rvI_zero : rvI 0 = zetaTwo := by
  simp only [rvI, mul_zero]
  rw [eulerZeta2Integral_eq_tsum (by omega)]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, div_one, one_mul]
  unfold zetaTwo
  refine tsum_congr fun m => ?_
  unfold eulerSeriesTerm
  simp only [add_zero, Nat.factorial_succ]
  push_cast
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hm, hm1]

theorem rv_base_linear_form (n : ℕ) :
    (rvQ0 n : ℝ) * zetaTwo - (rvP0 n : ℝ) = (lcmUpto (10 * n) : ℝ) ^ 2 * rvI n := by
  have h := euler_cleared_linear_form (h := 6 * n) (i := 8 * n) (j := 7 * n) (k := 8 * n)
    (e := 5 * n) (by omega) (by omega) (by omega)
  dsimp only at h
  rw [show max (6 * n + 8 * n - 5 * n) (7 * n + 8 * n - 5 * n) = 10 * n by omega] at h
  simpa only [rvQ0, rvP0, rvB, rvI, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h

/-! ### The 7 Active `S_5` Orbit Identities (`st1`–`st7`) from `st0 = (6n, 8n, 7n, 8n, 5n)` -/

/-- `S_5` orbit state `st1 = (8n, 9n, 11n, 5n, 7n)` (`M_1 = 10n`):
`((5n)! (9n)!) * rvI n = ((6n)! (8n)!) * I(8n, 9n, 11n, 5n, 7n)`. -/
theorem rvI_eq_st1 (n : ℕ) :
    (((5 * n).factorial * (9 * n).factorial : ℕ) : ℝ) * rvI n =
      (((6 * n).factorial * (8 * n).factorial : ℕ) : ℝ) *
        eulerZeta2Integral (8 * n) (9 * n) (11 * n) (5 * n) (7 * n) := by
  have s1 : rvI n = eulerZeta2Integral (7 * n) (8 * n) (6 * n) (8 * n) (5 * n) :=
    eulerZeta2Integral_tau (by omega)
  have s2 : eulerZeta2Integral (7 * n) (8 * n) (6 * n) (8 * n) (5 * n) =
      eulerZeta2Integral (8 * n) (7 * n) (6 * n) (11 * n) (10 * n) := by
    simpa [show 8 * n + 8 * n - 5 * n = 11 * n by omega,
      show 7 * n + 8 * n - 5 * n = 10 * n by omega] using
      eulerZeta2Integral_sigma (h := 7 * n) (i := 8 * n) (j := 6 * n) (k := 8 * n) (e := 5 * n)
        (by omega) (by omega)
  have s3 : eulerZeta2Integral (8 * n) (7 * n) (6 * n) (11 * n) (10 * n) =
      eulerZeta2Integral (6 * n) (11 * n) (8 * n) (7 * n) (10 * n) :=
    eulerZeta2Integral_tau (by omega)
  have s4 : eulerZeta2Integral (6 * n) (11 * n) (8 * n) (7 * n) (10 * n) =
      eulerZeta2Integral (11 * n) (6 * n) (8 * n) (8 * n) (7 * n) := by
    simpa [show 11 * n + 7 * n - 10 * n = 8 * n by omega,
      show 6 * n + 11 * n - 10 * n = 7 * n by omega] using
      eulerZeta2Integral_sigma (h := 6 * n) (i := 11 * n) (j := 8 * n) (k := 7 * n) (e := 10 * n)
        (by omega) (by omega)
  have s5 := eulerZeta2Integral_swap_hj (h := 11 * n) (i := 6 * n) (j := 8 * n) (k := 8 * n)
    (e := 7 * n) (by omega) (by omega) (by omega)
  rw [show 11 * n + 6 * n - 8 * n = 9 * n by omega,
    show 8 * n + 8 * n - 11 * n = 5 * n by omega] at s5
  rw [s1, s2, s3, s4]
  push_cast
  linear_combination s5

/-- `S_5` orbit state `st2 = (9n, 9n, 11n, 5n, 8n)` (`M_1 = 10n`):
`((5n)! (9n)! (9n)!) * rvI n = ((7n)! (8n)! (8n)!) * I(9n, 9n, 11n, 5n, 8n)`. -/
theorem rvI_eq_st2 (n : ℕ) :
    (((5 * n).factorial * (9 * n).factorial * (9 * n).factorial : ℕ) : ℝ) * rvI n =
      (((7 * n).factorial * (8 * n).factorial * (8 * n).factorial : ℕ) : ℝ) *
        eulerZeta2Integral (9 * n) (9 * n) (11 * n) (5 * n) (8 * n) := by
  have s1 : rvI n = eulerZeta2Integral (8 * n) (6 * n) (7 * n) (11 * n) (9 * n) := by
    simpa [rvI, show 8 * n + 8 * n - 5 * n = 11 * n by omega,
      show 6 * n + 8 * n - 5 * n = 9 * n by omega] using
      eulerZeta2Integral_sigma (h := 6 * n) (i := 8 * n) (j := 7 * n) (k := 8 * n) (e := 5 * n)
        (by omega) (by omega)
  have s2 : eulerZeta2Integral (8 * n) (6 * n) (7 * n) (11 * n) (9 * n) =
      eulerZeta2Integral (7 * n) (11 * n) (8 * n) (6 * n) (9 * n) :=
    eulerZeta2Integral_tau (by omega)
  have s3 : eulerZeta2Integral (7 * n) (11 * n) (8 * n) (6 * n) (9 * n) =
      eulerZeta2Integral (11 * n) (7 * n) (8 * n) (8 * n) (9 * n) := by
    simpa [show 11 * n + 6 * n - 9 * n = 8 * n by omega,
      show 7 * n + 11 * n - 9 * n = 9 * n by omega] using
      eulerZeta2Integral_sigma (h := 7 * n) (i := 11 * n) (j := 8 * n) (k := 6 * n) (e := 9 * n)
        (by omega) (by omega)
  have s4 := eulerZeta2Integral_swap_eh (h := 11 * n) (i := 7 * n) (j := 8 * n) (k := 8 * n)
    (e := 9 * n) (by omega) (by omega)
  rw [show 11 * n + 7 * n - 9 * n = 9 * n by omega] at s4
  have s5 := eulerZeta2Integral_swap_ej (h := 9 * n) (i := 9 * n) (j := 8 * n) (k := 8 * n)
    (e := 11 * n) (by omega) (by omega)
  rw [show 8 * n + 8 * n - 11 * n = 5 * n by omega] at s5
  rw [s1, s2, s3]
  apply mul_left_cancel₀ (by positivity : ((11 * n).factorial : ℝ) ≠ 0)
  push_cast
  linear_combination ((11 * n).factorial : ℝ) * ((5 * n).factorial : ℝ) * s4 +
    ((7 * n).factorial : ℝ) * ((11 * n).factorial : ℝ) * s5

/-- `S_5` orbit state `st3 = (7n, 7n, 6n, 9n, 5n)` (`M_1 = 10n`):
`((7n)! (9n)!) * rvI n = ((8n)! (8n)!) * I(7n, 7n, 6n, 9n, 5n)`. -/
theorem rvI_eq_st3 (n : ℕ) :
    (((7 * n).factorial * (9 * n).factorial : ℕ) : ℝ) * rvI n =
      (((8 * n).factorial * (8 * n).factorial : ℕ) : ℝ) *
        eulerZeta2Integral (7 * n) (7 * n) (6 * n) (9 * n) (5 * n) := by
  have s1 := eulerZeta2Integral_swap_hj (h := 6 * n) (i := 8 * n) (j := 7 * n) (k := 8 * n)
    (e := 5 * n) (by omega) (by omega) (by omega)
  rw [show 6 * n + 8 * n - 7 * n = 7 * n by omega,
    show 7 * n + 8 * n - 6 * n = 9 * n by omega] at s1
  unfold rvI
  push_cast
  linear_combination s1

/-- `S_5` orbit state `st4 = (8n, 9n, 10n, 5n, 6n)` (`M_1 = 11n`):
`((5n)! (9n)! (10n)!) * rvI n = ((6n)! (7n)! (11n)!) * I(8n, 9n, 10n, 5n, 6n)`. -/
theorem rvI_eq_st4 (n : ℕ) :
    (((5 * n).factorial * (9 * n).factorial * (10 * n).factorial : ℕ) : ℝ) * rvI n =
      (((6 * n).factorial * (7 * n).factorial * (11 * n).factorial : ℕ) : ℝ) *
        eulerZeta2Integral (8 * n) (9 * n) (10 * n) (5 * n) (6 * n) := by
  have s1 : rvI n = eulerZeta2Integral (7 * n) (8 * n) (6 * n) (8 * n) (5 * n) :=
    eulerZeta2Integral_tau (by omega)
  have s2 : eulerZeta2Integral (7 * n) (8 * n) (6 * n) (8 * n) (5 * n) =
      eulerZeta2Integral (8 * n) (7 * n) (6 * n) (11 * n) (10 * n) := by
    simpa [show 8 * n + 8 * n - 5 * n = 11 * n by omega,
      show 7 * n + 8 * n - 5 * n = 10 * n by omega] using
      eulerZeta2Integral_sigma (h := 7 * n) (i := 8 * n) (j := 6 * n) (k := 8 * n) (e := 5 * n)
        (by omega) (by omega)
  have s3 := eulerZeta2Integral_swap_ej (h := 8 * n) (i := 7 * n) (j := 6 * n) (k := 11 * n)
    (e := 10 * n) (by omega) (by omega)
  rw [show 6 * n + 11 * n - 10 * n = 7 * n by omega] at s3
  have s4 := eulerZeta2Integral_swap_sum (h := 8 * n) (i := 7 * n) (j := 10 * n) (k := 7 * n)
    (e := 6 * n) (by omega) (by omega) (by omega)
  rw [show 10 * n + 7 * n - 8 * n = 9 * n by omega,
    show 8 * n + 7 * n - 10 * n = 5 * n by omega] at s4
  rw [s1, s2]
  apply mul_left_cancel₀ (by positivity : ((7 * n).factorial : ℝ) ≠ 0)
  push_cast
  linear_combination ((9 * n).factorial : ℝ) * ((5 * n).factorial : ℝ) * s3 +
    ((11 * n).factorial : ℝ) * ((6 * n).factorial : ℝ) * s4

/-- `S_5` orbit state `st5 = (9n, 9n, 10n, 5n, 7n)` (`M_1 = 11n`):
`((5n)! (9n)! (9n)! (10n)!) * rvI n = ((6n)! (8n)! (8n)! (11n)!) * I(9n, 9n, 10n, 5n, 7n)`. -/
theorem rvI_eq_st5 (n : ℕ) :
    (((5 * n).factorial * (9 * n).factorial * (9 * n).factorial * (10 * n).factorial : ℕ) : ℝ) *
        rvI n =
      (((6 * n).factorial * (8 * n).factorial * (8 * n).factorial * (11 * n).factorial : ℕ) : ℝ) *
        eulerZeta2Integral (9 * n) (9 * n) (10 * n) (5 * n) (7 * n) := by
  have s1 := eulerZeta2Integral_swap_sum (h := 6 * n) (i := 8 * n) (j := 7 * n) (k := 8 * n)
    (e := 5 * n) (by omega) (by omega) (by omega)
  rw [show 7 * n + 8 * n - 6 * n = 9 * n by omega,
    show 6 * n + 8 * n - 7 * n = 7 * n by omega] at s1
  have s2 : eulerZeta2Integral (6 * n) (9 * n) (7 * n) (7 * n) (5 * n) =
      eulerZeta2Integral (9 * n) (6 * n) (7 * n) (11 * n) (10 * n) := by
    simpa [show 9 * n + 7 * n - 5 * n = 11 * n by omega,
      show 6 * n + 9 * n - 5 * n = 10 * n by omega] using
      eulerZeta2Integral_sigma (h := 6 * n) (i := 9 * n) (j := 7 * n) (k := 7 * n) (e := 5 * n)
        (by omega) (by omega)
  have s3 := eulerZeta2Integral_swap_ej (h := 9 * n) (i := 6 * n) (j := 7 * n) (k := 11 * n)
    (e := 10 * n) (by omega) (by omega)
  rw [show 7 * n + 11 * n - 10 * n = 8 * n by omega] at s3
  have s4 := eulerZeta2Integral_swap_sum (h := 9 * n) (i := 6 * n) (j := 10 * n) (k := 8 * n)
    (e := 7 * n) (by omega) (by omega) (by omega)
  rw [show 10 * n + 8 * n - 9 * n = 9 * n by omega,
    show 9 * n + 6 * n - 10 * n = 5 * n by omega] at s4
  rw [s2] at s1
  unfold rvI
  apply mul_left_cancel₀ (by positivity : ((7 * n).factorial : ℝ) * ((8 * n).factorial : ℝ) ≠ 0)
  push_cast
  linear_combination
    ((10 * n).factorial : ℝ) * ((8 * n).factorial : ℝ) * ((9 * n).factorial : ℝ) *
      ((5 * n).factorial : ℝ) * s1 +
    ((8 * n).factorial : ℝ) * ((8 * n).factorial : ℝ) * ((9 * n).factorial : ℝ) *
      ((5 * n).factorial : ℝ) * s3 +
    ((8 * n).factorial : ℝ) * ((8 * n).factorial : ℝ) * ((11 * n).factorial : ℝ) *
      ((7 * n).factorial : ℝ) * s4

/-- `S_5` orbit state `st6 = (7n, 7n, 9n, 8n, 6n)` (`M_1 = 11n`):
`((7n)! (9n)! (9n)!) * rvI n = ((6n)! (8n)! (11n)!) * I(7n, 7n, 9n, 8n, 6n)`. -/
theorem rvI_eq_st6 (n : ℕ) :
    (((7 * n).factorial * (9 * n).factorial * (9 * n).factorial : ℕ) : ℝ) * rvI n =
      (((6 * n).factorial * (8 * n).factorial * (11 * n).factorial : ℕ) : ℝ) *
        eulerZeta2Integral (7 * n) (7 * n) (9 * n) (8 * n) (6 * n) := by
  have s1 := rvI_eq_st3 n
  have s2 : eulerZeta2Integral (7 * n) (7 * n) (6 * n) (9 * n) (5 * n) =
      eulerZeta2Integral (7 * n) (7 * n) (6 * n) (11 * n) (9 * n) := by
    simpa [show 7 * n + 9 * n - 5 * n = 11 * n by omega,
      show 7 * n + 7 * n - 5 * n = 9 * n by omega] using
      eulerZeta2Integral_sigma (h := 7 * n) (i := 7 * n) (j := 6 * n) (k := 9 * n) (e := 5 * n)
        (by omega) (by omega)
  have s3 := eulerZeta2Integral_swap_ej (h := 7 * n) (i := 7 * n) (j := 6 * n) (k := 11 * n)
    (e := 9 * n) (by omega) (by omega)
  rw [show 6 * n + 11 * n - 9 * n = 8 * n by omega] at s3
  rw [s2] at s1
  apply mul_left_cancel₀ (by positivity : ((8 * n).factorial : ℝ) ≠ 0)
  push_cast at s1 ⊢
  linear_combination ((9 * n).factorial : ℝ) * ((8 * n).factorial : ℝ) * s1 +
    ((8 * n).factorial : ℝ) * ((8 * n).factorial : ℝ) * s3

/-- `S_5` orbit state `st7 = (10n, 7n, 8n, 7n, 6n)` (`M_1 = 11n`):
`((7n)! (10n)!) * rvI n = ((6n)! (11n)!) * I(10n, 7n, 8n, 7n, 6n)`. -/
theorem rvI_eq_st7 (n : ℕ) :
    (((7 * n).factorial * (10 * n).factorial : ℕ) : ℝ) * rvI n =
      (((6 * n).factorial * (11 * n).factorial : ℕ) : ℝ) *
        eulerZeta2Integral (10 * n) (7 * n) (8 * n) (7 * n) (6 * n) := by
  have s1 : rvI n = eulerZeta2Integral (7 * n) (8 * n) (6 * n) (8 * n) (5 * n) :=
    eulerZeta2Integral_tau (by omega)
  have s2 : eulerZeta2Integral (7 * n) (8 * n) (6 * n) (8 * n) (5 * n) =
      eulerZeta2Integral (8 * n) (7 * n) (6 * n) (11 * n) (10 * n) := by
    simpa [show 8 * n + 8 * n - 5 * n = 11 * n by omega,
      show 7 * n + 8 * n - 5 * n = 10 * n by omega] using
      eulerZeta2Integral_sigma (h := 7 * n) (i := 8 * n) (j := 6 * n) (k := 8 * n) (e := 5 * n)
        (by omega) (by omega)
  have s3 : eulerZeta2Integral (8 * n) (7 * n) (6 * n) (11 * n) (10 * n) =
      eulerZeta2Integral (6 * n) (11 * n) (8 * n) (7 * n) (10 * n) :=
    eulerZeta2Integral_tau (by omega)
  have s4 := eulerZeta2Integral_swap_eh (h := 6 * n) (i := 11 * n) (j := 8 * n) (k := 7 * n)
    (e := 10 * n) (by omega) (by omega)
  rw [show 6 * n + 11 * n - 10 * n = 7 * n by omega] at s4
  rw [s1, s2, s3]
  push_cast
  linear_combination s4

/-! ### Exact `D = 2` SOS/AM-GM Kernel Bound (`27 / 3276800000`) & Decay of `rvI n` -/

/-- **Pure-Polynomial `D = 2` SOS/AM-GM Kernel Bound:**
For all `x, y ∈ [0, 1]`,
`x^6 (1 - x)^8 y^7 (1 - y)^8 ≤ (27 / 3276800000) * (1 - x * y)^5`
(`27 / 3276800000 = 3^3 / (2^20 * 5^5)`), proved without `MeanInequalities`. -/
theorem rv_kernel_bound {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x ^ 6 * (1 - x) ^ 8 * y ^ 7 * (1 - y) ^ 8 ≤
      ((27 : ℝ) / 3276800000) * (1 - x * y) ^ 5 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  set A : ℝ := (1 - x) * (1 - y)
  set B : ℝ := x * (1 - y)
  set C : ℝ := y * (1 - x)
  set S : ℝ := 1 - y
  have hA : 0 ≤ A := mul_nonneg h1x h1y
  have hB : 0 ≤ B := mul_nonneg hx0 h1y
  have hC : 0 ≤ C := mul_nonneg hy0 h1x
  have hS : 0 ≤ S := h1y
  have hSC : S + C = 1 - x * y := by simp only [S, C]; ring
  have h1xy : 0 ≤ 1 - x * y := by rw [← hSC]; exact add_nonneg hS hC
  have hxx : 4 * (x * (1 - x)) ≤ 1 := by nlinarith only [sq_nonneg (1 - 2 * x)]
  have hyy : 4 * (y * (1 - y)) ≤ 1 := by nlinarith only [sq_nonneg (1 - 2 * y)]
  have hAB : 4 * (A * B) ≤ S ^ 2 := by
    have hsq : 0 ≤ (A - B) ^ 2 := sq_nonneg (A - B)
    have hsum : A + B = S := by simp only [A, B, S]; ring
    nlinarith only [hsq, hsum]
  have hSC_sos : 3125 * S ^ 3 * C ^ 2 ≤ 108 * (S + C) ^ 5 := by
    have hdiff : ∀ s c : ℝ, 108 * (s + c) ^ 5 - 3125 * s ^ 3 * c ^ 2 =
        (2 * s - 3 * c) ^ 2 * (27 * s ^ 3 + 216 * s ^ 2 * c + 76 * s * c ^ 2 + 12 * c ^ 3) := by
      intro s c; ring
    have hpos : 0 ≤ (2 * S - 3 * C) ^ 2 *
        (27 * S ^ 3 + 216 * S ^ 2 * C + 76 * S * C ^ 2 + 12 * C ^ 3) := by
      positivity
    linarith only [hdiff S C, hpos]
  have hSC_sq : (3125 * S ^ 3 * C ^ 2) ^ 2 ≤ (108 * (S + C) ^ 5) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hSC_sos 2
  have hAB3 : (4 * (A * B)) ^ 3 ≤ (S ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hAB 3
  have hxx9 : (4 * (x * (1 - x))) ^ 9 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hxx 9
  have hyy10 : (4 * (y * (1 - y))) ^ 10 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hyy 10
  have hid_aux : ∀ a b c d : ℝ,
      (a ^ 6 * b ^ 8 * c ^ 7 * d ^ 8) ^ 2 =
        ((b * d) * (a * d)) ^ 3 * (c * b) ^ 4 * (a * b) ^ 9 * (c * d) ^ 10 := by
    intro a b c d; ring
  have hid : (x ^ 6 * (1 - x) ^ 8 * y ^ 7 * (1 - y) ^ 8) ^ 2 =
      (A * B) ^ 3 * C ^ 4 * (x * (1 - x)) ^ 9 * (y * (1 - y)) ^ 10 :=
    hid_aux x (1 - x) y (1 - y)
  have hprod1 : (4 * (A * B)) ^ 3 * (4 * (x * (1 - x))) ^ 9 * (4 * (y * (1 - y))) ^ 10 ≤
      (S ^ 2) ^ 3 := by
    have h1 : (4 * (A * B)) ^ 3 * (4 * (x * (1 - x))) ^ 9 ≤ (S ^ 2) ^ 3 * 1 :=
      mul_le_mul hAB3 hxx9 (by positivity) (by positivity)
    have h2 : (4 * (A * B)) ^ 3 * (4 * (x * (1 - x))) ^ 9 * (4 * (y * (1 - y))) ^ 10 ≤
        ((S ^ 2) ^ 3 * 1) * 1 :=
      mul_le_mul h1 hyy10 (by positivity) (by positivity)
    simpa only [mul_one] using h2
  have hprod2 : ((3125 : ℝ) ^ 2 * 4 ^ 3 * 4 ^ 9 * 4 ^ 10) *
        ((A * B) ^ 3 * C ^ 4 * (x * (1 - x)) ^ 9 * (y * (1 - y)) ^ 10) ≤
      (3125 * S ^ 3 * C ^ 2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hprod1 (show (0 : ℝ) ≤ (3125 : ℝ) ^ 2 * C ^ 4 by positivity)
    have hl_aux : ∀ k c4 c3 c9 c10 a b d : ℝ,
        (k * c3 * c9 * c10) * (a * c4 * b * d) = (k * c4) * ((c3 * a) * (c9 * b) * (c10 * d)) := by
      intro k c4 c3 c9 c10 a b d; ring
    have hl : ((3125 : ℝ) ^ 2 * 4 ^ 3 * 4 ^ 9 * 4 ^ 10) *
          ((A * B) ^ 3 * C ^ 4 * (x * (1 - x)) ^ 9 * (y * (1 - y)) ^ 10) =
        ((3125 : ℝ) ^ 2 * C ^ 4) *
          ((4 * (A * B)) ^ 3 * (4 * (x * (1 - x))) ^ 9 * (4 * (y * (1 - y))) ^ 10) := by
      simp only [mul_pow]
      exact hl_aux _ _ _ _ _ _ _ _
    have hr_aux : ∀ k s c : ℝ, (k ^ 2 * c ^ 4) * (s ^ 2) ^ 3 = (k * s ^ 3 * c ^ 2) ^ 2 := by
      intro k s c; ring
    have hr : ((3125 : ℝ) ^ 2 * C ^ 4) * (S ^ 2) ^ 3 = (3125 * S ^ 3 * C ^ 2) ^ 2 :=
      hr_aux 3125 S C
    rw [hl, ← hr]
    exact hmul
  have hconstL : (3125 : ℝ) ^ 2 * 4 ^ 3 * 4 ^ 9 * 4 ^ 10 = 16 * (3276800000 : ℝ) ^ 2 := by
    norm_num
  have hconstR : (108 * (S + C) ^ 5) ^ 2 = 16 * (27 * (1 - x * y) ^ 5) ^ 2 := by
    rw [hSC, mul_pow, mul_pow, ← mul_assoc]
    congr 1
    norm_num
  have hsq16 : 16 * (3276800000 * (x ^ 6 * (1 - x) ^ 8 * y ^ 7 * (1 - y) ^ 8)) ^ 2 ≤
      16 * (27 * (1 - x * y) ^ 5) ^ 2 := by
    rw [mul_pow, ← mul_assoc, ← hconstL, hid, ← hconstR]
    exact le_trans hprod2 hSC_sq
  have hsq_final : (3276800000 * (x ^ 6 * (1 - x) ^ 8 * y ^ 7 * (1 - y) ^ 8)) ^ 2 ≤
      (27 * (1 - x * y) ^ 5) ^ 2 :=
    le_of_mul_le_mul_left hsq16 (by norm_num)
  have hle_of_sq : ∀ {u v : ℝ}, 0 ≤ v → u ^ 2 ≤ v ^ 2 → u ≤ v := fun hv h => by nlinarith only [hv, h]
  have hlin := hle_of_sq (by positivity) hsq_final
  rw [div_mul_eq_mul_div, le_div_iff₀' (by norm_num : (0 : ℝ) < 3276800000)]
  exact hlin

/-- One-step geometric contraction of `rvI`: `rvI (n + 1) ≤ (27 / 3276800000) * rvI n`. -/
theorem rvI_succ_le (n : ℕ) :
    rvI (n + 1) ≤ ((27 : ℝ) / 3276800000) * rvI n := by
  unfold rvI
  rw [eulerZeta2Integral_eq_setIntegral (by omega),
    eulerZeta2Integral_eq_setIntegral (by omega), ← integral_const_mul]
  refine integral_mono_ae (integrableOn_eulerIntegrand (by omega))
    ((integrableOn_eulerIntegrand (by omega)).const_mul _) ?_
  rw [← volume_restrict_openUnitSquare_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have h1x : 0 < 1 - p.1 := by linarith
  have h1y : 0 < 1 - p.2 := by linarith
  have hD : 0 < 1 - p.1 * p.2 := by nlinarith
  have hk := rv_kernel_bound hx0.le hx1.le hy0.le hy1.le
  have hk_div : p.1 ^ 6 * (1 - p.1) ^ 8 * p.2 ^ 7 * (1 - p.2) ^ 8 / (1 - p.1 * p.2) ^ 5 ≤
      (27 : ℝ) / 3276800000 := by
    rw [div_le_iff₀ (pow_pos hD 5)]
    exact hk
  have hfac : p.1 ^ (6 * (n + 1)) * (1 - p.1) ^ (8 * (n + 1)) * p.2 ^ (7 * (n + 1)) *
        (1 - p.2) ^ (8 * (n + 1)) / (1 - p.1 * p.2) ^ (5 * (n + 1) + 1) =
      (p.1 ^ 6 * (1 - p.1) ^ 8 * p.2 ^ 7 * (1 - p.2) ^ 8 / (1 - p.1 * p.2) ^ 5) *
        (p.1 ^ (6 * n) * (1 - p.1) ^ (8 * n) * p.2 ^ (7 * n) * (1 - p.2) ^ (8 * n) /
          (1 - p.1 * p.2) ^ (5 * n + 1)) := by
    rw [show 6 * (n + 1) = 6 + 6 * n by omega, show 8 * (n + 1) = 8 + 8 * n by omega,
      show 7 * (n + 1) = 7 + 7 * n by omega, show 5 * (n + 1) + 1 = 5 + (5 * n + 1) by omega]
    simp only [pow_add]
    field_simp [hD.ne']
  rw [hfac]
  exact mul_le_mul_of_nonneg_right hk_div (by positivity)

/-- Strict monotonicity of `rvI`: `rvI (n + 1) < rvI n` for every `n : ℕ`. -/
theorem rvI_succ_lt (n : ℕ) : rvI (n + 1) < rvI n := by
  have h1 := rvI_succ_le n
  have hpos := rvI_pos n
  linarith

/-- Explicit geometric upper bound `rvI n ≤ zetaTwo * (27 / 3276800000) ^ n`. -/
theorem rvI_le_geom (n : ℕ) :
    rvI n ≤ zetaTwo * ((27 : ℝ) / 3276800000) ^ n := by
  induction n with
  | zero => simp [rvI_zero]
  | succ n ih =>
    calc rvI (n + 1) ≤ ((27 : ℝ) / 3276800000) * rvI n := rvI_succ_le n
      _ ≤ ((27 : ℝ) / 3276800000) * (zetaTwo * ((27 : ℝ) / 3276800000) ^ n) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = zetaTwo * ((27 : ℝ) / 3276800000) ^ (n + 1) := by rw [pow_succ]; ring

/-! ### Exact Positive Binomial Sum, Monotonicity & `107495424^n` Bound for `rvB n` -/

/-- `rvB n` equals the strictly positive natural binomial sum `rvBNat n`. -/
theorem rvB_eq_natCast (n : ℕ) : rvB n = (rvBNat n : ℤ) := by
  unfold rvB rvBNat
  rw [eulerRawB_eq_single_sum (by omega) (by omega)]
  have heven : 5 * n + (7 * n - 6 * n) = 2 * (3 * n) := by omega
  rw [heven, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  rw [show 7 * n - 6 * n = n by omega, Nat.cast_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : 7 * n + 1 ≤ 8 * n + 1)) ?_
  intro b hb hnot
  rw [Finset.mem_range] at hb hnot
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem rvBNat_pos (n : ℕ) : 0 < rvBNat n := by
  unfold rvBNat
  have h0 : 0 ∈ Finset.range (7 * n + 1) := Finset.mem_range.mpr (by omega)
  have hterm : 0 < (8 * n).choose (n + 0) * (7 * n + 0).choose (5 * n) * (8 * n).choose 0 := by
    have h1 : 0 < (8 * n).choose (n + 0) := Nat.choose_pos (by omega)
    have h2 : 0 < (7 * n + 0).choose (5 * n) := Nat.choose_pos (by omega)
    have h3 : 0 < (8 * n).choose 0 := Nat.choose_pos (by omega)
    positivity
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum
      (f := fun b => (8 * n).choose (n + b) * (7 * n + b).choose (5 * n) * (8 * n).choose b)
      (fun _ _ => Nat.zero_le _) h0)

theorem rvB_pos (n : ℕ) : 0 < rvB n := by
  rw [rvB_eq_natCast]
  exact_mod_cast rvBNat_pos n

/-- Monotonicity of binomial coefficients along diagonal + vertical shifts:
if `k₁ ≤ k₂` and `n₁ + (k₂ - k₁) ≤ n₂`, then `C(n₁, k₁) ≤ C(n₂, k₂)`. -/
theorem choose_le_choose_of_diag_le {n₁ k₁ n₂ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hn : n₁ + (k₂ - k₁) ≤ n₂) :
    n₁.choose k₁ ≤ n₂.choose k₂ := by
  have hdiag : ∀ d : ℕ, n₁.choose k₁ ≤ (n₁ + d).choose (k₁ + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : (n₁ + d).choose (k₁ + d) ≤ (n₁ + d + 1).choose (k₁ + d + 1) := by
        rw [Nat.choose_succ_succ]; omega
      exact le_trans ih hstep
  have h1 := hdiag (k₂ - k₁)
  rw [Nat.add_sub_of_le hk] at h1
  exact le_trans h1 (Nat.choose_le_choose k₂ hn)

/-- Monotonicity of `rvBNat`: `rvBNat n ≤ rvBNat (n + 1)` for every `n : ℕ`. -/
theorem rvBNat_le_succ (n : ℕ) : rvBNat n ≤ rvBNat (n + 1) := by
  unfold rvBNat
  calc ∑ b ∈ Finset.range (7 * n + 1),
        (8 * n).choose (n + b) * (7 * n + b).choose (5 * n) * (8 * n).choose b
      ≤ ∑ b ∈ Finset.range (7 * n + 1),
        (8 * (n + 1)).choose ((n + 1) + b) * (7 * (n + 1) + b).choose (5 * (n + 1)) *
          (8 * (n + 1)).choose b := by
        refine Finset.sum_le_sum fun b _ => ?_
        have h1 : (8 * n).choose (n + b) ≤ (8 * (n + 1)).choose ((n + 1) + b) :=
          choose_le_choose_of_diag_le (by omega) (by omega)
        have h2 : (7 * n + b).choose (5 * n) ≤ (7 * (n + 1) + b).choose (5 * (n + 1)) :=
          choose_le_choose_of_diag_le (by omega) (by omega)
        have h3 : (8 * n).choose b ≤ (8 * (n + 1)).choose b :=
          Nat.choose_le_choose b (by omega)
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ ≤ ∑ b ∈ Finset.range (7 * (n + 1) + 1),
        (8 * (n + 1)).choose ((n + 1) + b) * (7 * (n + 1) + b).choose (5 * (n + 1)) *
          (8 * (n + 1)).choose b :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem rvB_le_succ (n : ℕ) : rvB n ≤ rvB (n + 1) := by
  rw [rvB_eq_natCast, rvB_eq_natCast]
  exact_mod_cast rvBNat_le_succ n

/-- Elementary binomial bound `C(N, K) * 2^K ≤ 3^N` from `(1 + 2)^N`. -/
theorem choose_mul_two_pow_le_three_pow (N K : ℕ) : N.choose K * 2 ^ K ≤ 3 ^ N := by
  by_cases hKN : K ≤ N
  · have h3 : 3 ^ N = ∑ k ∈ Finset.range (N + 1), 2 ^ k * 1 ^ (N - k) * N.choose k := by
      simpa only [Nat.cast_id, show (2 : ℕ) + 1 = 3 by norm_num] using add_pow (2 : ℕ) 1 N
    have hmem : K ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => 2 ^ k * 1 ^ (N - k) * N.choose k)
      (fun _ _ => Nat.zero_le _) hmem
    rw [one_pow, mul_one, mul_comm] at hle
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    exact Nat.zero_le _

/-- Elementary binomial bound `C(N, K) ≤ 2^N`. -/
theorem choose_le_two_pow_nat (N K : ℕ) : N.choose K ≤ 2 ^ N := by
  by_cases hKN : K ≤ N
  · have h2 : 2 ^ N = ∑ k ∈ Finset.range (N + 1), N.choose k := by
      simpa only [Nat.cast_id, one_pow, mul_one, one_mul, show (1 : ℕ) + 1 = 2 by norm_num] using
        add_pow (1 : ℕ) 1 N
    have hmem : K ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => N.choose k) (fun _ _ => Nat.zero_le _) hmem
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- **Explicit Integer Binomial Bound (`2^14 * 3^8 = 107495424`):**
`rvBNat n ≤ (7 * n + 1) * 107495424 ^ n` for every `n : ℕ`. -/
theorem rvBNat_le_bound (n : ℕ) : rvBNat n ≤ (7 * n + 1) * 107495424 ^ n := by
  unfold rvBNat
  have hterm : ∀ b ∈ Finset.range (7 * n + 1),
      (8 * n).choose (n + b) * (7 * n + b).choose (5 * n) * (8 * n).choose b ≤ 107495424 ^ n := by
    intro b _
    have h1 := choose_mul_two_pow_le_three_pow (8 * n) (n + b)
    have h2 := choose_le_two_pow_nat (7 * n + b) (5 * n)
    have h3 := choose_le_two_pow_nat (8 * n) b
    have hmul : ((8 * n).choose (n + b) * (7 * n + b).choose (5 * n) * (8 * n).choose b) *
          2 ^ (n + b) ≤ 107495424 ^ n * 2 ^ (n + b) := by
      calc ((8 * n).choose (n + b) * (7 * n + b).choose (5 * n) * (8 * n).choose b) * 2 ^ (n + b)
          = ((8 * n).choose (n + b) * 2 ^ (n + b)) * (7 * n + b).choose (5 * n) *
              (8 * n).choose b := by ring
        _ ≤ 3 ^ (8 * n) * 2 ^ (7 * n + b) * 2 ^ (8 * n) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = (2 ^ (14 * n) * 3 ^ (8 * n)) * 2 ^ (n + b) := by
            have hpow : 2 ^ (7 * n + b) * 2 ^ (8 * n) = 2 ^ (14 * n) * 2 ^ (n + b) := by
              rw [← pow_add, ← pow_add, show 7 * n + b + 8 * n = 14 * n + (n + b) by omega]
            calc 3 ^ (8 * n) * 2 ^ (7 * n + b) * 2 ^ (8 * n)
                = 3 ^ (8 * n) * (2 ^ (7 * n + b) * 2 ^ (8 * n)) := by ring
              _ = 3 ^ (8 * n) * (2 ^ (14 * n) * 2 ^ (n + b)) := by rw [hpow]
              _ = (2 ^ (14 * n) * 3 ^ (8 * n)) * 2 ^ (n + b) := by ring
        _ = 107495424 ^ n * 2 ^ (n + b) := by
            rw [pow_mul 2 14 n, pow_mul 3 8 n, ← mul_pow,
              show (2 : ℕ) ^ 14 * 3 ^ 8 = 107495424 by norm_num]
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  calc ∑ b ∈ Finset.range (7 * n + 1),
        (8 * n).choose (n + b) * (7 * n + b).choose (5 * n) * (8 * n).choose b
      ≤ ∑ _b ∈ Finset.range (7 * n + 1), 107495424 ^ n := Finset.sum_le_sum hterm
    _ = (7 * n + 1) * 107495424 ^ n := by simp

theorem abs_rvB_le_bound (n : ℕ) :
    |(rvB n : ℝ)| ≤ ((7 * n + 1 : ℕ) : ℝ) * (107495424 : ℝ) ^ n := by
  have hpos := rvB_pos n
  rw [abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < (rvB n : ℝ)), rvB_eq_natCast]
  exact_mod_cast rvBNat_le_bound n

/-! ### 6-Line Monotonicity Wronskian (`det ≠ 0` Without Creative Telescoping!) -/

/-- Base (un-sieved) consecutive-row approximation matrix for `(6, 8, 7, 8, 5)`. -/
def rvBaseMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![rvP0 n, rvQ0 n; rvP0 (n + 1), rvQ0 (n + 1)]

/-- **Monotonicity Wronskian:** `(rvBaseMatrix n).det ≠ 0` for EVERY `n : ℕ` (purely from
`0 < rvB n ≤ rvB (n + 1)` and `0 < rvI (n + 1) < rvI n`). -/
theorem rvBaseMatrix_det_ne_zero (n : ℕ) : (rvBaseMatrix n).det ≠ 0 := by
  intro hzero
  have hdetR : ((rvP0 n : ℝ) * (rvQ0 (n + 1) : ℝ) - (rvQ0 n : ℝ) * (rvP0 (n + 1) : ℝ)) = 0 := by
    have hdetZ : rvP0 n * rvQ0 (n + 1) - rvQ0 n * rvP0 (n + 1) = 0 := by
      simpa [rvBaseMatrix, Matrix.det_fin_two] using hzero
    exact_mod_cast hdetZ
  have hf0 := rv_base_linear_form n
  have hf1 := rv_base_linear_form (n + 1)
  have hdet_eq :
      (rvP0 n : ℝ) * (rvQ0 (n + 1) : ℝ) - (rvQ0 n : ℝ) * (rvP0 (n + 1) : ℝ) =
        (lcmUpto (10 * n) : ℝ) ^ 2 * (lcmUpto (10 * (n + 1)) : ℝ) ^ 2 *
          ((rvB n : ℝ) * rvI (n + 1) - (rvB (n + 1) : ℝ) * rvI n) := by
    have hQ0 : (rvQ0 n : ℝ) = (lcmUpto (10 * n) : ℝ) ^ 2 * (rvB n : ℝ) := by
      unfold rvQ0; push_cast; ring
    have hQ1 : (rvQ0 (n + 1) : ℝ) = (lcmUpto (10 * (n + 1)) : ℝ) ^ 2 * (rvB (n + 1) : ℝ) := by
      unfold rvQ0; push_cast; ring
    linear_combination (rvQ0 n : ℝ) * hf1 - (rvQ0 (n + 1) : ℝ) * hf0 +
      (lcmUpto (10 * (n + 1)) : ℝ) ^ 2 * rvI (n + 1) * hQ0 -
      (lcmUpto (10 * n) : ℝ) ^ 2 * rvI n * hQ1
  have hL0 : (0 : ℝ) < (lcmUpto (10 * n) : ℝ) ^ 2 := by
    have := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (10 * n); positivity
  have hL1 : (0 : ℝ) < (lcmUpto (10 * (n + 1)) : ℝ) ^ 2 := by
    have := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (10 * (n + 1)); positivity
  have hB0 : (0 : ℝ) < (rvB n : ℝ) := by exact_mod_cast rvB_pos n
  have hBle : (rvB n : ℝ) ≤ (rvB (n + 1) : ℝ) := by exact_mod_cast rvB_le_succ n
  have hI1 : 0 < rvI (n + 1) := rvI_pos (n + 1)
  have hIlt : rvI (n + 1) < rvI n := rvI_succ_lt n
  have hneg : (rvB n : ℝ) * rvI (n + 1) - (rvB (n + 1) : ℝ) * rvI n < 0 := by nlinarith
  have hprod_neg : (lcmUpto (10 * n) : ℝ) ^ 2 * (lcmUpto (10 * (n + 1)) : ℝ) ^ 2 *
      ((rvB n : ℝ) * rvI (n + 1) - (rvB (n + 1) : ℝ) * rvI n) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hL0 hL1) hneg
  linarith

/-! ## Section 6 (Part 2): 22-Window `S_5` Prime-Window Sieve & `WeakPNT` Measures (`< 8`, `< 38/5`, `< 6`, `< 28/5`) -/

section WeakPntPrimeWindow

open PiTower.WeakPntSzzbAndPrimeWindow

/-- Specification of one `ω`-window `[aNum / aDen, bNum / bDen)` with prime-power exponent
`r ∈ {1, 2}` certified by `S_5` orbit state `stIdx ∈ {1, …, 7}`. -/
structure RvWindow where
  aNum : ℕ
  aDen : ℕ
  bNum : ℕ
  bDen : ℕ
  r : ℕ
  stIdx : ℕ

/-- The 22 pairwise-disjoint `ω`-windows on `[0, 1)` for the `(6, 8, 7, 8, 5)` `S_5` orbit. -/
def rvWindows (i : Fin 22) : RvWindow :=
  match i.val with
  | 0  => ⟨1, 11, 1, 9,  1, 6⟩
  | 1  => ⟨1, 8,  1, 7,  1, 3⟩
  | 2  => ⟨1, 7,  2, 11, 1, 2⟩
  | 3  => ⟨2, 11, 1, 5,  2, 4⟩
  | 4  => ⟨1, 5,  2, 9,  1, 6⟩
  | 5  => ⟨1, 4,  2, 7,  1, 3⟩
  | 6  => ⟨2, 7,  1, 3,  1, 2⟩
  | 7  => ⟨4, 11, 3, 8,  1, 4⟩
  | 8  => ⟨3, 8,  2, 5,  2, 5⟩
  | 9  => ⟨2, 5,  3, 7,  1, 3⟩
  | 10 => ⟨3, 7,  4, 9,  1, 2⟩
  | 11 => ⟨1, 2,  6, 11, 1, 1⟩
  | 12 => ⟨6, 11, 5, 9,  2, 5⟩
  | 13 => ⟨5, 9,  4, 7,  1, 7⟩
  | 14 => ⟨4, 7,  3, 5,  1, 4⟩
  | 15 => ⟨5, 8,  2, 3,  1, 2⟩
  | 16 => ⟨2, 3,  7, 10, 1, 7⟩
  | 17 => ⟨8, 11, 3, 4,  1, 4⟩
  | 18 => ⟨3, 4,  7, 9,  2, 2⟩
  | 19 => ⟨5, 6,  6, 7,  1, 6⟩
  | 20 => ⟨6, 7,  7, 8,  1, 4⟩
  | _  => ⟨7, 8,  8, 9,  2, 2⟩

/-- Numerator of the lower `ω`-endpoint (clamped from `1/11` to `1/10` at `k = 0, i = 0` so
`p ≤ 10 n` holds on every window). -/
def rvANum (k : ℕ) (i : Fin 22) : ℕ :=
  if k = 0 ∧ i.val = 0 then 1 else (rvWindows i).aNum

/-- Denominator of the lower `ω`-endpoint. -/
def rvADen (k : ℕ) (i : Fin 22) : ℕ :=
  if k = 0 ∧ i.val = 0 then 10 else (rvWindows i).aDen

/-- Rational lower `ω`-endpoint `a_{k, i}`. -/
def rvA (k : ℕ) (i : Fin 22) : ℚ :=
  (rvANum k i : ℚ) / (rvADen k i : ℚ)

/-- Rational upper `ω`-endpoint `b_i`. -/
def rvBEnd (i : Fin 22) : ℚ :=
  ((rvWindows i).bNum : ℚ) / ((rvWindows i).bDen : ℚ)

/-- Real lower `p/n`-endpoint `α_{k, i} = 1 / (k + b_i)`. -/
noncomputable def rvAlpha (k : ℕ) (i : Fin 22) : ℝ :=
  1 / ((k : ℝ) + (rvBEnd i : ℝ))

/-- Real upper `p/n`-endpoint `β_{k, i} = 1 / (k + a_{k, i})`. -/
noncomputable def rvBeta (k : ℕ) (i : Fin 22) : ℝ :=
  1 / ((k : ℝ) + (rvA k i : ℝ))

/-- Left-hand factorial multipliers `D_f` for `S_5` orbit states `st1`–`st7`. -/
def rvDfList : ℕ → List ℕ
  | 1 => [5, 9]
  | 2 => [5, 9, 9]
  | 3 => [7, 9]
  | 4 => [5, 9, 10]
  | 5 => [5, 9, 9, 10]
  | 6 => [7, 9, 9]
  | _ => [7, 10]

/-- Right-hand factorial multipliers `N_f` for `S_5` orbit states `st1`–`st7`. -/
def rvNfList : ℕ → List ℕ
  | 1 => [6, 8]
  | 2 => [7, 8, 8]
  | 3 => [8, 8]
  | 4 => [6, 7, 11]
  | 5 => [6, 8, 8, 11]
  | 6 => [6, 8, 11]
  | _ => [6, 11]

theorem rvWindows_valid : ∀ i : Fin 22,
    0 < (rvWindows i).aNum ∧ 0 < (rvWindows i).aDen ∧ 0 < (rvWindows i).bNum ∧
      0 < (rvWindows i).bDen ∧
      (rvWindows i).aNum * (rvWindows i).bDen < (rvWindows i).bNum * (rvWindows i).aDen ∧
      (rvWindows i).bNum < (rvWindows i).bDen ∧
      1 ≤ (rvWindows i).r ∧ (rvWindows i).r ≤ 2 ∧
      1 ≤ (rvWindows i).stIdx ∧ (rvWindows i).stIdx ≤ 7 := by
  decide

theorem rvWindows_sorted : ∀ i j : Fin 22, i.val < j.val →
    (rvWindows i).bNum * (rvWindows j).aDen ≤ (rvWindows j).aNum * (rvWindows i).bDen := by
  decide

theorem rvWindows_lower_ge_tenth : ∀ i : Fin 22, i.val ≠ 0 →
    (rvWindows i).aDen ≤ 10 * (rvWindows i).aNum := by
  decide

theorem rvWindows_gap_ok : ∀ i : Fin 22,
    ((rvDfList (rvWindows i).stIdx).map
        (fun d => (d * (rvWindows i).bNum - 1) / (rvWindows i).bDen)).sum + (rvWindows i).r ≤
      ((rvNfList (rvWindows i).stIdx).map
        (fun u => (u * (rvWindows i).aNum) / (rvWindows i).aDen)).sum := by
  decide

theorem rvWindows_gap_clamped_zero :
    ((rvDfList 6).map (fun d => (d * 1 - 1) / 9)).sum + 1 ≤
      ((rvNfList 6).map (fun u => (u * 1) / 10)).sum := by
  decide

theorem rvA_pos (k : ℕ) (i : Fin 22) : (0 : ℝ) < (rvA k i : ℝ) := by
  have hv := rvWindows_valid i
  unfold rvA rvANum rvADen
  split_ifs
  · norm_num
  · push_cast
    exact div_pos (by exact_mod_cast hv.1) (by exact_mod_cast hv.2.1)

theorem rvBEnd_pos (i : Fin 22) : (0 : ℝ) < (rvBEnd i : ℝ) := by
  have hv := rvWindows_valid i
  unfold rvBEnd
  push_cast
  exact div_pos (by exact_mod_cast hv.2.2.1) (by exact_mod_cast hv.2.2.2.1)

theorem rvBEnd_lt_one (i : Fin 22) : (rvBEnd i : ℝ) < 1 := by
  have hv := rvWindows_valid i
  unfold rvBEnd
  push_cast
  rw [div_lt_one (by exact_mod_cast hv.2.2.2.1)]
  exact_mod_cast hv.2.2.2.2.2.1

theorem rvA_lt_rvBEnd (k : ℕ) (i : Fin 22) : (rvA k i : ℝ) < (rvBEnd i : ℝ) := by
  have hv := rvWindows_valid i
  unfold rvA rvANum rvADen rvBEnd
  split_ifs with h0
  · obtain ⟨_, hi0⟩ := h0
    have hi : i = (0 : Fin 22) := Fin.ext hi0
    rw [hi]
    norm_num [rvWindows]
  · push_cast
    rw [div_lt_div_iff₀ (by exact_mod_cast hv.2.1) (by exact_mod_cast hv.2.2.2.1)]
    exact_mod_cast hv.2.2.2.2.1

theorem rvA_ge_tenth_zero (i : Fin 22) : (1 : ℝ) / 10 ≤ (rvA 0 i : ℝ) := by
  have hv := rvWindows_valid i
  unfold rvA rvANum rvADen
  by_cases hi : i.val = 0
  · simp [hi]
  · simp only [true_and, hi, ↓reduceIte]
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hv.2.1)]
    have hge := rvWindows_lower_ge_tenth i hi
    have hgeR : ((rvWindows i).aDen : ℝ) ≤ 10 * ((rvWindows i).aNum : ℝ) := by exact_mod_cast hge
    linarith

theorem rvAlpha_pos (k : ℕ) (i : Fin 22) : 0 < rvAlpha k i := by
  unfold rvAlpha
  have hb := rvBEnd_pos i
  positivity

theorem rvAlpha_lt_rvBeta (k : ℕ) (i : Fin 22) : rvAlpha k i < rvBeta k i := by
  unfold rvAlpha rvBeta
  have ha := rvA_pos k i
  have hab := rvA_lt_rvBEnd k i
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem rvBeta_le_ten (k : ℕ) (i : Fin 22) : rvBeta k i ≤ 10 := by
  unfold rvBeta
  rcases eq_or_ne k 0 with rfl | hk
  · have hge := rvA_ge_tenth_zero i
    rw [Nat.cast_zero, zero_add, div_le_iff₀ (by linarith)]
    linarith
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have ha := rvA_pos k i
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem rvAlpha_gt_inv_succ (k : ℕ) (i : Fin 22) :
    1 / ((k : ℝ) + 1) < rvAlpha k i := by
  unfold rvAlpha
  have hb0 := rvBEnd_pos i
  have hb1 := rvBEnd_lt_one i
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Pairwise disjointness of the scaled `p/n`-intervals `(α_{k, i}, β_{k, i}]` across all
`(k, i) ∈ ℕ × Fin 22`. -/
theorem rv_windows_disjoint_endpoints {k₁ k₂ : ℕ} {i₁ i₂ : Fin 22}
    (hne : (k₁, i₁) ≠ (k₂, i₂)) :
    rvBeta k₁ i₁ ≤ rvAlpha k₂ i₂ ∨ rvBeta k₂ i₂ ≤ rvAlpha k₁ i₁ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · right
    unfold rvBeta rvAlpha
    have hb1 := rvBEnd_lt_one i₁
    have hb0 := rvBEnd_pos i₁
    have ha2 := rvA_pos k₂ i₂
    have hk : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    exact (one_div_lt_one_div_of_lt (by positivity) (by linarith)).le
  · have hine : i₁ ≠ i₂ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hine) with hlt | hgt
    · right
      unfold rvBeta rvAlpha
      have hs := rvWindows_sorted i₁ i₂ hlt
      have hv1 := rvWindows_valid i₁
      have hv2 := rvWindows_valid i₂
      have hi2_ne : i₂.val ≠ 0 := by omega
      have hba : (rvBEnd i₁ : ℝ) ≤ (rvA k₁ i₂ : ℝ) := by
        unfold rvBEnd rvA rvANum rvADen
        simp only [hi2_ne, and_false, ↓reduceIte]
        push_cast
        rw [div_le_div_iff₀ (by exact_mod_cast hv1.2.2.2.1) (by exact_mod_cast hv2.2.1)]
        exact_mod_cast hs
      have hb0 := rvBEnd_pos i₁
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · left
      unfold rvBeta rvAlpha
      have hs := rvWindows_sorted i₂ i₁ hgt
      have hv1 := rvWindows_valid i₁
      have hv2 := rvWindows_valid i₂
      have hi1_ne : i₁.val ≠ 0 := by omega
      have hba : (rvBEnd i₂ : ℝ) ≤ (rvA k₁ i₁ : ℝ) := by
        unfold rvBEnd rvA rvANum rvADen
        simp only [hi1_ne, and_false, ↓reduceIte]
        push_cast
        rw [div_le_div_iff₀ (by exact_mod_cast hv2.2.2.2.1) (by exact_mod_cast hv1.2.1)]
        exact_mod_cast hs
      have hb0 := rvBEnd_pos i₂
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · left
    unfold rvBeta rvAlpha
    have hb1 := rvBEnd_lt_one i₂
    have hb0 := rvBEnd_pos i₂
    have ha1 := rvA_pos k₁ i₁
    have hk : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    exact (one_div_lt_one_div_of_lt (by positivity) (by linarith)).le

/-! ### Exact Prime-Power Divisibility on Every Window `(k, i)` -/

/-- Pure `ℕ` lower bound on `(u * n) / p` from `(k * aDen + aNum) * p ≤ n * aDen`. -/
theorem nat_div_ge_of_lower_endpoint {k aNum aDen p n u : ℕ} (haDen : 0 < aDen) (hp : 0 < p)
    (hlo : (k * aDen + aNum) * p ≤ n * aDen) :
    u * k + (u * aNum) / aDen ≤ (u * n) / p := by
  have h1 : (u * aNum) / aDen * aDen ≤ u * aNum := Nat.div_mul_le_self (u * aNum) aDen
  have hmul : (u * k + (u * aNum) / aDen) * p * aDen ≤ (u * n) * aDen := by
    calc (u * k + (u * aNum) / aDen) * p * aDen
        = (u * k * aDen + (u * aNum) / aDen * aDen) * p := by ring
      _ ≤ (u * k * aDen + u * aNum) * p :=
          Nat.mul_le_mul_right p (Nat.add_le_add_left h1 _)
      _ = u * ((k * aDen + aNum) * p) := by ring
      _ ≤ u * (n * aDen) := Nat.mul_le_mul_left u hlo
      _ = (u * n) * aDen := by ring
  have hle : (u * k + (u * aNum) / aDen) * p ≤ u * n := Nat.le_of_mul_le_mul_right hmul haDen
  exact (Nat.le_div_iff_mul_le hp).mpr hle

/-- Pure `ℕ` upper bound on `(u * n) / p` from `n * bDen < (k * bDen + bNum) * p`. -/
theorem nat_div_le_of_upper_endpoint {k bNum bDen p n u : ℕ} (hbDen : 0 < bDen) (hp : 0 < p)
    (hu : 1 ≤ u) (hbNum : 1 ≤ bNum) (hhi : n * bDen < (k * bDen + bNum) * p) :
    (u * n) / p ≤ u * k + (u * bNum - 1) / bDen := by
  have hub_pos : 1 ≤ u * bNum := Nat.mul_pos hu hbNum
  have hq : u * bNum ≤ ((u * bNum - 1) / bDen + 1) * bDen := by
    have hlt := Nat.lt_div_mul_add (a := u * bNum - 1) hbDen
    have hrew : ((u * bNum - 1) / bDen + 1) * bDen = (u * bNum - 1) / bDen * bDen + bDen := by
      ring
    omega
  have hmul : (u * n) * bDen < (u * k + (u * bNum - 1) / bDen + 1) * p * bDen := by
    calc (u * n) * bDen = u * (n * bDen) := by ring
      _ < u * ((k * bDen + bNum) * p) := Nat.mul_lt_mul_of_pos_left hhi hu
      _ = (u * k * bDen + u * bNum) * p := by ring
      _ ≤ (u * k * bDen + ((u * bNum - 1) / bDen + 1) * bDen) * p :=
          Nat.mul_le_mul_right p (Nat.add_le_add_left hq _)
      _ = (u * k + (u * bNum - 1) / bDen + 1) * p * bDen := by ring
  have hlt : u * n < (u * k + (u * bNum - 1) / bDen + 1) * p :=
    Nat.lt_of_mul_lt_mul_right hmul
  have hdiv_lt : (u * n) / p < u * k + (u * bNum - 1) / bDen + 1 :=
    (Nat.div_lt_iff_lt_mul hp).mpr hlt
  omega

/-- Threshold `N_0(K) = 11 * (K + 1)^2` above which every prime in every window `(k, i)` with
`k ≤ K` satisfies `11 * n < p^2`. -/
def rvThreshold (K : ℕ) : ℕ :=
  11 * (K + 1) ^ 2

/-- **Single-Prime `S_5` Divisibility Theorem:**
For `k ≤ K`, `n ≥ rvThreshold K`, and any prime `p ∈ primeWindowSet (rvAlpha k i) (rvBeta k i) n`,
we have `p ^ (rvWindows i).r ∣ rvP0 n` and `p ^ (rvWindows i).r ∣ rvQ0 n`. -/
theorem rv_prime_pow_dvd_base_pair (K k : ℕ) (hk : k ≤ K) (i : Fin 22) (n : ℕ)
    (hn : rvThreshold K ≤ n) {p : ℕ}
    (hp_mem : p ∈ primeWindowSet (rvAlpha k i) (rvBeta k i) n) :
    ((p ^ (rvWindows i).r : ℕ) : ℤ) ∣ rvP0 n ∧ ((p ^ (rvWindows i).r : ℕ) : ℤ) ∣ rvQ0 n := by
  have hv := rvWindows_valid i
  rw [primeWindowSet, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
  have hp : Nat.Prime p := hp_mem.2
  have hn_pos : 0 < n := by unfold rvThreshold at hn; nlinarith
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  -- Step 1: Extract real and `ℕ` inequalities on `p`
  have hα_lt_p : rvAlpha k i * (n : ℝ) < (p : ℝ) := by
    have h1 : rvAlpha k i * (n : ℝ) < (⌊rvAlpha k i * (n : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (⌊rvAlpha k i * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_mem.1.1
    linarith
  have hp_le_β : (p : ℝ) ≤ rvBeta k i * (n : ℝ) := by
    have h1 : (p : ℝ) ≤ (⌊rvBeta k i * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hp_mem.1.2
    have h2 : (⌊rvBeta k i * (n : ℝ)⌋₊ : ℝ) ≤ rvBeta k i * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (lt_trans (rvAlpha_pos k i) (rvAlpha_lt_rvBeta k i)).le hnR_pos.le)
    linarith
  have hp_le_10n : p ≤ 10 * n := by
    have hR : (p : ℝ) ≤ ((10 * n : ℕ) : ℝ) := by
      push_cast
      have hβ := rvBeta_le_ten k i
      nlinarith
    exact_mod_cast hR
  have h11n_lt_psq : 11 * n < p ^ 2 := by
    have hk1 : (1 : ℝ) / ((K : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hgt : (n : ℝ) / ((K : ℝ) + 1) < (p : ℝ) := by
      have hα := rvAlpha_gt_inv_succ k i
      have h1 : (1 / ((K : ℝ) + 1)) * (n : ℝ) < rvAlpha k i * (n : ℝ) :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt hk1 hα) hnR_pos
      have h2 : (1 / ((K : ℝ) + 1)) * (n : ℝ) = (n : ℝ) / ((K : ℝ) + 1) := by ring
      linarith
    have hKp : (n : ℝ) < ((K : ℝ) + 1) * (p : ℝ) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hgt
      linarith
    have hKpN : n < (K + 1) * p := by exact_mod_cast hKp
    have hsq1 : n ^ 2 < ((K + 1) * p) ^ 2 := Nat.pow_lt_pow_left hKpN (by norm_num)
    have hsq2 : 11 * n * (K + 1) ^ 2 ≤ n * n := by
      unfold rvThreshold at hn
      calc 11 * n * (K + 1) ^ 2 = n * (11 * (K + 1) ^ 2) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n hn
    have hsq3 : 11 * n * (K + 1) ^ 2 < p ^ 2 * (K + 1) ^ 2 := by
      calc 11 * n * (K + 1) ^ 2 ≤ n * n := hsq2
        _ = n ^ 2 := by ring
        _ < ((K + 1) * p) ^ 2 := hsq1
        _ = p ^ 2 * (K + 1) ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right hsq3
  have haDen_pos : 0 < rvADen k i := by
    unfold rvADen; split_ifs <;> [norm_num; exact hv.2.1]
  have hbDen_pos : 0 < (rvWindows i).bDen := hv.2.2.2.1
  have hloN : (k * rvADen k i + rvANum k i) * p ≤ n * rvADen k i := by
    have h1 : (p : ℝ) * ((k : ℝ) + (rvA k i : ℝ)) ≤ (n : ℝ) := by
      have h2 := hp_le_β
      unfold rvBeta at h2
      rw [one_div_mul_eq_div, le_div_iff₀ (by have := rvA_pos k i; positivity)] at h2
      exact h2
    have h2 : (((k * rvADen k i + rvANum k i) * p : ℕ) : ℝ) ≤ ((n * rvADen k i : ℕ) : ℝ) := by
      have haDenR : (0 : ℝ) < (rvADen k i : ℝ) := by exact_mod_cast haDen_pos
      have hmul := mul_le_mul_of_nonneg_right h1 haDenR.le
      unfold rvA at hmul
      push_cast at hmul ⊢
      have heq : (p : ℝ) * ((k : ℝ) + (rvANum k i : ℝ) / (rvADen k i : ℝ)) * (rvADen k i : ℝ) =
          ((k : ℝ) * (rvADen k i : ℝ) + (rvANum k i : ℝ)) * (p : ℝ) := by
        field_simp [haDenR.ne']
      linarith
    exact_mod_cast h2
  have hhiN : n * (rvWindows i).bDen < (k * (rvWindows i).bDen + (rvWindows i).bNum) * p := by
    have h1 : (n : ℝ) < (p : ℝ) * ((k : ℝ) + (rvBEnd i : ℝ)) := by
      have h2 := hα_lt_p
      unfold rvAlpha at h2
      rw [one_div_mul_eq_div, div_lt_iff₀ (by have := rvBEnd_pos i; positivity)] at h2
      exact h2
    have h2 : ((n * (rvWindows i).bDen : ℕ) : ℝ) <
        (((k * (rvWindows i).bDen + (rvWindows i).bNum) * p : ℕ) : ℝ) := by
      have hbDenR : (0 : ℝ) < ((rvWindows i).bDen : ℝ) := by exact_mod_cast hbDen_pos
      have hmul := mul_lt_mul_of_pos_right h1 hbDenR
      unfold rvBEnd at hmul
      push_cast at hmul ⊢
      have heq : (p : ℝ) * ((k : ℝ) + ((rvWindows i).bNum : ℝ) / ((rvWindows i).bDen : ℝ)) *
            ((rvWindows i).bDen : ℝ) =
          ((k : ℝ) * ((rvWindows i).bDen : ℝ) + ((rvWindows i).bNum : ℝ)) * (p : ℝ) := by
        field_simp [hbDenR.ne']
      linarith
    exact_mod_cast h2
  -- Step 2: Uniform `v_p((u * n)!)` bounds for all `u ∈ {1, …, 11}`
  have hfac_lo : ∀ u : ℕ, u ≤ 11 →
      u * k + (u * rvANum k i) / rvADen k i ≤ ((u * n).factorial).factorization p := by
    intro u hu
    rw [factorization_factorial_of_lt_sq hp (lt_of_le_of_lt (Nat.mul_le_mul_right n hu) h11n_lt_psq)]
    exact nat_div_ge_of_lower_endpoint haDen_pos hp.pos hloN
  have hfac_hi : ∀ u : ℕ, 1 ≤ u → u ≤ 11 →
      ((u * n).factorial).factorization p ≤
        u * k + (u * (rvWindows i).bNum - 1) / (rvWindows i).bDen := by
    intro u hu1 hu11
    rw [factorization_factorial_of_lt_sq hp
      (lt_of_le_of_lt (Nat.mul_le_mul_right n hu11) h11n_lt_psq)]
    exact nat_div_le_of_upper_endpoint hbDen_pos hp.pos hu1 hv.2.2.1 hhiN
  have hgap :
      ((rvDfList (rvWindows i).stIdx).map
          (fun d => (d * (rvWindows i).bNum - 1) / (rvWindows i).bDen)).sum + (rvWindows i).r ≤
        ((rvNfList (rvWindows i).stIdx).map
          (fun u => (u * rvANum k i) / rvADen k i)).sum := by
    unfold rvANum rvADen
    split_ifs with h0
    · obtain ⟨_, hi0⟩ := h0
      have hi : i = (0 : Fin 22) := Fin.ext hi0
      rw [hi]
      simpa [rvWindows] using rvWindows_gap_clamped_zero
    · exact rvWindows_gap_ok i
  -- Step 3: Dispatch across the 7 active `S_5` orbit states `st1`–`st7`
  have hst_range := hv.2.2.2.2.2.2.2.2
  have hform0 := rv_base_linear_form n
  have hst_cases :
      (rvWindows i).stIdx = 1 ∨ (rvWindows i).stIdx = 2 ∨ (rvWindows i).stIdx = 3 ∨
      (rvWindows i).stIdx = 4 ∨ (rvWindows i).stIdx = 5 ∨ (rvWindows i).stIdx = 6 ∨
      (rvWindows i).stIdx = 7 := by omega
  rcases hst_cases with hst | hst | hst | hst | hst | hst | hst
  · -- st1 = (8n, 9n, 11n, 5n, 7n), M1 = 10n, Df = [5, 9], Nf = [6, 8]
    rw [hst] at hgap
    simp only [rvDfList, rvNfList, List.map, List.sum_cons, List.sum_nil, add_zero] at hgap
    have hform1 := euler_cleared_linear_form (h := 8 * n) (i := 9 * n) (j := 11 * n) (k := 5 * n)
      (e := 7 * n) (by omega) (by omega) (by omega)
    dsimp only at hform1
    rw [show max (8 * n + 9 * n - 7 * n) (11 * n + 5 * n - 7 * n) = 10 * n by omega] at hform1
    have hval : ((5 * n).factorial * (9 * n).factorial).factorization p + (rvWindows i).r ≤
        ((6 * n).factorial * (8 * n).factorial).factorization p := by
      rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Finsupp.add_apply, Finsupp.add_apply]
      have h5 := hfac_hi 5 (by omega) (by omega)
      have h9 := hfac_hi 9 (by omega) (by omega)
      have h6 := hfac_lo 6 (by omega)
      have h8 := hfac_lo 8 (by omega)
      omega
    exact s5_prime_pow_dvd_cleared_pair (le_refl (10 * n)) (by positivity) (by positivity)
      (by simpa only [rvQ0] using hform0) hform1 (rvI_eq_st1 n) hp hp_le_10n (by omega) hval
  · -- st2 = (9n, 9n, 11n, 5n, 8n), M1 = 10n, Df = [5, 9, 9], Nf = [7, 8, 8]
    rw [hst] at hgap
    simp only [rvDfList, rvNfList, List.map, List.sum_cons, List.sum_nil, add_zero] at hgap
    have hform1 := euler_cleared_linear_form (h := 9 * n) (i := 9 * n) (j := 11 * n) (k := 5 * n)
      (e := 8 * n) (by omega) (by omega) (by omega)
    dsimp only at hform1
    rw [show max (9 * n + 9 * n - 8 * n) (11 * n + 5 * n - 8 * n) = 10 * n by omega] at hform1
    have hval : ((5 * n).factorial * (9 * n).factorial * (9 * n).factorial).factorization p +
          (rvWindows i).r ≤
        ((7 * n).factorial * (8 * n).factorial * (8 * n).factorial).factorization p := by
      rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.add_apply]
      have h5 := hfac_hi 5 (by omega) (by omega)
      have h9 := hfac_hi 9 (by omega) (by omega)
      have h7 := hfac_lo 7 (by omega)
      have h8 := hfac_lo 8 (by omega)
      omega
    exact s5_prime_pow_dvd_cleared_pair (le_refl (10 * n)) (by positivity) (by positivity)
      (by simpa only [rvQ0] using hform0) hform1 (rvI_eq_st2 n) hp hp_le_10n (by omega) hval
  · -- st3 = (7n, 7n, 6n, 9n, 5n), M1 = 10n, Df = [7, 9], Nf = [8, 8]
    rw [hst] at hgap
    simp only [rvDfList, rvNfList, List.map, List.sum_cons, List.sum_nil, add_zero] at hgap
    have hform1 := euler_cleared_linear_form (h := 7 * n) (i := 7 * n) (j := 6 * n) (k := 9 * n)
      (e := 5 * n) (by omega) (by omega) (by omega)
    dsimp only at hform1
    rw [show max (7 * n + 7 * n - 5 * n) (6 * n + 9 * n - 5 * n) = 10 * n by omega] at hform1
    have hval : ((7 * n).factorial * (9 * n).factorial).factorization p + (rvWindows i).r ≤
        ((8 * n).factorial * (8 * n).factorial).factorization p := by
      rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Finsupp.add_apply, Finsupp.add_apply]
      have h7 := hfac_hi 7 (by omega) (by omega)
      have h9 := hfac_hi 9 (by omega) (by omega)
      have h8 := hfac_lo 8 (by omega)
      omega
    exact s5_prime_pow_dvd_cleared_pair (le_refl (10 * n)) (by positivity) (by positivity)
      (by simpa only [rvQ0] using hform0) hform1 (rvI_eq_st3 n) hp hp_le_10n (by omega) hval
  · -- st4 = (8n, 9n, 10n, 5n, 6n), M1 = 11n, Df = [5, 9, 10], Nf = [6, 7, 11]
    rw [hst] at hgap
    simp only [rvDfList, rvNfList, List.map, List.sum_cons, List.sum_nil, add_zero] at hgap
    have hform1 := euler_cleared_linear_form (h := 8 * n) (i := 9 * n) (j := 10 * n) (k := 5 * n)
      (e := 6 * n) (by omega) (by omega) (by omega)
    dsimp only at hform1
    rw [show max (8 * n + 9 * n - 6 * n) (10 * n + 5 * n - 6 * n) = 11 * n by omega] at hform1
    have hval : ((5 * n).factorial * (9 * n).factorial * (10 * n).factorial).factorization p +
          (rvWindows i).r ≤
        ((6 * n).factorial * (7 * n).factorial * (11 * n).factorial).factorization p := by
      rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.add_apply]
      have h5 := hfac_hi 5 (by omega) (by omega)
      have h9 := hfac_hi 9 (by omega) (by omega)
      have h10 := hfac_hi 10 (by omega) (by omega)
      have h6 := hfac_lo 6 (by omega)
      have h7 := hfac_lo 7 (by omega)
      have h11 := hfac_lo 11 (by omega)
      omega
    exact s5_prime_pow_dvd_cleared_pair (by omega) (by positivity) (by positivity)
      (by simpa only [rvQ0] using hform0) hform1 (rvI_eq_st4 n) hp hp_le_10n h11n_lt_psq hval
  · -- st5 = (9n, 9n, 10n, 5n, 7n), M1 = 11n, Df = [5, 9, 9, 10], Nf = [6, 8, 8, 11]
    rw [hst] at hgap
    simp only [rvDfList, rvNfList, List.map, List.sum_cons, List.sum_nil, add_zero] at hgap
    have hform1 := euler_cleared_linear_form (h := 9 * n) (i := 9 * n) (j := 10 * n) (k := 5 * n)
      (e := 7 * n) (by omega) (by omega) (by omega)
    dsimp only at hform1
    rw [show max (9 * n + 9 * n - 7 * n) (10 * n + 5 * n - 7 * n) = 11 * n by omega] at hform1
    have hval :
        ((5 * n).factorial * (9 * n).factorial * (9 * n).factorial * (10 * n).factorial).factorization p +
          (rvWindows i).r ≤
        ((6 * n).factorial * (8 * n).factorial * (8 * n).factorial * (11 * n).factorial).factorization p := by
      rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.add_apply]
      have h5 := hfac_hi 5 (by omega) (by omega)
      have h9 := hfac_hi 9 (by omega) (by omega)
      have h10 := hfac_hi 10 (by omega) (by omega)
      have h6 := hfac_lo 6 (by omega)
      have h8 := hfac_lo 8 (by omega)
      have h11 := hfac_lo 11 (by omega)
      omega
    exact s5_prime_pow_dvd_cleared_pair (by omega) (by positivity) (by positivity)
      (by simpa only [rvQ0] using hform0) hform1 (rvI_eq_st5 n) hp hp_le_10n h11n_lt_psq hval
  · -- st6 = (7n, 7n, 9n, 8n, 6n), M1 = 11n, Df = [7, 9, 9], Nf = [6, 8, 11]
    rw [hst] at hgap
    simp only [rvDfList, rvNfList, List.map, List.sum_cons, List.sum_nil, add_zero] at hgap
    have hform1 := euler_cleared_linear_form (h := 7 * n) (i := 7 * n) (j := 9 * n) (k := 8 * n)
      (e := 6 * n) (by omega) (by omega) (by omega)
    dsimp only at hform1
    rw [show max (7 * n + 7 * n - 6 * n) (9 * n + 8 * n - 6 * n) = 11 * n by omega] at hform1
    have hval : ((7 * n).factorial * (9 * n).factorial * (9 * n).factorial).factorization p +
          (rvWindows i).r ≤
        ((6 * n).factorial * (8 * n).factorial * (11 * n).factorial).factorization p := by
      rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.add_apply]
      have h7 := hfac_hi 7 (by omega) (by omega)
      have h9 := hfac_hi 9 (by omega) (by omega)
      have h6 := hfac_lo 6 (by omega)
      have h8 := hfac_lo 8 (by omega)
      have h11 := hfac_lo 11 (by omega)
      omega
    exact s5_prime_pow_dvd_cleared_pair (by omega) (by positivity) (by positivity)
      (by simpa only [rvQ0] using hform0) hform1 (rvI_eq_st6 n) hp hp_le_10n h11n_lt_psq hval
  · -- st7 = (10n, 7n, 8n, 7n, 6n), M1 = 11n, Df = [7, 10], Nf = [6, 11]
    rw [hst] at hgap
    simp only [rvDfList, rvNfList, List.map, List.sum_cons, List.sum_nil, add_zero] at hgap
    have hform1 := euler_cleared_linear_form (h := 10 * n) (i := 7 * n) (j := 8 * n) (k := 7 * n)
      (e := 6 * n) (by omega) (by omega) (by omega)
    dsimp only at hform1
    rw [show max (10 * n + 7 * n - 6 * n) (8 * n + 7 * n - 6 * n) = 11 * n by omega] at hform1
    have hval : ((7 * n).factorial * (10 * n).factorial).factorization p + (rvWindows i).r ≤
        ((6 * n).factorial * (11 * n).factorial).factorization p := by
      rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Finsupp.add_apply, Finsupp.add_apply]
      have h7 := hfac_hi 7 (by omega) (by omega)
      have h10 := hfac_hi 10 (by omega) (by omega)
      have h6 := hfac_lo 6 (by omega)
      have h11 := hfac_lo 11 (by omega)
      omega
    exact s5_prime_pow_dvd_cleared_pair (by omega) (by positivity) (by positivity)
      (by simpa only [rvQ0] using hform0) hform1 (rvI_eq_st7 n) hp hp_le_10n h11n_lt_psq hval

/-- Helper: a Finset product of pairwise coprime natural numbers divides an integer `z` whenever
each factor divides `z`. -/
theorem finset_prod_dvd_int_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (z : ℤ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, ((f a : ℕ) : ℤ) ∣ z) :
    ((∏ a ∈ s, f a : ℕ) : ℤ) ∣ z := by
  rw [Int.natCast_dvd]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : f a ∣ z.natAbs := Int.natCast_dvd.mp (hdvd a (Finset.mem_insert_self a t))
    have ht_dvd : (∏ b ∈ t, f b) ∣ z.natAbs :=
      ih (fun b hb c hc hbc =>
          hcop b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)
        (fun b hb => hdvd b (Finset.mem_insert_of_mem hb))
    have hcop_at : Nat.Coprime (f a) (∏ b ∈ t, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact hcop_at.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

/-- Total prime-power cancellation divisor `D_K(n)` over layers `0 ≤ k ≤ K` and all 22 windows. -/
noncomputable def rvD (K n : ℕ) : ℕ :=
  ∏ x ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 22)),
    primeWindowProd (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n ^ (rvWindows x.2).r

theorem rvD_pos (K n : ℕ) : 0 < rvD K n := by
  unfold rvD
  refine Finset.prod_pos fun x _ => pow_pos (primeWindowProd_pos _ _ _) _

/-- **Global Multi-Layer Cancellation Theorem:** For every `K : ℕ` and every `n ≥ rvThreshold K`,
`(rvD K n : ℤ)` divides BOTH `rvP0 n` and `rvQ0 n`. -/
theorem rvD_dvd_base_pair (K n : ℕ) (hn : rvThreshold K ≤ n) :
    ((rvD K n : ℕ) : ℤ) ∣ rvP0 n ∧ ((rvD K n : ℕ) : ℤ) ∣ rvQ0 n := by
  have hsingle : ∀ x ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 22)),
      ((primeWindowProd (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n ^ (rvWindows x.2).r : ℕ) : ℤ) ∣
        rvP0 n ∧
      ((primeWindowProd (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n ^ (rvWindows x.2).r : ℕ) : ℤ) ∣
        rvQ0 n := by
    intro x hx
    have hxk : x.1 ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).1)
    have hprod_eq :
        primeWindowProd (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n ^ (rvWindows x.2).r =
          ∏ p ∈ primeWindowSet (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n, p ^ (rvWindows x.2).r := by
      unfold primeWindowProd
      rw [Finset.prod_pow]
    rw [hprod_eq]
    have hcop_p : ∀ p ∈ primeWindowSet (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n,
        ∀ q ∈ primeWindowSet (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n, p ≠ q →
          Nat.Coprime (p ^ (rvWindows x.2).r) (q ^ (rvWindows x.2).r) := by
      intro p hp q hq hpq
      rw [primeWindowSet, Finset.mem_filter] at hp hq
      exact ((Nat.coprime_primes hp.2 hq.2).mpr hpq).pow _ _
    exact ⟨finset_prod_dvd_int_of_pairwise_coprime _ _ (rvP0 n) hcop_p
        (fun p hp => (rv_prime_pow_dvd_base_pair K x.1 hxk x.2 n hn hp).1),
      finset_prod_dvd_int_of_pairwise_coprime _ _ (rvQ0 n) hcop_p
        (fun p hp => (rv_prime_pow_dvd_base_pair K x.1 hxk x.2 n hn hp).2)⟩
  have hcop_x : ∀ x ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 22)),
      ∀ y ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 22)), x ≠ y →
        Nat.Coprime
          (primeWindowProd (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n ^ (rvWindows x.2).r)
          (primeWindowProd (rvAlpha y.1 y.2) (rvBeta y.1 y.2) n ^ (rvWindows y.2).r) := by
    intro x _ y _ hxy
    refine Nat.Coprime.pow _ _ ?_
    unfold primeWindowProd
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hdisj := disjoint_primeWindowSet (rv_windows_disjoint_endpoints hxy) n
    have hpq : p ≠ q := fun heq =>
      (Finset.disjoint_left.mp hdisj) hp (heq ▸ hq)
    rw [primeWindowSet, Finset.mem_filter] at hp hq
    exact (Nat.coprime_primes hp.2 hq.2).mpr hpq
  unfold rvD
  exact ⟨finset_prod_dvd_int_of_pairwise_coprime _ _ (rvP0 n) hcop_x (fun x hx => (hsingle x hx).1),
    finset_prod_dvd_int_of_pairwise_coprime _ _ (rvQ0 n) hcop_x (fun x hx => (hsingle x hx).2)⟩

/-! ### Shifted Sieved Approximants `(rvP K n, rvQ K n)` & `WeakPNT` Exponent Engine -/

/-- Sieved integer numerator `P_K(n) = rvP0(n + N_0(K)) / D_K(n + N_0(K))`. -/
noncomputable def rvP (K n : ℕ) : ℤ :=
  rvP0 (n + rvThreshold K) / ((rvD K (n + rvThreshold K) : ℕ) : ℤ)

/-- Sieved integer denominator `Q_K(n) = rvQ0(n + N_0(K)) / D_K(n + N_0(K))`. -/
noncomputable def rvQ (K n : ℕ) : ℤ :=
  rvQ0 (n + rvThreshold K) / ((rvD K (n + rvThreshold K) : ℕ) : ℤ)

/-- Sieved consecutive-row integer matrix `M_K(n)` for `cmf_irrationality_measure_le`. -/
noncomputable def rvMatrix (K n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![rvP K n, rvQ K n; rvP K (n + 1), rvQ K (n + 1)]

theorem rvD_mul_rvP (K n : ℕ) :
    ((rvD K (n + rvThreshold K) : ℕ) : ℤ) * rvP K n = rvP0 (n + rvThreshold K) :=
  Int.mul_ediv_cancel' (rvD_dvd_base_pair K (n + rvThreshold K) (by omega)).1

theorem rvD_mul_rvQ (K n : ℕ) :
    ((rvD K (n + rvThreshold K) : ℕ) : ℤ) * rvQ K n = rvQ0 (n + rvThreshold K) :=
  Int.mul_ediv_cancel' (rvD_dvd_base_pair K (n + rvThreshold K) (by omega)).2

theorem rv_sieved_Q_eq (K n : ℕ) :
    (rvQ K n : ℝ) =
      ((lcmUpto (10 * (n + rvThreshold K)) : ℝ) ^ 2 / (rvD K (n + rvThreshold K) : ℝ)) *
        (rvB (n + rvThreshold K) : ℝ) := by
  have hDpos : (0 : ℝ) < (rvD K (n + rvThreshold K) : ℝ) := by exact_mod_cast rvD_pos K _
  have hmul : (rvD K (n + rvThreshold K) : ℝ) * (rvQ K n : ℝ) =
      (rvQ0 (n + rvThreshold K) : ℝ) := by exact_mod_cast rvD_mul_rvQ K n
  have hQ0 : (rvQ0 (n + rvThreshold K) : ℝ) =
      (lcmUpto (10 * (n + rvThreshold K)) : ℝ) ^ 2 * (rvB (n + rvThreshold K) : ℝ) := by
    unfold rvQ0; push_cast; ring
  rw [hQ0] at hmul
  rw [div_mul_eq_mul_div, eq_div_iff hDpos.ne']
  linarith

theorem rv_sieved_linear_form (K n : ℕ) :
    (rvQ K n : ℝ) * zetaTwo - (rvP K n : ℝ) =
      ((lcmUpto (10 * (n + rvThreshold K)) : ℝ) ^ 2 / (rvD K (n + rvThreshold K) : ℝ)) *
        rvI (n + rvThreshold K) := by
  have hDpos : (0 : ℝ) < (rvD K (n + rvThreshold K) : ℝ) := by exact_mod_cast rvD_pos K _
  have hP : (rvD K (n + rvThreshold K) : ℝ) * (rvP K n : ℝ) =
      (rvP0 (n + rvThreshold K) : ℝ) := by exact_mod_cast rvD_mul_rvP K n
  have hQ : (rvD K (n + rvThreshold K) : ℝ) * (rvQ K n : ℝ) =
      (rvQ0 (n + rvThreshold K) : ℝ) := by exact_mod_cast rvD_mul_rvQ K n
  have hbase := rv_base_linear_form (n + rvThreshold K)
  rw [div_mul_eq_mul_div, eq_div_iff hDpos.ne']
  linear_combination hbase + zetaTwo * hQ - hP

/-- Nonsingularity of every sieved consecutive-row matrix `rvMatrix K n`. -/
theorem rvMatrix_det_ne_zero (K n : ℕ) : (rvMatrix K n).det ≠ 0 := by
  intro hzero
  have hdet0 : rvP K n * rvQ K (n + 1) - rvQ K n * rvP K (n + 1) = 0 := by
    simpa [rvMatrix, Matrix.det_fin_two] using hzero
  have hP0 := rvD_mul_rvP K n
  have hQ0 := rvD_mul_rvQ K n
  have hP1 := rvD_mul_rvP K (n + 1)
  have hQ1 := rvD_mul_rvQ K (n + 1)
  rw [show n + 1 + rvThreshold K = (n + rvThreshold K) + 1 by omega] at hP1 hQ1
  have hbase_zero : (rvBaseMatrix (n + rvThreshold K)).det = 0 := by
    simp only [rvBaseMatrix, Matrix.det_fin_two]
    set d0 : ℤ := ((rvD K (n + rvThreshold K) : ℕ) : ℤ)
    set d1 : ℤ := ((rvD K ((n + rvThreshold K) + 1) : ℕ) : ℤ)
    calc rvP0 (n + rvThreshold K) * rvQ0 ((n + rvThreshold K) + 1) -
          rvQ0 (n + rvThreshold K) * rvP0 ((n + rvThreshold K) + 1)
        = (d0 * rvP K n) * (d1 * rvQ K (n + 1)) -
            (d0 * rvQ K n) * (d1 * rvP K (n + 1)) := by rw [← hP0, ← hQ0, ← hP1, ← hQ1]
      _ = d0 * d1 * (rvP K n * rvQ K (n + 1) - rvQ K n * rvP K (n + 1)) := by ring
      _ = 0 := by rw [hdet0, mul_zero]
  exact rvBaseMatrix_det_ne_zero (n + rvThreshold K) hbase_zero

/-- Exact rational single-layer window gain `W_k` (for `k : ℕ`). -/
def rvLayerSumQ (k : ℕ) : ℚ :=
  ∑ i : Fin 22, ((rvWindows i).r : ℚ) * (1 / ((k : ℚ) + rvA k i) - 1 / ((k : ℚ) + rvBEnd i))

/-- Real single-layer window gain `W_k`. -/
noncomputable def rvLayerSum (k : ℕ) : ℝ :=
  ∑ i : Fin 22, ((rvWindows i).r : ℝ) * (rvBeta k i - rvAlpha k i)

theorem rvLayerSum_eq_ratCast (k : ℕ) : rvLayerSum k = (rvLayerSumQ k : ℝ) := by
  unfold rvLayerSum rvLayerSumQ rvBeta rvAlpha
  push_cast
  rfl

/-- Total window gain `W(K) = ∑_{k=0}^K W_k`. -/
noncomputable def rvWindowSum (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), rvLayerSum k

/-- **`WeakPNT` Asymptotic Slope of the Sieved Denominator Factor:**
`log (lcmUpto(10 n)^2 / D_K(n)) / n → 20 - rvWindowSum K`. -/
theorem tendsto_log_rvFactor_div (K : ℕ) :
    Tendsto
      (fun n : ℕ => Real.log ((lcmUpto (10 * n) : ℝ) ^ 2 / (rvD K n : ℝ)) / (n : ℝ))
      atTop (𝓝 (20 - rvWindowSum K)) := by
  have hL : Tendsto (fun n : ℕ => 2 * (Real.log (lcmUpto (10 * n) : ℝ) / (n : ℝ)))
      atTop (𝓝 (2 * (10 : ℝ))) :=
    (tendsto_log_lcmUpto_mul_div 10).const_mul 2
  have hD : Tendsto
      (fun n : ℕ =>
        ∑ x ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 22)),
          ((rvWindows x.2).r : ℝ) *
            (Real.log (primeWindowProd (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n : ℝ) / (n : ℝ)))
      atTop
      (𝓝 (∑ x ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 22)),
        ((rvWindows x.2).r : ℝ) * (rvBeta x.1 x.2 - rvAlpha x.1 x.2))) := by
    have hsum_tend : ∀ (s : Finset (ℕ × Fin 22)),
        Tendsto
          (fun n : ℕ =>
            ∑ x ∈ s, ((rvWindows x.2).r : ℝ) *
              (Real.log (primeWindowProd (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n : ℝ) / (n : ℝ)))
          atTop
          (𝓝 (∑ x ∈ s, ((rvWindows x.2).r : ℝ) * (rvBeta x.1 x.2 - rvAlpha x.1 x.2))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
      | insert x t hx ih =>
        simp only [Finset.sum_insert hx]
        exact ((tendsto_log_primeWindowProd_div (rvAlpha x.1 x.2) (rvBeta x.1 x.2)
          (rvAlpha_pos x.1 x.2).le (rvAlpha_lt_rvBeta x.1 x.2).le).const_mul _).add ih
    exact hsum_tend _
  have hsum_eq :
      ∑ x ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 22)),
        ((rvWindows x.2).r : ℝ) * (rvBeta x.1 x.2 - rvAlpha x.1 x.2) = rvWindowSum K := by
    rw [Finset.sum_product]
    rfl
  rw [hsum_eq] at hD
  have hsub := hL.sub hD
  rw [show 2 * (10 : ℝ) - rvWindowSum K = 20 - rvWindowSum K by ring] at hsub
  refine hsub.congr fun n => ?_
  have hLpos : (0 : ℝ) < (lcmUpto (10 * n) : ℝ) := by
    exact_mod_cast PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (10 * n)
  have hDpos : (0 : ℝ) < (rvD K n : ℝ) := by exact_mod_cast rvD_pos K n
  have hlogD : Real.log (rvD K n : ℝ) =
      ∑ x ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 22)),
        ((rvWindows x.2).r : ℝ) *
          Real.log (primeWindowProd (rvAlpha x.1 x.2) (rvBeta x.1 x.2) n : ℝ) := by
    unfold rvD
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro x _
      exact_mod_cast pow_ne_zero _ (primeWindowProd_ne_zero _ _ _)
  rw [Real.log_div (pow_ne_zero 2 hLpos.ne') hDpos.ne', Real.log_pow, hlogD, sub_div,
    Finset.sum_div]
  simp only [Nat.cast_ofNat, mul_div_assoc]

/-- Converting `log (f n) / n → L` into a uniform all-`n` exponential envelope
`f n ≤ C * exp ((L + δ) * n)` with `1 ≤ C`. -/
theorem exists_rvFactor_le_exp (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      (lcmUpto (10 * n) : ℝ) ^ 2 / (rvD K n : ℝ) ≤
        C * Real.exp ((20 - rvWindowSum K + δ) * (n : ℝ)) := by
  have hev := (tendsto_log_rvFactor_div K).eventually
    (gt_mem_nhds (show 20 - rvWindowSum K < 20 - rvWindowSum K + δ by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let f : ℕ → ℝ := fun n => (lcmUpto (10 * n) : ℝ) ^ 2 / (rvD K n : ℝ)
  let C : ℝ := 1 + ∑ m ∈ Finset.range (N + 1),
    f m * Real.exp (-((20 - rvWindowSum K + δ) * (m : ℝ)))
  have hterm_nn : ∀ m : ℕ, 0 ≤ f m * Real.exp (-((20 - rvWindowSum K + δ) * (m : ℝ))) := by
    intro m
    have hL : (0 : ℝ) < (lcmUpto (10 * m) : ℝ) := by
      exact_mod_cast PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (10 * m)
    have hD : (0 : ℝ) < (rvD K m : ℝ) := by exact_mod_cast rvD_pos K m
    positivity
  have hC1 : 1 ≤ C := by
    have hs : 0 ≤ ∑ m ∈ Finset.range (N + 1),
        f m * Real.exp (-((20 - rvWindowSum K + δ) * (m : ℝ))) :=
      Finset.sum_nonneg fun m _ => hterm_nn m
    linarith
  refine ⟨C, hC1, fun n => ?_⟩
  by_cases hn : N + 1 ≤ n
  · have hle : Real.log (f n) / (n : ℝ) < 20 - rvWindowSum K + δ := hN n (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog : Real.log (f n) < (20 - rvWindowSum K + δ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hle
    have hf_pos : 0 < f n := by
      have hL : (0 : ℝ) < (lcmUpto (10 * n) : ℝ) := by
        exact_mod_cast PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (10 * n)
      have hD : (0 : ℝ) < (rvD K n : ℝ) := by exact_mod_cast rvD_pos K n
      positivity
    have hexp : f n ≤ Real.exp ((20 - rvWindowSum K + δ) * (n : ℝ)) := by
      rw [← Real.exp_log hf_pos]
      exact Real.exp_le_exp.mpr hlog.le
    exact hexp.trans (le_mul_of_one_le_left (Real.exp_pos _).le hC1)
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hleC : f n * Real.exp (-((20 - rvWindowSum K + δ) * (n : ℝ))) ≤ C := by
      have h1 := Finset.single_le_sum (fun m _ => hterm_nn m) hmem
      linarith
    have hmul := mul_le_mul_of_nonneg_right hleC
      (Real.exp_pos ((20 - rvWindowSum K + δ) * (n : ℝ))).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul

/-- **Master `WeakPNT` `S_5` Prime-Window Irrationality-Measure Bridge for `ζ(2)`:**
For ANY layer cutoff `K : ℕ` and any target exponent `μ` strictly exceeding the `K`-layer
sieved exponent `1 + (log 107495424 + (20 - W(K))) / (-log(27 / 3276800000) - (20 - W(K)))`,
we have `¬ LiouvilleWith μ zetaTwo`. -/
theorem rv_weakPnt_not_liouvilleWith_of_K (K : ℕ) (μ : ℝ)
    (hτ_pos : 0 < -Real.log ((27 : ℝ) / 3276800000) - (20 - rvWindowSum K))
    (hσ_pos : 0 < Real.log 107495424 + (20 - rvWindowSum K))
    (hμ : 1 + (Real.log 107495424 + (20 - rvWindowSum K)) /
        (-Real.log ((27 : ℝ) / 3276800000) - (20 - rvWindowSum K)) < μ) :
    ¬ LiouvilleWith μ zetaTwo := by
  set L : ℝ := 20 - rvWindowSum K
  set c0 : ℝ := -Real.log ((27 : ℝ) / 3276800000)
  set c1 : ℝ := Real.log 107495424
  have hμ1 : 1 < μ := by
    have hdiv : 0 < (c1 + L) / (c0 - L) := div_pos hσ_pos hτ_pos
    linarith
  have hgap : 0 < (μ - 1) * (c0 - L) - (c1 + L) := by
    have h1 : (c1 + L) / (c0 - L) < μ - 1 := by linarith
    have h2 := (div_lt_iff₀ hτ_pos).mp h1
    linarith
  set δ : ℝ := min ((c0 - L) / 4) (((μ - 1) * (c0 - L) - (c1 + L)) / (2 * (μ + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hgap (by linarith))
  have hδ1 : δ ≤ (c0 - L) / 4 := min_le_left _ _
  have hδ2 : δ ≤ ((μ - 1) * (c0 - L) - (c1 + L)) / (2 * (μ + 1)) := min_le_right _ _
  set σ : ℝ := c1 + L + 2 * δ
  set τ : ℝ := c0 - L - δ
  have hσ : 0 < σ := by linarith
  have hτ : 0 < τ := by linarith
  have hμ_exp : 1 + σ / τ < μ := by
    rw [show μ = 1 + (μ - 1) by ring, add_lt_add_iff_left, div_lt_iff₀ hτ]
    have hmul : δ * (2 * (μ + 1)) ≤ (μ - 1) * (c0 - L) - (c1 + L) :=
      (le_div_iff₀ (by linarith)).mp hδ2
    have hstrict : (μ + 1) * δ < 2 * (μ + 1) * δ := by nlinarith
    nlinarith
  obtain ⟨C_d, hCd1, hCd⟩ := exists_rvFactor_le_exp K hδ_pos
  have hlin_poly : ∀ m : ℕ, ((7 * m + 1 : ℕ) : ℝ) ≤ (7 / δ + 1) * Real.exp (δ * (m : ℝ)) := by
    intro m
    have hexp := Real.add_one_le_exp (δ * (m : ℝ))
    have h7δ : 0 < 7 / δ + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hexp h7δ.le
    have hid : (7 / δ + 1) * (δ * (m : ℝ) + 1) =
        7 * (m : ℝ) + 1 + 7 / δ + δ * (m : ℝ) := by
      field_simp [hδ_pos.ne']; ring
    push_cast
    nlinarith [show (0 : ℝ) ≤ 7 / δ + δ * (m : ℝ) by positivity]
  set N0 : ℕ := rvThreshold K
  set C_q : ℝ := C_d * (7 / δ + 1) * Real.exp (σ * ((N0 + 1 : ℕ) : ℝ))
  set C_r : ℝ := C_d * zetaTwo
  have hCq1 : 1 ≤ C_q := by
    have h7δ_pos : 0 < 7 / δ := by positivity
    have h1 : 1 ≤ 7 / δ + 1 := by linarith
    have h2 : 1 ≤ Real.exp (σ * ((N0 + 1 : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
    have h3 : 1 ≤ C_d * (7 / δ + 1) := one_le_mul_of_one_le_of_one_le hCd1 h1
    exact one_le_mul_of_one_le_of_one_le h3 h2
  have hCr_pos : 0 < C_r := mul_pos (by linarith) zetaTwo_pos
  have hQ_single : ∀ n : ℕ,
      |(rvQ K n : ℝ)| ≤ (C_d * (7 / δ + 1)) * Real.exp (σ * ((n + N0 : ℕ) : ℝ)) := by
    intro n
    set m : ℕ := n + N0
    rw [rv_sieved_Q_eq K n, abs_mul, abs_of_nonneg (by positivity)]
    have h1 := hCd m
    have h2 := abs_rvB_le_bound m
    have h3 := hlin_poly m
    have hpow : (107495424 : ℝ) ^ m = Real.exp (c1 * (m : ℝ)) := by
      simp only [c1]; rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    calc ((lcmUpto (10 * m) : ℝ) ^ 2 / (rvD K m : ℝ)) * |(rvB m : ℝ)|
        ≤ (C_d * Real.exp ((L + δ) * (m : ℝ))) *
            (((7 / δ + 1) * Real.exp (δ * (m : ℝ))) * Real.exp (c1 * (m : ℝ))) := by
          refine mul_le_mul h1 ?_ (abs_nonneg _) (by positivity)
          rw [← hpow]
          exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
      _ = (C_d * (7 / δ + 1)) *
            (Real.exp ((L + δ) * (m : ℝ)) * Real.exp (δ * (m : ℝ)) * Real.exp (c1 * (m : ℝ))) := by
          ring
      _ = (C_d * (7 / δ + 1)) * Real.exp (σ * (m : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          simp only [σ]; ring
  have hR_single : ∀ n : ℕ,
      |(rvQ K n : ℝ) * zetaTwo - (rvP K n : ℝ)| ≤ C_r * Real.exp (-τ * ((n + N0 : ℕ) : ℝ)) := by
    intro n
    set m : ℕ := n + N0
    rw [rv_sieved_linear_form K n, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (rvI_pos m)]
    have h1 := hCd m
    have h2 := rvI_le_geom m
    have hpow : ((27 : ℝ) / 3276800000) ^ m = Real.exp (-c0 * (m : ℝ)) := by
      simp only [c0]; rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    calc ((lcmUpto (10 * m) : ℝ) ^ 2 / (rvD K m : ℝ)) * rvI m
        ≤ (C_d * Real.exp ((L + δ) * (m : ℝ))) * (zetaTwo * Real.exp (-c0 * (m : ℝ))) := by
          rw [← hpow]
          exact mul_le_mul h1 h2 (rvI_pos m).le (by positivity)
      _ = C_r * (Real.exp ((L + δ) * (m : ℝ)) * Real.exp (-c0 * (m : ℝ))) := by
          simp only [C_r]; ring
      _ = C_r * Real.exp (-τ * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 2; simp only [τ]; ring
  refine not_liouvilleWith_of_forall_pos hμ_exp fun ε hε =>
    cmf_irrationality_measure_le zetaTwo (rvMatrix K) σ τ C_q C_r hσ hτ hCq1 hCr_pos
      (rvMatrix_det_ne_zero K) ?_ ?_ ε hε
  · intro n j
    fin_cases j
    · simp only [Fin.zero_eta, rvMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := hQ_single n
      have hexp : Real.exp (σ * ((n + N0 : ℕ) : ℝ)) ≤
          Real.exp (σ * ((N0 + 1 : ℕ) : ℝ)) * Real.exp (σ * (n : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast; nlinarith
      calc |(rvQ K n : ℝ)|
          ≤ (C_d * (7 / δ + 1)) * Real.exp (σ * ((n + N0 : ℕ) : ℝ)) := h1
        _ ≤ (C_d * (7 / δ + 1)) * (Real.exp (σ * ((N0 + 1 : ℕ) : ℝ)) * Real.exp (σ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = C_q * Real.exp (σ * (n : ℝ)) := by simp only [C_q]; ring
    · simp only [Fin.mk_one, rvMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := hQ_single (n + 1)
      have hexp : Real.exp (σ * ((n + 1 + N0 : ℕ) : ℝ)) =
          Real.exp (σ * ((N0 + 1 : ℕ) : ℝ)) * Real.exp (σ * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp] at h1
      simpa only [C_q, mul_assoc] using h1
  · intro n j
    fin_cases j
    · simp only [Fin.zero_eta, rvMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := hR_single n
      have hexp : Real.exp (-τ * ((n + N0 : ℕ) : ℝ)) ≤ Real.exp (-τ * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr; push_cast; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hexp hCr_pos.le)
    · simp only [Fin.mk_one, rvMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := hR_single (n + 1)
      have hexp : Real.exp (-τ * ((n + 1 + N0 : ℕ) : ℝ)) ≤ Real.exp (-τ * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr; push_cast; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hexp hCr_pos.le)

/-! ### Certified `log 3`, `log 5`, Exact `W_0, W_1, W_2, L`, and Universal Telescoping Tail -/

/-- Certified 5-digit enclosure `0.40546 < log (3 / 2) < 0.40547` (Taylor degree 9). -/
theorem log_three_div_two_mem :
    (40546 : ℝ) / 100000 < Real.log ((3 : ℝ) / 2) ∧
      Real.log ((3 : ℝ) / 2) < (40547 : ℝ) / 100000 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := (exp_mem_of_bound ((40546 : ℝ) / 100000)
      (by rw [abs_le]; constructor <;> norm_num) 9 (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 40547 / 100000) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

/-- Certified 5-digit enclosure `0.22314 < log (5 / 4) < 0.22315` (Taylor degree 8). -/
theorem log_five_div_four_mem :
    (22314 : ℝ) / 100000 < Real.log ((5 : ℝ) / 4) ∧
      Real.log ((5 : ℝ) / 4) < (22315 : ℝ) / 100000 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := (exp_mem_of_bound ((22314 : ℝ) / 100000)
      (by rw [abs_le]; constructor <;> norm_num) 8 (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 22315 / 100000) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

/-- Certified upper bound `Real.log 107495424 < 184930 / 10000` (`18.49296 < 18.4930`). -/
theorem log_107495424_lt : Real.log (107495424 : ℝ) < (184930 : ℝ) / 10000 := by
  have hid : Real.log (107495424 : ℝ) =
      22 * Real.log 2 + 8 * Real.log ((3 : ℝ) / 2) := by
    have hpow : (107495424 : ℝ) = (2 : ℝ) ^ (22 : ℕ) * ((3 : ℝ) / 2) ^ (8 : ℕ) := by norm_num
    rw [hpow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hid]
  have h2 := Real.log_two_lt_d9
  have h3 := log_three_div_two_mem.2
  linarith

/-- Certified lower bound `186142 / 10000 < -Real.log (27 / 3276800000)` (`18.6142 < 18.61430`). -/
theorem neg_log_rv_rho_gt : (186142 : ℝ) / 10000 < -Real.log ((27 : ℝ) / 3276800000) := by
  have hid : -Real.log ((27 : ℝ) / 3276800000) =
      27 * Real.log 2 + 5 * Real.log ((5 : ℝ) / 4) - 3 * Real.log ((3 : ℝ) / 2) := by
    have hpow : ((27 : ℝ) / 3276800000) =
        ((3 : ℝ) / 2) ^ (3 : ℕ) / ((2 : ℝ) ^ (27 : ℕ) * ((5 : ℝ) / 4) ^ (5 : ℕ)) := by norm_num
    rw [hpow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hid]
  have h2 := Real.log_two_gt_d9
  have h5 := log_five_div_four_mem.1
  have h3 := log_three_div_two_mem.2
  linarith

/-- Exact rational sum of lengths `L = ∑_{i=0}^{21} r_i * (b_i - a_i) = 217 / 330`. -/
def rvTotalLenQ : ℚ :=
  ∑ i : Fin 22, ((rvWindows i).r : ℚ) *
    (((rvWindows i).bNum : ℚ) / ((rvWindows i).bDen : ℚ) -
      ((rvWindows i).aNum : ℚ) / ((rvWindows i).aDen : ℚ))

theorem rvLayerSumQ_zero : rvLayerSumQ 0 = 1249 / 168 := by
  norm_num [rvLayerSumQ, Fin.sum_univ_succ, rvWindows, rvA, rvANum, rvADen, rvBEnd]

theorem rvLayerSumQ_one : rvLayerSumQ 1 = 220855 / 684684 := by
  norm_num [rvLayerSumQ, Fin.sum_univ_succ, rvWindows, rvA, rvANum, rvADen, rvBEnd]

theorem rvLayerSumQ_two : rvLayerSumQ 2 = 399668083 / 3650610600 := by
  norm_num [rvLayerSumQ, Fin.sum_univ_succ, rvWindows, rvA, rvANum, rvADen, rvBEnd]

theorem rvTotalLenQ_eq : rvTotalLenQ = 217 / 330 := by
  norm_num [rvTotalLenQ, Fin.sum_univ_succ, rvWindows]

theorem rvWindowSum_zero_eq : rvWindowSum 0 = (1249 : ℝ) / 168 := by
  unfold rvWindowSum
  rw [Finset.sum_range_one, rvLayerSum_eq_ratCast, rvLayerSumQ_zero]
  norm_num

theorem rvWindowSum_one_eq :
    rvWindowSum 1 = (1249 : ℝ) / 168 + (220855 : ℝ) / 684684 := by
  unfold rvWindowSum
  rw [Finset.sum_range_succ, Finset.sum_range_one, rvLayerSum_eq_ratCast, rvLayerSum_eq_ratCast,
    rvLayerSumQ_zero, rvLayerSumQ_one]
  norm_num

theorem rvWindowSum_two_eq :
    rvWindowSum 2 = (1249 : ℝ) / 168 + (220855 : ℝ) / 684684 + (399668083 : ℝ) / 3650610600 := by
  unfold rvWindowSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    rvLayerSum_eq_ratCast, rvLayerSum_eq_ratCast, rvLayerSum_eq_ratCast,
    rvLayerSumQ_zero, rvLayerSumQ_one, rvLayerSumQ_two]
  norm_num

/-- Universal layer lower bound for `k ≥ 1`:
`W_k ≥ (217 / 330) * (1 / (k + 1) - 1 / (k + 2))`. -/
theorem rvLayerSum_ge_telescope {k : ℕ} (hk : 1 ≤ k) :
    ((217 : ℝ) / 330) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) ≤ rvLayerSum k := by
  have hk_ne : k ≠ 0 := by omega
  have hlen : ((217 : ℝ) / 330) = (rvTotalLenQ : ℝ) := by rw [rvTotalLenQ_eq]; norm_num
  rw [hlen]
  unfold rvTotalLenQ rvLayerSum
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha_eq : (rvA k i : ℝ) = ((rvWindows i).aNum : ℝ) / ((rvWindows i).aDen : ℝ) := by
    unfold rvA rvANum rvADen; simp [hk_ne]
  have hb_eq : (rvBEnd i : ℝ) = ((rvWindows i).bNum : ℝ) / ((rvWindows i).bDen : ℝ) := by
    unfold rvBEnd; push_cast; rfl
  have ha0 : 0 < (rvA k i : ℝ) := rvA_pos k i
  have hb0 : 0 < (rvBEnd i : ℝ) := rvBEnd_pos i
  have hb1 : (rvBEnd i : ℝ) < 1 := rvBEnd_lt_one i
  have hab : (rvA k i : ℝ) < (rvBEnd i : ℝ) := rvA_lt_rvBEnd k i
  have hka : 0 < (k : ℝ) + (rvA k i : ℝ) := by positivity
  have hkb : 0 < (k : ℝ) + (rvBEnd i : ℝ) := by positivity
  have hdiff : rvBeta k i - rvAlpha k i =
      ((rvBEnd i : ℝ) - (rvA k i : ℝ)) / (((k : ℝ) + (rvA k i : ℝ)) * ((k : ℝ) + (rvBEnd i : ℝ))) := by
    unfold rvBeta rvAlpha
    field_simp [hka.ne', hkb.ne']
    ring
  have htel : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have hden_le : ((k : ℝ) + (rvA k i : ℝ)) * ((k : ℝ) + (rvBEnd i : ℝ)) ≤
      ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
    nlinarith
  have hstep : ((rvBEnd i : ℝ) - (rvA k i : ℝ)) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) ≤
      rvBeta k i - rvAlpha k i := by
    rw [hdiff, htel, mul_one_div]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos hka hkb) hden_le
  rw [← ha_eq, ← hb_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- Universal upper bound `rvLayerSum k ≤ 2 / k^2` for `k ≥ 1`. -/
theorem rvLayerSum_le_two_div_sq {k : ℕ} (hk : 1 ≤ k) :
    rvLayerSum k ≤ 2 / ((k : ℝ) * (k : ℝ)) := by
  have hk_ne : k ≠ 0 := by omega
  have hlen : (rvTotalLenQ : ℝ) = 217 / 330 := by rw [rvTotalLenQ_eq]; norm_num
  have hsum_ub : rvLayerSum k ≤ (rvTotalLenQ : ℝ) / ((k : ℝ) * (k : ℝ)) := by
    unfold rvTotalLenQ rvLayerSum
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have ha_eq : (rvA k i : ℝ) = ((rvWindows i).aNum : ℝ) / ((rvWindows i).aDen : ℝ) := by
      unfold rvA rvANum rvADen; simp [hk_ne]
    have hb_eq : (rvBEnd i : ℝ) = ((rvWindows i).bNum : ℝ) / ((rvWindows i).bDen : ℝ) := by
      unfold rvBEnd; push_cast; rfl
    have ha := rvA_pos k i
    have hb := rvBEnd_pos i
    have hab := rvA_lt_rvBEnd k i
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : rvBeta k i - rvAlpha k i =
        ((rvBEnd i : ℝ) - (rvA k i : ℝ)) /
          (((k : ℝ) + (rvA k i : ℝ)) * ((k : ℝ) + (rvBEnd i : ℝ))) := by
      unfold rvBeta rvAlpha
      field_simp [show (k : ℝ) + (rvA k i : ℝ) ≠ 0 by linarith,
        show (k : ℝ) + (rvBEnd i : ℝ) ≠ 0 by linarith]
      ring
    rw [h1, ← ha_eq, ← hb_eq, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  rw [hlen] at hsum_ub
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkk : (0 : ℝ) < (k : ℝ) * (k : ℝ) := by positivity
  exact hsum_ub.trans (div_le_div_of_nonneg_right (by norm_num : (217 : ℝ) / 330 ≤ 2) hkk.le)

/-- Universal upper bound `rvWindowSum K ≤ 12` for ALL `K : ℕ`. -/
theorem rvWindowSum_le_twelve (K : ℕ) : rvWindowSum K ≤ 12 := by
  rcases eq_or_ne K 0 with rfl | hK
  · rw [rvWindowSum_zero_eq]; norm_num
  · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    have htot : ∀ M : ℕ, 1 ≤ M → rvWindowSum M ≤ 10 + 2 * (1 - 1 / (M : ℝ)) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base =>
        rw [rvWindowSum_one_eq]; norm_num
      | succ m hm ih =>
        have hstep : rvWindowSum (m + 1) = rvWindowSum m + rvLayerSum (m + 1) := by
          unfold rvWindowSum; rw [Finset.sum_range_succ]
        rw [hstep]
        have hlay := rvLayerSum_le_two_div_sq (k := m + 1) (by omega)
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have htel : 2 / (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤
            2 * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
          have h1 : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
              1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            push_cast
            field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ) + 1 ≠ 0 by linarith]
            ring
          rw [h1, mul_one_div]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          push_cast; nlinarith
        linarith
    have hM := htot K hK1
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hinv : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    linarith

/-- **Symbolic Telescoping Lower Bound for `rvWindowSum K` (`K ≥ 2`):**
`rvWindowSum K ≥ W_0 + W_1 + W_2 + (217 / 330) * (1 / 4 - 1 / (K + 2))`. -/
theorem rvWindowSum_ge_telescope (K : ℕ) (hK : 2 ≤ K) :
    (1249 : ℝ) / 168 + (220855 : ℝ) / 684684 + (399668083 : ℝ) / 3650610600 +
      ((217 : ℝ) / 330) * (1 / 4 - 1 / ((K : ℝ) + 2)) ≤ rvWindowSum K := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [rvWindowSum_two_eq]
    norm_num
  | succ k hk ih =>
    have hstep : rvWindowSum (k + 1) = rvWindowSum k + rvLayerSum (k + 1) := by
      unfold rvWindowSum
      rw [Finset.sum_range_succ]
    rw [hstep]
    have hlay := rvLayerSum_ge_telescope (k := k + 1) (by omega)
    have halg :
        (1 / 4 - 1 / (((k + 1 : ℕ) : ℝ) + 2)) =
          (1 / 4 - 1 / ((k : ℝ) + 2)) +
            (1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 2)) := by
      push_cast; ring
    rw [halg, mul_add]
    linarith

theorem rvWindowSum_100_ge : (80245 : ℝ) / 10000 ≤ rvWindowSum 100 := by
  have h := rvWindowSum_ge_telescope 100 (by norm_num)
  norm_num at h
  linarith only [h]

/-! ### Headline `WeakPNT` Irrationality Measures for `ζ(2)`, `(riemannZeta 2).re`, `π² / 6`, `π²`, and `π` -/

/-- Clean rational-threshold wrapper for `rv_weakPnt_not_liouvilleWith_of_K`: any lower bound
`W₀ ≤ rvWindowSum K` directly yields `¬ LiouvilleWith μ zetaTwo` without unfolding `rvWindowSum K`. -/
theorem rv_weakPnt_not_liouvilleWith_of_K_ge {K : ℕ} {W₀ μ : ℝ}
    (hW : W₀ ≤ rvWindowSum K)
    (hτ_lb : 0 < (186142 : ℝ) / 10000 - (20 - W₀))
    (hμ_lb : 1 + ((184930 : ℝ) / 10000 + (20 - W₀)) /
        ((186142 : ℝ) / 10000 - (20 - W₀)) < μ) :
    ¬ LiouvilleWith μ zetaTwo := by
  have hW_ub := rvWindowSum_le_twelve K
  have hc0 := neg_log_rv_rho_gt
  have hc1 := log_107495424_lt
  have hlog_pos : (0 : ℝ) < Real.log 107495424 := Real.log_pos (by norm_num)
  have hτ : 0 < -Real.log ((27 : ℝ) / 3276800000) - (20 - rvWindowSum K) := by
    linarith only [hW, hc0, hτ_lb]
  have hσ : 0 < Real.log 107495424 + (20 - rvWindowSum K) := by
    linarith only [hW_ub, hlog_pos]
  refine rv_weakPnt_not_liouvilleWith_of_K K μ hτ hσ ?_
  have hnum_lt : Real.log 107495424 + (20 - rvWindowSum K) <
      (184930 : ℝ) / 10000 + (20 - W₀) := by linarith only [hW, hc1]
  have hden_lt : (186142 : ℝ) / 10000 - (20 - W₀) <
      -Real.log ((27 : ℝ) / 3276800000) - (20 - rvWindowSum K) := by linarith only [hW, hc0]
  have hdiv_lt : (Real.log 107495424 + (20 - rvWindowSum K)) /
        (-Real.log ((27 : ℝ) / 3276800000) - (20 - rvWindowSum K)) <
      ((184930 : ℝ) / 10000 + (20 - W₀)) / ((186142 : ℝ) / 10000 - (20 - W₀)) := by
    rw [div_lt_div_iff₀ hτ hτ_lb]
    nlinarith only [hσ, hτ_lb, hnum_lt, hden_lt]
  linarith only [hdiv_lt, hμ_lb]

/-- **`K = 0` Layer Theorem (`< 31 / 5 = 6.2`):** Single-layer `S_5` prime-window measure
(`μ ≤ 6.1347 < 31 / 5`) already slashes Lean's `11.86` record nearly in half! -/
theorem rv_not_liouvilleWith_31_div_5_zetaTwo :
    ¬ LiouvilleWith ((31 : ℝ) / 5) zetaTwo :=
  rv_weakPnt_not_liouvilleWith_of_K_ge (K := 0) (W₀ := (1249 : ℝ) / 168)
    (by rw [rvWindowSum_zero_eq]) (by norm_num) (by norm_num)

/-- **`K = 1` Layer Theorem (`< 6`):** Two-layer `S_5` prime-window measure (`μ ≤ 5.8242 < 6`). -/
theorem rv_not_liouvilleWith_6_zetaTwo :
    ¬ LiouvilleWith (6 : ℝ) zetaTwo :=
  rv_weakPnt_not_liouvilleWith_of_K_ge (K := 1)
    (W₀ := (1249 : ℝ) / 168 + (220855 : ℝ) / 684684)
    (by rw [rvWindowSum_one_eq]) (by norm_num) (by norm_num)

/-- **HEADLINE THEOREM (`K = 100`, `< 28 / 5 = 5.6`):**
`¬ LiouvilleWith (28 / 5) zetaTwo` (`μ ≤ 5.5896 < 5.6`), slashing Lean's previous `WeakPNT`
`ζ(2)` measure `1186 / 100 = 11.86` by more than a factor of 2 (`C1`+`C2`+`C4`-clean)! -/
theorem rv_not_liouvilleWith_28_div_5_zetaTwo :
    ¬ LiouvilleWith ((28 : ℝ) / 5) zetaTwo :=
  rv_weakPnt_not_liouvilleWith_of_K_ge (K := 100) (W₀ := (80245 : ℝ) / 10000)
    rvWindowSum_100_ge (by norm_num) (by norm_num)

/-- Corollary `< 38 / 5 = 7.6` for `zetaTwo`. -/
theorem rv_not_liouvilleWith_38_div_5_zetaTwo :
    ¬ LiouvilleWith ((38 : ℝ) / 5) zetaTwo :=
  fun h => rv_not_liouvilleWith_28_div_5_zetaTwo (h.mono (by norm_num))

/-- Corollary `< 8` for `zetaTwo`. -/
theorem rv_not_liouvilleWith_8_zetaTwo :
    ¬ LiouvilleWith (8 : ℝ) zetaTwo :=
  fun h => rv_not_liouvilleWith_28_div_5_zetaTwo (h.mono (by norm_num))

/-- **Canonical `riemannZeta 2` Headline (`< 28 / 5 = 5.6`):** -/
theorem rv_not_liouvilleWith_28_div_5_re_riemannZeta_two :
    ¬ LiouvilleWith ((28 : ℝ) / 5) (riemannZeta 2).re := by
  rw [re_riemannZeta_two_eq_zetaTwo]
  exact rv_not_liouvilleWith_28_div_5_zetaTwo

theorem rv_not_liouvilleWith_6_re_riemannZeta_two :
    ¬ LiouvilleWith (6 : ℝ) (riemannZeta 2).re := by
  rw [re_riemannZeta_two_eq_zetaTwo]
  exact rv_not_liouvilleWith_6_zetaTwo

theorem rv_not_liouvilleWith_38_div_5_re_riemannZeta_two :
    ¬ LiouvilleWith ((38 : ℝ) / 5) (riemannZeta 2).re := by
  rw [re_riemannZeta_two_eq_zetaTwo]
  exact rv_not_liouvilleWith_38_div_5_zetaTwo

theorem rv_not_liouvilleWith_8_re_riemannZeta_two :
    ¬ LiouvilleWith (8 : ℝ) (riemannZeta 2).re := by
  rw [re_riemannZeta_two_eq_zetaTwo]
  exact rv_not_liouvilleWith_8_zetaTwo

/-- **Fourier-Free `π² / 6` Headline via Matsuoka (`< 28 / 5 = 5.6`, `C1`+`C2`+`C4`-Clean):** -/
theorem rv_not_liouvilleWith_28_div_5_pi_sq_div_six :
    ¬ LiouvilleWith ((28 : ℝ) / 5) (Real.pi ^ 2 / 6) := by
  rw [← zetaTwo_eq_pi_sq_div_six_matsuoka]
  exact rv_not_liouvilleWith_28_div_5_zetaTwo

theorem rv_not_liouvilleWith_6_pi_sq_div_six :
    ¬ LiouvilleWith (6 : ℝ) (Real.pi ^ 2 / 6) := by
  rw [← zetaTwo_eq_pi_sq_div_six_matsuoka]
  exact rv_not_liouvilleWith_6_zetaTwo

theorem rv_not_liouvilleWith_38_div_5_pi_sq_div_six :
    ¬ LiouvilleWith ((38 : ℝ) / 5) (Real.pi ^ 2 / 6) := by
  rw [← zetaTwo_eq_pi_sq_div_six_matsuoka]
  exact rv_not_liouvilleWith_38_div_5_zetaTwo

theorem rv_not_liouvilleWith_8_pi_sq_div_six :
    ¬ LiouvilleWith (8 : ℝ) (Real.pi ^ 2 / 6) := by
  rw [← zetaTwo_eq_pi_sq_div_six_matsuoka]
  exact rv_not_liouvilleWith_8_zetaTwo

/-- **Fourier-Free `π²` Headline via Matsuoka (`< 28 / 5 = 5.6`, `C1`+`C2`+`C4`-Clean):** -/
theorem rv_not_liouvilleWith_28_div_5_pi_sq :
    ¬ LiouvilleWith ((28 : ℝ) / 5) (Real.pi ^ 2) := by
  have heq : Real.pi ^ 2 = ((6 : ℚ) : ℝ) * zetaTwo := by
    rw [zetaTwo_eq_pi_sq_div_six_matsuoka]; push_cast; ring
  rw [heq, LiouvilleWith.rat_mul_iff (by norm_num : (6 : ℚ) ≠ 0)]
  exact rv_not_liouvilleWith_28_div_5_zetaTwo

theorem rv_not_liouvilleWith_6_pi_sq :
    ¬ LiouvilleWith (6 : ℝ) (Real.pi ^ 2) :=
  fun h => rv_not_liouvilleWith_28_div_5_pi_sq (h.mono (by norm_num))

theorem rv_not_liouvilleWith_38_div_5_pi_sq :
    ¬ LiouvilleWith ((38 : ℝ) / 5) (Real.pi ^ 2) :=
  fun h => rv_not_liouvilleWith_28_div_5_pi_sq (h.mono (by norm_num))

theorem rv_not_liouvilleWith_8_pi_sq :
    ¬ LiouvilleWith (8 : ℝ) (Real.pi ^ 2) :=
  fun h => rv_not_liouvilleWith_28_div_5_pi_sq (h.mono (by norm_num))

/-- **Fourier-Free `π` Corollary via `π²` (`< 56 / 5 = 11.2`, `C1`+`C2`+`C4`-Clean):** -/
theorem rv_not_liouvilleWith_56_div_5_pi :
    ¬ LiouvilleWith ((56 : ℝ) / 5) Real.pi := by
  have h := not_liouvilleWith_of_sq (p := (28 : ℝ) / 5) (by norm_num) Real.pi_ne_zero
    rv_not_liouvilleWith_28_div_5_pi_sq
  norm_num at h
  exact h

theorem rv_not_liouvilleWith_12_pi :
    ¬ LiouvilleWith (12 : ℝ) Real.pi :=
  fun h => rv_not_liouvilleWith_56_div_5_pi (h.mono (by norm_num))

end WeakPntPrimeWindow

/-! ## Section 7 (Part 3): `O3` Concrete Evaluations, Hypothesis-Necessity Witnesses & Master Package -/

/-- **`O3` Concrete Witness 1 — Exact `n = 1` Evaluation of Hata's `(8, 6, 7, 7, 8)` Integral:**
- Birational `σ` identity `I(8, 6, 7, 7, 8) = I(6, 8, 7, 5, 6) > 0`;
- Exact raw integer `ζ(2)` coefficient `B_1 = -353248`;
- Exact cleared numerator `P_1 = -410002758620` over `lcmUpto 8 = 840`;
- Exact reduced rational part `-2928591133 / 5040` with reduced denominator `5040` (`< 840^2 = 705600`,
  exhibiting factor-140 cancellation already at `n = 1`!). -/
theorem o3_hata_86778_n1_exact :
    eulerZeta2Integral 8 6 7 7 8 = eulerZeta2Integral 6 8 7 5 6 ∧
    0 < eulerZeta2Integral 8 6 7 7 8 ∧
    eulerRawB 6 8 7 5 6 = -353248 ∧
    eulerClearedP 6 8 7 5 6 = -410002758620 ∧
    lcmUpto 8 = 840 ∧
    ((eulerClearedP 6 8 7 5 6 : ℚ) / ((lcmUpto 8 : ℚ) ^ 2)) = (-2928591133 : ℚ) / 5040 ∧
    ((eulerClearedP 6 8 7 5 6 : ℚ) / ((lcmUpto 8 : ℚ) ^ 2)).den = 5040 := by
  have hsig : eulerZeta2Integral 8 6 7 7 8 = eulerZeta2Integral 6 8 7 5 6 :=
    eulerZeta2Integral_sigma (h := 8) (i := 6) (j := 7) (k := 7) (e := 8) (by omega) (by omega)
  have hpos : 0 < eulerZeta2Integral 8 6 7 7 8 := eulerZeta2Integral_pos (by omega)
  have hB : eulerRawB 6 8 7 5 6 = -353248 := by
    rw [eulerRawB_eq_single_sum (by omega) (by omega)]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hP : eulerClearedP 6 8 7 5 6 = -410002758620 := by
    unfold eulerClearedP; decide
  have hL : lcmUpto 8 = 840 := by decide
  have hQ : ((eulerClearedP 6 8 7 5 6 : ℚ) / ((lcmUpto 8 : ℚ) ^ 2)) = (-2928591133 : ℚ) / 5040 := by
    rw [hP, hL]; norm_num
  have hden : ((eulerClearedP 6 8 7 5 6 : ℚ) / ((lcmUpto 8 : ℚ) ^ 2)).den = 5040 := by
    rw [hQ]
    have hdi : ((-2928591133 : ℚ) / 5040) = Rat.divInt (-2928591133) 5040 := by
      rw [Rat.divInt_eq_div]; norm_num
    rw [hdi]; decide
  exact ⟨hsig, hpos, hB, hP, hL, hQ, hden⟩

/-- **`O3` Concrete Witness 2 — Exact `n = 1` Evaluation of the `S_5`-Optimal `(6, 8, 7, 8, 5)` Integral:**
- Strict positivity `0 < rvI 1`;
- Exact positive integer coefficient `rvB 1 = 4555320`;
- Exact cleared numerator `rvP0 1 = 47584823969480` over `lcmUpto 10 = 2520`;
- Exact reduced rational part `24277971413 / 3240` with reduced denominator `3240` (`< 2520^2 = 6350400`,
  exhibiting factor-1960 cancellation already at `n = 1`, including `7^2`!). -/
theorem o3_rv_68785_n1_exact :
    0 < rvI 1 ∧
    rvB 1 = 4555320 ∧
    rvP0 1 = 47584823969480 ∧
    lcmUpto 10 = 2520 ∧
    ((rvP0 1 : ℚ) / ((lcmUpto 10 : ℚ) ^ 2)) = (24277971413 : ℚ) / 3240 ∧
    ((rvP0 1 : ℚ) / ((lcmUpto 10 : ℚ) ^ 2)).den = 3240 := by
  have hpos : 0 < rvI 1 := rvI_pos 1
  have hB : rvB 1 = 4555320 := by
    rw [rvB_eq_natCast]; unfold rvBNat
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hP : rvP0 1 = 47584823969480 := by
    unfold rvP0 eulerClearedP; decide
  have hL : lcmUpto 10 = 2520 := by decide
  have hQ : ((rvP0 1 : ℚ) / ((lcmUpto 10 : ℚ) ^ 2)) = (24277971413 : ℚ) / 3240 := by
    rw [hP, hL]; norm_num
  have hden : ((rvP0 1 : ℚ) / ((lcmUpto 10 : ℚ) ^ 2)).den = 3240 := by
    rw [hQ]
    have hdi : ((24277971413 : ℚ) / 3240) = Rat.divInt 24277971413 3240 := by
      rw [Rat.divInt_eq_div]; norm_num
    rw [hdi]; decide
  exact ⟨hpos, hB, hP, hL, hQ, hden⟩

/-- **`O3` Necessity & Sharpness Witness 3 (Part 1, `100%` PNT-Free):**
1. The sharpened `(74 / 25)^n` bound is strictly necessary for `< 41 / 2`: with the prior
   `(149 / 50)^n` bound, Beukers `(1, 1, 1, 1, 1)` exceeds `21.6 > 41 / 2 = 20.5`.
2. Even with `(74 / 25)^n`, `beukersSharpPntFreeExponent > 203 / 10`, so `41 / 2 = 20.5` is sharp
   to within `0.2`. -/
theorem o3_part1_sharpness_and_74_div_25_necessary :
    let σ149 := 5 * Real.log ((1 + Real.sqrt 5) / 2) + 2 * Real.log ((149 : ℝ) / 50)
    let τ149 := 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log ((149 : ℝ) / 50)
    (41 : ℝ) / 2 < 1 + σ149 / τ149 ∧ (203 : ℝ) / 10 < beukersSharpPntFreeExponent := by
  have hphi := log_goldenRatio_mem
  have hφ_eq : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hφ_eq] at hphi
  have h74 := log_74_div_25_mem
  have h149_lb : (10918 : ℝ) / 10000 < Real.log ((149 : ℝ) / 50) := by
    have h149_100 : (3987 : ℝ) / 10000 < Real.log ((149 : ℝ) / 100) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h := (exp_mem_of_bound ((3987 : ℝ) / 10000)
        (by rw [abs_le]; constructor <;> norm_num) 7 (by norm_num)).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hid : Real.log ((149 : ℝ) / 50) = Real.log 2 + Real.log ((149 : ℝ) / 100) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [hid]
    linarith [Real.log_two_gt_d9]
  have h149_ub : Real.log ((149 : ℝ) / 50) < (1092 : ℝ) / 1000 := by
    have h149_100 : Real.log ((149 : ℝ) / 100) < (3988 : ℝ) / 10000 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3988 / 10000) 7
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hid : Real.log ((149 : ℝ) / 50) = Real.log 2 + Real.log ((149 : ℝ) / 100) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [hid]
    linarith [Real.log_two_lt_d9]
  constructor
  · have hτ149 : 0 < 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log ((149 : ℝ) / 50) := by
      linarith [hphi.1, h149_ub]
    rw [show (41 : ℝ) / 2 = 1 + 39 / 2 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ149]
    linarith [hphi.2, h149_lb]
  · unfold beukersSharpPntFreeExponent beukersSharpSigma beukersSharpTau
    have hτ74 : 0 < 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log ((74 : ℝ) / 25) :=
      beukersSharpTau_pos
    rw [show (203 : ℝ) / 10 = 1 + 193 / 10 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ74]
    linarith [hphi.1, hphi.2, h74.1, h74.2]

/-- **`O3` Necessity Witness 4 (Window-Free `(6, 8, 7, 8, 5)` Diverges):**
Without `S_5` prime-window cancellation (`W = 0`), the un-sieved decay slope satisfies
`-Real.log (27 / 3276800000) < 20` (`18.6143 < 20`), so `S_5` prime-window divisibility is
strictly necessary even for irrationality! -/
theorem o3_rv_window_free_fails :
    -Real.log ((27 : ℝ) / 3276800000) < 20 := by
  have hid : -Real.log ((27 : ℝ) / 3276800000) =
      27 * Real.log 2 + 5 * Real.log ((5 : ℝ) / 4) - 3 * Real.log ((3 : ℝ) / 2) := by
    have hpow : ((27 : ℝ) / 3276800000) =
        ((3 : ℝ) / 2) ^ (3 : ℕ) / ((2 : ℝ) ^ (27 : ℕ) * ((5 : ℝ) / 4) ^ (5 : ℕ)) := by norm_num
    rw [hpow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hid]
  have h2 := Real.log_two_lt_d9
  have h5 := log_five_div_four_mem.2
  have h3 := log_three_div_two_mem.1
  linarith

/-- **`O3` Layer-Depth Necessity Witness 5 (`K = 0` Exceeds `6`; `K = 1` Exceeds `28 / 5`):**
1. At `K = 0`, the `(6, 8, 7, 8, 5)` prime-window exponent strictly exceeds `6` (`6.134 > 6`),
   proving `K ≥ 1` is strictly necessary to break `6`.
2. At `K = 1`, the `(6, 8, 7, 8, 5)` prime-window exponent strictly exceeds `28 / 5` (`5.823 > 5.6`),
   proving `K ≥ 2` is strictly necessary to break `28 / 5`. -/
theorem o3_rv_layer_depth_necessity :
    (6 : ℝ) <
      1 + (Real.log 107495424 + (20 - rvWindowSum 0)) /
        (-Real.log ((27 : ℝ) / 3276800000) - (20 - rvWindowSum 0)) ∧
    (28 : ℝ) / 5 <
      1 + (Real.log 107495424 + (20 - rvWindowSum 1)) /
        (-Real.log ((27 : ℝ) / 3276800000) - (20 - rvWindowSum 1)) := by
  have hc0_ub : -Real.log ((27 : ℝ) / 3276800000) < (186144 : ℝ) / 10000 := by
    have hid : -Real.log ((27 : ℝ) / 3276800000) =
        27 * Real.log 2 + 5 * Real.log ((5 : ℝ) / 4) - 3 * Real.log ((3 : ℝ) / 2) := by
      have hpow : ((27 : ℝ) / 3276800000) =
          ((3 : ℝ) / 2) ^ (3 : ℕ) / ((2 : ℝ) ^ (27 : ℕ) * ((5 : ℝ) / 4) ^ (5 : ℕ)) := by norm_num
      rw [hpow, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hid]
    linarith [Real.log_two_lt_d9, log_five_div_four_mem.2, log_three_div_two_mem.1]
  have hc1_lb : (184929 : ℝ) / 10000 < Real.log (107495424 : ℝ) := by
    have hid : Real.log (107495424 : ℝ) =
        22 * Real.log 2 + 8 * Real.log ((3 : ℝ) / 2) := by
      have hpow : (107495424 : ℝ) = (2 : ℝ) ^ (22 : ℕ) * ((3 : ℝ) / 2) ^ (8 : ℕ) := by norm_num
      rw [hpow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hid]
    linarith [Real.log_two_gt_d9, log_three_div_two_mem.1]
  have hc0_lb := neg_log_rv_rho_gt
  have hW0 := rvWindowSum_zero_eq
  have hW1 := rvWindowSum_one_eq
  constructor
  · have hτ0 : 0 < -Real.log ((27 : ℝ) / 3276800000) - (20 - rvWindowSum 0) := by
      linarith only [hW0, hc0_lb]
    rw [show (6 : ℝ) = 1 + 5 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ0]
    linarith only [hW0, hc0_ub, hc1_lb]
  · have hτ1 : 0 < -Real.log ((27 : ℝ) / 3276800000) - (20 - rvWindowSum 1) := by
      linarith only [hW1, hc0_lb]
    rw [show (28 : ℝ) / 5 = 1 + 23 / 5 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ1]
    linarith only [hW1, hc0_ub, hc1_lb]

/-- **`O3` Falsification Witness 6 — Why Hata's `(8, 6, 7, 7, 8)` Stalls Above `8`:**
At the exact saddle parameters (`c_0 < 15.5601`, `c_1 > 15.7274`) and full `K = ∞` asymptotic
`S_5` denominator slope (`d > 11.7149`), the resulting irrationality exponent strictly exceeds
`813 / 100 > 8`, explaining why pivoting inside the same `eulerZeta2Integral` `S_5` family to
`(6, 8, 7, 8, 5)` was essential to break `8`, `38 / 5`, `6`, and `28 / 5`. -/
theorem o3_hata_86778_asymptotic_exceeds_8 {c0 c1 d : ℝ}
    (hc0 : c0 < (155601 : ℝ) / 10000)
    (hc1 : (157274 : ℝ) / 10000 < c1)
    (hd_lo : (117149 : ℝ) / 10000 < d)
    (hd_hi : d < c0) :
    (813 : ℝ) / 100 < 1 + (c1 + d) / (c0 - d) := by
  have hden : 0 < c0 - d := by linarith
  rw [show (813 : ℝ) / 100 = 1 + 713 / 100 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hden]
  linarith

/-- **Master Package (`HataZetaTwoPrimeWindowMeasure`, 90th `PiTower/Verified/` Module):**
Packages all Part 1 (`100%` PNT-free `< 41 / 2`) and Part 2 (`WeakPNT` `S_5` prime-window
`< 28 / 5`, `< 6`, `< 38 / 5`, `< 8`) irrationality measures for `ζ(2)`, `(riemannZeta 2).re`,
`π² / 6`, `π²`, and `π` (`100%` `C1`+`C2`+`C4`-clean; Part 1 also `100%` `C3`-clean). -/
theorem hata_zeta_two_prime_window_master_package :
    (¬ LiouvilleWith ((41 : ℝ) / 2) zetaTwo ∧
     ¬ LiouvilleWith ((41 : ℝ) / 2) (riemannZeta 2).re ∧
     ¬ LiouvilleWith ((41 : ℝ) / 2) (Real.pi ^ 2 / 6) ∧
     ¬ LiouvilleWith ((41 : ℝ) / 2) (Real.pi ^ 2) ∧
     ¬ LiouvilleWith (41 : ℝ) Real.pi) ∧
    (¬ LiouvilleWith ((28 : ℝ) / 5) zetaTwo ∧
     ¬ LiouvilleWith ((28 : ℝ) / 5) (riemannZeta 2).re ∧
     ¬ LiouvilleWith ((28 : ℝ) / 5) (Real.pi ^ 2 / 6) ∧
     ¬ LiouvilleWith ((28 : ℝ) / 5) (Real.pi ^ 2) ∧
     ¬ LiouvilleWith ((56 : ℝ) / 5) Real.pi) ∧
    (¬ LiouvilleWith (6 : ℝ) zetaTwo ∧
     ¬ LiouvilleWith ((38 : ℝ) / 5) zetaTwo ∧
     ¬ LiouvilleWith (8 : ℝ) zetaTwo) :=
  ⟨⟨beukers_pntFree_not_liouvilleWith_41_div_2_zetaTwo,
    beukers_pntFree_not_liouvilleWith_41_div_2_re_riemannZeta_two,
    beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq_div_six,
    beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq,
    beukers_pntFree_not_liouvilleWith_41_pi⟩,
   ⟨rv_not_liouvilleWith_28_div_5_zetaTwo,
    rv_not_liouvilleWith_28_div_5_re_riemannZeta_two,
    rv_not_liouvilleWith_28_div_5_pi_sq_div_six,
    rv_not_liouvilleWith_28_div_5_pi_sq,
    rv_not_liouvilleWith_56_div_5_pi⟩,
   ⟨rv_not_liouvilleWith_6_zetaTwo,
    rv_not_liouvilleWith_38_div_5_zetaTwo,
    rv_not_liouvilleWith_8_zetaTwo⟩⟩

end PiTower.HataZetaTwoPrimeWindowMeasure
