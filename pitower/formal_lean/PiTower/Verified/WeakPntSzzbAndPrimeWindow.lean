import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.LSeries.WeakPNT
import PiTower.Verified.RiemannZetaThreeAndDstepMeasure
import PiTower.Verified.SzzbPiMeasurePntFree
import PiTower.Verified.WeakPntClassicalMeasures

/-!
# `WeakPNT` Prime-Window Sieve Engine & Classical `SZZB(2,1,2)` Sub-`8.6` Irrationality Measure for `π`
(`PiTower.Verified.WeakPntSzzbAndPrimeWindow`)

Round 5 task `R5.11c` (`Cycle #5 Gemini #6`, treated as guidelines). This module combines:

1. **General `WeakPNT` Bridge for Window-Free `SZZB(2,1,2)` & Sub-`8.9` Warmup:**
   - Feeding `WeakPntClassicalMeasures.exists_lcmUpto_le_exp` (`lcmUpto m ≤ C_δ * exp ((1 + δ) m)`,
     ineffective via Mathlib's `Mathlib.NumberTheory.LSeries.WeakPNT`) into the already-proved
     window-free `SZZB(2,1,2)` 4-term recurrence and cleared linear forms (`SzzbPiMeasurePntFree`
     + `RiemannZetaThreeAndDstepMeasure.dstep_not_liouvilleWith`) immediately upgrades the PNT-free
     `¬ LiouvilleWith 11 Real.pi` to **`¬ LiouvilleWith (89 / 10) Real.pi`** (`8.8363 < 8.9`) and
     `¬ LiouvilleWith 9 Real.pi` with zero extra analytic bounds.
2. **Discrete Root-of-Unity Cauchy Circle Bound `|(szzbFourB n : ℝ)| ≤ (5 / 3) * 183 ^ n` &
   Tightened Parabola Bound `|szzbI n| ≤ 2 * (131 / 2500) ^ n` ⇒ `¬ LiouvilleWith (86 / 10) Real.pi`:**
   - Rewriting `szzbFourB n = [X^{2n}] (P_u(X)^n * (1 - X)^{-(2n+1)})` via discrete Fourier
     orthogonality over `M`-th roots of unity on the circle `‖u‖ = 2 / 5` (zero 2D contour
     integration, zero branch cuts!) and taking the `N → ∞` limit of the binomial partial sums
     `∑_{k < N} C(2n + k, k) u^k → (1 - u)^{-(2n+1)}` reduces `|szzbFourB n|` to a single-interval
     degree-6 nonnegative Bernstein polynomial certificate in `x = u.re ∈ [-2/5, 2/5]`, slashing
     `226^n` to `(5 / 3) * 183^n` (`182.6633 < 183`, vs. complex saddle optimum `182.5986`).
   - Refining the parabola `γ₁(y) = -(y²/4) + i y` Bernstein certificate (2 intervals split at
     `y² = 17 / 7`) tightens `21 / 400 = 0.0525` to `131 / 2500 = 0.0524` (vs. exact parabola max
     `0.0523474` and exact saddle optimum `0.0523283`).
   - Together these prove **`szzb_weakPnt_not_liouvilleWith_86_div_10_pi : ¬ LiouvilleWith (86 / 10) Real.pi`**
     (`1 + (log 183 + 2) / (-log (131 / 2500) - 2) ≈ 8.59814 < 8.6`, vs. exact window-free
     `SZZB(2,1,2)` saddle limit `8.5845`), with **0** `Real.irrational_pi` / `Lindemann` /
     `PiTranscendental` (Rule `C1`) and **0** `hasSum_zeta_two` / `zetaTwo_eq_pi_sq_div_six`
     (Rule `C2`) in the transitive constant closure!
3. **General `WeakPNT` Prime-Window Sieve Engine:**
   - Deduces from Mathlib's `Chebyshev.tendsto_theta_div_atTop` (`θ(x) / x → 1`) the scaled
     prime-window product asymptotic
     `tendsto_log_prime_prod_window_div`:
     `log (∏ p ∈ (Ioc ⌊α n⌋₊ ⌊β n⌋₊).filter Nat.Prime, p) / n → β - α`
     (plus the arithmetic-progression variant `→ (β - α) / φ(q)` from
     `Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`).
   - Proves exact divisibility of `lcmUpto (R * n)` by any finite disjoint family of prime windows
     `(α_i n, β_i n] ⊆ (0, R n]`, complete coprime removal above `√(R n)` (`R * n < p ^ 2`),
     and the general window-reduced asymptotic & exponential `lcm` law
     `exists_lcmUpto_div_primeWindows_le_exp` / `exists_lcmUpto_div_primeWindow_le_exp`:
     exponent drops from `R` to `R - ∑_i (β_i - α_i)` (formalizing the Giraudin–Salikhov–
     Zeilberger–Zudilin asymptotic prime-sieve exponent law in Lean 4!).
4. **O3 Sharpness & Hypothesis-Necessity Witnesses:**
   - Proves that BOTH sharpenings (`226 → 183` and `21/400 → 131/2500`) are individually necessary
     to break `8.6` (`8.6 < szzbWeakPntWarmupExponent` and `8.6 < 1 + (log 183 + 2)/(-log(21/400) - 2)`),
     plus near-sharpness `103 / 12 < szzbWeakPntSharpExponent < 86 / 10`.
   - Proves the `(1/2, 2/3]` prime-window witness (`R = 4`, exponent `23 / 6 < 4`, exact `n = 12`
     complete removal of `p = 7` from `lcmUpto 48`) and the below-`√(R n)` non-coprimality witness
     (`R = 4`, `(1/6, 1/3]`, `n = 6`, `p = 2`, `2 ∣ lcmUpto 24 / 2`).

## O5 Novelty, Effectivity & Literature Check (`2026-11-29`)
- **Effectivity:** The `π` irrationality measures and prime-window `exists_*_le_exp` bounds in this
  module are **ineffective** because they invoke Mathlib's `WeakPNT` (`Tendsto`). The PNT-free
  effective modules (`SzzbPiMeasurePntFree`, `EffectivePiAndLogTwoMeasures`, etc.) remain completely
  isolated and do not import this file.
- **Novelty tag:** `re-formalization` of `μ(π) < 8.6` as a mathematical bound (prior classical
  records: Hata 1993 `≤ 8.0161`, Salikhov 2008 `≤ 7.6063`, Zeilberger–Zudilin 2020 `≤ 7.1032`;
  window-free `SZZB(2,1,2)` construction from Salikhov 2008 / Zeilberger–Zudilin 2020 / Bai 2024),
  and **`first formalization`** in Lean 4 of a sub-`8.6` irrationality measure for `π`
  (`¬ LiouvilleWith (86 / 10) Real.pi`, `C1`- and `C2`-clean) and of the general `WeakPNT`
  prime-window sieve asymptotic (`tendsto_log_prime_prod_window_div`,
  `exists_lcmUpto_div_primeWindows_le_exp`).
- **Evidence class:** `Lean kernel`
- **External / Human Gate:** `no`
-/

namespace PiTower.WeakPntSzzbAndPrimeWindow

open Finset Filter Topology Complex
open scoped Polynomial PowerSeries
open PiTower.ArcsinDenominatorAndS6
open PiTower.RiemannZetaThreeAndDstepMeasure
open PiTower.SzzbPiMeasurePntFree
open PiTower.WeakPntClassicalMeasures

/-! ## Section 1: General `WeakPNT` `SZZB(2,1,2)` Bridge & Sub-`8.9` Warmup -/

/-- Continuity window lemma for asymmetric `SZZB` exponents `1 + (A + 2(1 + δ)) / (D - 2(1 + δ))`. -/
theorem exists_delta_window_szzb (A D p : ℝ) (hA : 0 < A) (hD : 2 < D)
    (hp : 1 + (A + 2) / (D - 2) < p) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * (1 + δ) < D ∧ 0 < A + 2 * (1 + δ) ∧
      1 + (A + 2 * (1 + δ)) / (D - 2 * (1 + δ)) < p := by
  have hcont : ContinuousAt
      (fun δ : ℝ => 1 + (A + 2 * (1 + δ)) / (D - 2 * (1 + δ))) 0 := by
    have hne : D - 2 * (1 + (0 : ℝ)) ≠ 0 := by linarith
    exact continuousAt_const.add
      ((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.add continuousAt_id))).div
        (continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.add continuousAt_id)))
        hne)
  have hcont2 : ContinuousAt (fun δ : ℝ => 2 * (1 + δ)) 0 :=
    continuousAt_const.mul (continuousAt_const.add continuousAt_id)
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), 1 + (A + 2 * (1 + δ)) / (D - 2 * (1 + δ)) < p :=
    hcont.eventually (gt_mem_nhds (by simpa using hp))
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), 2 * (1 + δ) < D :=
    hcont2.eventually (gt_mem_nhds (by simpa using hD))
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ0⟩ :=
    ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
  exact ⟨δ, hδ0, hδ2, by linarith, hδ1⟩

/-- **General `WeakPNT` Bridge for Window-Free `SZZB(2,1,2)`:**
Given any exponential upper bounds `|4 b_n| ≤ C_b * B^n` and `|I_n| ≤ C_I * ρ^n` with `1 < B`,
`0 < ρ`, `2 < -log ρ`, and `1 + (log B + 2) / (-log ρ - 2) < p`, Mathlib's `WeakPNT`
(`exists_lcmUpto_le_exp`) plus the 4-term SZZB recurrence (`dstep_not_liouvilleWith`, `d = 3`)
yields `¬ LiouvilleWith p Real.pi` (with zero `Real.irrational_pi` and zero `hasSum_zeta_two`). -/
theorem szzb_weakPnt_not_liouvilleWith_of_bounds (B C_b ρ C_I p : ℝ)
    (hB : 1 < B) (hCb : 1 ≤ C_b) (hρ : 0 < ρ) (hCI : 0 < C_I)
    (hFourB : ∀ n : ℕ, |(szzbFourB n : ℝ)| ≤ C_b * B ^ n)
    (hI : ∀ n : ℕ, |szzbI n| ≤ C_I * ρ ^ n)
    (hτ0 : 2 < -Real.log ρ)
    (hp : 1 + (Real.log B + 2) / (-Real.log ρ - 2) < p) :
    ¬ LiouvilleWith p Real.pi := by
  have hA : 0 < Real.log B := Real.log_pos hB
  obtain ⟨δ, hδ, h2δ, hσ_pos, hlt⟩ :=
    exists_delta_window_szzb (Real.log B) (-Real.log ρ) p hA hτ0 hp
  obtain ⟨C, hC, hL⟩ := exists_lcmUpto_le_exp δ hδ
  set σ : ℝ := Real.log B + 2 * (1 + δ)
  set τ : ℝ := -Real.log ρ - 2 * (1 + δ)
  have hτ_pos : 0 < τ := by linarith
  have hL2 : ∀ n : ℕ, (lcmUpto (2 * n) : ℝ) ≤ C * Real.exp ((2 * (1 + δ)) * (n : ℝ)) := by
    intro n
    have h := hL (2 * n)
    have heq : (1 + δ) * ((2 * n : ℕ) : ℝ) = 2 * (1 + δ) * (n : ℝ) := by push_cast; ring
    rwa [heq] at h
  have hQ_bound : ∀ n : ℕ, |(szzbQ n : ℝ)| ≤ (C * C_b) * Real.exp (σ * (n : ℝ)) := by
    intro n
    unfold szzbQ
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hBn : B ^ n = Real.exp (Real.log B * (n : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
    calc (lcmUpto (2 * n) : ℝ) * |(szzbFourB n : ℝ)|
        ≤ (C * Real.exp ((2 * (1 + δ)) * (n : ℝ))) * (C_b * B ^ n) :=
          mul_le_mul (hL2 n) (hFourB n) (abs_nonneg _) (by positivity)
      _ = (C * C_b) * (Real.exp (Real.log B * (n : ℝ)) * Real.exp ((2 * (1 + δ)) * (n : ℝ))) := by
          rw [hBn]; ring
      _ = (C * C_b) * Real.exp (σ * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 2; simp only [σ]; ring
  have hR_bound : ∀ n : ℕ,
      |(szzbQ n : ℝ) * Real.pi - (szzbP n : ℝ)| ≤ (4 * C * C_I) * Real.exp (-τ * (n : ℝ)) := by
    intro n
    rw [szzb_cleared_linear_form, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (Nat.cast_nonneg _)]
    have hρn : ρ ^ n = Real.exp (Real.log ρ * (n : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hρ]
    calc 4 * (lcmUpto (2 * n) : ℝ) * |szzbI n|
        ≤ 4 * (C * Real.exp ((2 * (1 + δ)) * (n : ℝ))) * (C_I * ρ ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hL2 n) (by norm_num)) (hI n)
            (abs_nonneg _) (by positivity)
      _ = (4 * C * C_I) * (Real.exp (Real.log ρ * (n : ℝ)) * Real.exp ((2 * (1 + δ)) * (n : ℝ))) := by
          rw [hρn]; ring
      _ = (4 * C * C_I) * Real.exp (-τ * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 2; simp only [τ]; ring
  exact dstep_not_liouvilleWith (d := 3) Real.pi szzbP szzbQ szzbScaledRecC
    σ τ (C * C_b) (4 * C * C_I) p hσ_pos hτ_pos
    (one_le_mul_of_one_le_of_one_le hC hCb) (by positivity)
    szzbScaledRecC_last_ne_zero szzbP_recurrence szzbQ_recurrence
    szzb_cleared_form_ne_zero_frequently hQ_bound hR_bound hlt

/-- Compact rational upper bound `exp 1 < 27183 / 10000` from Mathlib's `Real.exp_one_lt_d9`. -/
theorem exp_one_lt_27183_div_10000 : Real.exp 1 < (27183 : ℝ) / 10000 := by
  linarith [Real.exp_one_lt_d9]

/-- Compact rational lower bound `27182 / 10000 < exp 1` from Mathlib's `Real.exp_one_gt_d9`. -/
theorem exp_one_gt_27182_div_10000 : (27182 : ℝ) / 10000 < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

/-- `Real.exp 2 < (27183 / 10000) ^ 2`. -/
theorem exp_two_lt_sq : Real.exp 2 < ((27183 : ℝ) / 10000) ^ 2 := by
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [h2]
  have h1 := exp_one_lt_27183_div_10000
  have hp := Real.exp_pos 1
  nlinarith

/-- `(27182 / 10000) ^ 2 < Real.exp 2`. -/
theorem exp_two_gt_sq : ((27182 : ℝ) / 10000) ^ 2 < Real.exp 2 := by
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [h2]
  have h1 := exp_one_gt_27182_div_10000
  nlinarith

/-- Warmup `WeakPNT` exponent for `SZZB(2,1,2)` using the already-proved `226^n` and `(21/400)^n`
bounds (`≈ 8.83631 < 89 / 10`). -/
noncomputable def szzbWeakPntWarmupExponent : ℝ :=
  1 + (Real.log 226 + 2) / (-Real.log ((21 : ℝ) / 400) - 2)

theorem two_lt_neg_log_21_div_400 : (2 : ℝ) < -Real.log ((21 : ℝ) / 400) := by
  have hlt : ((21 : ℝ) / 400) * Real.exp 2 < 1 := by
    have h2 := exp_two_lt_sq
    nlinarith
  have hlog := Real.log_neg (by positivity) hlt
  rw [Real.log_mul (by positivity) (Real.exp_pos 2).ne', Real.log_exp] at hlog
  linarith

/-- Certified rational inequality `szzbWeakPntWarmupExponent < 89 / 10` (`8.8363 < 8.9`). -/
theorem szzbWeakPntWarmupExponent_lt_89_div_10 :
    szzbWeakPntWarmupExponent < (89 : ℝ) / 10 := by
  have hτ : 0 < -Real.log ((21 : ℝ) / 400) - 2 := by linarith [two_lt_neg_log_21_div_400]
  unfold szzbWeakPntWarmupExponent
  rw [show (89 : ℝ) / 10 = 1 + 79 / 10 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
  have h2 : Real.exp 2 < 739 / 100 := by linarith [exp_two_lt_sq]
  have h2pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hA : 226 * Real.exp 2 ≤ 1671 := by linarith
  have hB : ((21 : ℝ) / 400) * Real.exp 2 ≤ 39 / 100 := by linarith
  have h8 : (226 * Real.exp 2) * (((21 : ℝ) / 400) * Real.exp 2) ^ (8 : ℕ) ≤ 9 / 10 := by
    calc (226 * Real.exp 2) * (((21 : ℝ) / 400) * Real.exp 2) ^ (8 : ℕ)
        ≤ 1671 * ((39 : ℝ) / 100) ^ (8 : ℕ) :=
          mul_le_mul hA (pow_le_pow_left₀ (by positivity) hB 8) (by positivity) (by norm_num)
      _ ≤ 9 / 10 := by norm_num
  have h7 : (226 * Real.exp 2) * (((21 : ℝ) / 400) * Real.exp 2) ^ (7 : ℕ) ≤ 23 / 10 := by
    calc (226 * Real.exp 2) * (((21 : ℝ) / 400) * Real.exp 2) ^ (7 : ℕ)
        ≤ 1671 * ((39 : ℝ) / 100) ^ (7 : ℕ) :=
          mul_le_mul hA (pow_le_pow_left₀ (by positivity) hB 7) (by positivity) (by norm_num)
      _ ≤ 23 / 10 := by norm_num
  have hprod :
      ((226 * Real.exp 2) * (((21 : ℝ) / 400) * Real.exp 2) ^ (8 : ℕ)) ^ (9 : ℕ) *
        ((226 * Real.exp 2) * (((21 : ℝ) / 400) * Real.exp 2) ^ (7 : ℕ)) < 1 := by
    calc ((226 * Real.exp 2) * (((21 : ℝ) / 400) * Real.exp 2) ^ (8 : ℕ)) ^ (9 : ℕ) *
          ((226 * Real.exp 2) * (((21 : ℝ) / 400) * Real.exp 2) ^ (7 : ℕ))
        ≤ ((9 : ℝ) / 10) ^ (9 : ℕ) * (23 / 10) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h8 9) h7 (by positivity) (by positivity)
      _ < 1 := by norm_num
  have hlog := Real.log_neg (by positivity) hprod
  set a : ℝ := 226 * Real.exp 2
  set b : ℝ := ((21 : ℝ) / 400) * Real.exp 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hlogA : Real.log a = Real.log 226 + 2 := by
    simp only [a]; rw [Real.log_mul (by norm_num) h2pos.ne', Real.log_exp]
  have hlogB : Real.log b = Real.log ((21 : ℝ) / 400) + 2 := by
    simp only [b]; rw [Real.log_mul (by norm_num) h2pos.ne', Real.log_exp]
  have hlog_expand :
      Real.log ((a * b ^ (8 : ℕ)) ^ (9 : ℕ) * (a * b ^ (7 : ℕ))) =
      10 * Real.log a + 79 * Real.log b := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul ha_pos.ne' (by positivity), Real.log_pow,
      Real.log_mul ha_pos.ne' (by positivity), Real.log_pow]
    push_cast; ring
  change Real.log ((a * b ^ (8 : ℕ)) ^ (9 : ℕ) * (a * b ^ (7 : ℕ))) < 0 at hlog
  rw [hlog_expand, hlogA, hlogB] at hlog
  linarith

/-- **Sub-`8.9` Warmup Theorem:** `¬ LiouvilleWith (89 / 10) Real.pi` (`8.8363 < 8.9`) via
`WeakPNT` + `SzzbPiMeasurePntFree` (`0` `irrational_pi`, `0` `hasSum_zeta_two`). -/
theorem szzb_weakPnt_not_liouvilleWith_89_div_10_pi :
    ¬ LiouvilleWith ((89 : ℝ) / 10) Real.pi := by
  refine szzb_weakPnt_not_liouvilleWith_of_bounds 226 1 ((21 : ℝ) / 400) 2 ((89 : ℝ) / 10)
    (by norm_num) le_rfl (by norm_num) (by norm_num) ?_ abs_szzbI_le_parabola
    two_lt_neg_log_21_div_400 szzbWeakPntWarmupExponent_lt_89_div_10
  intro n
  simpa using abs_szzbFourB_le n

/-- Immediate integer-exponent warmup corollary: `¬ LiouvilleWith 9 Real.pi`. -/
theorem szzb_weakPnt_not_liouvilleWith_9_pi : ¬ LiouvilleWith (9 : ℝ) Real.pi := by
  have h89 : 1 + (Real.log 226 + 2) / (-Real.log ((21 : ℝ) / 400) - 2) < 9 := by
    have h := szzbWeakPntWarmupExponent_lt_89_div_10
    unfold szzbWeakPntWarmupExponent at h
    linarith
  refine szzb_weakPnt_not_liouvilleWith_of_bounds 226 1 ((21 : ℝ) / 400) 2 9
    (by norm_num) le_rfl (by norm_num) (by norm_num) ?_ abs_szzbI_le_parabola
    two_lt_neg_log_21_div_400 h89
  intro n
  simpa using abs_szzbFourB_le n

/-! ## Section 2: Discrete Root-of-Unity Cauchy Circle Bound `|(szzbFourB n : ℝ)| ≤ (5 / 3) * 183 ^ n` -/

/-- Hockey-stick binomial identity `∑_{k=0}^n C(K + k, k) = C(K + 1 + n, n)`. -/
theorem sum_range_choose_add (K n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (K + k) k = Nat.choose (K + 1 + n) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : K + 1 + (n + 1) = (K + 1 + n) + 1 := by omega
    have h2 : K + (n + 1) = K + 1 + n := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

/-- Negative-binomial power series on the open unit disk `‖z‖ < 1`:
`∑' k, C(K + k, k) * z^k = (1 - z)⁻¹ ^ (K + 1)` with absolute summability. -/
theorem summable_and_tsum_choose_mul_pow (K : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => ‖(Nat.choose (K + k) k : ℂ) * z ^ k‖) ∧
    (∑' k : ℕ, (Nat.choose (K + k) k : ℂ) * z ^ k) = (1 - z)⁻¹ ^ (K + 1) := by
  induction K with
  | zero =>
    constructor
    · have h : (fun k : ℕ => ‖(Nat.choose (0 + k) k : ℂ) * z ^ k‖) = (fun k : ℕ => ‖z‖ ^ k) := by
        ext k; simp [norm_pow]
      rw [h]
      exact summable_geometric_of_lt_one (norm_nonneg z) hz
    · have h : (fun k : ℕ => (Nat.choose (0 + k) k : ℂ) * z ^ k) = (fun k : ℕ => z ^ k) := by
        ext k; simp
      rw [h, pow_one]
      exact (hasSum_geometric_of_norm_lt_one hz).tsum_eq
  | succ K ih =>
    obtain ⟨hf, htsum⟩ := ih
    have hg : Summable (fun k : ℕ => ‖z ^ k‖) := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
    have hconv : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1), ((Nat.choose (K + k) k : ℂ) * z ^ k) * z ^ (n - k) =
        (Nat.choose (K + 1 + n) n : ℂ) * z ^ n := by
      intro n
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ((Nat.choose (K + k) k : ℂ) * z ^ k) * z ^ (n - k) =
          (Nat.choose (K + k) k : ℂ) * z ^ n := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      congr 1
      exact_mod_cast sum_range_choose_add K n
    constructor
    · have hsum_norm := summable_norm_sum_mul_range_of_summable_norm hf hg
      simpa only [hconv] using hsum_norm
    · have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg
      rw [htsum, (hasSum_geometric_of_norm_lt_one hz).tsum_eq, ← pow_succ] at hmul
      simpa only [hconv] using hmul.symm

/-- Real nonnegative version of the negative-binomial summability for `0 ≤ r < 1`. -/
theorem summable_real_choose_mul_pow (K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => (Nat.choose (K + k) k : ℝ) * r ^ k) := by
  have hC := (summable_and_tsum_choose_mul_pow K (z := (r : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)).1
  have heq : (fun k : ℕ => ‖(Nat.choose (K + k) k : ℂ) * (r : ℂ) ^ k‖) =
      (fun k : ℕ => (Nat.choose (K + k) k : ℝ) * r ^ k) := by
    ext k
    rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0]
  rwa [heq] at hC

/-- Uniform tail bound for the negative-binomial partial sums on the circle `‖z‖ = r < 1`:
the remainder depends ONLY on `r` and `N`, not on the argument of `z`. -/
theorem norm_inv_one_sub_pow_sub_partialSum_le (K N : ℕ) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ = r) (hr1 : r < 1) :
    ‖(1 - z)⁻¹ ^ (K + 1) - ∑ k ∈ Finset.range N, (Nat.choose (K + k) k : ℂ) * z ^ k‖ ≤
      ∑' k : ℕ, (Nat.choose (K + (k + N)) (k + N) : ℝ) * r ^ (k + N) := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hr0 : 0 ≤ r := by rw [← hz]; exact norm_nonneg z
  obtain ⟨hsnorm, htsum⟩ := summable_and_tsum_choose_mul_pow K hz1
  have hs : Summable (fun k : ℕ => (Nat.choose (K + k) k : ℂ) * z ^ k) := hsnorm.of_norm
  have hsplit := hs.sum_add_tsum_nat_add N
  rw [htsum] at hsplit
  have hdiff : (1 - z)⁻¹ ^ (K + 1) - ∑ k ∈ Finset.range N, (Nat.choose (K + k) k : ℂ) * z ^ k =
      ∑' k : ℕ, (Nat.choose (K + (k + N)) (k + N) : ℂ) * z ^ (k + N) := by
    rw [← hsplit, add_sub_cancel_left]
  rw [hdiff]
  have hshift_norm : Summable (fun k : ℕ => ‖(Nat.choose (K + (k + N)) (k + N) : ℂ) * z ^ (k + N)‖) :=
    (summable_nat_add_iff N).mpr hsnorm
  have hle := norm_tsum_le_tsum_norm hshift_norm
  have heq : (fun k : ℕ => ‖(Nat.choose (K + (k + N)) (k + N) : ℂ) * z ^ (k + N)‖) =
      (fun k : ℕ => (Nat.choose (K + (k + N)) (k + N) : ℝ) * r ^ (k + N)) := by
    ext k
    rw [norm_mul, norm_pow, Complex.norm_natCast, hz]
  rwa [heq] at hle

/-- The real negative-binomial tail tends to `0` as `N → ∞` for `0 ≤ r < 1`. -/
theorem tendsto_binomial_tail_zero (K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, (Nat.choose (K + (k + N)) (k + N) : ℝ) * r ^ (k + N))
      atTop (𝓝 0) := by
  have hs := summable_real_choose_mul_pow K hr0 hr1
  set S : ℝ := ∑' k : ℕ, (Nat.choose (K + k) k : ℝ) * r ^ k
  have hpart : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (Nat.choose (K + k) k : ℝ) * r ^ k)
      atTop (𝓝 S) :=
    hs.hasSum.tendsto_sum_nat
  have hsub := (tendsto_const_nhds (x := S)).sub hpart
  rw [sub_self] at hsub
  refine hsub.congr fun N => ?_
  have hsp := hs.sum_add_tsum_nat_add N
  linarith

/-- Discrete Fourier orthogonality over primitive `M`-th roots of unity:
for `0 < M`, `k < M`, `m < M`, `∑_{j=0}^{M-1} (ζ^j)^k / (ζ^j)^m = if k = m then M else 0`. -/
theorem sum_rootOfUnity_pow_div_eq (M : ℕ) (hM : 0 < M) (k m : ℕ) (hk : k < M) (hm : m < M) :
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ))
    ∑ j ∈ Finset.range M, (ζ ^ j) ^ k / (ζ ^ j) ^ m = if k = m then (M : ℂ) else 0 := by
  intro ζ
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  by_cases hkm : k = m
  · subst hkm
    simp only [↓reduceIte]
    have hterm : ∀ j ∈ Finset.range M, (ζ ^ j) ^ k / (ζ ^ j) ^ k = 1 := fun j _ =>
      div_self (pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero _)))
    rw [Finset.sum_congr rfl hterm]
    simp
  · simp only [hkm, ↓reduceIte]
    set ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) / (M : ℂ))
    have hterm : ∀ j ∈ Finset.range M, (ζ ^ j) ^ k / (ζ ^ j) ^ m = ω ^ j := by
      intro j _
      rw [← pow_mul, ← pow_mul]
      simp only [ζ, ω, ← Complex.exp_nat_mul, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hdiv : (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) / (M : ℂ) = (t : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc 2 * (Real.pi : ℂ) * Complex.I * ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) / (M : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) / (M : ℂ) := by ring
          _ = (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := ht
          _ = 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) := by ring
      have hint_C : (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) = ((t * (M : ℤ) : ℤ) : ℂ) := by
        rw [div_eq_iff hM_ne] at hdiv
        simpa [Int.cast_mul] using hdiv
      have hint : (k : ℤ) - (m : ℤ) = t * (M : ℤ) := by exact_mod_cast hint_C
      have hlt : -(M : ℤ) < (k : ℤ) - (m : ℤ) ∧ (k : ℤ) - (m : ℤ) < (M : ℤ) := by omega
      have hne0 : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
      rcases lt_trichotomy t 0 with htneg | rfl | htpos
      · have : t ≤ -1 := by omega
        nlinarith
      · simp at hint; exact hne0 hint
      · have : 1 ≤ t := by omega
        nlinarith
    have hω_pow : ω ^ M = 1 := by
      simp only [ω, ← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨(k : ℤ) - (m : ℤ), ?_⟩
      field_simp [hM_ne]
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]

/-- **Discrete Cauchy Coefficient Formula for Polynomials:**
If `Q : Polynomial ℂ` has `Q.natDegree < M`, `m < M`, and `r ≠ 0`, then
`Q.coeff m = (1 / M) * ∑_{j=0}^{M-1} Q.eval (r * ζ^j) / (r * ζ^j)^m`. -/
theorem poly_coeff_eq_rootOfUnity_avg (Q : Polynomial ℂ) (M m : ℕ)
    (hdeg : Q.natDegree < M) (hm : m < M) {r : ℂ} (hr : r ≠ 0) :
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ))
    Q.coeff m = (1 / (M : ℂ)) * ∑ j ∈ Finset.range M, Q.eval (r * ζ ^ j) / (r * ζ ^ j) ^ m := by
  intro ζ
  have hM : 0 < M := by omega
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsum : ∑ j ∈ Finset.range M, Q.eval (r * ζ ^ j) / (r * ζ ^ j) ^ m =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        Q.coeff k * r ^ k / r ^ m * ((ζ ^ j) ^ k / (ζ ^ j) ^ m) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow]
    have hr_ne : r ^ m ≠ 0 := pow_ne_zero m hr
    have hζ_ne : (ζ ^ j) ^ m ≠ 0 := pow_ne_zero m (pow_ne_zero j (Complex.exp_ne_zero _))
    field_simp [hr_ne, hζ_ne]
  rw [hsum, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range M,
      ∑ j ∈ Finset.range M, Q.coeff k * r ^ k / r ^ m * ((ζ ^ j) ^ k / (ζ ^ j) ^ m) =
      if k = m then Q.coeff m * (M : ℂ) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.mul_sum, sum_rootOfUnity_pow_div_eq M hM k m hk hm]
    split_ifs with hkm
    · subst hkm
      have hr_ne : r ^ k ≠ 0 := pow_ne_zero k hr
      field_simp [hr_ne]
    · simp
  rw [Finset.sum_congr rfl hinner]
  have hfin : ∑ k ∈ Finset.range M, (if k = m then Q.coeff m * (M : ℂ) else 0) =
      Q.coeff m * (M : ℂ) := by
    simp [Finset.mem_range.mpr hm]
  rw [hfin]
  field_simp [hM_ne]

/-- The truncated negative-binomial polynomial `∑_{k < N} C(2n + k, k) X^k ∈ ℂ[X]`. -/
noncomputable def binomTruncPoly (n N : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range N, Polynomial.C (Nat.choose (2 * n + k) k : ℂ) * Polynomial.X ^ k

theorem binomTruncPoly_coeff (n N k : ℕ) :
    (binomTruncPoly n N).coeff k = if k < N then (Nat.choose (2 * n + k) k : ℂ) else 0 := by
  unfold binomTruncPoly
  change (Polynomial.lcoeff ℂ k)
    (∑ j ∈ Finset.range N, Polynomial.C (Nat.choose (2 * n + j) j : ℂ) * Polynomial.X ^ j) = _
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range N,
      (Polynomial.lcoeff ℂ k) (Polynomial.C (Nat.choose (2 * n + j) j : ℂ) * Polynomial.X ^ j) =
      if j = k then (Nat.choose (2 * n + j) j : ℂ) else 0 := by
    intro j _
    change (Polynomial.C (Nat.choose (2 * n + j) j : ℂ) * Polynomial.X ^ j).coeff k = _
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = j
    · subst h; simp
    · have h' : j ≠ k := fun heq => h heq.symm
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k < N
  · simp [Finset.mem_range.mpr hk, hk]
  · simp [hk]

theorem binomTruncPoly_natDegree_lt (n N : ℕ) (hN : 0 < N) :
    (binomTruncPoly n N).natDegree < N := by
  unfold binomTruncPoly
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨hN, fun k hk => ?_⟩
  rw [Finset.mem_range] at hk
  refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
  exact lt_of_le_of_lt (Polynomial.natDegree_X_pow_le k) hk

theorem szzbPuPoly_natDegree_le : szzbPuPoly.natDegree ≤ 6 := by
  unfold szzbPuPoly
  compute_degree!

/-- Identification of `(szzbFourB n : ℂ)` as the `X^{2n}`-coefficient of the finite polynomial
product `P_u(X)^n * binomTruncPoly n N` for any `N > 2n`. -/
theorem szzbFourB_eq_trunc_poly_coeff (n N : ℕ) (hN : 2 * n < N) :
    (szzbFourB n : ℂ) =
      ((szzbPuPoly.map (Int.castRingHom ℂ)) ^ n * binomTruncPoly n N).coeff (2 * n) := by
  have hps := szzbPoleCoeff_eq_powerSeries_coeff n 1 (le_rfl) (by omega)
  change szzbFourB n = _ at hps
  have hsub : 2 * n + 1 - 1 = 2 * n := by omega
  rw [hsub, PowerSeries.coeff_mul] at hps
  have hcast : (szzbFourB n : ℂ) =
      ∑ p ∈ Finset.antidiagonal (2 * n),
        ((szzbPuPoly ^ n).coeff p.1 : ℂ) * (Nat.choose (2 * n + p.2) p.2 : ℂ) := by
    rw [hps]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Polynomial.coe_pow, Polynomial.coeff_coe, coeff_invOneSub_pow_succ]
    push_cast
    rfl
  rw [hcast, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hp2 : p.2 < N := by omega
  rw [← Polynomial.map_pow, Polynomial.coeff_map, binomTruncPoly_coeff]
  simp [hp2]

/-- Exact `x = u.re` algebraic identities on the circle `‖u‖ = 2 / 5` (`Complex.normSq u = 4 / 25`). -/
theorem circle_two_fifths_normSq_one_sub {u : ℂ} (hu : Complex.normSq u = 4 / 25) :
    Complex.normSq (1 - u) = 29 / 25 - 2 * u.re := by
  rw [Complex.normSq_apply] at hu ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  linarith

theorem circle_two_fifths_normSq_Pu {u : ℂ} (hu : Complex.normSq u = 4 / 25) :
    let x : ℝ := u.re
    Complex.normSq (Polynomial.aeval u szzbPuPoly) =
      (41 / 25 - 4 * x) ^ 2 *
        ((1 / 5 - 4 * x + 10 * x ^ 2) ^ 2 + (10 * x - 4) ^ 2 * (4 / 25 - x ^ 2)) *
        ((6 / 5 - 6 * x + 10 * x ^ 2) ^ 2 + (10 * x - 6) ^ 2 * (4 / 25 - x ^ 2)) := by
  intro x
  have hPu : Polynomial.aeval u szzbPuPoly =
      (2 * u - 1) ^ 2 * (5 * u ^ 2 - 4 * u + 1) * (5 * u ^ 2 - 6 * u + 2) := by
    unfold szzbPuPoly
    simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_one, Polynomial.aeval_X]
  rw [hPu, map_mul, map_mul, map_pow]
  have h1 : Complex.normSq (2 * u - 1) = 41 / 25 - 4 * x := by
    rw [Complex.normSq_apply] at hu ⊢
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.one_re, Complex.sub_im, Complex.mul_im, add_zero, Complex.one_im, sub_zero,
      x]
    nlinarith
  have him2 : u.im ^ 2 = 4 / 25 - x ^ 2 := by
    rw [Complex.normSq_apply] at hu
    simp only [x]
    nlinarith
  have him4 : u.im ^ 4 = (4 / 25 - x ^ 2) ^ 2 := by
    rw [show u.im ^ 4 = (u.im ^ 2) ^ 2 by ring, him2]
  have h2 : Complex.normSq (5 * u ^ 2 - 4 * u + 1) =
      (1 / 5 - 4 * x + 10 * x ^ 2) ^ 2 + (10 * x - 4) ^ 2 * (4 / 25 - x ^ 2) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      sq, zero_mul, sub_zero, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
      add_zero, Complex.one_im, x]
    have hexp :
        (5 * (u.re * u.re - u.im * u.im) - 4 * u.re + 1) *
          (5 * (u.re * u.re - u.im * u.im) - 4 * u.re + 1) +
        (5 * (u.re * u.im + u.im * u.re) - 4 * u.im) *
          (5 * (u.re * u.im + u.im * u.re) - 4 * u.im) =
        25 * u.im ^ 4 + (50 * u.re ^ 2 - 40 * u.re + 6) * u.im ^ 2 +
          (5 * u.re ^ 2 - 4 * u.re + 1) ^ 2 := by ring
    rw [hexp, him4, him2]
    ring
  have h3 : Complex.normSq (5 * u ^ 2 - 6 * u + 2) =
      (6 / 5 - 6 * x + 10 * x ^ 2) ^ 2 + (10 * x - 6) ^ 2 * (4 / 25 - x ^ 2) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      sq, zero_mul, sub_zero, Complex.add_im, Complex.sub_im, Complex.mul_im, add_zero, x]
    have hexp :
        (5 * (u.re * u.re - u.im * u.im) - 6 * u.re + 2) *
          (5 * (u.re * u.re - u.im * u.im) - 6 * u.re + 2) +
        (5 * (u.re * u.im + u.im * u.re) - 6 * u.im) *
          (5 * (u.re * u.im + u.im * u.re) - 6 * u.im) =
        25 * u.im ^ 4 + (50 * u.re ^ 2 - 60 * u.re + 16) * u.im ^ 2 +
          (5 * u.re ^ 2 - 6 * u.re + 2) ^ 2 := by ring
    rw [hexp, him4, him2]
    ring
  rw [h1, h2, h3]

/-- **Single-Interval Exact Nonnegative Bernstein Certificate on `‖u‖ = 2 / 5` (`B = 183`):**
For every `x ∈ [-2/5, 2/5]`, the degree-6 difference `183² * (4/25)² * (29/25 - 2x)² - |P_u|²`
is a strictly positive rational combination of `(5x + 2)^k * (2 - 5x)^(6 - k)`. -/
theorem circle_two_fifths_bernstein_gap_nonneg {x : ℝ} (hx1 : -(2 : ℝ) / 5 ≤ x)
    (hx2 : x ≤ (2 : ℝ) / 5) :
    (41 / 25 - 4 * x) ^ 2 *
        ((1 / 5 - 4 * x + 10 * x ^ 2) ^ 2 + (10 * x - 4) ^ 2 * (4 / 25 - x ^ 2)) *
        ((6 / 5 - 6 * x + 10 * x ^ 2) ^ 2 + (10 * x - 6) ^ 2 * (4 / 25 - x ^ 2)) ≤
      (183 : ℝ) ^ 2 * ((4 / 25 : ℝ) ^ 2 * (29 / 25 - 2 * x) ^ 2) := by
  set s : ℝ := 5 * x + 2
  set t : ℝ := 2 - 5 * x
  have hs : 0 ≤ s := by linarith
  have ht : 0 ≤ t := by linarith
  have hid : (400000000 : ℝ) *
      ((183 : ℝ) ^ 2 * ((4 / 25 : ℝ) ^ 2 * (29 / 25 - 2 * x) ^ 2) -
        (41 / 25 - 4 * x) ^ 2 *
          ((1 / 5 - 4 * x + 10 * x ^ 2) ^ 2 + (10 * x - 4) ^ 2 * (4 / 25 - x ^ 2)) *
          ((6 / 5 - 6 * x + 10 * x ^ 2) ^ 2 + (10 * x - 6) ^ 2 * (4 / 25 - x ^ 2))) =
      (1182555 : ℝ) * t ^ 6 + (1411053354 : ℝ) * s * t ^ 5 +
        (2412485021 : ℝ) * s ^ 2 * t ^ 4 + (2038918124 : ℝ) * s ^ 3 * t ^ 3 +
        (859324261 : ℝ) * s ^ 4 * t ^ 2 + (161550794 : ℝ) * s ^ 5 * t +
        (10850435 : ℝ) * s ^ 6 := by
    simp only [s, t]; ring
  have hnn : 0 ≤ (400000000 : ℝ) *
      ((183 : ℝ) ^ 2 * ((4 / 25 : ℝ) ^ 2 * (29 / 25 - 2 * x) ^ 2) -
        (41 / 25 - 4 * x) ^ 2 *
          ((1 / 5 - 4 * x + 10 * x ^ 2) ^ 2 + (10 * x - 4) ^ 2 * (4 / 25 - x ^ 2)) *
          ((6 / 5 - 6 * x + 10 * x ^ 2) ^ 2 + (10 * x - 6) ^ 2 * (4 / 25 - x ^ 2))) := by
    rw [hid]; positivity
  linarith

/-- Pointwise kernel norm bound on the circle `‖u‖ = 2 / 5`:
`‖P_u(u) / (u^2 * (1 - u)^2)‖ ≤ 183`. -/
theorem circle_two_fifths_kernel_norm_le {u : ℂ} (hu : ‖u‖ = (2 : ℝ) / 5) :
    ‖Polynomial.aeval u szzbPuPoly / (u ^ 2 * (1 - u) ^ 2)‖ ≤ 183 := by
  have hns : Complex.normSq u = 4 / 25 := by
    rw [← Complex.sq_norm, hu]; norm_num
  have hx_abs : |u.re| ≤ (2 : ℝ) / 5 := by
    calc |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
      _ = 2 / 5 := hu
  rw [abs_le] at hx_abs
  have h1mu : (3 : ℝ) / 5 ≤ ‖1 - u‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖u‖ ≤ ‖(1 : ℂ) - u‖ := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one, hu] at htri
    linarith
  have hden_pos : 0 < Complex.normSq u ^ 2 * Complex.normSq (1 - u) ^ 2 := by
    have hns1 : 0 < Complex.normSq (1 - u) := by
      rw [← Complex.sq_norm]; positivity
    rw [hns]; positivity
  have hsq : ‖Polynomial.aeval u szzbPuPoly / (u ^ 2 * (1 - u) ^ 2)‖ ^ 2 ≤ (183 : ℝ) ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, div_pow, mul_pow,
      Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    rw [div_le_iff₀ hden_pos]
    rw [circle_two_fifths_normSq_Pu hns, circle_two_fifths_normSq_one_sub hns, hns]
    exact circle_two_fifths_bernstein_gap_nonneg (by linarith) (by linarith)
  nlinarith [norm_nonneg (Polynomial.aeval u szzbPuPoly / (u ^ 2 * (1 - u) ^ 2))]

/-- **Sharpened Exponential Bound on `4 * b_n` (`|(szzbFourB n : ℝ)| ≤ (5 / 3) * 183 ^ n`):**
Proved completely without 2D Cauchy integrals or branch cuts via discrete Fourier averaging over
`M`-th roots of unity on `‖u‖ = 2 / 5`, negative-binomial tail decay, and the single-interval
degree-6 Bernstein certificate (`182.6633 < 183`). -/
theorem abs_szzbFourB_le_183_pow (n : ℕ) :
    |(szzbFourB n : ℝ)| ≤ ((5 : ℝ) / 3) * (183 : ℝ) ^ n := by
  have hnorm_eq : |(szzbFourB n : ℝ)| = ‖(szzbFourB n : ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  set r : ℝ := 2 / 5
  have hr0 : (0 : ℝ) ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hr_pos : 0 < r := by norm_num [r]
  have hrC_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  -- Uniform bound on `‖P_u(u)^n / u^(2n)‖` on `‖u‖ = 2 / 5`
  set M_n : ℝ := (183 * (7 / 5 : ℝ) ^ 2) ^ n
  have hMn_nn : 0 ≤ M_n := by positivity
  -- Prove `‖(szzbFourB n : ℂ)‖ ≤ (5/3)*183^n + M_n * tail(N)` for all `N > 2n`, then let `N → ∞`
  have hstep : ∀ᶠ N : ℕ in atTop,
      ‖(szzbFourB n : ℂ)‖ ≤
        ((5 : ℝ) / 3) * (183 : ℝ) ^ n +
        M_n * (∑' k : ℕ, (Nat.choose (2 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)) := by
    filter_upwards [eventually_gt_atTop (2 * n)] with N hN
    set M : ℕ := 6 * n + N
    have hM_pos : 0 < M := by omega
    have hm_lt : 2 * n < M := by omega
    set Q : Polynomial ℂ := (szzbPuPoly.map (Int.castRingHom ℂ)) ^ n * binomTruncPoly n N
    have hdeg_Pu : ((szzbPuPoly.map (Int.castRingHom ℂ)) ^ n).natDegree ≤ 6 * n := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      have hmap : (szzbPuPoly.map (Int.castRingHom ℂ)).natDegree ≤ 6 :=
        le_trans Polynomial.natDegree_map_le szzbPuPoly_natDegree_le
      calc n * (szzbPuPoly.map (Int.castRingHom ℂ)).natDegree ≤ n * 6 := Nat.mul_le_mul_left n hmap
        _ = 6 * n := Nat.mul_comm n 6
    have hdeg_Q : Q.natDegree < M := by
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
      have hdeg_B := binomTruncPoly_natDegree_lt n N (by omega)
      omega
    have havg := poly_coeff_eq_rootOfUnity_avg Q M (2 * n) hdeg_Q hm_lt hrC_ne
    rw [← szzbFourB_eq_trunc_poly_coeff n N hN] at havg
    rw [havg]
    set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ))
    have hterm_le : ∀ j ∈ Finset.range M,
        ‖Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (2 * n)‖ ≤
          ((5 : ℝ) / 3) * (183 : ℝ) ^ n +
          M_n * (∑' k : ℕ, (Nat.choose (2 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)) := by
      intro j _
      set u : ℂ := (r : ℂ) * ζ ^ j
      have hζ_norm : ‖ζ‖ = 1 := by
        simp only [ζ]
        have harg : 2 * (Real.pi : ℂ) * Complex.I / (M : ℂ) =
            (((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hu_norm : ‖u‖ = r := by
        simp only [u, norm_mul, norm_pow, hζ_norm, one_pow, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hu_norm; linarith
      have h1mu_lb : (3 : ℝ) / 5 ≤ ‖1 - u‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) u
        rw [norm_one, hu_norm] at htri
        norm_num [r] at htri
        linarith
      have h1mu_ub : ‖1 - u‖ ≤ (7 : ℝ) / 5 := by
        calc ‖1 - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le (1 : ℂ) u
          _ = 1 + r := by rw [norm_one, hu_norm]
          _ = 7 / 5 := by norm_num [r]
      have h1mu_ne : 1 - u ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1mu_lb; linarith
      have hQ_eval : Q.eval u =
          (Polynomial.aeval u szzbPuPoly) ^ n *
            (∑ k ∈ Finset.range N, (Nat.choose (2 * n + k) k : ℂ) * u ^ k) := by
        have h1 : (szzbPuPoly.map (Int.castRingHom ℂ)).eval u = Polynomial.aeval u szzbPuPoly := by
          rw [Polynomial.eval_map, Polynomial.aeval_def]
          rfl
        have h2 : (binomTruncPoly n N).eval u =
            ∑ k ∈ Finset.range N, (Nat.choose (2 * n + k) k : ℂ) * u ^ k := by
          unfold binomTruncPoly
          change (Polynomial.evalRingHom u)
            (∑ k ∈ Finset.range N, Polynomial.C (Nat.choose (2 * n + k) k : ℂ) * Polynomial.X ^ k) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => by simp
        simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, h1, h2]
      rw [hQ_eval]
      set S_N : ℂ := ∑ k ∈ Finset.range N, (Nat.choose (2 * n + k) k : ℂ) * u ^ k
      set full : ℂ := (1 - u)⁻¹ ^ (2 * n + 1)
      have hsplit : (Polynomial.aeval u szzbPuPoly) ^ n * S_N / u ^ (2 * n) =
          (Polynomial.aeval u szzbPuPoly) ^ n * full / u ^ (2 * n) -
          (Polynomial.aeval u szzbPuPoly) ^ n / u ^ (2 * n) * (full - S_N) := by ring
      rw [hsplit]
      refine le_trans (norm_sub_le _ _) ?_
      have hker := circle_two_fifths_kernel_norm_le (u := u) (by simpa [r] using hu_norm)
      have hmain : ‖(Polynomial.aeval u szzbPuPoly) ^ n * full / u ^ (2 * n)‖ ≤
          ((5 : ℝ) / 3) * (183 : ℝ) ^ n := by
        have hrew : (Polynomial.aeval u szzbPuPoly) ^ n * full / u ^ (2 * n) =
            (1 - u)⁻¹ * (Polynomial.aeval u szzbPuPoly / (u ^ 2 * (1 - u) ^ 2)) ^ n := by
          have hfull : full = (1 - u)⁻¹ * ((1 - u) ^ (2 * n))⁻¹ := by
            simp only [full, pow_succ', inv_pow]
          rw [hfull]
          conv_rhs => rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
          field_simp [pow_ne_zero _ hu_ne, pow_ne_zero _ h1mu_ne]
        rw [hrew, norm_mul, norm_inv, norm_pow]
        have hinv_le : ‖1 - u‖⁻¹ ≤ (5 : ℝ) / 3 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
        exact mul_le_mul hinv_le (pow_le_pow_left₀ (norm_nonneg _) hker n) (by positivity)
          (by positivity)
      have hpre : ‖(Polynomial.aeval u szzbPuPoly) ^ n / u ^ (2 * n)‖ ≤ M_n := by
        have hrew : (Polynomial.aeval u szzbPuPoly) ^ n / u ^ (2 * n) =
            (Polynomial.aeval u szzbPuPoly / (u ^ 2 * (1 - u) ^ 2) * (1 - u) ^ 2) ^ n := by
          conv_rhs => rw [mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]
          field_simp [pow_ne_zero _ hu_ne, pow_ne_zero _ h1mu_ne]
        rw [hrew, norm_pow, norm_mul, norm_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ n
        exact mul_le_mul hker (pow_le_pow_left₀ (norm_nonneg _) h1mu_ub 2) (by positivity)
          (by positivity)
      have htail : ‖full - S_N‖ ≤
          ∑' k : ℕ, (Nat.choose (2 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N) :=
        norm_inv_one_sub_pow_sub_partialSum_le (2 * n) N hu_norm hr1
      rw [norm_mul]
      exact add_le_add hmain (mul_le_mul hpre htail (norm_nonneg _) hMn_nn)
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_le : ‖∑ j ∈ Finset.range M, Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (2 * n)‖ ≤
        (M : ℝ) * (((5 : ℝ) / 3) * (183 : ℝ) ^ n +
          M_n * (∑' k : ℕ, (Nat.choose (2 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N))) := by
      calc ‖∑ j ∈ Finset.range M, Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (2 * n)‖
          ≤ ∑ j ∈ Finset.range M, ‖Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (2 * n)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range M, (((5 : ℝ) / 3) * (183 : ℝ) ^ n +
              M_n * (∑' k : ℕ, (Nat.choose (2 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N))) :=
            Finset.sum_le_sum hterm_le
        _ = (M : ℝ) * _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hM_Rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    calc (1 / (M : ℝ)) *
          ‖∑ j ∈ Finset.range M, Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (2 * n)‖
        ≤ (1 / (M : ℝ)) * ((M : ℝ) * (((5 : ℝ) / 3) * (183 : ℝ) ^ n +
            M_n * (∑' k : ℕ, (Nat.choose (2 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((5 : ℝ) / 3) * (183 : ℝ) ^ n +
          M_n * (∑' k : ℕ, (Nat.choose (2 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)) := by
          field_simp [hM_Rpos.ne']
  have hlim : Tendsto
      (fun N : ℕ => ((5 : ℝ) / 3) * (183 : ℝ) ^ n +
        M_n * (∑' k : ℕ, (Nat.choose (2 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)))
      atTop (𝓝 (((5 : ℝ) / 3) * (183 : ℝ) ^ n)) := by
    have ht := (tendsto_const_nhds (x := ((5 : ℝ) / 3) * (183 : ℝ) ^ n)).add
      ((tendsto_binomial_tail_zero (2 * n) hr0 hr1).const_mul M_n)
    simpa only [mul_zero, add_zero] using ht
  exact ge_of_tendsto hlim hstep

/-! ## Section 3: Tightened Parabola Bound (`131 / 2500`) & Headline `¬ LiouvilleWith (86 / 10) Real.pi` -/

/-- **Two-Interval Exact Nonnegative Bernstein Certificate (Tightened Parabola `131 / 2500`):**
On `u ∈ [0, 4]` (splitting at `u = 17 / 7`),
`131² * 256 * (u² - 24 u + 400)² (u² + 56 u + 400)² ≥ 2500² * u² (4 - u)² (u + 16)² (u² + 24 u + 400) (u⁴ + 48 u³ + 736 u² - 256 u + 6400)`. -/
theorem parabola_bernstein_gap_nonneg_tight {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    (2500 : ℝ) ^ 2 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
        (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400)) ≤
      (131 : ℝ) ^ 2 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) := by
  suffices hgap : 0 ≤ (131 : ℝ) ^ 2 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
      (2500 : ℝ) ^ 2 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
        (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400)) by linarith
  by_cases hmid : u ≤ 17 / 7
  · set s : ℝ := 7 * u
    set t : ℝ := 17 - 7 * u
    have hs : 0 ≤ s := by linarith
    have ht : 0 ≤ t := by linarith
    have hid : (8064241715186276625588961 : ℝ) *
        ((131 : ℝ) ^ 2 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
          (2500 : ℝ) ^ 2 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
            (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) =
        (1556678768435927449600000000 : ℝ) * t ^ 12 +
          (19285026114109089775616000000 : ℝ) * s * t ^ 11 +
          (104040761948857349384437760000 : ℝ) * s ^ 2 * t ^ 10 +
          (326809812388236683220457881600 : ℝ) * s ^ 3 * t ^ 9 +
          (667411865031798934719043076096 : ℝ) * s ^ 4 * t ^ 8 +
          (929620819002133687328092454912 : ℝ) * s ^ 5 * t ^ 7 +
          (895269368290173063886538391552 : ℝ) * s ^ 6 * t ^ 6 +
          (587893123512999126129397350400 : ℝ) * s ^ 7 * t ^ 5 +
          (251186685391953780503985490176 : ℝ) * s ^ 8 * t ^ 4 +
          (62822693580773914703741772800 : ℝ) * s ^ 9 * t ^ 3 +
          (6995763810331951036809968128 : ℝ) * s ^ 10 * t ^ 2 +
          (33989880165693771358265856 : ℝ) * s ^ 11 * t +
          (4337595478205262242789616 : ℝ) * s ^ 12 := by
      simp only [s, t]; ring
    have hnn : 0 ≤ (8064241715186276625588961 : ℝ) *
        ((131 : ℝ) ^ 2 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
          (2500 : ℝ) ^ 2 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
            (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) := by
      rw [hid]; positivity
    linarith
  · set s : ℝ := 7 * u - 17
    set t : ℝ := 28 - 7 * u
    have hs : 0 ≤ s := by linarith
    have ht : 0 ≤ t := by linarith
    have hid : (43439888521963583647921 : ℝ) *
        ((131 : ℝ) ^ 2 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
          (2500 : ℝ) ^ 2 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
            (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) =
        (4337595478205262242789616 : ℝ) * t ^ 12 +
          (63737846991431566390375680 : ℝ) * s * t ^ 11 +
          (3307177326896362171567845376 : ℝ) * s ^ 2 * t ^ 10 +
          (32205485423185054490455249920 : ℝ) * s ^ 3 * t ^ 9 +
          (148893025193632802301175224576 : ℝ) * s ^ 4 * t ^ 8 +
          (410067734974388397930960527360 : ℝ) * s ^ 5 * t ^ 7 +
          (737188782916604041080865325056 : ℝ) * s ^ 6 * t ^ 6 +
          (899116426851033583358692556800 : ℝ) * s ^ 7 * t ^ 5 +
          (749865471132443690843767832576 : ℝ) * s ^ 8 * t ^ 4 +
          (419748862030159650597623562240 : ℝ) * s ^ 9 * t ^ 3 +
          (149597753413972359813844172800 : ℝ) * s ^ 10 * t ^ 2 +
          (30204762967089944417271808000 : ℝ) * s ^ 11 * t +
          (2550462494205423533424640000 : ℝ) * s ^ 12 := by
      simp only [s, t]; ring
    have hnn : 0 ≤ (43439888521963583647921 : ℝ) *
        ((131 : ℝ) ^ 2 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
          (2500 : ℝ) ^ 2 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
            (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) := by
      rw [hid]; positivity
    linarith

/-- Pointwise tightened kernel norm bound on the parabola `γ₁(y) = -(y²/4) + i y`, `y ∈ [-2, 2]`:
`‖t² P₄(t) / Q₂(t)²‖ ≤ 131 / 2500`. -/
theorem parabola_kernel_norm_le_tight {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    let t : ℂ := -((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)
    ‖t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2‖ ≤ 131 / 2500 := by
  intro t
  set u : ℝ := y ^ 2
  have hu0 : 0 ≤ u := sq_nonneg y
  have hu4 : u ≤ 4 := by rw [Set.mem_Icc] at hy; nlinarith
  have hQ_sq : (400 : ℝ) ≤ Complex.normSq (szzbQ2 t) := by
    rw [parabola_den_normSq y]
    have h1 : (320 : ℝ) ≤ u ^ 2 - 24 * u + 400 := by nlinarith
    have h2 : (400 : ℝ) ≤ u ^ 2 + 56 * u + 400 := by nlinarith
    nlinarith
  have hsq : ‖t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2‖ ^ 2 ≤ ((131 : ℝ) / 2500) ^ 2 := by
    rw [norm_div, norm_pow, div_pow, Complex.sq_norm, Complex.sq_norm,
      div_le_iff₀ (by positivity)]
    rw [parabola_num_normSq y, parabola_den_normSq y]
    have hbern := parabola_bernstein_gap_nonneg_tight hu0 hu4
    have hcalc : ((131 : ℝ) / 2500) ^ 2 *
        (((u ^ 2 - 24 * u + 400) * (u ^ 2 + 56 * u + 400) / 256) ^ 2) =
        (131 : ℝ) ^ 2 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) /
          ((2500 : ℝ) ^ 2 * 16777216) := by ring
    have hcalc2 : u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
          (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400) / 16777216 =
        ((2500 : ℝ) ^ 2 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
          (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) /
          ((2500 : ℝ) ^ 2 * 16777216) := by ring
    rw [hcalc, hcalc2]
    exact div_le_div_of_nonneg_right hbern (by positivity)
  nlinarith [norm_nonneg (t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2)]

/-- **Tightened Parabola Decay Bound (`|szzbI n| ≤ 2 * (131 / 2500) ^ n`):**
Reuses `SzzbPiMeasurePntFree.szzb_parabola_integral_eq` with the sharpened 2-interval certificate. -/
theorem abs_szzbI_le_parabola_tight (n : ℕ) :
    |szzbI n| ≤ 2 * ((131 : ℝ) / 2500) ^ n := by
  have hnorm : |szzbI n| = ‖((szzbI n : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← szzb_parabola_integral_eq n, norm_div, Complex.norm_I, div_one]
  have hbound : ∀ y ∈ Set.uIoc (-2 : ℝ) 2,
      ‖szzbR n (-((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)) *
        (-((y / 2 : ℝ) : ℂ) + Complex.I)‖ ≤ (1 / 2 : ℝ) * ((131 : ℝ) / 2500) ^ n := by
    intro y hy
    rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2), Set.mem_Ioc] at hy
    have hyIcc : y ∈ Set.Icc (-2 : ℝ) 2 := ⟨hy.1.le, hy.2⟩
    set t : ℂ := -((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)
    have hQ_sq : (400 : ℝ) ≤ Complex.normSq (szzbQ2 t) := by
      rw [parabola_den_normSq y]
      have hu0 : 0 ≤ y ^ 2 := sq_nonneg y
      have hu4 : y ^ 2 ≤ 4 := by nlinarith
      have h1 : (320 : ℝ) ≤ (y ^ 2) ^ 2 - 24 * y ^ 2 + 400 := by nlinarith
      have h2 : (400 : ℝ) ≤ (y ^ 2) ^ 2 + 56 * y ^ 2 + 400 := by nlinarith
      nlinarith
    have hQ_norm : (20 : ℝ) ≤ ‖szzbQ2 t‖ := by
      have : (20 : ℝ) ^ 2 ≤ ‖szzbQ2 t‖ ^ 2 := by rw [Complex.sq_norm]; linarith
      nlinarith [norm_nonneg (szzbQ2 t)]
    have hR_eq : szzbR n t = (5 / szzbQ2 t) * (t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2) ^ n := by
      unfold szzbR
      rw [div_pow, ← pow_mul, pow_succ' (szzbQ2 t) (2 * n), mul_div_mul_comm]
    have hγ'_norm : ‖-((y / 2 : ℝ) : ℂ) + Complex.I‖ ≤ 2 := by
      have hsq : ‖-((y / 2 : ℝ) : ℂ) + Complex.I‖ ^ 2 ≤ 2 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re, add_zero,
          Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.I_im, neg_zero, zero_add]
        nlinarith
      nlinarith [norm_nonneg (-((y / 2 : ℝ) : ℂ) + Complex.I)]
    have h5Q : ‖(5 : ℂ) / szzbQ2 t‖ ≤ 1 / 4 := by
      rw [norm_div, Complex.norm_ofNat, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hk := parabola_kernel_norm_le_tight hyIcc
    rw [hR_eq, norm_mul, norm_mul, norm_pow]
    calc ‖(5 : ℂ) / szzbQ2 t‖ * ‖t ^ 2 * szzbP4 t / szzbQ2 t ^ 2‖ ^ n *
          ‖-((y / 2 : ℝ) : ℂ) + Complex.I‖
        = (‖(5 : ℂ) / szzbQ2 t‖ * ‖-((y / 2 : ℝ) : ℂ) + Complex.I‖) *
            ‖t ^ 2 * szzbP4 t / szzbQ2 t ^ 2‖ ^ n := by ring
      _ ≤ ((1 / 4 : ℝ) * 2) * ((131 : ℝ) / 2500) ^ n :=
          mul_le_mul (mul_le_mul h5Q hγ'_norm (norm_nonneg _) (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) hk n) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * ((131 : ℝ) / 2500) ^ n := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc ‖∫ y in (-2 : ℝ)..2, szzbR n (-((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)) *
          (-((y / 2 : ℝ) : ℂ) + Complex.I)‖
      ≤ (1 / 2 : ℝ) * ((131 : ℝ) / 2500) ^ n * |(2 : ℝ) - (-2 : ℝ)| := hint
    _ = 2 * ((131 : ℝ) / 2500) ^ n := by norm_num; ring

/-- Sharpened `WeakPNT` exponent for `SZZB(2,1,2)` using `183^n` and `(131 / 2500)^n`
(`≈ 8.59814 < 86 / 10`). -/
noncomputable def szzbWeakPntSharpExponent : ℝ :=
  1 + (Real.log 183 + 2) / (-Real.log ((131 : ℝ) / 2500) - 2)

theorem two_lt_neg_log_131_div_2500 : (2 : ℝ) < -Real.log ((131 : ℝ) / 2500) := by
  have hlt : ((131 : ℝ) / 2500) * Real.exp 2 < 1 := by
    have h2 := exp_two_lt_sq
    nlinarith
  have hlog := Real.log_neg (by positivity) hlt
  rw [Real.log_mul (by positivity) (Real.exp_pos 2).ne', Real.log_exp] at hlog
  linarith

/-- Certified rational inequality `szzbWeakPntSharpExponent < 86 / 10` (`8.59814 < 8.6`). -/
theorem szzbWeakPntSharpExponent_lt_86_div_10 :
    szzbWeakPntSharpExponent < (86 : ℝ) / 10 := by
  have hτ : 0 < -Real.log ((131 : ℝ) / 2500) - 2 := by linarith [two_lt_neg_log_131_div_2500]
  unfold szzbWeakPntSharpExponent
  rw [show (86 : ℝ) / 10 = 1 + 38 / 5 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
  have hprod : (183 * Real.exp 2) ^ (5 : ℕ) * (((131 : ℝ) / 2500) * Real.exp 2) ^ (38 : ℕ) < 1 := by
    have h2 := exp_two_lt_sq
    have h2pos : 0 < Real.exp 2 := Real.exp_pos 2
    have h1 : (183 * Real.exp 2) ^ (5 : ℕ) ≤ (183 * ((27183 : ℝ) / 10000) ^ 2) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    have h3 : (((131 : ℝ) / 2500) * Real.exp 2) ^ (38 : ℕ) ≤
        (((131 : ℝ) / 2500) * ((27183 : ℝ) / 10000) ^ 2) ^ (38 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by linarith) 38
    have hnum : (183 * ((27183 : ℝ) / 10000) ^ 2) ^ (5 : ℕ) *
        (((131 : ℝ) / 2500) * ((27183 : ℝ) / 10000) ^ 2) ^ (38 : ℕ) < 1 := by norm_num
    exact lt_of_le_of_lt (mul_le_mul h1 h3 (by positivity) (by positivity)) hnum
  have hlog := Real.log_neg (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (Real.exp_pos 2).ne',
    Real.log_mul (by positivity) (Real.exp_pos 2).ne', Real.log_exp] at hlog
  push_cast at hlog
  linarith

/-- **General Sharpened `WeakPNT` `SZZB(2,1,2)` Theorem:**
`¬ LiouvilleWith p Real.pi` for every `p > szzbWeakPntSharpExponent ≈ 8.59814`
(`0` `Real.irrational_pi`, `0` `hasSum_zeta_two`). -/
theorem szzb_weakPnt_not_liouvilleWith_of_gt {p : ℝ} (hp : szzbWeakPntSharpExponent < p) :
    ¬ LiouvilleWith p Real.pi :=
  szzb_weakPnt_not_liouvilleWith_of_bounds 183 ((5 : ℝ) / 3) ((131 : ℝ) / 2500) 2 p
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    abs_szzbFourB_le_183_pow abs_szzbI_le_parabola_tight
    two_lt_neg_log_131_div_2500 hp

/-- **HEADLINE THEOREM — Classical `SZZB(2,1,2)` Sub-`8.6` Irrationality Measure for `π`:**
`¬ LiouvilleWith (86 / 10) Real.pi` (`8.59814 < 8.6`), achieved via `WeakPNT`, discrete
root-of-unity circle averaging (`|4 b_n| ≤ (5/3) * 183^n`), and the 2-interval parabola
certificate (`|I_n| ≤ 2 * (131/2500)^n`), with **0** `Real.irrational_pi` / `Lindemann` (`C1`)
and **0** `hasSum_zeta_two` (`C2`) in its transitive constant closure! -/
theorem szzb_weakPnt_not_liouvilleWith_86_div_10_pi :
    ¬ LiouvilleWith ((86 : ℝ) / 10) Real.pi :=
  szzb_weakPnt_not_liouvilleWith_of_gt szzbWeakPntSharpExponent_lt_86_div_10

/-! ## Section 4: General `WeakPNT` Prime-Window Sieve Engine -/

/-- Re-export of Mathlib's Chebyshev `θ` form of the weak Prime Number Theorem: `θ(x) / x → 1`. -/
theorem tendsto_chebyshev_theta_div_atTop :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) :=
  Chebyshev.tendsto_theta_div_atTop

/-- Scaled Chebyshev `θ` limit along `n : ℕ`: for any `c ≥ 0`, `θ(c * n) / n → c`. -/
theorem tendsto_chebyshev_theta_mul_div_atTop (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => Chebyshev.theta (c * (n : ℝ)) / (n : ℝ)) atTop (𝓝 c) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_mul, Chebyshev.theta_zero, zero_div]
    exact tendsto_const_nhds
  · have hscale : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hcpos
    have hcomp : Tendsto (fun n : ℕ => Chebyshev.theta (c * (n : ℝ)) / (c * (n : ℝ)))
        atTop (𝓝 1) :=
      Chebyshev.tendsto_theta_div_atTop.comp hscale
    have hmul : Tendsto (fun n : ℕ => Chebyshev.theta (c * (n : ℝ)) / (c * (n : ℝ)) * c)
        atTop (𝓝 (1 * c)) :=
      hcomp.mul_const c
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hcpos.ne', hn_ne]

/-- The finite set of primes in the scaled half-open window `(⌊α * n⌋₊, ⌊β * n⌋₊]`. -/
noncomputable def primeWindowSet (α β : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊).filter Nat.Prime

/-- The product of all primes in `(⌊α * n⌋₊, ⌊β * n⌋₊]`. -/
noncomputable def primeWindowProd (α β : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ primeWindowSet α β n, p

theorem primeWindowProd_pos (α β : ℝ) (n : ℕ) : 0 < primeWindowProd α β n := by
  unfold primeWindowProd
  refine Finset.prod_pos fun p hp => ?_
  rw [primeWindowSet, Finset.mem_filter] at hp
  exact hp.2.pos

theorem primeWindowProd_ne_zero (α β : ℝ) (n : ℕ) : primeWindowProd α β n ≠ 0 :=
  (primeWindowProd_pos α β n).ne'

/-- Exact partition of `Chebyshev.theta (β * n)` into `Chebyshev.theta (α * n)` plus the log
product over the prime window `(⌊α * n⌋₊, ⌊β * n⌋₊]`. -/
theorem log_primeWindowProd_eq_theta_sub (α β : ℝ) (_h0 : 0 ≤ α) (hαβ : α ≤ β) (n : ℕ) :
    Real.log (primeWindowProd α β n : ℝ) =
      Chebyshev.theta (β * (n : ℝ)) - Chebyshev.theta (α * (n : ℝ)) := by
  have hfl : ⌊α * (n : ℝ)⌋₊ ≤ ⌊β * (n : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg n))
  have hIoc : Finset.Ioc 0 ⌊β * (n : ℝ)⌋₊ =
      Finset.Ioc 0 ⌊α * (n : ℝ)⌋₊ ∪ Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hunion : (Finset.Ioc 0 ⌊β * (n : ℝ)⌋₊).filter Nat.Prime =
      (Finset.Ioc 0 ⌊α * (n : ℝ)⌋₊).filter Nat.Prime ∪ primeWindowSet α β n := by
    unfold primeWindowSet
    rw [hIoc, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ioc 0 ⌊α * (n : ℝ)⌋₊).filter Nat.Prime) (primeWindowSet α β n) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [primeWindowSet, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  have htheta : Chebyshev.theta (β * (n : ℝ)) =
      Chebyshev.theta (α * (n : ℝ)) + ∑ p ∈ primeWindowSet α β n, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    rw [hunion, Finset.sum_union hdisj]
  have hlogprod : Real.log (primeWindowProd α β n : ℝ) =
      ∑ p ∈ primeWindowSet α β n, Real.log (p : ℝ) := by
    unfold primeWindowProd
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    rw [primeWindowSet, Finset.mem_filter] at hp
    exact_mod_cast hp.2.pos.ne'
  linarith

/-- **Prime-Window Asymptotic Law (`WeakPNT`):**
For any `0 ≤ α < β`,
`Real.log (∏ p ∈ (Finset.Ioc ⌊α * n⌋₊ ⌊β * n⌋₊).filter Nat.Prime, (p : ℝ)) / n → β - α`. -/
theorem tendsto_log_prime_prod_window_div (α β : ℝ) (h0 : 0 ≤ α) (hαβ : α < β) :
    Tendsto (fun n : ℕ =>
      Real.log (∏ p ∈ (Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊).filter Nat.Prime, (p : ℝ)) / (n : ℝ))
      atTop (𝓝 (β - α)) := by
  have hsub := (tendsto_chebyshev_theta_mul_div_atTop β (by linarith)).sub
    (tendsto_chebyshev_theta_mul_div_atTop α h0)
  refine hsub.congr fun n => ?_
  have hcast : (∏ p ∈ (Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊).filter Nat.Prime, (p : ℝ)) =
      (primeWindowProd α β n : ℝ) := by
    unfold primeWindowProd primeWindowSet
    rw [Nat.cast_prod]
  rw [hcast, log_primeWindowProd_eq_theta_sub α β h0 hαβ.le n, sub_div]

/-- `primeWindowProd` spelling (including degenerate `α = β`): `log (primeWindowProd α β n) / n → β - α`. -/
theorem tendsto_log_primeWindowProd_div (α β : ℝ) (h0 : 0 ≤ α) (hαβ : α ≤ β) :
    Tendsto (fun n : ℕ => Real.log (primeWindowProd α β n : ℝ) / (n : ℝ))
      atTop (𝓝 (β - α)) := by
  have hsub := (tendsto_chebyshev_theta_mul_div_atTop β (by linarith)).sub
    (tendsto_chebyshev_theta_mul_div_atTop α h0)
  refine hsub.congr fun n => ?_
  rw [log_primeWindowProd_eq_theta_sub α β h0 hαβ n, sub_div]

/-- **Bonus Arithmetic-Progression Prime-Window Asymptotic (`WeakPNT` in AP):**
For `a.Coprime q` (`[NeZero q]`) and `0 ≤ α ≤ β`, the primes `p ∈ (⌊α n⌋₊, ⌊β n⌋₊]` with
`p ≡ a [MOD q]` satisfy `log (∏ p, p) / n → (β - α) / φ(q)`. -/
theorem tendsto_log_prime_prod_window_modEq_div {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (α β : ℝ) (h0 : 0 ≤ α) (hαβ : α ≤ β) :
    Tendsto (fun n : ℕ =>
      Real.log (∏ p ∈ (Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊).filter
        (fun p => Nat.Prime p ∧ p ≡ a [MOD q]), (p : ℝ)) / (n : ℝ))
      atTop (𝓝 ((β - α) / (Nat.totient q : ℝ))) := by
  have hlim : ∀ c : ℝ, 0 ≤ c →
      Tendsto (fun n : ℕ =>
        (∑ p ∈ (Finset.Ioc 0 ⌊c * (n : ℝ)⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q]),
          Real.log (p : ℝ)) / (n : ℝ)) atTop (𝓝 (c * (Nat.totient q : ℝ)⁻¹)) := by
    intro c hc
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp only [zero_mul, Nat.floor_zero, Finset.Ioc_eq_empty_of_le (le_refl 0),
        Finset.filter_empty, Finset.sum_empty, zero_div]
      exact tendsto_const_nhds
    · have hscale : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hcpos
      have hcomp := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).comp hscale
      have hmul := hcomp.mul_const c
      rw [mul_comm] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [Function.comp_apply]
      field_simp [hcpos.ne', hn_ne]
  have hsub := (hlim β (by linarith)).sub (hlim α h0)
  rw [show β * (Nat.totient q : ℝ)⁻¹ - α * (Nat.totient q : ℝ)⁻¹ =
      (β - α) / (Nat.totient q : ℝ) by ring] at hsub
  refine hsub.congr fun n => ?_
  have hfl : ⌊α * (n : ℝ)⌋₊ ≤ ⌊β * (n : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg n))
  have hIoc : Finset.Ioc 0 ⌊β * (n : ℝ)⌋₊ =
      Finset.Ioc 0 ⌊α * (n : ℝ)⌋₊ ∪ Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hunion : (Finset.Ioc 0 ⌊β * (n : ℝ)⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q]) =
      (Finset.Ioc 0 ⌊α * (n : ℝ)⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q]) ∪
      (Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q]) := by
    rw [hIoc, Finset.filter_union]
  have hdisj : Disjoint
      ((Finset.Ioc 0 ⌊α * (n : ℝ)⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q]))
      ((Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q])) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  have hlog : Real.log (∏ p ∈ (Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊).filter
      (fun p => Nat.Prime p ∧ p ≡ a [MOD q]), (p : ℝ)) =
      ∑ p ∈ (Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊).filter
        (fun p => Nat.Prime p ∧ p ≡ a [MOD q]), Real.log (p : ℝ) := by
    rw [Real.log_prod]
    intro p hp
    rw [Finset.mem_filter] at hp
    exact_mod_cast hp.2.1.pos.ne'
  rw [hlog, hunion, Finset.sum_union hdisj, add_div, add_sub_cancel_left]

/-- Any Finset `S` of primes `≤ M` has product dividing `lcmUpto M`. -/
theorem prod_primes_dvd_lcmUpto (S : Finset ℕ) (M : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ M) :
    (∏ p ∈ S, p) ∣ lcmUpto M := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_info := hS p (Finset.mem_insert_self p s)
    have hp_dvd : p ∣ lcmUpto M := by
      unfold lcmUpto
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp_info.1.one_le, hp_info.2⟩)
    have hs_dvd : (∏ q ∈ s, q) ∣ lcmUpto M :=
      ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime := (hS q (Finset.mem_insert_of_mem hq)).1
      exact (Nat.coprime_primes hp_info.1 hq_prime).mpr fun heq => hp (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd

/-- Single-window divisibility: for `0 ≤ α ≤ β ≤ R`, `primeWindowProd α β n ∣ lcmUpto (R * n)`. -/
theorem primeWindowProd_dvd_lcmUpto (R : ℕ) (α β : ℝ) (_h0 : 0 ≤ α) (_hαβ : α ≤ β)
    (hβR : β ≤ (R : ℝ)) (n : ℕ) :
    primeWindowProd α β n ∣ lcmUpto (R * n) := by
  refine prod_primes_dvd_lcmUpto (primeWindowSet α β n) (R * n) fun p hp => ?_
  rw [primeWindowSet, Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨hp.2, ?_⟩
  have hle : ⌊β * (n : ℝ)⌋₊ ≤ R * n := by
    have h1 : ⌊β * (n : ℝ)⌋₊ ≤ ⌊((R * n : ℕ) : ℝ)⌋₊ := by
      refine Nat.floor_mono ?_
      push_cast
      exact mul_le_mul_of_nonneg_right hβR (Nat.cast_nonneg n)
    rwa [Nat.floor_natCast] at h1
  exact le_trans hp.1.2 hle

/-- Disjointness of two scaled prime windows when `β₁ ≤ α₂ ∨ β₂ ≤ α₁`. -/
theorem disjoint_primeWindowSet {α₁ β₁ α₂ β₂ : ℝ} (hdisj : β₁ ≤ α₂ ∨ β₂ ≤ α₁) (n : ℕ) :
    Disjoint (primeWindowSet α₁ β₁ n) (primeWindowSet α₂ β₂ n) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [primeWindowSet, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
  rcases hdisj with h | h
  · have hfl : ⌊β₁ * (n : ℝ)⌋₊ ≤ ⌊α₂ * (n : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))
    omega
  · have hfl : ⌊β₂ * (n : ℝ)⌋₊ ≤ ⌊α₁ * (n : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))
    omega

/-- Multi-window exact divisibility: for any finite collection of pairwise disjoint windows
`(α_i, β_i] ⊆ [0, R]`, their prime-window product divides `lcmUpto (R * n)` for EVERY `n : ℕ`. -/
theorem prod_primeWindowProd_dvd_lcmUpto {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α β : ι → ℝ) (R : ℕ)
    (hwin : ∀ i ∈ s, 0 ≤ α i ∧ α i ≤ β i ∧ β i ≤ (R : ℝ))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → β i ≤ α j ∨ β j ≤ α i) (n : ℕ) :
    (∏ i ∈ s, primeWindowProd (α i) (β i) n) ∣ lcmUpto (R * n) := by
  have hpw : Set.PairwiseDisjoint (s : Set ι) (fun i => primeWindowSet (α i) (β i) n) := by
    intro i hi j hj hij
    exact disjoint_primeWindowSet (hdisj i hi j hj hij) n
  have hprod_eq : (∏ i ∈ s, primeWindowProd (α i) (β i) n) =
      ∏ p ∈ s.biUnion (fun i => primeWindowSet (α i) (β i) n), p := by
    unfold primeWindowProd
    exact (Finset.prod_biUnion hpw).symm
  rw [hprod_eq]
  refine prod_primes_dvd_lcmUpto _ (R * n) fun p hp => ?_
  rw [Finset.mem_biUnion] at hp
  obtain ⟨i, hi, hp_i⟩ := hp
  rw [primeWindowSet, Finset.mem_filter, Finset.mem_Ioc] at hp_i
  refine ⟨hp_i.2, ?_⟩
  have hle : ⌊β i * (n : ℝ)⌋₊ ≤ R * n := by
    have h1 : ⌊β i * (n : ℝ)⌋₊ ≤ ⌊((R * n : ℕ) : ℝ)⌋₊ := by
      refine Nat.floor_mono ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (hwin i hi).2.2 (Nat.cast_nonneg n)
    rwa [Nat.floor_natCast] at h1
  exact le_trans hp_i.1.2 hle

/-- **Complete Prime Removal Above `√(R n)` (Single Prime):**
If `p` is prime with `p ≤ M` and `M < p ^ 2`, then `(lcmUpto M).factorization p = 1`, so `p`
does NOT divide `lcmUpto M / p` (and `p` is coprime to `lcmUpto M / D` for any `p ∣ D ∣ lcmUpto M`). -/
theorem not_dvd_lcmUpto_div_of_sq_gt {M D p : ℕ} (hp : Nat.Prime p)
    (hpM : p ≤ M) (hsq : M < p ^ 2) (hpD : p ∣ D) (hDM : D ∣ lcmUpto M) :
    ¬ (p ∣ lcmUpto M / D) := by
  have hLne : lcmUpto M ≠ 0 := by rw [lcmUpto_eq_nat_lcmUpto]; exact Nat.lcmUpto_ne_zero M
  have hDne : D ≠ 0 := by intro h0; rw [h0] at hDM; exact hLne (zero_dvd_iff.mp hDM)
  have hfacL : (lcmUpto M).factorization p = 1 := by
    rw [lcmUpto_eq_nat_lcmUpto, Nat.factorization_lcmUpto M hp]
    have hMne : M ≠ 0 := (lt_of_lt_of_le hp.pos hpM).ne'
    have h1 : 1 ≤ Nat.log p M := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpM)
    have h2 : Nat.log p M < 2 := Nat.log_lt_of_lt_pow hMne hsq
    omega
  have hfacD : 1 ≤ D.factorization p := by
    have h := (Nat.factorization_le_iff_dvd hp.ne_zero hDne).mpr hpD p
    rw [hp.factorization_self] at h
    exact h
  intro hdvd
  have hmul : D * (lcmUpto M / D) = lcmUpto M := Nat.mul_div_cancel' hDM
  have hQne : lcmUpto M / D ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hLne hmul.symm
  have hfacQ : 1 ≤ (lcmUpto M / D).factorization p := by
    have h := (Nat.factorization_le_iff_dvd hp.ne_zero hQne).mpr hdvd p
    rw [hp.factorization_self] at h
    exact h
  have hadd : (lcmUpto M).factorization p = D.factorization p + (lcmUpto M / D).factorization p := by
    conv_lhs => rw [← hmul]
    rw [Nat.factorization_mul hDne hQne, Finsupp.add_apply]
  omega

/-- **Complete Prime Removal Above `√(R n)` (Single Window):**
If `0 < α ≤ β ≤ R`, `1 ≤ n`, and `R ≤ α ^ 2 * n`, then every prime in `primeWindowSet α β n`
satisfies `R * n < p ^ 2`, and `primeWindowProd α β n` is coprime to
`lcmUpto (R * n) / primeWindowProd α β n`. -/
theorem coprime_primeWindowProd_lcmUpto_div (R : ℕ) (α β : ℝ)
    (hα : 0 < α) (hαβ : α ≤ β) (hβR : β ≤ (R : ℝ)) (n : ℕ)
    (hn : 1 ≤ n) (hsqrt : (R : ℝ) ≤ α ^ 2 * (n : ℝ)) :
    Nat.Coprime (primeWindowProd α β n) (lcmUpto (R * n) / primeWindowProd α β n) := by
  have hDM := primeWindowProd_dvd_lcmUpto R α β hα.le hαβ hβR n
  unfold primeWindowProd
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hp_mem := hp
  rw [primeWindowSet, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
  have hp_prime : Nat.Prime p := hp_mem.2
  have hαn_lt_p : α * (n : ℝ) < (p : ℝ) := by
    have h1 : α * (n : ℝ) < (⌊α * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊α * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_mem.1.1
    linarith
  have hsq : R * n < p ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hR : ((R * n : ℕ) : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
      push_cast
      have h1 : (R : ℝ) * (n : ℝ) ≤ (α * (n : ℝ)) ^ 2 := by nlinarith
      have h2 : (α * (n : ℝ)) ^ 2 < (p : ℝ) ^ 2 := by nlinarith [mul_pos hα hn_pos]
      linarith
    exact_mod_cast hR
  have hp_le : p ≤ R * n := by
    have h1 : ⌊β * (n : ℝ)⌋₊ ≤ ⌊((R * n : ℕ) : ℝ)⌋₊ := by
      refine Nat.floor_mono ?_; push_cast
      exact mul_le_mul_of_nonneg_right hβR (Nat.cast_nonneg n)
    rw [Nat.floor_natCast] at h1
    exact le_trans hp_mem.1.2 h1
  have hnotdvd := not_dvd_lcmUpto_div_of_sq_gt hp_prime hp_le hsq
    (Finset.dvd_prod_of_mem _ hp) hDM
  exact hp_prime.coprime_iff_not_dvd.mpr hnotdvd

/-- **Complete Prime Removal Above `√(R n)` (Multi-Window Disjoint Family):**
For any finite collection of pairwise disjoint windows `(α_i, β_i] ⊆ (0, R]` with `0 < α_i`,
once `n ≥ 1` and `R ≤ (α_i)^2 * n` for all `i ∈ s`, dividing `lcmUpto (R * n)` by
`∏ i ∈ s, primeWindowProd (α i) (β i) n` removes EVERY prime in those windows completely. -/
theorem coprime_prod_primeWindowProd_lcmUpto_div {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α β : ι → ℝ) (R : ℕ)
    (hwin : ∀ i ∈ s, 0 < α i ∧ α i ≤ β i ∧ β i ≤ (R : ℝ))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → β i ≤ α j ∨ β j ≤ α i) (n : ℕ)
    (hn : 1 ≤ n) (hsqrt : ∀ i ∈ s, (R : ℝ) ≤ (α i) ^ 2 * (n : ℝ)) :
    Nat.Coprime (∏ i ∈ s, primeWindowProd (α i) (β i) n)
      (lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n) := by
  have hDM := prod_primeWindowProd_dvd_lcmUpto s α β R
    (fun i hi => ⟨(hwin i hi).1.le, (hwin i hi).2.1, (hwin i hi).2.2⟩) hdisj n
  refine Nat.Coprime.prod_left fun i hi => ?_
  unfold primeWindowProd
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hp_mem := hp
  rw [primeWindowSet, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
  have hp_prime : Nat.Prime p := hp_mem.2
  have hαn_lt_p : α i * (n : ℝ) < (p : ℝ) := by
    have h1 : α i * (n : ℝ) < (⌊α i * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊α i * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_mem.1.1
    linarith
  have hsq : R * n < p ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hαi := (hwin i hi).1
    have hR : ((R * n : ℕ) : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
      push_cast
      have h1 : (R : ℝ) * (n : ℝ) ≤ (α i * (n : ℝ)) ^ 2 := by nlinarith [hsqrt i hi]
      have h2 : (α i * (n : ℝ)) ^ 2 < (p : ℝ) ^ 2 := by nlinarith [mul_pos hαi hn_pos]
      linarith
    exact_mod_cast hR
  have hp_le : p ≤ R * n := by
    have h1 : ⌊β i * (n : ℝ)⌋₊ ≤ ⌊((R * n : ℕ) : ℝ)⌋₊ := by
      refine Nat.floor_mono ?_; push_cast
      exact mul_le_mul_of_nonneg_right (hwin i hi).2.2 (Nat.cast_nonneg n)
    rw [Nat.floor_natCast] at h1
    exact le_trans hp_mem.1.2 h1
  have hpD : p ∣ ∏ j ∈ s, primeWindowProd (α j) (β j) n :=
    dvd_trans (Finset.dvd_prod_of_mem _ hp) (Finset.dvd_prod_of_mem _ hi)
  have hnotdvd := not_dvd_lcmUpto_div_of_sq_gt hp_prime hp_le hsq hpD hDM
  exact hp_prime.coprime_iff_not_dvd.mpr hnotdvd

/-- Asymptotic complete prime removal for any finite disjoint collection of positive windows
`(α_i, β_i] ⊆ (0, R]`. -/
theorem eventually_coprime_prod_primeWindowProd_lcmUpto_div {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α β : ι → ℝ) (R : ℕ)
    (hwin : ∀ i ∈ s, 0 < α i ∧ α i ≤ β i ∧ β i ≤ (R : ℝ))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → β i ≤ α j ∨ β j ≤ α i) :
    ∀ᶠ n : ℕ in atTop,
      Nat.Coprime (∏ i ∈ s, primeWindowProd (α i) (β i) n)
        (lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n) := by
  have hev_each : ∀ i ∈ s, ∀ᶠ n : ℕ in atTop, (R : ℝ) ≤ (α i) ^ 2 * (n : ℝ) := by
    intro i hi
    have hαsq : 0 < (α i) ^ 2 := sq_pos_of_pos (hwin i hi).1
    filter_upwards [eventually_ge_atTop (Nat.ceil ((R : ℝ) / (α i) ^ 2))] with n hn
    have h1 : (R : ℝ) / (α i) ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    exact (div_le_iff₀' hαsq).mp h1
  have hev_all : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, (R : ℝ) ≤ (α i) ^ 2 * (n : ℝ) :=
    (Filter.eventually_all_finset s).mpr hev_each
  filter_upwards [eventually_ge_atTop 1, hev_all] with n hn hsqrt
  exact coprime_prod_primeWindowProd_lcmUpto_div s α β R hwin hdisj n hn hsqrt

/-- Sum of lengths of pairwise disjoint subintervals `(α_i, β_i] ⊆ [0, R]` is at most `R`. -/
theorem sum_disjoint_windows_le {ι : Type*} [DecidableEq ι] :
    ∀ (k : ℕ) (s : Finset ι), s.card = k → ∀ (α β : ι → ℝ) (R : ℝ), 0 ≤ R →
      (∀ i ∈ s, 0 ≤ α i ∧ α i ≤ β i ∧ β i ≤ R) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → β i ≤ α j ∨ β j ≤ α i) →
      ∑ i ∈ s, (β i - α i) ≤ R := by
  intro k
  induction k with
  | zero =>
    intro s hs _ _ R hR _ _
    rw [Finset.card_eq_zero.mp hs, Finset.sum_empty]
    exact hR
  | succ k ih =>
    intro s hs α β R hR hwin hdisj
    by_cases hdeg : ∃ i ∈ s, α i = β i
    · obtain ⟨i, hi, hab⟩ := hdeg
      have hcard : (s.erase i).card = k := by
        have := Finset.card_erase_of_mem hi; omega
      have hsum : ∑ j ∈ s, (β j - α j) = ∑ j ∈ s.erase i, (β j - α j) := by
        rw [← Finset.add_sum_erase s (fun j => β j - α j) hi, hab, sub_self, zero_add]
      rw [hsum]
      exact ih (s.erase i) hcard α β R hR
        (fun j hj => hwin j (Finset.mem_of_mem_erase hj))
        (fun j hj l hl hjl => hdisj j (Finset.mem_of_mem_erase hj) l (Finset.mem_of_mem_erase hl) hjl)
    · push Not at hdeg
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s β hne
      have hcard : (s.erase m).card = k := by
        have := Finset.card_erase_of_mem hm; omega
      have hsub_win : ∀ j ∈ s.erase m, 0 ≤ α j ∧ α j ≤ β j ∧ β j ≤ α m := by
        intro j hj
        have hjm : j ≠ m := Finset.ne_of_mem_erase hj
        have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
        have hlt : α j < β j := lt_of_le_of_ne (hwin j hj_s).2.1 (hdeg j hj_s)
        have hle_m : β j ≤ β m := hmax j hj_s
        refine ⟨(hwin j hj_s).1, (hwin j hj_s).2.1, ?_⟩
        rcases hdisj j hj_s m hm hjm with h | h
        · exact h
        · exfalso; linarith
      have hih := ih (s.erase m) hcard α β (α m) (hwin m hm).1 hsub_win
        (fun j hj l hl hjl => hdisj j (Finset.mem_of_mem_erase hj) l (Finset.mem_of_mem_erase hl) hjl)
      rw [← Finset.add_sum_erase s (fun j => β j - α j) hm]
      linarith [(hwin m hm).2.2]

/-- Scaled `lcmUpto (R * n)` asymptotic from `WeakPNT`: `log (lcmUpto (R * n)) / n → R`. -/
theorem tendsto_log_lcmUpto_mul_div (R : ℕ) :
    Tendsto (fun n : ℕ => Real.log (lcmUpto (R * n) : ℝ) / (n : ℝ)) atTop (𝓝 (R : ℝ)) := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp [lcmUpto]
  · have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR
    have hmul_tend : Tendsto (fun n : ℕ => R * n) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by
        have h1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr hR
        nlinarith⟩
    have hcomp := (Nat.tendsto_log_lcmUpto_div_atTop.comp hmul_tend).mul_const (R : ℝ)
    rw [one_mul] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Function.comp_apply, lcmUpto_eq_nat_lcmUpto]
    push_cast
    field_simp [hRpos.ne', hn_ne]

/-- **General Window-Reduced `lcm` Asymptotic (`WeakPNT` Prime-Sieve Exponent Law):**
Dividing `lcmUpto (R * n)` by any finite collection of pairwise disjoint prime windows
`⋃_{i ∈ s} (⌊α_i n⌋₊, ⌊β_i n⌋₊]` inside `[0, R n]` reduces `log (lcmUpto (R * n) / D_n) / n`
to the exact limit `R - ∑_{i ∈ s} (β_i - α_i)`. -/
theorem tendsto_log_lcmUpto_div_primeWindows {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α β : ι → ℝ) (R : ℕ)
    (hwin : ∀ i ∈ s, 0 ≤ α i ∧ α i ≤ β i ∧ β i ≤ (R : ℝ))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → β i ≤ α j ∨ β j ≤ α i) :
    Tendsto (fun n : ℕ =>
      Real.log (((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ)) / (n : ℝ))
      atTop (𝓝 ((R : ℝ) - ∑ i ∈ s, (β i - α i))) := by
  have hsum_lim : Tendsto (fun n : ℕ =>
      ∑ i ∈ s, Real.log (primeWindowProd (α i) (β i) n : ℝ) / (n : ℝ))
      atTop (𝓝 (∑ i ∈ s, (β i - α i))) := by
    clear hdisj
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (tendsto_log_primeWindowProd_div (α i) (β i)
        (hwin i (Finset.mem_insert_self i t)).1 (hwin i (Finset.mem_insert_self i t)).2.1).add
        (ih fun j hj => hwin j (Finset.mem_insert_of_mem hj))
  have hsub := (tendsto_log_lcmUpto_mul_div R).sub hsum_lim
  refine hsub.congr fun n => ?_
  have hdvd := prod_primeWindowProd_dvd_lcmUpto s α β R hwin hdisj n
  have hDpos : 0 < ∏ i ∈ s, primeWindowProd (α i) (β i) n :=
    Finset.prod_pos fun i _ => primeWindowProd_pos (α i) (β i) n
  have hDne : ((∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hDpos.ne'
  have hLne : (lcmUpto (R * n) : ℝ) ≠ 0 := by
    rw [lcmUpto_eq_nat_lcmUpto]; exact_mod_cast Nat.lcmUpto_ne_zero (R * n)
  rw [Nat.cast_div hdvd hDne, Real.log_div hLne hDne, Nat.cast_prod, Real.log_prod]
  · rw [sub_div, Finset.sum_div]
  · intro i _
    exact_mod_cast primeWindowProd_ne_zero (α i) (β i) n

/-- **General Multi-Window `WeakPNT` Exponential `lcm` Bound:**
For any finite collection of pairwise disjoint prime windows `⋃_{i ∈ s} (α_i n, β_i n] ⊆ (0, R n]`
and every `δ > 0`, there exists `C ≥ 1` such that for ALL `n : ℕ`,
`(lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℝ) ≤ C * exp ((R - ∑_i (β_i - α_i) + δ) * n)`. -/
theorem exists_lcmUpto_div_primeWindows_le_exp {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α β : ι → ℝ) (R : ℕ)
    (hwin : ∀ i ∈ s, 0 ≤ α i ∧ α i ≤ β i ∧ β i ≤ (R : ℝ))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → β i ≤ α j ∨ β j ≤ α i)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      (((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ)) ≤
        C * Real.exp (((R : ℝ) - ∑ i ∈ s, (β i - α i) + δ) * (n : ℝ)) := by
  set E : ℝ := (R : ℝ) - ∑ i ∈ s, (β i - α i)
  have hE_nn : 0 ≤ E := by
    have hsum_le := sum_disjoint_windows_le s.card s rfl α β (R : ℝ) (Nat.cast_nonneg R) hwin hdisj
    linarith
  have hlim := tendsto_log_lcmUpto_div_primeWindows s α β R hwin hdisj
  have hev : ∀ᶠ n : ℕ in atTop,
      Real.log (((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ)) / (n : ℝ) <
        E + δ :=
    hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  refine ⟨max 1 (lcmUpto (R * N) : ℝ), le_max_left _ _, fun n => ?_⟩
  have hexp1 : 1 ≤ Real.exp ((E + δ) * (n : ℝ)) := Real.one_le_exp (by positivity)
  have hDpos : 0 < ∏ i ∈ s, primeWindowProd (α i) (β i) n :=
    Finset.prod_pos fun i _ => primeWindowProd_pos (α i) (β i) n
  have hdvd := prod_primeWindowProd_dvd_lcmUpto s α β R hwin hdisj n
  have hLpos : 0 < lcmUpto (R * n) := by rw [lcmUpto_eq_nat_lcmUpto]; exact Nat.lcmUpto_pos (R * n)
  have hQpos : 0 < lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n :=
    Nat.div_pos (Nat.le_of_dvd hLpos hdvd) hDpos
  rcases le_or_gt N n with hn | hn
  · obtain ⟨h1, h2⟩ := hN n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h2
    have hlog : Real.log (((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ)) <
        (E + δ) * (n : ℝ) := by
      rwa [div_lt_iff₀ hnpos] at h1
    have hQposR : (0 : ℝ) < ((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ) := by
      exact_mod_cast hQpos
    have hlt : ((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ) <
        Real.exp ((E + δ) * (n : ℝ)) := by
      calc ((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ)
          = Real.exp (Real.log _) := (Real.exp_log hQposR).symm
        _ < Real.exp ((E + δ) * (n : ℝ)) := Real.exp_lt_exp.mpr hlog
    calc ((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ)
        ≤ Real.exp ((E + δ) * (n : ℝ)) := hlt.le
      _ ≤ max 1 (lcmUpto (R * N) : ℝ) * Real.exp ((E + δ) * (n : ℝ)) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
  · have hle1 : lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n ≤ lcmUpto (R * n) :=
      Nat.div_le_self _ _
    have hle2 : lcmUpto (R * n) ≤ lcmUpto (R * N) := by
      rw [lcmUpto_eq_nat_lcmUpto, lcmUpto_eq_nat_lcmUpto]
      exact Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto (Nat.mul_le_mul_left R hn.le))
    have hleR : ((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ) ≤
        (lcmUpto (R * N) : ℝ) := by
      exact_mod_cast le_trans hle1 hle2
    calc ((lcmUpto (R * n) / ∏ i ∈ s, primeWindowProd (α i) (β i) n : ℕ) : ℝ)
        ≤ (lcmUpto (R * N) : ℝ) := hleR
      _ ≤ max 1 (lcmUpto (R * N) : ℝ) := le_max_right _ _
      _ ≤ max 1 (lcmUpto (R * N) : ℝ) * Real.exp ((E + δ) * (n : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hexp1

/-- **Single-Window `WeakPNT` Exponential `lcm` Bound:**
Dividing `lcmUpto (R * n)` by `primeWindowProd α β n` (`0 ≤ α ≤ β ≤ R`) reduces the asymptotic
exponent from `R` to `R - (β - α)`. -/
theorem exists_lcmUpto_div_primeWindow_le_exp (R : ℕ) (α β : ℝ)
    (h0 : 0 ≤ α) (hαβ : α ≤ β) (hβR : β ≤ (R : ℝ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      (((lcmUpto (R * n) / primeWindowProd α β n : ℕ) : ℝ)) ≤
        C * Real.exp (((R : ℝ) - (β - α) + δ) * (n : ℝ)) := by
  have h := exists_lcmUpto_div_primeWindows_le_exp ({()} : Finset Unit)
    (fun _ => α) (fun _ => β) R
    (fun _ _ => ⟨h0, hαβ, hβR⟩)
    (fun i hi j hj hij => absurd (Subsingleton.elim i j) hij) δ hδ
  simpa using h

/-! ## Section 5: O3 Sharpness & Hypothesis-Necessity Witnesses + Master Package -/

/-- **O3 Witness 1 (Necessity of Both Sharpenings for `< 8.6` — Warmup Fails):**
Even with `WeakPNT`, the unsharpened `226^n` + `(21 / 400)^n` exponent lies strictly between
`8.6` and `8.9`, so it cannot reach `¬ LiouvilleWith (86 / 10) Real.pi`. -/
theorem o3_szzb_warmup_beats_pntFree_and_exceeds_86_div_10 :
    (86 : ℝ) / 10 < szzbWeakPntWarmupExponent ∧ szzbWeakPntWarmupExponent < (89 : ℝ) / 10 := by
  refine ⟨?_, szzbWeakPntWarmupExponent_lt_89_div_10⟩
  have hτ : 0 < -Real.log ((21 : ℝ) / 400) - 2 := by linarith [two_lt_neg_log_21_div_400]
  unfold szzbWeakPntWarmupExponent
  rw [show (86 : ℝ) / 10 = 1 + 38 / 5 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
  have hprod : (1 : ℝ) < (226 * Real.exp 2) ^ (5 : ℕ) * (((21 : ℝ) / 400) * Real.exp 2) ^ (38 : ℕ) := by
    have h2 := exp_two_gt_sq
    have h1 : (226 * ((27182 : ℝ) / 10000) ^ 2) ^ (5 : ℕ) ≤ (226 * Real.exp 2) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    have h3 : (((21 : ℝ) / 400) * ((27182 : ℝ) / 10000) ^ 2) ^ (38 : ℕ) ≤
        (((21 : ℝ) / 400) * Real.exp 2) ^ (38 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by linarith) 38
    have hnum : (1 : ℝ) < (226 * ((27182 : ℝ) / 10000) ^ 2) ^ (5 : ℕ) *
        (((21 : ℝ) / 400) * ((27182 : ℝ) / 10000) ^ 2) ^ (38 : ℕ) := by norm_num
    exact lt_of_lt_of_le hnum (mul_le_mul h1 h3 (by positivity) (by positivity))
  have hlog := Real.log_pos hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (Real.exp_pos 2).ne',
    Real.log_mul (by positivity) (Real.exp_pos 2).ne', Real.log_exp] at hlog
  push_cast at hlog
  linarith

/-- **O3 Witness 2 (Necessity of Tightening the Parabola Bound `21/400 → 131/2500`):**
Even after tightening `|4 b_n|` from `226^n` to `(5/3) * 183^n`, keeping the old `21 / 400`
parabola bound STILL leaves the exponent strictly above `8.6` (`8.6134 > 8.6`). -/
theorem o3_szzb_183_with_21_div_400_exceeds_86_div_10 :
    (86 : ℝ) / 10 < 1 + (Real.log 183 + 2) / (-Real.log ((21 : ℝ) / 400) - 2) := by
  have hτ : 0 < -Real.log ((21 : ℝ) / 400) - 2 := by linarith [two_lt_neg_log_21_div_400]
  rw [show (86 : ℝ) / 10 = 1 + 38 / 5 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
  have hprod : (1 : ℝ) < (183 * Real.exp 2) ^ (5 : ℕ) * (((21 : ℝ) / 400) * Real.exp 2) ^ (38 : ℕ) := by
    have h2 := exp_two_gt_sq
    have h1 : (183 * ((27182 : ℝ) / 10000) ^ 2) ^ (5 : ℕ) ≤ (183 * Real.exp 2) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    have h3 : (((21 : ℝ) / 400) * ((27182 : ℝ) / 10000) ^ 2) ^ (38 : ℕ) ≤
        (((21 : ℝ) / 400) * Real.exp 2) ^ (38 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by linarith) 38
    have hnum : (1 : ℝ) < (183 * ((27182 : ℝ) / 10000) ^ 2) ^ (5 : ℕ) *
        (((21 : ℝ) / 400) * ((27182 : ℝ) / 10000) ^ 2) ^ (38 : ℕ) := by norm_num
    exact lt_of_lt_of_le hnum (mul_le_mul h1 h3 (by positivity) (by positivity))
  have hlog := Real.log_pos hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (Real.exp_pos 2).ne',
    Real.log_mul (by positivity) (Real.exp_pos 2).ne', Real.log_exp] at hlog
  push_cast at hlog
  linarith

/-- **O3 Witness 3 (Near-Sharpness of `szzbWeakPntSharpExponent`):**
`103 / 12 < szzbWeakPntSharpExponent < 86 / 10` (`8.5833 < 8.5981 < 8.6`). -/
theorem o3_szzb_sharp_exponent_enclosure :
    (103 : ℝ) / 12 < szzbWeakPntSharpExponent ∧ szzbWeakPntSharpExponent < (86 : ℝ) / 10 := by
  refine ⟨?_, szzbWeakPntSharpExponent_lt_86_div_10⟩
  have hτ : 0 < -Real.log ((131 : ℝ) / 2500) - 2 := by linarith [two_lt_neg_log_131_div_2500]
  unfold szzbWeakPntSharpExponent
  rw [show (103 : ℝ) / 12 = 1 + 91 / 12 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
  have h2 : (7388 : ℝ) / 1000 < Real.exp 2 := by linarith [exp_two_gt_sq]
  have h2pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hA : (1352 : ℝ) ≤ 183 * Real.exp 2 := by linarith
  have hB : (387 : ℝ) / 1000 ≤ ((131 : ℝ) / 2500) * Real.exp 2 := by linarith
  have h8 : (678 : ℝ) / 1000 ≤ (183 * Real.exp 2) * (((131 : ℝ) / 2500) * Real.exp 2) ^ (8 : ℕ) := by
    calc (678 : ℝ) / 1000 ≤ 1352 * ((387 : ℝ) / 1000) ^ (8 : ℕ) := by norm_num
      _ ≤ (183 * Real.exp 2) * (((131 : ℝ) / 2500) * Real.exp 2) ^ (8 : ℕ) :=
          mul_le_mul hA (pow_le_pow_left₀ (by norm_num) hB 8) (by positivity) (by positivity)
  have h7 : (175 : ℝ) / 100 ≤ (183 * Real.exp 2) * (((131 : ℝ) / 2500) * Real.exp 2) ^ (7 : ℕ) := by
    calc (175 : ℝ) / 100 ≤ 1352 * ((387 : ℝ) / 1000) ^ (7 : ℕ) := by norm_num
      _ ≤ (183 * Real.exp 2) * (((131 : ℝ) / 2500) * Real.exp 2) ^ (7 : ℕ) :=
          mul_le_mul hA (pow_le_pow_left₀ (by norm_num) hB 7) (by positivity) (by positivity)
  have hprod :
      (1 : ℝ) < ((183 * Real.exp 2) * (((131 : ℝ) / 2500) * Real.exp 2) ^ (8 : ℕ)) ^ (7 : ℕ) *
        ((183 * Real.exp 2) * (((131 : ℝ) / 2500) * Real.exp 2) ^ (7 : ℕ)) ^ (5 : ℕ) := by
    calc (1 : ℝ) < ((678 : ℝ) / 1000) ^ (7 : ℕ) * ((175 : ℝ) / 100) ^ (5 : ℕ) := by norm_num
      _ ≤ ((183 * Real.exp 2) * (((131 : ℝ) / 2500) * Real.exp 2) ^ (8 : ℕ)) ^ (7 : ℕ) *
            ((183 * Real.exp 2) * (((131 : ℝ) / 2500) * Real.exp 2) ^ (7 : ℕ)) ^ (5 : ℕ) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) h8 7) (pow_le_pow_left₀ (by norm_num) h7 5)
            (by positivity) (by positivity)
  have hlog := Real.log_pos hprod
  set a : ℝ := 183 * Real.exp 2
  set b : ℝ := ((131 : ℝ) / 2500) * Real.exp 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hlogA : Real.log a = Real.log 183 + 2 := by
    simp only [a]; rw [Real.log_mul (by norm_num) h2pos.ne', Real.log_exp]
  have hlogB : Real.log b = Real.log ((131 : ℝ) / 2500) + 2 := by
    simp only [b]; rw [Real.log_mul (by norm_num) h2pos.ne', Real.log_exp]
  have hlog_expand :
      Real.log ((a * b ^ (8 : ℕ)) ^ (7 : ℕ) * (a * b ^ (7 : ℕ)) ^ (5 : ℕ)) =
      12 * Real.log a + 91 * Real.log b := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul ha_pos.ne' (by positivity), Real.log_pow,
      Real.log_mul ha_pos.ne' (by positivity), Real.log_pow]
    push_cast; ring
  change 0 < Real.log ((a * b ^ (8 : ℕ)) ^ (7 : ℕ) * (a * b ^ (7 : ℕ)) ^ (5 : ℕ)) at hlog
  rw [hlog_expand, hlogA, hlogB] at hlog
  linarith

/-- **O3 Witness 4 (Concrete Prime-Window Sieve at `(1/2, 2/3]` Inside `R = 4`):**
Dividing `lcmUpto (4 * n)` by the prime window `(n / 2, 2n / 3]` drops the asymptotic `lcm`
exponent strictly from `4` to `4 - (2 / 3 - 1 / 2) = 23 / 6 < 4`; at `n = 12` (`4 * 12 = 48 < 7^2`),
`primeWindowProd (1 / 2) (2 / 3) 12 = 7` divides `lcmUpto 48` and is completely removed
(`Nat.Coprime 7 (lcmUpto 48 / 7)`). -/
theorem o3_primeWindow_half_twoThirds_witness :
    ((4 : ℝ) - ((2 : ℝ) / 3 - 1 / 2) = 23 / 6) ∧
    Tendsto (fun n : ℕ =>
      Real.log (((lcmUpto (4 * n) / primeWindowProd (1 / 2) (2 / 3) n : ℕ) : ℝ)) / (n : ℝ))
      atTop (𝓝 ((23 : ℝ) / 6)) ∧
    primeWindowProd (1 / 2) (2 / 3) 12 = 7 ∧
    Nat.Coprime 7 (lcmUpto 48 / 7) ∧
    ¬ (7 ∣ lcmUpto 48 / 7) := by
  have hlim_raw := tendsto_log_lcmUpto_div_primeWindows ({()} : Finset Unit)
    (fun _ => (1 : ℝ) / 2) (fun _ => (2 : ℝ) / 3) 4
    (fun _ _ => by norm_num) (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij)
  have hlim : Tendsto (fun n : ℕ =>
      Real.log (((lcmUpto (4 * n) / primeWindowProd (1 / 2) (2 / 3) n : ℕ) : ℝ)) / (n : ℝ))
      atTop (𝓝 ((23 : ℝ) / 6)) := by
    have h23 : ((4 : ℕ) : ℝ) - ∑ _i ∈ ({()} : Finset Unit), ((2 : ℝ) / 3 - 1 / 2) = 23 / 6 := by
      simp; norm_num
    simpa only [Finset.prod_singleton, h23] using hlim_raw
  have hfl6 : ⌊((1 : ℝ) / 2) * (12 : ℕ)⌋₊ = 6 := by
    rw [show ((1 : ℝ) / 2) * (12 : ℕ) = ((6 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hfl8 : ⌊((2 : ℝ) / 3) * (12 : ℕ)⌋₊ = 8 := by
    rw [show ((2 : ℝ) / 3) * (12 : ℕ) = ((8 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hprod12 : primeWindowProd (1 / 2) (2 / 3) 12 = 7 := by
    unfold primeWindowProd primeWindowSet
    rw [hfl6, hfl8]
    decide
  have h7p : Nat.Prime 7 := by decide
  have h7dvd : 7 ∣ lcmUpto 48 := by
    have h := primeWindowProd_dvd_lcmUpto 4 (1 / 2) (2 / 3)
      (by norm_num) (by norm_num) (by norm_num) 12
    rw [hprod12] at h
    exact h
  have hnotdvd : ¬ (7 ∣ lcmUpto 48 / 7) :=
    not_dvd_lcmUpto_div_of_sq_gt h7p (by norm_num) (by norm_num) dvd_rfl h7dvd
  have hcop : Nat.Coprime 7 (lcmUpto 48 / 7) :=
    h7p.coprime_iff_not_dvd.mpr hnotdvd
  exact ⟨by norm_num, hlim, hprod12, hcop, hnotdvd⟩

/-- **O3 Witness 5 (Necessity of `p > √(R n)` for Complete Prime Removal):**
At `R = 4`, `(α, β) = (1/6, 1/3]`, `n = 6`, we have `primeWindowProd (1/6) (1/3) 6 = 2` with
`2^2 ≤ 4 * 6 = 24`, so single-power division leaves a surviving factor of `2` (`2 ∣ lcmUpto 24 / 2`). -/
theorem o3_primeWindow_below_sqrt_not_coprime :
    primeWindowProd (1 / 6) (1 / 3) 6 = 2 ∧
    2 ^ 2 ≤ 4 * 6 ∧
    2 ∣ lcmUpto 24 / 2 := by
  have hfl1 : ⌊((1 : ℝ) / 6) * (6 : ℕ)⌋₊ = 1 := by
    rw [show ((1 : ℝ) / 6) * (6 : ℕ) = ((1 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hfl2 : ⌊((1 : ℝ) / 3) * (6 : ℕ)⌋₊ = 2 := by
    rw [show ((1 : ℝ) / 3) * (6 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hprod6 : primeWindowProd (1 / 6) (1 / 3) 6 = 2 := by
    unfold primeWindowProd primeWindowSet
    rw [hfl1, hfl2]
    decide
  refine ⟨hprod6, by norm_num, ?_⟩
  have h4dvd : 4 ∣ lcmUpto 24 := by
    unfold lcmUpto
    exact Finset.dvd_lcm (by decide : 4 ∈ Finset.Icc 1 24)
  rcases h4dvd with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega

/-- **Master `WeakPNT` `SZZB(2,1,2)` & Prime-Window Sieve Package:**
Bundles `¬ LiouvilleWith (86 / 10) Real.pi`, `¬ LiouvilleWith (89 / 10) Real.pi`,
`¬ LiouvilleWith 9 Real.pi`, the sharpened `|4 b_n| ≤ (5/3) * 183^n` and `|I_n| ≤ 2 * (131/2500)^n`
bounds, the `(1/2, 2/3]` prime-window witness, and the O3 necessity witnesses. -/
theorem weakPnt_szzb_primeWindow_master_package :
    ¬ LiouvilleWith ((86 : ℝ) / 10) Real.pi ∧
    ¬ LiouvilleWith ((89 : ℝ) / 10) Real.pi ∧
    ¬ LiouvilleWith (9 : ℝ) Real.pi ∧
    (∀ n : ℕ, |(szzbFourB n : ℝ)| ≤ ((5 : ℝ) / 3) * (183 : ℝ) ^ n) ∧
    (∀ n : ℕ, |szzbI n| ≤ 2 * ((131 : ℝ) / 2500) ^ n) ∧
    ((86 : ℝ) / 10 < 1 + (Real.log 183 + 2) / (-Real.log ((21 : ℝ) / 400) - 2)) ∧
    ((103 : ℝ) / 12 < szzbWeakPntSharpExponent ∧ szzbWeakPntSharpExponent < (86 : ℝ) / 10) :=
  ⟨szzb_weakPnt_not_liouvilleWith_86_div_10_pi,
    szzb_weakPnt_not_liouvilleWith_89_div_10_pi,
    szzb_weakPnt_not_liouvilleWith_9_pi,
    abs_szzbFourB_le_183_pow,
    abs_szzbI_le_parabola_tight,
    o3_szzb_183_with_21_div_400_exceeds_86_div_10,
    o3_szzb_sharp_exponent_enclosure⟩

end PiTower.WeakPntSzzbAndPrimeWindow
