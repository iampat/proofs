import PiTower.Verified.RiemannZetaThreeAndDstepMeasure
import PiTower.Verified.WeakPntSzzbAndPrimeWindow
import PiTower.Verified.ZudilinZzTwoTwoThreeIntegrality

/-!
# Zeilberger–Zudilin `ZZ(2, 2, 3)` Stage 2: Discharging `¬ LiouvilleWith 8 Real.pi`,
# `¬ LiouvilleWith (15 / 2) Real.pi`, `¬ LiouvilleWith (711 / 100) Real.pi`, and
# `¬ LiouvilleWith (1421 / 200) Real.pi` (`μ(π) < 7.105`)
(`PiTower.Verified.ZudilinZzTwoTwoThreeMeasure`)

Wave-12 Lean 4 formalization (`R5.15a`, Stage 2 consuming Stage 1
`PiTower.Verified.ZudilinZzTwoTwoThreeIntegrality` and the `WeakPNT` multi-window prime-sieve
engine `PiTower.Verified.WeakPntSzzbAndPrimeWindow`). This module proves — strictly `C1`-clean
(`0` `Real.irrational_pi` / `Lindemann` / `PiTranscendental` / `HermiteLindemann`), strictly
`C2`-clean (`0` `hasSum_zeta_two` / `zetaTwo_eq_pi_sq_div_six`), and strictly `C4`-clean (`0`
`Schanuel*` / `FiveExponentialsStatement`) — the pre-registered Round 5 irrationality measures for
`π`, slashing Lean's clean-room upper bound from `8.6` to **`7.105`** (within `0.0018` of
Zeilberger–Zudilin's `2020` `ZZ(2, 2, 3)` record `7.103205...`):

1. **Discrete Root-of-Unity DFT Circle Bound (`|(zzFourB n : ℝ)| ≤ (35 / 24) * 21852 ^ n`):**
   - Extracts `(zzFourB n : ℂ) = [X^{3n}] ((4 P_u(X))^n * (1 - X)^{-(3n+1)})` via finite discrete
     Fourier averaging over `(10n + N)`-th roots of unity on the circle `‖u‖ = 11 / 35`
     (`0` 2D Cauchy theorem, `0` branch cuts!) and takes `N → ∞` via negative-binomial tail decay.
   - A single-interval degree-10 exact nonnegative Bernstein polynomial certificate in
     `x = u.re ∈ [-11/35, 11/35]` certifies `‖4 P_u(u) / (u^3 (1 - u)^3)‖ ≤ 21852`
     (exact circle maximum `21851.700 < 21852`), giving `|(zzB n : ℝ)| ≤ (35 / 96) * 21852 ^ n`.
2. **Calibrated Parabola Contour Bound (`|zzI n| ≤ (5 / 3) * (2947 / 100000) ^ n`):**
   - Evaluates `zzI n` along the calibrated parabola `γ_ZZ(y) = (1 - y²)/3 + i y` on `y ∈ [-2, 2]`
     (`-1 ≤ Re(γ_ZZ(y)) ≤ 1/3`, staying strictly inside `-5 < Re(t) < 5`, `‖γ_ZZ'(y)‖ ≤ 5 / 3`,
     `20 ≤ ‖25 - t²‖`) via Stage 1's 1D-FTC contour theorem `zz_contour_integral_eq`.
   - A 4-interval (`[0, 3/2]`, `[3/2, 2]`, `[2, 5/2]`, `[5/2, 4]`) degree-20 exact nonnegative
     Bernstein polynomial certificate in `s = y² ∈ [0, 4]` certifies
     `‖t² (t⁴ + 6 t² + 25)² / (25 - t²)³‖ ≤ 2947 / 100000` (exact maximum `0.0294591 < 0.02947`).
3. **General Multi-Window Stage-2 `WeakPNT` Bridge (`zz_weakPnt_not_liouvilleWith_of_K`):**
   - Connects Stage 1's `exists_zz_cleared_form_multiWindow K` (for `n ≥ 4 (3K + 2)² + 1`),
     `zzWindowSet_floor_eq_real`, `zzA_recurrence`, `zzB_recurrence`, `zzRecC_last_ne_zero`, and
     `zzI_ne_zero_frequently` with `WeakPntSzzbAndPrimeWindow.exists_lcmUpto_div_primeWindows_le_exp`
     and `RiemannZetaThreeAndDstepMeasure.dstep_not_liouvilleWith_from` (`d = 3`, `n₀ = 4(3K+2)²+1`).
   - Uses the exact `2^{⌊5n/2⌋ - 2}` cancellation bound
     `1 / 2^(5n/2 - 2) ≤ 8 * exp (-(5/2 * log 2) * n)` for all `n ≥ 1`.
4. **Certified Rational Log & Telescoping Window-Sum Bounds (`M = 15`, `K = 10000`):**
   - Derives 5-digit certified rational enclosures for `Real.log 21852` (via `e^{10}`) and
     `-Real.log (2947 / 100000)` (via `e^7 / 32`) from `Real.exp_one_{gt,lt}_d9`,
     `Real.log_two_{gt,lt}_d9`, and `Real.log_le_sub_one_of_pos`.
   - Rewrites `2/(2k+1) - 3/(3k+2) = 1/((2k+1)(3k+2))` and proves exact telescoping lower and upper
     bounds via `(1/6)(1/(k + 1/6) - 1/(k + 7/6)) ≤ 1/((2k+1)(3k+2)) ≤ (1/6)(1/(k + 1/12) - 1/(k + 13/12))`,
     evaluating `K = 10000` symbolically from a 15-term prefix (`zzWindowSum 10000 > 6452 / 10000`).
5. **Headline Discharged Pre-Registered Targets & Bonus Record Tightening:**
   - `K = 1`: **`zz_not_liouvilleWith_8_pi : ¬ LiouvilleWith (8 : ℝ) Real.pi`**
     (`7.6915 < zzExponent 1 < 8`, exact match to `PiTower.FrozenRound5.T_R5_pi_mu_lt_8`!).
   - `K = 3`: **`zz_not_liouvilleWith_15_div_2_pi : ¬ LiouvilleWith ((15 : ℝ) / 2) Real.pi`**
     (`7.3102 < zzExponent 3 < 7.5`).
   - `K = 10000`: **`zz_not_liouvilleWith_1421_div_200_pi : ¬ LiouvilleWith ((1421 : ℝ) / 200) Real.pi`**
     (`zzExponent 10000 < 7.105`) and
     **`zz_not_liouvilleWith_711_div_100_pi : ¬ LiouvilleWith ((711 : ℝ) / 100) Real.pi`**
     (exact match to `PiTower.FrozenRound5.T_R5_pi_mu_lt_711_div_100`!).
6. **Four O3 Hypothesis-Necessity & Sharpness Witnesses:**
   - `o3_zz_window_free_exceeds_107_div_10_and_8` (`K = 0 ⇒ 10.75 < zzExponent 0`, proving prime
     windows are strictly necessary to beat `8`).
   - `o3_zz_k1_beats_8_exceeds_15_div_2` (`K = 1 ⇒ 7.5 < zzExponent 1 < 8`).
   - `o3_zz_k3_beats_15_div_2_exceeds_711_div_100` (`K = 3 ⇒ 7.3 < zzExponent 3 < 7.5`, proving
     deep multi-window sieving `k ≥ 3` is strictly necessary to reach `< 7.11`).
   - `o3_zz_two_adic_removal_necessary` (for EVERY `K : ℕ`, `zzWindowSum K < 17 / 26`, and dropping
     the `2^{⌊5n/2⌋ - 2}` cancellation pushes the exponent strictly above `70 > 8`).

## O5 Novelty, Effectivity & Literature Check (`2026-11-29`)
- **Effectivity:** The `¬ LiouvilleWith` results in this module are **ineffective** because they
  invoke Mathlib's `WeakPNT` (`Tendsto`) through `WeakPntSzzbAndPrimeWindow`. Our two new analytic
  bounds (`abs_zzFourB_le_21852_pow` and `abs_zzI_le_parabola`) are themselves 100% explicit and
  PNT-free.
- **Novelty tag:** `re-formalization` of Zeilberger–Zudilin's (`2020`, `arXiv:1912.06345`)
  `ZZ(2, 2, 3)` irrationality measure for `π` (`μ(π) ≤ 7.103205...`; prior records: Hata `1993`
  `≤ 8.0161`, Salikhov `2008` `≤ 7.6063`), and **`first formalization`** in Lean 4 of
  `¬ LiouvilleWith 8 Real.pi`, `¬ LiouvilleWith (15 / 2) Real.pi`,
  `¬ LiouvilleWith (711 / 100) Real.pi`, and `¬ LiouvilleWith (1421 / 200) Real.pi` (`C1`+`C2`+`C4`-clean).
- **Evidence class:** `Lean kernel`
- **External / Human Gate:** `no`
-/

namespace PiTower.ZudilinZzTwoTwoThreeMeasure

open Finset Filter Topology Complex
open scoped Polynomial PowerSeries
open PiTower.ArcsinDenominatorAndS6
open PiTower.ChebyshevLcmBound
open PiTower.RiemannZetaThreeAndDstepMeasure
open PiTower.SzzbPiMeasurePntFree
open PiTower.WeakPntClassicalMeasures
open PiTower.WeakPntSzzbAndPrimeWindow
open PiTower.ZudilinZzTwoTwoThreeIntegrality

/-! ## Section 1: Discrete Root-of-Unity DFT Circle Bound (`|(zzFourB n : ℝ)| ≤ (35 / 24) * 21852 ^ n`) -/

/-- The truncated negative-binomial polynomial `∑_{k < N} C(3n + k, k) X^k ∈ ℂ[X]`. -/
noncomputable def zzBinomTruncPoly (n N : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range N, Polynomial.C (Nat.choose (3 * n + k) k : ℂ) * Polynomial.X ^ k

theorem zzBinomTruncPoly_coeff (n N k : ℕ) :
    (zzBinomTruncPoly n N).coeff k = if k < N then (Nat.choose (3 * n + k) k : ℂ) else 0 := by
  unfold zzBinomTruncPoly
  change (Polynomial.lcoeff ℂ k)
    (∑ j ∈ Finset.range N, Polynomial.C (Nat.choose (3 * n + j) j : ℂ) * Polynomial.X ^ j) = _
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range N,
      (Polynomial.lcoeff ℂ k) (Polynomial.C (Nat.choose (3 * n + j) j : ℂ) * Polynomial.X ^ j) =
      if j = k then (Nat.choose (3 * n + j) j : ℂ) else 0 := by
    intro j _
    change (Polynomial.C (Nat.choose (3 * n + j) j : ℂ) * Polynomial.X ^ j).coeff k = _
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = j
    · subst h; simp
    · have h' : j ≠ k := fun heq => h heq.symm
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k < N
  · simp [Finset.mem_range.mpr hk, hk]
  · simp [hk]

theorem zzBinomTruncPoly_natDegree_lt (n N : ℕ) (hN : 0 < N) :
    (zzBinomTruncPoly n N).natDegree < N := by
  unfold zzBinomTruncPoly
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨hN, fun k hk => ?_⟩
  rw [Finset.mem_range] at hk
  refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
  exact lt_of_le_of_lt (Polynomial.natDegree_X_pow_le k) hk

theorem zzPuPoly_natDegree_le : zzPuPoly.natDegree ≤ 10 := by
  unfold zzPuPoly
  compute_degree!

/-- Identification of `(zzFourB n : ℂ)` as the `X^{3n}`-coefficient of the finite polynomial
product `(4 * P_u(X))^n * zzBinomTruncPoly n N` for any `N > 3n`. -/
theorem zzFourB_eq_trunc_poly_coeff (n N : ℕ) (hN : 3 * n < N) :
    (zzFourB n : ℂ) =
      (((Polynomial.C (4 : ℤ) * zzPuPoly).map (Int.castRingHom ℂ)) ^ n *
        zzBinomTruncPoly n N).coeff (3 * n) := by
  have hps := zzPoleCoeff_eq_powerSeries_coeff n 1 le_rfl (by omega)
  change zzFourB n = _ at hps
  have hsub : 3 * n + 1 - 1 = 3 * n := by omega
  have hpow4 : Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n = (Polynomial.C (4 : ℤ) * zzPuPoly) ^ n := by
    rw [mul_pow, map_pow]
  rw [hsub, hpow4, PowerSeries.coeff_mul] at hps
  have hcast : (zzFourB n : ℂ) =
      ∑ p ∈ Finset.antidiagonal (3 * n),
        (((Polynomial.C (4 : ℤ) * zzPuPoly) ^ n).coeff p.1 : ℂ) *
          (Nat.choose (3 * n + p.2) p.2 : ℂ) := by
    rw [hps, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Int.cast_mul, Polynomial.coeff_coe, coeff_invOneSub_pow_succ]
    push_cast
    rfl
  rw [hcast, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hp2 : p.2 < N := by omega
  rw [← Polynomial.map_pow, Polynomial.coeff_map, zzBinomTruncPoly_coeff]
  simp [hp2]

/-- Exact `x = u.re` identity for `Complex.normSq (1 - u)` on `‖u‖ = 11 / 35`. -/
theorem circle_zz_normSq_one_sub {u : ℂ} (hu : Complex.normSq u = 121 / 1225) :
    Complex.normSq (1 - u) = 1346 / 1225 - 2 * u.re := by
  rw [Complex.normSq_apply] at hu ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  linarith

/-- Exact `x = u.re` identity for `Complex.normSq (4 * Polynomial.aeval u zzPuPoly)` on `‖u‖ = 11 / 35`. -/
theorem circle_zz_normSq_four_Pu {u : ℂ} (hu : Complex.normSq u = 121 / 1225) :
    let x : ℝ := u.re
    Complex.normSq ((4 : ℂ) * Polynomial.aeval u zzPuPoly) =
      16 * ((1709 / 1225 - 4 * x) *
        (20 * x ^ 2 - 2928 / 245 * x + 22048 / 12005) *
        (40 * x ^ 2 - 7332 / 245 * x + 69921 / 12005)) ^ 2 := by
  intro x
  have hPu : Polynomial.aeval u zzPuPoly =
      ((2 * u - 1) * (5 * u ^ 2 - 4 * u + 1) * (5 * u ^ 2 - 6 * u + 2)) ^ 2 := by
    unfold zzPuPoly
    simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_one, Polynomial.aeval_X]
    ring
  rw [hPu, map_mul, map_pow, map_mul, map_mul]
  have h4 : Complex.normSq (4 : ℂ) = 16 := by norm_num [Complex.normSq_apply]
  have him2 : u.im ^ 2 = 121 / 1225 - x ^ 2 := by
    rw [Complex.normSq_apply] at hu
    simp only [x]
    nlinarith
  have him4 : u.im ^ 4 = (121 / 1225 - x ^ 2) ^ 2 := by
    rw [show u.im ^ 4 = (u.im ^ 2) ^ 2 by ring, him2]
  have h1 : Complex.normSq (2 * u - 1) = 1709 / 1225 - 4 * x := by
    rw [Complex.normSq_apply] at hu ⊢
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.one_re, Complex.sub_im, Complex.mul_im, add_zero, Complex.one_im, x]
    nlinarith
  have h2 : Complex.normSq (5 * u ^ 2 - 4 * u + 1) =
      20 * x ^ 2 - 2928 / 245 * x + 22048 / 12005 := by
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
      40 * x ^ 2 - 7332 / 245 * x + 69921 / 12005 := by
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
  rw [h4, h1, h2, h3]

/-- Integer-cleared degree-10 circle gap polynomial on `‖u‖ = 11 / 35` (`B = 21852`). -/
def zzCircleGapInt (x : ℝ) : ℝ :=
  (21852 : ℝ) ^ 2 * (11 : ℝ) ^ 6 * (7 : ℝ) ^ 8 * (1346 - 2450 * x) ^ 3 -
    (10000 : ℝ) *
      ((1709 - 4900 * x) * (240100 * x ^ 2 - 143472 * x + 22048) *
        (480200 * x ^ 2 - 359268 * x + 69921)) ^ 2

theorem zzCircleGapInt_expanded (x : ℝ) :
    zzCircleGapInt x =
      (11822672201794100989258905005184 : ℝ) -
        (62923487808776697931578444374400 : ℝ) * x +
        (91839421428065645193765102960000 : ℝ) * x ^ 2 +
        (133042118634694271260261817520000 : ℝ) * x ^ 3 -
        (1045526574080800294246989100960000 : ℝ) * x ^ 4 +
        (3667132252586031266607430336000000 : ℝ) * x ^ 5 -
        (8947956121461381896795851200000000 : ℝ) * x ^ 6 +
        (14998667191779616727254880000000000 : ℝ) * x ^ 7 -
        (16529780109907585916388000000000000 : ℝ) * x ^ 8 +
        (10816574482760366437600000000000000 : ℝ) * x ^ 9 -
        (3191690651904480040000000000000000 : ℝ) * x ^ 10 := by
  unfold zzCircleGapInt
  ring

/-- **Single-Interval Exact Nonnegative Degree-10 Bernstein Certificate on `‖u‖ = 11 / 35` (`B = 21852`):**
For every `x ∈ [-11/35, 11/35]`, all 11 Bernstein coefficients are strictly positive. -/
theorem zzCircleGapInt_nonneg {x : ℝ} (hx1 : -(11 : ℝ) / 35 ≤ x) (hx2 : x ≤ (11 : ℝ) / 35) :
    0 ≤ zzCircleGapInt x := by
  set s : ℝ := 35 * x + 11
  set t : ℝ := 11 - 35 * x
  have hs : 0 ≤ s := by linarith
  have ht : 0 ≤ t := by linarith
  have hid : (103749698404 : ℝ) * zzCircleGapInt x =
      (4955821866066825259828803 : ℝ) * t ^ 10 +
        (1334722075458091539544315831338 : ℝ) * s * t ^ 9 +
        (4843883928786417751557477180263 : ℝ) * s ^ 2 * t ^ 8 +
        (9693667927991054308013388379828 : ℝ) * s ^ 3 * t ^ 7 +
        (12343013385829466732495824993258 : ℝ) * s ^ 4 * t ^ 6 +
        (10429243482366026682175611299976 : ℝ) * s ^ 5 * t ^ 5 +
        (5890103922599524980272695603738 : ℝ) * s ^ 6 * t ^ 4 +
        (2182127862660132643263484729068 : ℝ) * s ^ 7 * t ^ 3 +
        (504677634120848587175285146723 : ℝ) * s ^ 8 * t ^ 2 +
        (65603221544322961237617770158 : ℝ) * s ^ 9 * t +
        (3640409998651704474659257583 : ℝ) * s ^ 10 := by
    rw [zzCircleGapInt_expanded]
    simp only [s, t]
    ring
  have hnn : 0 ≤ (103749698404 : ℝ) * zzCircleGapInt x := by
    rw [hid]
    positivity
  linarith

/-- Pointwise kernel norm bound on the circle `‖u‖ = 11 / 35`:
`‖4 * P_u(u) / (u^3 * (1 - u)^3)‖ ≤ 21852`. -/
theorem circle_zz_kernel_norm_le {u : ℂ} (hu : ‖u‖ = (11 : ℝ) / 35) :
    ‖(4 : ℂ) * Polynomial.aeval u zzPuPoly / (u ^ 3 * (1 - u) ^ 3)‖ ≤ 21852 := by
  have hns : Complex.normSq u = 121 / 1225 := by
    rw [← Complex.sq_norm, hu]; norm_num
  have hx_abs : |u.re| ≤ (11 : ℝ) / 35 := by
    calc |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
      _ = 11 / 35 := hu
  rw [abs_le] at hx_abs
  have h1mu : (24 : ℝ) / 35 ≤ ‖1 - u‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖u‖ ≤ ‖(1 : ℂ) - u‖ := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one, hu] at htri
    linarith
  have hden_pos : 0 < Complex.normSq u ^ 3 * Complex.normSq (1 - u) ^ 3 := by
    have hns1 : 0 < Complex.normSq (1 - u) := by
      rw [← Complex.sq_norm]; positivity
    rw [hns]; positivity
  have hsq : ‖(4 : ℂ) * Polynomial.aeval u zzPuPoly / (u ^ 3 * (1 - u) ^ 3)‖ ^ 2 ≤ (21852 : ℝ) ^ 2 := by
    rw [norm_div, div_pow, Complex.sq_norm, norm_mul, mul_pow, norm_pow, norm_pow,
      ← pow_mul, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, pow_mul,
      Complex.sq_norm, Complex.sq_norm, div_le_iff₀ hden_pos,
      circle_zz_normSq_four_Pu hns, circle_zz_normSq_one_sub hns, hns]
    have hgap := zzCircleGapInt_nonneg (x := u.re) (by linarith) (by linarith)
    have hid :
        (21852 : ℝ) ^ 2 * ((121 / 1225 : ℝ) ^ 3 * (1346 / 1225 - 2 * u.re) ^ 3) -
          16 * ((1709 / 1225 - 4 * u.re) *
            (20 * u.re ^ 2 - 2928 / 245 * u.re + 22048 / 12005) *
            (40 * u.re ^ 2 - 7332 / 245 * u.re + 69921 / 12005)) ^ 2 =
        zzCircleGapInt u.re / ((5 : ℝ) ^ 12 * (7 : ℝ) ^ 20) := by
      unfold zzCircleGapInt
      ring
    have hdiff_nn : 0 ≤
        (21852 : ℝ) ^ 2 * ((121 / 1225 : ℝ) ^ 3 * (1346 / 1225 - 2 * u.re) ^ 3) -
          16 * ((1709 / 1225 - 4 * u.re) *
            (20 * u.re ^ 2 - 2928 / 245 * u.re + 22048 / 12005) *
            (40 * u.re ^ 2 - 7332 / 245 * u.re + 69921 / 12005)) ^ 2 := by
      rw [hid]
      exact div_nonneg hgap (by positivity)
    linarith
  nlinarith [norm_nonneg ((4 : ℂ) * Polynomial.aeval u zzPuPoly / (u ^ 3 * (1 - u) ^ 3))]

/-- **Discrete DFT Circle Bound for `4 * b_n` (`|(zzFourB n : ℝ)| ≤ (35 / 24) * 21852 ^ n`):**
Proved completely without 2D Cauchy integrals or branch cuts via root-of-unity averaging on
`‖u‖ = 11 / 35` and the single-interval degree-10 Bernstein certificate (`21851.700 < 21852`). -/
theorem abs_zzFourB_le_21852_pow (n : ℕ) :
    |(zzFourB n : ℝ)| ≤ ((35 : ℝ) / 24) * (21852 : ℝ) ^ n := by
  have hnorm_eq : |(zzFourB n : ℝ)| = ‖(zzFourB n : ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  set r : ℝ := 11 / 35
  have hr0 : (0 : ℝ) ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hr_pos : 0 < r := by norm_num [r]
  have hrC_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  set M_n : ℝ := (21852 * ((46 : ℝ) / 35) ^ 3) ^ n
  have hMn_nn : 0 ≤ M_n := by positivity
  have hstep : ∀ᶠ N : ℕ in atTop,
      ‖(zzFourB n : ℂ)‖ ≤
        ((35 : ℝ) / 24) * (21852 : ℝ) ^ n +
        M_n * (∑' k : ℕ, (Nat.choose (3 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)) := by
    filter_upwards [eventually_gt_atTop (3 * n)] with N hN
    set M : ℕ := 10 * n + N
    have hM_pos : 0 < M := by omega
    have hm_lt : 3 * n < M := by omega
    set Q : Polynomial ℂ :=
      ((Polynomial.C (4 : ℤ) * zzPuPoly).map (Int.castRingHom ℂ)) ^ n * zzBinomTruncPoly n N
    have hdeg_Pu :
        (((Polynomial.C (4 : ℤ) * zzPuPoly).map (Int.castRingHom ℂ)) ^ n).natDegree ≤ 10 * n := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      have hmap : ((Polynomial.C (4 : ℤ) * zzPuPoly).map (Int.castRingHom ℂ)).natDegree ≤ 10 := by
        refine le_trans Polynomial.natDegree_map_le ?_
        exact le_trans (Polynomial.natDegree_C_mul_le 4 zzPuPoly) zzPuPoly_natDegree_le
      calc n * ((Polynomial.C (4 : ℤ) * zzPuPoly).map (Int.castRingHom ℂ)).natDegree
          ≤ n * 10 := Nat.mul_le_mul_left n hmap
        _ = 10 * n := Nat.mul_comm n 10
    have hdeg_Q : Q.natDegree < M := by
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      have hdeg_B := zzBinomTruncPoly_natDegree_lt n N (by omega)
      omega
    have havg := poly_coeff_eq_rootOfUnity_avg Q M (3 * n) hdeg_Q hm_lt hrC_ne
    rw [← zzFourB_eq_trunc_poly_coeff n N hN] at havg
    rw [havg]
    set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ))
    have hterm_le : ∀ j ∈ Finset.range M,
        ‖Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (3 * n)‖ ≤
          ((35 : ℝ) / 24) * (21852 : ℝ) ^ n +
          M_n * (∑' k : ℕ, (Nat.choose (3 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)) := by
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
      have h1mu_lb : (24 : ℝ) / 35 ≤ ‖1 - u‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) u
        rw [norm_one, hu_norm] at htri
        norm_num [r] at htri
        linarith
      have h1mu_ub : ‖1 - u‖ ≤ (46 : ℝ) / 35 := by
        calc ‖1 - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le (1 : ℂ) u
          _ = 1 + r := by rw [norm_one, hu_norm]
          _ = 46 / 35 := by norm_num [r]
      have h1mu_ne : 1 - u ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1mu_lb; linarith
      have hQ_eval : Q.eval u =
          ((4 : ℂ) * Polynomial.aeval u zzPuPoly) ^ n *
            (∑ k ∈ Finset.range N, (Nat.choose (3 * n + k) k : ℂ) * u ^ k) := by
        have h1 : ((Polynomial.C (4 : ℤ) * zzPuPoly).map (Int.castRingHom ℂ)).eval u =
            (4 : ℂ) * Polynomial.aeval u zzPuPoly := by
          rw [Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
          simp [Polynomial.aeval_def]
        have h2 : (zzBinomTruncPoly n N).eval u =
            ∑ k ∈ Finset.range N, (Nat.choose (3 * n + k) k : ℂ) * u ^ k := by
          unfold zzBinomTruncPoly
          change (Polynomial.evalRingHom u)
            (∑ k ∈ Finset.range N, Polynomial.C (Nat.choose (3 * n + k) k : ℂ) * Polynomial.X ^ k) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => by simp
        simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, h1, h2]
      rw [hQ_eval]
      set S_N : ℂ := ∑ k ∈ Finset.range N, (Nat.choose (3 * n + k) k : ℂ) * u ^ k
      set full : ℂ := (1 - u)⁻¹ ^ (3 * n + 1)
      have hsplit : ((4 : ℂ) * Polynomial.aeval u zzPuPoly) ^ n * S_N / u ^ (3 * n) =
          ((4 : ℂ) * Polynomial.aeval u zzPuPoly) ^ n * full / u ^ (3 * n) -
          ((4 : ℂ) * Polynomial.aeval u zzPuPoly) ^ n / u ^ (3 * n) * (full - S_N) := by ring
      rw [hsplit]
      refine le_trans (norm_sub_le _ _) ?_
      have hker := circle_zz_kernel_norm_le (u := u) (by simpa [r] using hu_norm)
      have hmain : ‖((4 : ℂ) * Polynomial.aeval u zzPuPoly) ^ n * full / u ^ (3 * n)‖ ≤
          ((35 : ℝ) / 24) * (21852 : ℝ) ^ n := by
        have hrew : ((4 : ℂ) * Polynomial.aeval u zzPuPoly) ^ n * full / u ^ (3 * n) =
            (1 - u)⁻¹ * ((4 : ℂ) * Polynomial.aeval u zzPuPoly / (u ^ 3 * (1 - u) ^ 3)) ^ n := by
          have hfull : full = (1 - u)⁻¹ * ((1 - u) ^ (3 * n))⁻¹ := by
            simp only [full, pow_succ', inv_pow]
          rw [hfull, div_pow, mul_pow (u ^ 3), ← pow_mul, ← pow_mul]
          field_simp [pow_ne_zero _ hu_ne, pow_ne_zero _ h1mu_ne]
        rw [hrew, norm_mul, norm_inv, norm_pow]
        have hinv_le : ‖1 - u‖⁻¹ ≤ (35 : ℝ) / 24 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
        exact mul_le_mul hinv_le (pow_le_pow_left₀ (norm_nonneg _) hker n) (by positivity)
          (by positivity)
      have hpre : ‖((4 : ℂ) * Polynomial.aeval u zzPuPoly) ^ n / u ^ (3 * n)‖ ≤ M_n := by
        have hrew : ((4 : ℂ) * Polynomial.aeval u zzPuPoly) ^ n / u ^ (3 * n) =
            ((4 : ℂ) * Polynomial.aeval u zzPuPoly / (u ^ 3 * (1 - u) ^ 3) * (1 - u) ^ 3) ^ n := by
          rw [mul_pow (_ / _), div_pow, mul_pow (u ^ 3), ← pow_mul, ← pow_mul]
          field_simp [pow_ne_zero _ hu_ne, pow_ne_zero _ h1mu_ne]
        rw [hrew, norm_pow, norm_mul, norm_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ n
        exact mul_le_mul hker (pow_le_pow_left₀ (norm_nonneg _) h1mu_ub 3) (by positivity)
          (by positivity)
      have htail : ‖full - S_N‖ ≤
          ∑' k : ℕ, (Nat.choose (3 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N) :=
        norm_inv_one_sub_pow_sub_partialSum_le (3 * n) N hu_norm hr1
      rw [norm_mul]
      exact add_le_add hmain (mul_le_mul hpre htail (norm_nonneg _) hMn_nn)
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_le : ‖∑ j ∈ Finset.range M, Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (3 * n)‖ ≤
        (M : ℝ) * (((35 : ℝ) / 24) * (21852 : ℝ) ^ n +
          M_n * (∑' k : ℕ, (Nat.choose (3 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N))) := by
      calc ‖∑ j ∈ Finset.range M, Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (3 * n)‖
          ≤ ∑ j ∈ Finset.range M, ‖Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (3 * n)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range M, (((35 : ℝ) / 24) * (21852 : ℝ) ^ n +
              M_n * (∑' k : ℕ, (Nat.choose (3 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N))) :=
            Finset.sum_le_sum hterm_le
        _ = (M : ℝ) * _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hM_Rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    calc (1 / (M : ℝ)) *
          ‖∑ j ∈ Finset.range M, Q.eval ((r : ℂ) * ζ ^ j) / ((r : ℂ) * ζ ^ j) ^ (3 * n)‖
        ≤ (1 / (M : ℝ)) * ((M : ℝ) * (((35 : ℝ) / 24) * (21852 : ℝ) ^ n +
            M_n * (∑' k : ℕ, (Nat.choose (3 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((35 : ℝ) / 24) * (21852 : ℝ) ^ n +
          M_n * (∑' k : ℕ, (Nat.choose (3 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)) := by
          field_simp [hM_Rpos.ne']
  have hlim : Tendsto
      (fun N : ℕ => ((35 : ℝ) / 24) * (21852 : ℝ) ^ n +
        M_n * (∑' k : ℕ, (Nat.choose (3 * n + (k + N)) (k + N) : ℝ) * r ^ (k + N)))
      atTop (𝓝 (((35 : ℝ) / 24) * (21852 : ℝ) ^ n)) := by
    have ht := (tendsto_const_nhds (x := ((35 : ℝ) / 24) * (21852 : ℝ) ^ n)).add
      ((tendsto_binomial_tail_zero (3 * n) hr0 hr1).const_mul M_n)
    simpa only [mul_zero, add_zero] using ht
  exact ge_of_tendsto hlim hstep

/-- Immediate corollary for `zzB n = zzFourB n / 4`: `|(zzB n : ℝ)| ≤ (35 / 96) * 21852 ^ n`. -/
theorem abs_zzB_le_21852_pow (n : ℕ) :
    |(zzB n : ℝ)| ≤ ((35 : ℝ) / 96) * (21852 : ℝ) ^ n := by
  have hB : (zzB n : ℝ) = (zzFourB n : ℝ) / 4 := by
    unfold zzB
    push_cast
    rfl
  rw [hB, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h4 := abs_zzFourB_le_21852_pow n
  linarith

/-! ## Section 2: Calibrated Parabola Contour Bound (`|zzI n| ≤ (5 / 3) * (2947 / 100000) ^ n`) -/

/-- Calibrated parabola contour `γ_ZZ(y) = (1 - y²)/3 + i y` from `-1 - 2i` to `-1 + 2i`. -/
noncomputable def zzParabola (y : ℝ) : ℂ :=
  (((1 - y ^ 2) / 3 : ℝ) : ℂ) + Complex.I * (y : ℂ)

/-- Derivative `γ_ZZ'(y) = -2y/3 + i`. -/
noncomputable def zzParabolaDeriv (y : ℝ) : ℂ :=
  ((-(2 * y / 3) : ℝ) : ℂ) + Complex.I

theorem hasDerivAt_zzParabola (y : ℝ) : HasDerivAt zzParabola (zzParabolaDeriv y) y := by
  have hre_real : HasDerivAt (fun x : ℝ => (1 - x ^ 2) / 3) (-(2 * y / 3)) y := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have hsub : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2) (-(2 * y)) y := hsq.const_sub 1
    simpa [neg_div] using hsub.div_const (3 : ℝ)
  have hre : HasDerivAt (fun x : ℝ => (((1 - x ^ 2) / 3 : ℝ) : ℂ)) ((-(2 * y / 3) : ℝ) : ℂ) y :=
    hre_real.ofReal_comp
  have him : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I y := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    simpa using h1.const_mul Complex.I
  exact hre.add him

/-- Evaluation of `zzI n` along the calibrated parabola `γ_ZZ(y) = (1 - y²)/3 + i y`. -/
theorem zz_parabola_integral_eq (n : ℕ) :
    (∫ y in (-2 : ℝ)..2, zzR n (zzParabola y) * zzParabolaDeriv y) / Complex.I =
      ((zzI n : ℝ) : ℂ) := by
  have hstrip : ∀ y ∈ Set.Icc (-2 : ℝ) 2, -5 < (zzParabola y).re ∧ (zzParabola y).re < 5 := by
    intro y hy
    rw [Set.mem_Icc] at hy
    simp only [zzParabola, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    constructor <;> nlinarith
  have hcont : ContinuousOn zzParabolaDeriv (Set.Icc (-2 : ℝ) 2) := by
    unfold zzParabolaDeriv
    exact ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).div_const 3).neg).add continuous_const).continuousOn
  have hlo : zzParabola (-2) = -1 - 2 * Complex.I := by
    unfold zzParabola
    apply Complex.ext <;> simp <;> norm_num
  have hhi : zzParabola 2 = -1 + 2 * Complex.I := by
    unfold zzParabola
    apply Complex.ext <;> simp <;> norm_num
  rw [zz_contour_integral_eq n zzParabola zzParabolaDeriv hstrip
    (fun y _ => hasDerivAt_zzParabola y) hcont hlo hhi, zzI_eq]

/-- Exact `s = y²` formula for `Complex.normSq (zzParabola y)`. -/
theorem zzParabola_t_normSq (y : ℝ) :
    Complex.normSq (zzParabola y) = ((y ^ 2) ^ 2 + 7 * y ^ 2 + 1) / 9 := by
  rw [Complex.normSq_apply]
  simp only [zzParabola, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, one_mul, zero_add]
  ring

/-- Exact `s = y²` formula for `Complex.normSq (szzbQ2 (zzParabola y))`. -/
theorem zzParabola_Q2_normSq (y : ℝ) :
    Complex.normSq (szzbQ2 (zzParabola y)) =
      (((y ^ 2) ^ 2 - 23 * y ^ 2 + 256) * ((y ^ 2) ^ 2 + 37 * y ^ 2 + 196)) / 81 := by
  rw [Complex.normSq_apply]
  unfold szzbQ2 zzParabola
  simp only [sq, Complex.sub_re, Complex.re_ofNat, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
    Complex.sub_im, Complex.im_ofNat, Complex.mul_im, Complex.add_im, one_mul, zero_add]
  ring

/-- Exact `s = y²` formula for `Complex.normSq (szzbP4 (zzParabola y))` via the algebraic
factorization `t⁴ + 6t² + 25 = (t² + 2t + 5)(t² - 2t + 5)`. -/
theorem zzParabola_P4_normSq (y : ℝ) :
    let s : ℝ := y ^ 2
    Complex.normSq (szzbP4 (zzParabola y)) =
      ((4 - s) ^ 2 * (s ^ 2 + 10 * s + 169) / 81) *
        ((s ^ 4 + 26 * s ^ 3 + 249 * s ^ 2 - 256 * s + 1600) / 81) := by
  intro s
  have hfac : szzbP4 (zzParabola y) =
      ((zzParabola y) ^ 2 + 2 * zzParabola y + 5) *
        ((zzParabola y) ^ 2 - 2 * zzParabola y + 5) := by
    unfold szzbP4
    ring
  rw [hfac, map_mul]
  have hA : Complex.normSq ((zzParabola y) ^ 2 + 2 * zzParabola y + 5) =
      (4 - s) ^ 2 * (s ^ 2 + 10 * s + 169) / 81 := by
    rw [Complex.normSq_apply]
    simp only [zzParabola, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
      Complex.mul_im, zero_mul, mul_zero, sub_zero, add_zero, one_mul, zero_add, s]
    ring
  have hB : Complex.normSq ((zzParabola y) ^ 2 - 2 * zzParabola y + 5) =
      (s ^ 4 + 26 * s ^ 3 + 249 * s ^ 2 - 256 * s + 1600) / 81 := by
    rw [Complex.normSq_apply]
    simp only [zzParabola, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_im, Complex.sub_im, Complex.mul_im, zero_mul, mul_zero, sub_zero, add_zero,
      one_mul, zero_add, s]
    ring
  rw [hA, hB]

/-- Integer-cleared degree-20 parabola gap polynomial on `s = y² ∈ [0, 4]` (`ρ = 2947 / 100000`). -/
def zzParabolaGapInt (s : ℝ) : ℝ :=
  (2947 : ℝ) ^ 2 * 6561 * ((s ^ 2 - 23 * s + 256) * (s ^ 2 + 37 * s + 196)) ^ 3 -
    (100000 : ℝ) ^ 2 * (s ^ 2 + 7 * s + 1) ^ 2 *
      ((4 - s) ^ 2 * (s ^ 2 + 10 * s + 169)) ^ 2 *
      (s ^ 4 + 26 * s ^ 3 + 249 * s ^ 2 - 256 * s + 1600) ^ 2

theorem zzParabolaGapInt_expanded (s : ℝ) :
    zzParabolaGapInt s =
      (7010931640879885083213824 : ℝ) -
        (259195430885094055739392 : ℝ) * s -
        (6524258268130454781116416 : ℝ) * s ^ 2 +
        (6576077439512611278089280 : ℝ) * s ^ 3 -
        (4430772363074680331645520 : ℝ) * s ^ 4 +
        (1674782197957471023211308 : ℝ) * s ^ 5 -
        (281442136882917371034759 : ℝ) * s ^ 6 -
        (9314236472052930628542 : ℝ) * s ^ 7 +
        (23184360358831408455255 : ℝ) * s ^ 8 -
        (3475853606678785762120 : ℝ) * s ^ 9 -
        (858505211011448396041 : ℝ) * s ^ 10 +
        (62706323773203337658 : ℝ) * s ^ 11 +
        (26332066346981031849 : ℝ) * s ^ 12 +
        (2307008280000000000 : ℝ) * s ^ 13 -
        (167495460000000000 : ℝ) * s ^ 14 -
        (59230920000000000 : ℝ) * s ^ 15 -
        (7127310000000000 : ℝ) * s ^ 16 -
        (515100000000000 : ℝ) * s ^ 17 -
        (24310000000000 : ℝ) * s ^ 18 -
        (700000000000 : ℝ) * s ^ 19 -
        (10000000000 : ℝ) * s ^ 20 := by
  unfold zzParabolaGapInt
  ring

/-- Subinterval 1 (`s ∈ [0, 3 / 2]`): degree-20 exact nonnegative Bernstein certificate. -/
theorem zzParabolaGapInt_nonneg_I1 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ (3 : ℝ) / 2) :
    0 ≤ zzParabolaGapInt s := by
  set u : ℝ := 2 * s
  set v : ℝ := 3 - 2 * s
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hid : (14281868906496 : ℝ) * zzParabolaGapInt s =
      (28716776001044009300843823104 : ℝ) * v ^ 20 +
        (572743023293522168138413637632 : ℝ) * u * v ^ 19 +
        (5365802438179469156206763835392 : ℝ) * u ^ 2 * v ^ 18 +
        (31473419239752147001323281547264 : ℝ) * u ^ 3 * v ^ 17 +
        (129843687384971757415038409912320 : ℝ) * u ^ 4 * v ^ 16 +
        (400933800367682623599864896315904 : ℝ) * u ^ 5 * v ^ 15 +
        (962114647613184368320402568258112 : ℝ) * u ^ 6 * v ^ 14 +
        (1837938579027234573069151095400512 : ℝ) * u ^ 7 * v ^ 13 +
        (2838824133087781588894078661724144 : ℝ) * u ^ 8 * v ^ 12 +
        (3579467404491449717644831962365440 : ℝ) * u ^ 9 * v ^ 11 +
        (3702906352928133117188115335777180 : ℝ) * u ^ 10 * v ^ 10 +
        (3146126461965237603217752870553300 : ℝ) * u ^ 11 * v ^ 9 +
        (2189590841898768068727373699345425 : ℝ) * u ^ 12 * v ^ 8 +
        (1240042132565289448965734772039000 : ℝ) * u ^ 13 * v ^ 7 +
        (565100555450674890935086148446500 : ℝ) * u ^ 14 * v ^ 6 +
        (203688317749045965123463154850000 : ℝ) * u ^ 15 * v ^ 5 +
        (56596373530718340782531441883750 : ℝ) * u ^ 16 * v ^ 4 +
        (11655755999842095624797930325000 : ℝ) * u ^ 17 * v ^ 3 +
        (1669192312101830563818467825000 : ℝ) * u ^ 18 * v ^ 2 +
        (147747944835599885114249687500 : ℝ) * u ^ 19 * v +
        (6058953148684105704621828125 : ℝ) * u ^ 20 := by
    rw [zzParabolaGapInt_expanded]
    simp only [u, v]
    ring
  have hnn : 0 ≤ (14281868906496 : ℝ) * zzParabolaGapInt s := by
    rw [hid]; positivity
  linarith

/-- Subinterval 2 (`s ∈ [3 / 2, 2]`): degree-20 exact nonnegative Bernstein certificate. -/
theorem zzParabolaGapInt_nonneg_I2 {s : ℝ} (h0 : (3 : ℝ) / 2 ≤ s) (h1 : s ≤ 2) :
    0 ≤ zzParabolaGapInt s := by
  set u : ℝ := 2 * s - 3
  set v : ℝ := 4 - 2 * s
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hid : (4096 : ℝ) * zzParabolaGapInt s =
      (6058953148684105704621828125 : ℝ) * v ^ 20 +
        (112322769019709523751832187500 : ℝ) * u * v ^ 19 +
        (984396230732880070798427675000 : ℝ) * u ^ 2 * v ^ 18 +
        (5420330930714102648398266225000 : ℝ) * u ^ 3 * v ^ 17 +
        (21018419358247463837470600683750 : ℝ) * u ^ 4 * v ^ 16 +
        (60971979164545939782110146170000 : ℝ) * u ^ 5 * v ^ 15 +
        (137186047510349085497606732458500 : ℝ) * u ^ 6 * v ^ 14 +
        (244929659933292820904932003695000 : ℝ) * u ^ 7 * v ^ 13 +
        (352032072670518244350995440153425 : ℝ) * u ^ 8 * v ^ 12 +
        (410789179459875850072409172787700 : ℝ) * u ^ 9 * v ^ 11 +
        (390675055848507738492135773722220 : ℝ) * u ^ 10 * v ^ 10 +
        (302732505842034625331619461466080 : ℝ) * u ^ 11 * v ^ 9 +
        (190321983304535460441025668122544 : ℝ) * u ^ 12 * v ^ 8 +
        (96234904756986462953978723441472 : ℝ) * u ^ 13 * v ^ 7 +
        (38592912071206209731232819945792 : ℝ) * u ^ 14 * v ^ 6 +
        (12019584280840192026207029796864 : ℝ) * u ^ 15 * v ^ 5 +
        (2818529087115954093767535989760 : ℝ) * u ^ 16 * v ^ 4 +
        (475109645503437761509436964864 : ℝ) * u ^ 17 * v ^ 3 +
        (53571015021024063840297009152 : ℝ) * u ^ 18 * v ^ 2 +
        (3578555262777961822053466112 : ℝ) * u ^ 19 * v +
        (109288693174282160169549824 : ℝ) * u ^ 20 := by
    rw [zzParabolaGapInt_expanded]
    simp only [u, v]
    ring
  have hnn : 0 ≤ (4096 : ℝ) * zzParabolaGapInt s := by
    rw [hid]; positivity
  linarith

/-- Subinterval 3 (`s ∈ [2, 5 / 2]`): degree-20 exact nonnegative Bernstein certificate. -/
theorem zzParabolaGapInt_nonneg_I3 {s : ℝ} (h0 : 2 ≤ s) (h1 : s ≤ (5 : ℝ) / 2) :
    0 ≤ zzParabolaGapInt s := by
  set u : ℝ := 2 * s - 4
  set v : ℝ := 5 - 2 * s
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hid : (4096 : ℝ) * zzParabolaGapInt s =
      (109288693174282160169549824 : ℝ) * v ^ 20 +
        (792992464193324584728526848 : ℝ) * u * v ^ 19 +
        (645321847915956331123163136 : ℝ) * u ^ 2 * v ^ 18 +
        (2427977262755951202978938880 : ℝ) * u ^ 3 * v ^ 17 +
        (181361430681390284493481841664 : ℝ) * u ^ 4 * v ^ 16 +
        (1718783000977464666809949413376 : ℝ) * u ^ 5 * v ^ 15 +
        (8679574129517972627229229343040 : ℝ) * u ^ 6 * v ^ 14 +
        (29311345599903809020933292099520 : ℝ) * u ^ 7 * v ^ 13 +
        (72409486026612884638480753592880 : ℝ) * u ^ 8 * v ^ 12 +
        (136950040089500445788630516871840 : ℝ) * u ^ 9 * v ^ 11 +
        (203423140634457909977846023339692 : ℝ) * u ^ 10 * v ^ 10 +
        (240679769776150191094133763155964 : ℝ) * u ^ 11 * v ^ 9 +
        (228280299168616781651230398883353 : ℝ) * u ^ 12 * v ^ 8 +
        (173614955751652971588222084008760 : ℝ) * u ^ 13 * v ^ 7 +
        (105273729357969693415919435974692 : ℝ) * u ^ 14 * v ^ 6 +
        (50265205938422886824227750800384 : ℝ) * u ^ 15 * v ^ 5 +
        (18499132629142585782305726108502 : ℝ) * u ^ 16 * v ^ 4 +
        (5066901262540836731725545941064 : ℝ) * u ^ 17 * v ^ 3 +
        (973093599674205612083176708440 : ℝ) * u ^ 18 * v ^ 2 +
        (116975153022337121386219383636 : ℝ) * u ^ 19 * v +
        (6625954683377883777271572549 : ℝ) * u ^ 20 := by
    rw [zzParabolaGapInt_expanded]
    simp only [u, v]
    ring
  have hnn : 0 ≤ (4096 : ℝ) * zzParabolaGapInt s := by
    rw [hid]; positivity
  linarith

/-- Subinterval 4 (`s ∈ [5 / 2, 4]`): degree-20 exact nonnegative Bernstein certificate. -/
theorem zzParabolaGapInt_nonneg_I4 {s : ℝ} (h0 : (5 : ℝ) / 2 ≤ s) (h1 : s ≤ 4) :
    0 ≤ zzParabolaGapInt s := by
  set u : ℝ := 2 * s - 5
  set v : ℝ := 8 - 2 * s
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hid : (4096 : ℝ) * zzParabolaGapInt s =
      (1900305244418776949 : ℝ) * v ^ 20 +
        (51379980807485360212 : ℝ) * u * v ^ 19 +
        (639675267792318403112 : ℝ) * u ^ 2 * v ^ 18 +
        (4891588991650405437544 : ℝ) * u ^ 3 * v ^ 17 +
        (25842738174264105094390 : ℝ) * u ^ 4 * v ^ 16 +
        (100504409441129501578624 : ℝ) * u ^ 5 * v ^ 15 +
        (299109959425183325626692 : ℝ) * u ^ 6 * v ^ 14 +
        (698546060056763881290232 : ℝ) * u ^ 7 * v ^ 13 +
        (1301592622962442510975049 : ℝ) * u ^ 8 * v ^ 12 +
        (1955598154816546468603260 : ℝ) * u ^ 9 * v ^ 11 +
        (2383662430684399907837180 : ℝ) * u ^ 10 * v ^ 10 +
        (2362441927205631790804800 : ℝ) * u ^ 11 * v ^ 9 +
        (1901558800909588830834800 : ℝ) * u ^ 12 * v ^ 8 +
        (1237190818032521719480000 : ℝ) * u ^ 13 * v ^ 7 +
        (644976998716453946664000 : ℝ) * u ^ 14 * v ^ 6 +
        (265706428925345604160000 : ℝ) * u ^ 15 * v ^ 5 +
        (84671111876750563840000 : ℝ) * u ^ 16 * v ^ 4 +
        (20178443419185049600000 : ℝ) * u ^ 17 * v ^ 3 +
        (3395611468321587200000 : ℝ) * u ^ 18 * v ^ 2 +
        (360852285423616000000 : ℝ) * u ^ 19 * v +
        (18213364563968000000 : ℝ) * u ^ 20 := by
    rw [zzParabolaGapInt_expanded]
    simp only [u, v]
    ring
  have hnn : 0 ≤ (4096 : ℝ) * zzParabolaGapInt s := by
    rw [hid]; positivity
  linarith

/-- **4-Interval Exact Nonnegative Degree-20 Bernstein Certificate on `[0, 4]` (`ρ = 2947 / 100000`):** -/
theorem zzParabolaGapInt_nonneg {s : ℝ} (h0 : 0 ≤ s) (h4 : s ≤ 4) :
    0 ≤ zzParabolaGapInt s := by
  by_cases h1 : s ≤ (3 : ℝ) / 2
  · exact zzParabolaGapInt_nonneg_I1 h0 h1
  · by_cases h2 : s ≤ 2
    · exact zzParabolaGapInt_nonneg_I2 (by linarith) h2
    · by_cases h3 : s ≤ (5 : ℝ) / 2
      · exact zzParabolaGapInt_nonneg_I3 (by linarith) h3
      · exact zzParabolaGapInt_nonneg_I4 (by linarith) h4

/-- Lower bound `400 ≤ Complex.normSq (szzbQ2 (zzParabola y))` (`20 ≤ ‖25 - t²‖`) on `y ∈ [-2, 2]`. -/
theorem zzParabola_Q2_normSq_ge_400 {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    (400 : ℝ) ≤ Complex.normSq (szzbQ2 (zzParabola y)) := by
  rw [zzParabola_Q2_normSq y]
  set s : ℝ := y ^ 2
  have hs0 : 0 ≤ s := sq_nonneg y
  have hs4 : s ≤ 4 := by rw [Set.mem_Icc] at hy; nlinarith
  have h1 : (180 : ℝ) ≤ s ^ 2 - 23 * s + 256 := by nlinarith
  have h2 : (196 : ℝ) ≤ s ^ 2 + 37 * s + 196 := by nlinarith
  nlinarith

/-- Pointwise kernel norm bound on the calibrated parabola `γ_ZZ(y) = (1 - y²)/3 + i y`, `y ∈ [-2, 2]`:
`‖t² P₄(t)² / Q₂(t)³‖ ≤ 2947 / 100000`. -/
theorem zzParabola_kernel_norm_le {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    let t : ℂ := zzParabola y
    ‖t ^ 2 * (szzbP4 t) ^ 2 / (szzbQ2 t) ^ 3‖ ≤ (2947 : ℝ) / 100000 := by
  intro t
  set s : ℝ := y ^ 2
  have hs0 : 0 ≤ s := sq_nonneg y
  have hs4 : s ≤ 4 := by rw [Set.mem_Icc] at hy; nlinarith
  have hQ_sq : (400 : ℝ) ≤ Complex.normSq (szzbQ2 t) := zzParabola_Q2_normSq_ge_400 hy
  have hden_pos : 0 < Complex.normSq (szzbQ2 t) ^ 3 := by positivity
  have hsq : ‖t ^ 2 * (szzbP4 t) ^ 2 / (szzbQ2 t) ^ 3‖ ^ 2 ≤ ((2947 : ℝ) / 100000) ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, div_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul,
      show 3 * 2 = 2 * 3 by norm_num,
      pow_mul, pow_mul, pow_mul,
      Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      div_le_iff₀ hden_pos]
    rw [zzParabola_t_normSq y, zzParabola_P4_normSq y, zzParabola_Q2_normSq y]
    have hgap := zzParabolaGapInt_nonneg hs0 hs4
    have hid :
        ((2947 : ℝ) / 100000) ^ 2 *
            (((s ^ 2 - 23 * s + 256) * (s ^ 2 + 37 * s + 196) / 81) ^ 3) -
          (((s ^ 2 + 7 * s + 1) / 9) ^ 2 *
            (((4 - s) ^ 2 * (s ^ 2 + 10 * s + 169) / 81) *
              ((s ^ 4 + 26 * s ^ 3 + 249 * s ^ 2 - 256 * s + 1600) / 81)) ^ 2) =
        zzParabolaGapInt s / ((100000 : ℝ) ^ 2 * (9 : ℝ) ^ 10) := by
      unfold zzParabolaGapInt
      ring
    have hdiff_nn : 0 ≤
        ((2947 : ℝ) / 100000) ^ 2 *
            (((s ^ 2 - 23 * s + 256) * (s ^ 2 + 37 * s + 196) / 81) ^ 3) -
          (((s ^ 2 + 7 * s + 1) / 9) ^ 2 *
            (((4 - s) ^ 2 * (s ^ 2 + 10 * s + 169) / 81) *
              ((s ^ 4 + 26 * s ^ 3 + 249 * s ^ 2 - 256 * s + 1600) / 81)) ^ 2) := by
      rw [hid]
      exact div_nonneg hgap (by positivity)
    linarith
  nlinarith [norm_nonneg (t ^ 2 * (szzbP4 t) ^ 2 / (szzbQ2 t) ^ 3)]

/-- **Calibrated Parabola Decay Bound (`|zzI n| ≤ (5 / 3) * (2947 / 100000) ^ n`):**
Evaluates `zzI n` along `γ_ZZ(y) = (1 - y²)/3 + i y` and applies the 4-interval degree-20
Bernstein certificate (`0.0294591 < 2947 / 100000`). -/
theorem abs_zzI_le_parabola (n : ℕ) :
    |zzI n| ≤ ((5 : ℝ) / 3) * ((2947 : ℝ) / 100000) ^ n := by
  have hnorm : |zzI n| = ‖((zzI n : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← zz_parabola_integral_eq n, norm_div, Complex.norm_I, div_one]
  have hbound : ∀ y ∈ Set.uIoc (-2 : ℝ) 2,
      ‖zzR n (zzParabola y) * zzParabolaDeriv y‖ ≤
        ((5 : ℝ) / 12) * ((2947 : ℝ) / 100000) ^ n := by
    intro y hy
    rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2), Set.mem_Ioc] at hy
    have hyIcc : y ∈ Set.Icc (-2 : ℝ) 2 := ⟨hy.1.le, hy.2⟩
    set t : ℂ := zzParabola y
    have hQ_sq : (400 : ℝ) ≤ Complex.normSq (szzbQ2 t) := zzParabola_Q2_normSq_ge_400 hyIcc
    have hQ_norm : (20 : ℝ) ≤ ‖szzbQ2 t‖ := by
      have : (20 : ℝ) ^ 2 ≤ ‖szzbQ2 t‖ ^ 2 := by rw [Complex.sq_norm]; linarith
      nlinarith [norm_nonneg (szzbQ2 t)]
    have hR_eq : zzR n t = (5 / szzbQ2 t) * (t ^ 2 * (szzbP4 t) ^ 2 / (szzbQ2 t) ^ 3) ^ n := by
      unfold zzR
      rw [div_pow, ← pow_mul, pow_succ' (szzbQ2 t) (3 * n), mul_div_mul_comm]
    have hγ'_norm : ‖zzParabolaDeriv y‖ ≤ (5 : ℝ) / 3 := by
      have hsq : ‖zzParabolaDeriv y‖ ^ 2 ≤ ((5 : ℝ) / 3) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [zzParabolaDeriv, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
          Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]
        nlinarith [hy.1, hy.2]
      nlinarith [norm_nonneg (zzParabolaDeriv y)]
    have h5Q : ‖(5 : ℂ) / szzbQ2 t‖ ≤ (1 : ℝ) / 4 := by
      rw [norm_div, Complex.norm_ofNat, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hk := zzParabola_kernel_norm_le hyIcc
    rw [hR_eq, norm_mul, norm_mul, norm_pow]
    calc ‖(5 : ℂ) / szzbQ2 t‖ * ‖t ^ 2 * (szzbP4 t) ^ 2 / (szzbQ2 t) ^ 3‖ ^ n *
          ‖zzParabolaDeriv y‖
        = (‖(5 : ℂ) / szzbQ2 t‖ * ‖zzParabolaDeriv y‖) *
            ‖t ^ 2 * (szzbP4 t) ^ 2 / (szzbQ2 t) ^ 3‖ ^ n := by ring
      _ ≤ (((1 : ℝ) / 4) * ((5 : ℝ) / 3)) * ((2947 : ℝ) / 100000) ^ n :=
          mul_le_mul (mul_le_mul h5Q hγ'_norm (norm_nonneg _) (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) hk n) (by positivity) (by positivity)
      _ = ((5 : ℝ) / 12) * ((2947 : ℝ) / 100000) ^ n := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc ‖∫ y in (-2 : ℝ)..2, zzR n (zzParabola y) * zzParabolaDeriv y‖
      ≤ ((5 : ℝ) / 12) * ((2947 : ℝ) / 100000) ^ n * |(2 : ℝ) - (-2 : ℝ)| := hint
    _ = ((5 : ℝ) / 3) * ((2947 : ℝ) / 100000) ^ n := by norm_num; ring

/-! ## Section 3: Multi-Window Prime-Sieve Exponent & General Stage-2 `WeakPNT` Bridge -/

/-- Lower real endpoint `α_k = 3 / (3k + 2)` of the `k`-th `ZZ(2, 2, 3)` prime window. -/
noncomputable def zzWinAlpha (k : ℕ) : ℝ := (3 : ℝ) / ((3 * k + 2 : ℕ) : ℝ)

/-- Upper real endpoint `β_k = 2 / (2k + 1)` of the `k`-th `ZZ(2, 2, 3)` prime window. -/
noncomputable def zzWinBeta (k : ℕ) : ℝ := (2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)

/-- Total prime-window asymptotic saving over the first `K` windows:
`W(K) = ∑_{k < K} (2/(2k+1) - 3/(3k+2)) = ∑_{k < K} 1 / ((2k+1)(3k+2))`. -/
noncomputable def zzWindowSum (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, (zzWinBeta k - zzWinAlpha k)

theorem zzWinBeta_sub_zzWinAlpha (k : ℕ) :
    zzWinBeta k - zzWinAlpha k =
      (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ)) := by
  unfold zzWinBeta zzWinAlpha
  have h1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((3 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  push_cast
  ring

theorem zzWindowSum_eq_sum_inv (K : ℕ) :
    zzWindowSum K =
      ∑ k ∈ Finset.range K, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ)) := by
  unfold zzWindowSum
  refine Finset.sum_congr rfl fun k _ => zzWinBeta_sub_zzWinAlpha k

theorem zzWindowProd_eq_primeWindowProd (k n : ℕ) :
    zzWindowProd k n = primeWindowProd (zzWinAlpha k) (zzWinBeta k) n := by
  unfold zzWindowProd primeWindowProd zzWindowSet primeWindowSet zzWinAlpha zzWinBeta
  have hf := zzWindowSet_floor_eq_real k n
  rw [hf.1, hf.2]

theorem zzWin_valid (k : ℕ) :
    0 ≤ zzWinAlpha k ∧ zzWinAlpha k ≤ zzWinBeta k ∧ zzWinBeta k ≤ (4 : ℝ) := by
  unfold zzWinAlpha zzWinBeta
  have h1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((3 * k + 2 : ℕ) : ℝ) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ h2 h1]
    push_cast
    linarith
  · rw [div_le_iff₀ h1]
    push_cast
    linarith

theorem zzWin_disjoint {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    zzWinBeta k₁ ≤ zzWinAlpha k₂ ∨ zzWinBeta k₂ ≤ zzWinAlpha k₁ := by
  unfold zzWinAlpha zzWinBeta
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    have h1 : (0 : ℝ) < ((2 * k₂ + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((3 * k₁ + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ h1 h2]
    have hnat : 2 * (3 * k₁ + 2) ≤ 3 * (2 * k₂ + 1) := by omega
    exact_mod_cast hnat
  · left
    have h1 : (0 : ℝ) < ((2 * k₁ + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((3 * k₂ + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ h1 h2]
    have hnat : 2 * (3 * k₂ + 2) ≤ 3 * (2 * k₁ + 1) := by omega
    exact_mod_cast hnat

/-- Multi-window `WeakPNT` exponential upper bound for `ZZ(2, 2, 3)`'s reduced `lcm` denominator:
`lcmUpto (4 * n) / ∏_{k < K} zzWindowProd k n ≤ C * exp ((4 - zzWindowSum K + δ) * n)`. -/
theorem zz_lcm_exponent_bound (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      (((lcmUpto (4 * n) / ∏ k ∈ Finset.range K, zzWindowProd k n : ℕ) : ℝ)) ≤
        C * Real.exp ((4 - zzWindowSum K + δ) * (n : ℝ)) := by
  have h := exists_lcmUpto_div_primeWindows_le_exp (Finset.range K) zzWinAlpha zzWinBeta 4
    (fun k _ => zzWin_valid k) (fun k₁ _ k₂ _ hne => zzWin_disjoint hne) δ hδ
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun n => ?_⟩
  have hprod : (∏ k ∈ Finset.range K, zzWindowProd k n) =
      ∏ k ∈ Finset.range K, primeWindowProd (zzWinAlpha k) (zzWinBeta k) n :=
    Finset.prod_congr rfl fun k _ => zzWindowProd_eq_primeWindowProd k n
  rw [hprod]
  simpa only [Nat.cast_ofNat, zzWindowSum] using hbound n

/-- Exponential lower bound on the `2`-adic cancellation factor `2^(5 * n / 2 - 2)` for all `n : ℕ`:
`1 / 2^(5 * n / 2 - 2) ≤ 8 * exp (-(5 / 2 * log 2) * n)`. -/
theorem inv_two_pow_zz_le_exp (n : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ (5 * n / 2 - 2) ≤
      8 * Real.exp (-((5 : ℝ) / 2 * Real.log 2) * (n : ℝ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (5 * n / 2 - 2) := by positivity
  rw [div_le_iff₀ h2pos]
  have hpow8 : (8 : ℝ) * (2 : ℝ) ^ (5 * n / 2 - 2) = (2 : ℝ) ^ (5 * n / 2 - 2 + 3) := by
    rw [pow_add]
    norm_num
    ring
  have hnat : 5 * n ≤ 2 * (5 * n / 2 - 2 + 3) := by omega
  have hreal : (5 : ℝ) / 2 * (n : ℝ) ≤ ((5 * n / 2 - 2 + 3 : ℕ) : ℝ) := by
    have hR : ((5 * n : ℕ) : ℝ) ≤ ((2 * (5 * n / 2 - 2 + 3) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_ge : Real.exp ((5 : ℝ) / 2 * Real.log 2 * (n : ℝ)) ≤
      (2 : ℝ) ^ (5 * n / 2 - 2 + 3) := by
    have h2exp : (2 : ℝ) ^ (5 * n / 2 - 2 + 3) =
        Real.exp (((5 * n / 2 - 2 + 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2exp]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmul_eq :
      8 * Real.exp (-((5 : ℝ) / 2 * Real.log 2) * (n : ℝ)) * (2 : ℝ) ^ (5 * n / 2 - 2) =
      Real.exp (-((5 : ℝ) / 2 * Real.log 2) * (n : ℝ)) * (2 : ℝ) ^ (5 * n / 2 - 2 + 3) := by
    rw [← hpow8]; ring
  rw [hmul_eq]
  have h1 : (1 : ℝ) = Real.exp (-((5 : ℝ) / 2 * Real.log 2) * (n : ℝ)) *
      Real.exp ((5 : ℝ) / 2 * Real.log 2 * (n : ℝ)) := by
    rw [← Real.exp_add]
    have : -((5 : ℝ) / 2 * Real.log 2) * (n : ℝ) + (5 : ℝ) / 2 * Real.log 2 * (n : ℝ) = 0 := by ring
    rw [this, Real.exp_zero]
  rw [h1]
  exact mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le

/-- Net denominator-clearing exponential rate `L(K) = 4 - W(K) - (5 / 2) log 2` for `ZZ(2, 2, 3)`. -/
noncomputable def zzLcmExp (K : ℕ) : ℝ :=
  4 - zzWindowSum K - ((5 : ℝ) / 2) * Real.log 2

/-- Certified `ZZ(2, 2, 3)` irrationality exponent using `K` prime windows, `B = 21852`, and
`ρ = 2947 / 100000`. -/
noncomputable def zzExponent (K : ℕ) : ℝ :=
  1 + (Real.log 21852 + zzLcmExp K) / (-Real.log ((2947 : ℝ) / 100000) - zzLcmExp K)

/-- Continuity perturbation lemma for `1 + (A + E + δ) / (D - E - δ) < p`. -/
theorem exists_delta_window_zz (A D E p : ℝ) (hσ0 : 0 < A + E) (hτ0 : E < D)
    (hp : 1 + (A + E) / (D - E) < p) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < A + E + δ ∧ 0 < D - E - δ ∧
      1 + (A + E + δ) / (D - E - δ) < p := by
  have hcont : ContinuousAt (fun δ : ℝ => 1 + (A + E + δ) / (D - E - δ)) 0 := by
    have hne : D - E - (0 : ℝ) ≠ 0 := by linarith
    exact continuousAt_const.add
      ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hne)
  have hcont2 : ContinuousAt (fun δ : ℝ => D - E - δ) 0 :=
    continuousAt_const.sub continuousAt_id
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), 1 + (A + E + δ) / (D - E - δ) < p :=
    hcont.eventually (gt_mem_nhds (by simpa using hp))
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < D - E - δ :=
    hcont2.eventually (lt_mem_nhds (by simpa using sub_pos.mpr hτ0))
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ0⟩ :=
    ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
  exact ⟨δ, hδ0, by linarith, hδ2, hδ1⟩

/-- **General Stage-2 `WeakPNT` Multi-Window Bridge for `ZZ(2, 2, 3)`:**
Given any `K : ℕ`, any exponential bounds `|zzB n| ≤ C_b * B ^ n` and `|zzI n| ≤ C_I * ρ ^ n`
with `1 < B`, `0 < ρ`, `zzLcmExp K < -log ρ`, `0 < log B + zzLcmExp K`, and
`1 + (log B + zzLcmExp K) / (-log ρ - zzLcmExp K) < p`, proves `¬ LiouvilleWith p Real.pi`
via `exists_zz_cleared_form_multiWindow K`, `exists_lcmUpto_div_primeWindows_le_exp`, and
`dstep_not_liouvilleWith_from` (`d = 3`, `n₀ = 4 * (3 * K + 2) ^ 2 + 1`). -/
theorem zz_weakPnt_not_liouvilleWith_of_bounds_K (K : ℕ) (B C_b ρ C_I p : ℝ)
    (hB : 1 < B) (_hCb : 0 < C_b) (hρ : 0 < ρ) (hCI : 0 < C_I)
    (hB_bound : ∀ n : ℕ, |(zzB n : ℝ)| ≤ C_b * B ^ n)
    (hI_bound : ∀ n : ℕ, |zzI n| ≤ C_I * ρ ^ n)
    (hσ0 : 0 < Real.log B + zzLcmExp K)
    (hτ0 : zzLcmExp K < -Real.log ρ)
    (hp : 1 + (Real.log B + zzLcmExp K) / (-Real.log ρ - zzLcmExp K) < p) :
    ¬ LiouvilleWith p Real.pi := by
  obtain ⟨δ, hδ, hσ_pos, hτ_pos, hlt⟩ :=
    exists_delta_window_zz (Real.log B) (-Real.log ρ) (zzLcmExp K) p hσ0 hτ0 hp
  obtain ⟨C, hC, hL_exp⟩ := zz_lcm_exponent_bound K δ hδ
  set n₀ : ℕ := 4 * (3 * K + 2) ^ 2 + 1
  set L : ℕ → ℕ := fun n => lcmUpto (4 * n) / ∏ k ∈ Finset.range K, zzWindowProd k n
  have hL_pos : ∀ n : ℕ, 0 < L n := by
    intro n
    have hdvd : (∏ k ∈ Finset.range K, zzWindowProd k n) ∣ lcmUpto (4 * n) :=
      prod_zzWindowProd_dvd_lcmUpto K n
    have hDpos : 0 < ∏ k ∈ Finset.range K, zzWindowProd k n := by
      refine Finset.prod_pos fun k _ => ?_
      rw [zzWindowProd_eq_primeWindowProd]
      exact primeWindowProd_pos _ _ _
    have hLcmPos : 0 < lcmUpto (4 * n) := by
      rw [lcmUpto_eq_nat_lcmUpto]
      exact Nat.lcmUpto_pos (4 * n)
    exact Nat.div_pos (Nat.le_of_dvd hLcmPos hdvd) hDpos
  have hcond : ∀ n : ℕ, n₀ ≤ n →
      1 ≤ n ∧ 4 * (3 * K + 2) ^ 2 ≤ 9 * n ∧ 5 * (3 * K + 2) ≤ 3 * n := by
    intro n hn
    simp only [n₀] at hn
    have hK2 : 2 ≤ 3 * K + 2 := by omega
    refine ⟨by omega, by nlinarith, by nlinarith⟩
  have hex : ∀ n : ℕ, ∃ PQ : ℤ × ℤ,
      n₀ ≤ n →
        (PQ.1 : ℚ) = -((L n : ℚ) * (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2))) ∧
        (PQ.2 : ℚ) = (L n : ℚ) * (zzB n / (2 : ℚ) ^ (5 * n / 2 - 2)) ∧
        (PQ.2 : ℝ) * Real.pi - (PQ.1 : ℝ) = ((L n : ℝ) / (2 : ℝ) ^ (5 * n / 2 - 2)) * zzI n := by
    intro n
    by_cases hn : n₀ ≤ n
    · obtain ⟨h1, h2, h3⟩ := hcond n hn
      obtain ⟨P, Q, hP, hQ, hI⟩ := exists_zz_cleared_form_multiWindow K n h1 h2 h3
      exact ⟨(P, Q), fun _ => ⟨hP, hQ, hI⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hn⟩
  choose PQ hPQ using hex
  let pSeq : ℕ → ℤ := fun n => (PQ n).1
  let qSeq : ℕ → ℤ := fun n => (PQ n).2
  let scale : ℕ → ℝ := fun n => (L n : ℝ) / (2 : ℝ) ^ (5 * n / 2 - 2)
  have hscale_pos : ∀ n : ℕ, 0 < scale n := fun n =>
    div_pos (by exact_mod_cast hL_pos n) (by positivity)
  have hscale_ne : ∀ n : ℕ, scale n ≠ 0 := fun n => (hscale_pos n).ne'
  have hp_val : ∀ n : ℕ, n₀ ≤ n → (pSeq n : ℝ) = -scale n * (zzA n : ℝ) := by
    intro n hn
    have hq : (pSeq n : ℚ) = -((L n : ℚ) * (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2))) := (hPQ n hn).1
    have hR : ((pSeq n : ℚ) : ℝ) = ((-((L n : ℚ) * (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2))) : ℚ) : ℝ) :=
      congrArg (fun x : ℚ => (x : ℝ)) hq
    simp only [Rat.cast_intCast, Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat] at hR
    rw [hR]
    simp only [scale]
    ring
  have hq_val : ∀ n : ℕ, n₀ ≤ n → (qSeq n : ℝ) = scale n * (zzB n : ℝ) := by
    intro n hn
    have hq : (qSeq n : ℚ) = (L n : ℚ) * (zzB n / (2 : ℚ) ^ (5 * n / 2 - 2)) := (hPQ n hn).2.1
    have hR : ((qSeq n : ℚ) : ℝ) = (((L n : ℚ) * (zzB n / (2 : ℚ) ^ (5 * n / 2 - 2)) : ℚ) : ℝ) :=
      congrArg (fun x : ℚ => (x : ℝ)) hq
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat] at hR
    rw [hR]
    simp only [scale]
    ring
  have hrem_val : ∀ n : ℕ, n₀ ≤ n → (qSeq n : ℝ) * Real.pi - (pSeq n : ℝ) = scale n * zzI n :=
    fun n hn => (hPQ n hn).2.2
  let cSeq : ℕ → Fin 4 → ℝ := fun t j => (zzRecC t j : ℝ) / scale (t + j)
  have hc_lead : ∀ t ≥ n₀, cSeq t (Fin.last 3) ≠ 0 := by
    intro t _
    exact div_ne_zero (Int.cast_ne_zero.mpr (zzRecC_last_ne_zero t)) (hscale_ne _)
  have hp_rec : ∀ t ≥ n₀, ∑ j : Fin 4, cSeq t j * (pSeq (t + j) : ℝ) = 0 := by
    intro t ht
    have hsum : ∑ j : Fin 4, cSeq t j * (pSeq (t + j) : ℝ) =
        -(∑ j : Fin 4, (zzRecC t j : ℝ) * (zzA (t + j) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hp_val (t + j) (by omega)]
      simp only [cSeq]
      have hsne := hscale_ne (t + j)
      field_simp [hsne]
    rw [hsum, zzA_recurrence t, neg_zero]
  have hq_rec : ∀ t ≥ n₀, ∑ j : Fin 4, cSeq t j * (qSeq (t + j) : ℝ) = 0 := by
    intro t ht
    have hsum : ∑ j : Fin 4, cSeq t j * (qSeq (t + j) : ℝ) =
        ∑ j : Fin 4, (zzRecC t j : ℝ) * (zzB (t + j) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hq_val (t + j) (by omega)]
      simp only [cSeq]
      have hsne := hscale_ne (t + j)
      field_simp [hsne]
    rw [hsum, zzB_recurrence t]
  have hne : ∀ N : ℕ, ∃ m ≥ N, (qSeq m : ℝ) * Real.pi - (pSeq m : ℝ) ≠ 0 := by
    intro N
    obtain ⟨m, hm, hIm⟩ := zzI_ne_zero_frequently (max N n₀)
    have hmN : N ≤ m := le_trans (le_max_left N n₀) hm
    have hmn0 : n₀ ≤ m := le_trans (le_max_right N n₀) hm
    refine ⟨m, hmN, ?_⟩
    rw [hrem_val m hmn0]
    exact mul_ne_zero (hscale_ne m) hIm
  have hscale_bound : ∀ m ≥ n₀,
      scale m ≤ (8 * C) * Real.exp ((zzLcmExp K + δ) * (m : ℝ)) := by
    intro m _
    have hL1 := hL_exp m
    have h2inv := inv_two_pow_zz_le_exp m
    have hrew : scale m = (L m : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (5 * m / 2 - 2)) := by
      simp only [scale]; ring
    rw [hrew]
    calc (L m : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (5 * m / 2 - 2))
        ≤ (C * Real.exp ((4 - zzWindowSum K + δ) * (m : ℝ))) *
            (8 * Real.exp (-((5 : ℝ) / 2 * Real.log 2) * (m : ℝ))) :=
          mul_le_mul hL1 h2inv (by positivity) (by positivity)
      _ = (8 * C) * (Real.exp ((4 - zzWindowSum K + δ) * (m : ℝ)) *
            Real.exp (-((5 : ℝ) / 2 * Real.log 2) * (m : ℝ))) := by ring
      _ = (8 * C) * Real.exp ((zzLcmExp K + δ) * (m : ℝ)) := by
          rw [← Real.exp_add]
          congr 2
          unfold zzLcmExp
          ring
  set σ : ℝ := Real.log B + zzLcmExp K + δ
  set τ : ℝ := -Real.log ρ - zzLcmExp K - δ
  set C_q : ℝ := max 1 (8 * C * C_b)
  set C_r : ℝ := 8 * C * C_I
  have hQ_bound : ∀ m ≥ n₀, |(qSeq m : ℝ)| ≤ C_q * Real.exp (σ * (m : ℝ)) := by
    intro m hm
    rw [hq_val m hm, abs_mul, abs_of_pos (hscale_pos m)]
    have hBm : B ^ m = Real.exp (Real.log B * (m : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
    calc scale m * |(zzB m : ℝ)|
        ≤ ((8 * C) * Real.exp ((zzLcmExp K + δ) * (m : ℝ))) * (C_b * B ^ m) :=
          mul_le_mul (hscale_bound m hm) (hB_bound m) (abs_nonneg _) (by positivity)
      _ = (8 * C * C_b) * (Real.exp (Real.log B * (m : ℝ)) *
            Real.exp ((zzLcmExp K + δ) * (m : ℝ))) := by rw [hBm]; ring
      _ = (8 * C * C_b) * Real.exp (σ * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 2; simp only [σ]; ring
      _ ≤ C_q * Real.exp (σ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 (8 * C * C_b)) (Real.exp_pos _).le
  have hR_bound : ∀ m ≥ n₀, |(qSeq m : ℝ) * Real.pi - (pSeq m : ℝ)| ≤ C_r * Real.exp (-τ * (m : ℝ)) := by
    intro m hm
    rw [hrem_val m hm, abs_mul, abs_of_pos (hscale_pos m)]
    have hρm : ρ ^ m = Real.exp (Real.log ρ * (m : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hρ]
    calc scale m * |zzI m|
        ≤ ((8 * C) * Real.exp ((zzLcmExp K + δ) * (m : ℝ))) * (C_I * ρ ^ m) :=
          mul_le_mul (hscale_bound m hm) (hI_bound m) (abs_nonneg _) (by positivity)
      _ = C_r * (Real.exp (Real.log ρ * (m : ℝ)) *
            Real.exp ((zzLcmExp K + δ) * (m : ℝ))) := by rw [hρm]; simp only [C_r]; ring
      _ = C_r * Real.exp (-τ * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 2; simp only [τ]; ring
  exact dstep_not_liouvilleWith_from (d := 3) (n₀ := n₀) Real.pi pSeq qSeq cSeq
    σ τ C_q C_r p hσ_pos hτ_pos (le_max_left 1 _) (by positivity)
    hc_lead hp_rec hq_rec hne hQ_bound hR_bound hlt

/-- Specialized Stage-2 `ZZ(2, 2, 3)` theorem using our certified `B = 21852` and `ρ = 2947 / 100000`. -/
theorem zz_weakPnt_not_liouvilleWith_of_K (K : ℕ) {p : ℝ}
    (hσ0 : 0 < Real.log 21852 + zzLcmExp K)
    (hτ0 : zzLcmExp K < -Real.log ((2947 : ℝ) / 100000))
    (hp : zzExponent K < p) :
    ¬ LiouvilleWith p Real.pi :=
  zz_weakPnt_not_liouvilleWith_of_bounds_K K 21852 ((35 : ℝ) / 96) ((2947 : ℝ) / 100000)
    ((5 : ℝ) / 3) p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    abs_zzB_le_21852_pow abs_zzI_le_parabola hσ0 hτ0 hp

/-! ## Section 4: Certified Rational Enclosures for `log 21852`, `-log (2947 / 100000)` & Telescoping `zzWindowSum K` -/

/-- Certified upper bound `Real.log 21852 < 999208 / 100000` (via `e^{10} ≈ 22026.47`). -/
theorem log_21852_lt : Real.log (21852 : ℝ) < (999208 : ℝ) / 100000 := by
  have he10 : Real.exp 10 = Real.exp 1 ^ (10 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : (27182818283 : ℝ) / 10000000000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlo : ((27182818283 : ℝ) / 10000000000) ^ (10 : ℕ) < Real.exp 10 := by
    rw [he10]
    exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hlog_eq : Real.log (21852 : ℝ) = 10 + Real.log ((21852 : ℝ) / Real.exp 10) := by
    rw [Real.log_div (by norm_num) (Real.exp_pos 10).ne', Real.log_exp]
    ring
  have hlog_le : Real.log ((21852 : ℝ) / Real.exp 10) ≤ (21852 : ℝ) / Real.exp 10 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hdiv_lt : (21852 : ℝ) / Real.exp 10 < (99208 : ℝ) / 100000 := by
    rw [div_lt_iff₀ (Real.exp_pos 10)]
    have hnum : (21852 : ℝ) < ((99208 : ℝ) / 100000) *
        ((27182818283 : ℝ) / 10000000000) ^ (10 : ℕ) := by norm_num
    have hmul := mul_lt_mul_of_pos_left hlo (by norm_num : (0 : ℝ) < (99208 : ℝ) / 100000)
    linarith
  linarith

/-- Certified lower bound `999201 / 100000 < Real.log 21852` (via `e^{10}`). -/
theorem log_21852_gt : (999201 : ℝ) / 100000 < Real.log (21852 : ℝ) := by
  have he10 : Real.exp 10 = Real.exp 1 ^ (10 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp 1 < (27182818286 : ℝ) / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have hhi : Real.exp 10 < ((27182818286 : ℝ) / 10000000000) ^ (10 : ℕ) := by
    rw [he10]
    exact pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have hlog_eq : Real.log (Real.exp 10 / (21852 : ℝ)) = 10 - Real.log (21852 : ℝ) := by
    rw [Real.log_div (Real.exp_pos 10).ne' (by norm_num), Real.log_exp]
  have hlog_le : Real.log (Real.exp 10 / (21852 : ℝ)) ≤ Real.exp 10 / (21852 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hdiv_lt : Real.exp 10 / (21852 : ℝ) < (100799 : ℝ) / 100000 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 21852)]
    have hnum : ((27182818286 : ℝ) / 10000000000) ^ (10 : ℕ) <
        ((100799 : ℝ) / 100000) * 21852 := by norm_num
    linarith
  linarith

/-- Certified lower bound `352433 / 100000 < -Real.log (2947 / 100000)` (via `e^7 / 32 ≈ 34.270`). -/
theorem neg_log_2947_div_100000_gt :
    (352433 : ℝ) / 100000 < -Real.log ((2947 : ℝ) / 100000) := by
  have he7 : Real.exp 7 = Real.exp 1 ^ (7 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp 1 < (27182818286 : ℝ) / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have hhi : Real.exp 7 < ((27182818286 : ℝ) / 10000000000) ^ (7 : ℕ) := by
    rw [he7]
    exact pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    push_cast; rfl
  have hlog_eq : Real.log (((2947 : ℝ) / 100000) * (Real.exp 7 / 32)) =
      Real.log ((2947 : ℝ) / 100000) + 7 - 5 * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_div (Real.exp_pos 7).ne' (by norm_num), Real.log_exp, hlog32]
    ring
  have hlog_le : Real.log (((2947 : ℝ) / 100000) * (Real.exp 7 / 32)) ≤
      ((2947 : ℝ) / 100000) * (Real.exp 7 / 32) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hprod_lt : ((2947 : ℝ) / 100000) * (Real.exp 7 / 32) < (1009931 : ℝ) / 1000000 := by
    have h1 : ((2947 : ℝ) / 100000) * (Real.exp 7 / 32) <
        ((2947 : ℝ) / 100000) * (((27182818286 : ℝ) / 10000000000) ^ (7 : ℕ) / 32) := by
      refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hhi (by norm_num)) (by norm_num)
    have hnum : ((2947 : ℝ) / 100000) * (((27182818286 : ℝ) / 10000000000) ^ (7 : ℕ) / 32) <
        (1009931 : ℝ) / 1000000 := by norm_num
    linarith
  have hln2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  linarith

/-- Certified upper bound `-Real.log (2947 / 100000) < 352444 / 100000` (via `e^7 / 32`). -/
theorem neg_log_2947_div_100000_lt :
    -Real.log ((2947 : ℝ) / 100000) < (352444 : ℝ) / 100000 := by
  have he7 : Real.exp 7 = Real.exp 1 ^ (7 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : (27182818283 : ℝ) / 10000000000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlo : ((27182818283 : ℝ) / 10000000000) ^ (7 : ℕ) < Real.exp 7 := by
    rw [he7]
    exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    push_cast; rfl
  have hlog_eq : Real.log ((3200000 : ℝ) / (2947 * Real.exp 7)) =
      -Real.log ((2947 : ℝ) / 100000) + 5 * Real.log 2 - 7 := by
    have hrew : (3200000 : ℝ) / (2947 * Real.exp 7) =
        ((32 : ℝ) / Real.exp 7) / ((2947 : ℝ) / 100000) := by ring
    rw [hrew, Real.log_div (by positivity) (by norm_num),
      Real.log_div (by norm_num) (Real.exp_pos 7).ne', hlog32, Real.log_exp]
    ring
  have hlog_le : Real.log ((3200000 : ℝ) / (2947 * Real.exp 7)) ≤
      (3200000 : ℝ) / (2947 * Real.exp 7) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hdiv_lt : (3200000 : ℝ) / (2947 * Real.exp 7) < (99017 : ℝ) / 100000 := by
    rw [div_lt_iff₀ (by positivity)]
    have hnum : (3200000 : ℝ) < ((99017 : ℝ) / 100000) *
        (2947 * ((27182818283 : ℝ) / 10000000000) ^ (7 : ℕ)) := by norm_num
    have hmul : ((99017 : ℝ) / 100000) * (2947 * ((27182818283 : ℝ) / 10000000000) ^ (7 : ℕ)) <
        ((99017 : ℝ) / 100000) * (2947 * Real.exp 7) := by
      refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlo (by norm_num)) (by norm_num)
    linarith
  have hln2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

theorem zzWindowSum_zero : zzWindowSum 0 = 0 := by
  simp [zzWindowSum]

theorem zzWindowSum_one : zzWindowSum 1 = (1 : ℝ) / 2 := by
  rw [zzWindowSum_eq_sum_inv, Finset.sum_range_one]
  norm_num

theorem zzWindowSum_three : zzWindowSum 3 = (71 : ℝ) / 120 := by
  rw [zzWindowSum_eq_sum_inv]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- **Telescoping Lower Bound on `zzWindowSum K` (`∀ 1 ≤ M ≤ K`):**
For every `k ≥ 1`, `6 (k + 1/6)(k + 7/6) = 6k² + 8k + 7/6 > 6k² + 7k + 2 = (2k+1)(3k+2)`, so
`zzWindowSum M + (1 / 6) * (1 / (M + 1/6) - 1 / (K + 1/6)) ≤ zzWindowSum K`. -/
theorem zzWindowSum_ge_of_telescoping (M K : ℕ) (hM : 1 ≤ M) (hMK : M ≤ K) :
    zzWindowSum M + (1 / 6 : ℝ) * (1 / ((M : ℝ) + 1 / 6) - 1 / ((K : ℝ) + 1 / 6)) ≤
      zzWindowSum K := by
  rw [zzWindowSum_eq_sum_inv, zzWindowSum_eq_sum_inv]
  have hsplit : ∑ k ∈ Finset.range K, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ)) =
      (∑ k ∈ Finset.range M, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ))) +
      ∑ k ∈ Finset.Ico M K, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ)) := by
    rw [Finset.sum_range_add_sum_Ico _ hMK]
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.Ico M K,
      (1 / 6 : ℝ) * (1 / ((k : ℝ) + 1 / 6) - 1 / (((k + 1 : ℕ) : ℝ) + 1 / 6)) ≤
        (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hd1 : (0 : ℝ) < (k : ℝ) + 1 / 6 := by linarith
    have hd2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 / 6 := by push_cast; linarith
    have hd3 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ) := by positivity
    have hdiff : (1 / 6 : ℝ) * (1 / ((k : ℝ) + 1 / 6) - 1 / (((k + 1 : ℕ) : ℝ) + 1 / 6)) =
        (1 : ℝ) / (6 * ((k : ℝ) + 1 / 6) * (((k + 1 : ℕ) : ℝ) + 1 / 6)) := by
      field_simp [hd1.ne', hd2.ne']
      push_cast
      ring
    rw [hdiff, one_div_le_one_div (by positivity) hd3]
    push_cast
    nlinarith
  have htele : ∑ k ∈ Finset.Ico M K,
        (1 / 6 : ℝ) * (1 / ((k : ℝ) + 1 / 6) - 1 / (((k + 1 : ℕ) : ℝ) + 1 / 6)) =
      (1 / 6 : ℝ) * (1 / ((M : ℝ) + 1 / 6) - 1 / ((K : ℝ) + 1 / 6)) := by
    rw [← Finset.mul_sum]
    congr 1
    have hs := Finset.sum_Ico_sub (fun k : ℕ => -(1 : ℝ) / ((k : ℝ) + 1 / 6)) hMK
    calc ∑ k ∈ Finset.Ico M K, (1 / ((k : ℝ) + 1 / 6) - 1 / (((k + 1 : ℕ) : ℝ) + 1 / 6))
        = ∑ k ∈ Finset.Ico M K, (-(1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1 / 6) -
            (-(1 : ℝ) / ((k : ℝ) + 1 / 6))) := by
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = -(1 : ℝ) / ((K : ℝ) + 1 / 6) - (-(1 : ℝ) / ((M : ℝ) + 1 / 6)) := hs
      _ = 1 / ((M : ℝ) + 1 / 6) - 1 / ((K : ℝ) + 1 / 6) := by ring
  have hsum_le := Finset.sum_le_sum hterm
  rw [htele] at hsum_le
  linarith

/-- **Telescoping Upper Bound on `zzWindowSum K` (`∀ M ≤ K`):**
For every `k : ℕ`, `6 (k + 1/12)(k + 13/12) = 6k² + 7k + 13/24 < 6k² + 7k + 2 = (2k+1)(3k+2)`, so
`zzWindowSum K ≤ zzWindowSum M + (1 / 6) * (1 / (M + 1/12) - 1 / (K + 1/12))`. -/
theorem zzWindowSum_le_of_telescoping (M K : ℕ) (hMK : M ≤ K) :
    zzWindowSum K ≤
      zzWindowSum M + (1 / 6 : ℝ) * (1 / ((M : ℝ) + 1 / 12) - 1 / ((K : ℝ) + 1 / 12)) := by
  rw [zzWindowSum_eq_sum_inv, zzWindowSum_eq_sum_inv]
  have hsplit : ∑ k ∈ Finset.range K, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ)) =
      (∑ k ∈ Finset.range M, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ))) +
      ∑ k ∈ Finset.Ico M K, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ)) := by
    rw [Finset.sum_range_add_sum_Ico _ hMK]
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.Ico M K,
      (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ)) ≤
        (1 / 6 : ℝ) * (1 / ((k : ℝ) + 1 / 12) - 1 / (((k + 1 : ℕ) : ℝ) + 1 / 12)) := by
    intro k _
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd1 : (0 : ℝ) < (k : ℝ) + 1 / 12 := by linarith
    have hd2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 / 12 := by push_cast; linarith
    have hd3 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * ((3 * k + 2 : ℕ) : ℝ) := by positivity
    have hdiff : (1 / 6 : ℝ) * (1 / ((k : ℝ) + 1 / 12) - 1 / (((k + 1 : ℕ) : ℝ) + 1 / 12)) =
        (1 : ℝ) / (6 * ((k : ℝ) + 1 / 12) * (((k + 1 : ℕ) : ℝ) + 1 / 12)) := by
      field_simp [hd1.ne', hd2.ne']
      push_cast
      ring
    rw [hdiff, one_div_le_one_div hd3 (by positivity)]
    push_cast
    nlinarith
  have htele : ∑ k ∈ Finset.Ico M K,
        (1 / 6 : ℝ) * (1 / ((k : ℝ) + 1 / 12) - 1 / (((k + 1 : ℕ) : ℝ) + 1 / 12)) =
      (1 / 6 : ℝ) * (1 / ((M : ℝ) + 1 / 12) - 1 / ((K : ℝ) + 1 / 12)) := by
    rw [← Finset.mul_sum]
    congr 1
    have hs := Finset.sum_Ico_sub (fun k : ℕ => -(1 : ℝ) / ((k : ℝ) + 1 / 12)) hMK
    calc ∑ k ∈ Finset.Ico M K, (1 / ((k : ℝ) + 1 / 12) - 1 / (((k + 1 : ℕ) : ℝ) + 1 / 12))
        = ∑ k ∈ Finset.Ico M K, (-(1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1 / 12) -
            (-(1 : ℝ) / ((k : ℝ) + 1 / 12))) := by
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = -(1 : ℝ) / ((K : ℝ) + 1 / 12) - (-(1 : ℝ) / ((M : ℝ) + 1 / 12)) := hs
      _ = 1 / ((M : ℝ) + 1 / 12) - 1 / ((K : ℝ) + 1 / 12) := by ring
  have hsum_le := Finset.sum_le_sum hterm
  rw [htele] at hsum_le
  linarith

/-- Universal upper bound `zzWindowSum K < 17 / 26` (`≈ 0.65385`) for EVERY `K : ℕ`. -/
theorem zzWindowSum_lt_17_div_26 (K : ℕ) : zzWindowSum K < (17 : ℝ) / 26 := by
  by_cases hK : K = 0
  · subst hK; rw [zzWindowSum_zero]; norm_num
  · have h1K : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    have hle := zzWindowSum_le_of_telescoping 1 K h1K
    rw [zzWindowSum_one] at hle
    have hpos : (0 : ℝ) < 1 / ((K : ℝ) + 1 / 12) := by positivity
    push_cast at hle
    linarith

/-- Exact 15-term prefix evaluation: `634229 / 1000000 < zzWindowSum 15`. -/
theorem zzWindowSum_15_gt : (634229 : ℝ) / 1000000 < zzWindowSum 15 := by
  rw [zzWindowSum_eq_sum_inv]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Certified symbolic lower bound `6452 / 10000 < zzWindowSum K` for ALL `K ≥ 10000`
(computed symbolically from the 15-term prefix + telescoping tail without unfolding `Finset.range K`). -/
theorem zzWindowSum_gt_of_ge_10000 {K : ℕ} (hK : 10000 ≤ K) :
    (6452 : ℝ) / 10000 < zzWindowSum K := by
  have htele := zzWindowSum_ge_of_telescoping 15 K (by norm_num) (by omega)
  have h15 := zzWindowSum_15_gt
  have hKR : (10000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hinv_le : (1 : ℝ) / ((K : ℝ) + 1 / 6) ≤ (1 : ℝ) / ((10000 : ℝ) + 1 / 6) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  push_cast at htele
  generalize zzWindowSum 15 = w15 at htele h15
  generalize zzWindowSum K = wK at htele ⊢
  linarith

/-! ## Section 5: Headline Irrationality Measures (`< 8`, `< 15/2`, `< 711/100`, `< 1421/200`) -/

/-- Certified `K = 1` exponent bound: `zzExponent 1 < 8` (`≈ 7.6918 < 8`). -/
theorem zzExponent_1_lt_8 : zzExponent 1 < (8 : ℝ) := by
  unfold zzExponent zzLcmExp
  rw [zzWindowSum_one]
  have hlogB := log_21852_lt
  have hnegRho := neg_log_2947_div_100000_gt
  have hln2 := Real.log_two_gt_d9
  have hτ : 0 < -Real.log ((2947 : ℝ) / 100000) - (4 - (1 : ℝ) / 2 - (5 : ℝ) / 2 * Real.log 2) := by
    linarith
  rw [show (8 : ℝ) = 1 + 7 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
  linarith

/-- **PRE-REGISTERED TARGET `T_R5_pi_mu_lt_8` (`K = 1` Window):**
`¬ LiouvilleWith (8 : ℝ) Real.pi` (`C1`+`C2`+`C4`-clean). -/
theorem zz_not_liouvilleWith_8_pi : ¬ LiouvilleWith (8 : ℝ) Real.pi := by
  have hln2_lo := Real.log_two_gt_d9
  have hln2_hi := Real.log_two_lt_d9
  have hlogB := log_21852_gt
  have hnegRho := neg_log_2947_div_100000_gt
  have hσ0 : 0 < Real.log 21852 + zzLcmExp 1 := by
    unfold zzLcmExp; rw [zzWindowSum_one]; linarith
  have hτ0 : zzLcmExp 1 < -Real.log ((2947 : ℝ) / 100000) := by
    unfold zzLcmExp; rw [zzWindowSum_one]; linarith
  exact zz_weakPnt_not_liouvilleWith_of_K 1 hσ0 hτ0 zzExponent_1_lt_8

/-- Certified `K = 3` exponent bound: `zzExponent 3 < 15 / 2` (`≈ 7.3105 < 7.5`). -/
theorem zzExponent_3_lt_15_div_2 : zzExponent 3 < (15 : ℝ) / 2 := by
  unfold zzExponent zzLcmExp
  rw [zzWindowSum_three]
  have hlogB := log_21852_lt
  have hnegRho := neg_log_2947_div_100000_gt
  have hln2 := Real.log_two_gt_d9
  have hτ : 0 < -Real.log ((2947 : ℝ) / 100000) - (4 - (71 : ℝ) / 120 - (5 : ℝ) / 2 * Real.log 2) := by
    linarith
  rw [show (15 : ℝ) / 2 = 1 + 13 / 2 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
  linarith

/-- **Tier-2b Milestone (`K = 3` Windows):**
`¬ LiouvilleWith ((15 : ℝ) / 2) Real.pi` (`C1`+`C2`+`C4`-clean). -/
theorem zz_not_liouvilleWith_15_div_2_pi : ¬ LiouvilleWith ((15 : ℝ) / 2) Real.pi := by
  have hln2_lo := Real.log_two_gt_d9
  have hln2_hi := Real.log_two_lt_d9
  have hlogB := log_21852_gt
  have hnegRho := neg_log_2947_div_100000_gt
  have hσ0 : 0 < Real.log 21852 + zzLcmExp 3 := by
    unfold zzLcmExp; rw [zzWindowSum_three]; linarith
  have hτ0 : zzLcmExp 3 < -Real.log ((2947 : ℝ) / 100000) := by
    unfold zzLcmExp; rw [zzWindowSum_three]; linarith
  exact zz_weakPnt_not_liouvilleWith_of_K 3 hσ0 hτ0 zzExponent_3_lt_15_div_2

/-- Certified `∀ K ≥ 10000` exponent bound: `zzExponent K < 1421 / 200` (`7.10493 < 7.105`). -/
theorem zzExponent_lt_1421_div_200_of_ge {K : ℕ} (hK : 10000 ≤ K) :
    zzExponent K < (1421 : ℝ) / 200 := by
  unfold zzExponent zzLcmExp
  have hW := zzWindowSum_gt_of_ge_10000 hK
  have hlogB := log_21852_lt
  have hnegRho := neg_log_2947_div_100000_gt
  have hln2 := Real.log_two_gt_d9
  generalize zzWindowSum K = wK at hW ⊢
  have hτ : 0 < -Real.log ((2947 : ℝ) / 100000) - (4 - wK - (5 : ℝ) / 2 * Real.log 2) := by
    linarith
  rw [show (1421 : ℝ) / 200 = 1 + 1221 / 200 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
  linarith

/-- Certified `∀ K ≥ 10000` exponent bound: `zzExponent K < 711 / 100` (`7.10493 < 7.11`). -/
theorem zzExponent_lt_711_div_100_of_ge {K : ℕ} (hK : 10000 ≤ K) :
    zzExponent K < (711 : ℝ) / 100 :=
  lt_trans (zzExponent_lt_1421_div_200_of_ge hK) (by norm_num)

/-- General `∀ K ≥ 10000` `¬ LiouvilleWith p Real.pi` dispatcher for any `p > zzExponent K`. -/
theorem zz_not_liouvilleWith_of_ge_10000 {K : ℕ} (hK : 10000 ≤ K) {p : ℝ}
    (hp : zzExponent K < p) : ¬ LiouvilleWith p Real.pi := by
  have hW_lo := zzWindowSum_gt_of_ge_10000 hK
  have hW_hi := zzWindowSum_lt_17_div_26 K
  have hln2_lo := Real.log_two_gt_d9
  have hln2_hi := Real.log_two_lt_d9
  have hlogB := log_21852_gt
  have hnegRho := neg_log_2947_div_100000_gt
  have hσ0 : 0 < Real.log 21852 + zzLcmExp K := by
    unfold zzLcmExp
    generalize zzWindowSum K = wK at hW_hi ⊢
    linarith
  have hτ0 : zzLcmExp K < -Real.log ((2947 : ℝ) / 100000) := by
    unfold zzLcmExp
    generalize zzWindowSum K = wK at hW_lo ⊢
    linarith
  exact zz_weakPnt_not_liouvilleWith_of_K K hσ0 hτ0 hp

/-- **BONUS RECORD-TIGHTENING HEADLINE (`K = 10000` Windows, `μ(π) < 7.105`):**
`¬ LiouvilleWith ((1421 : ℝ) / 200) Real.pi` (`C1`+`C2`+`C4`-clean, within `0.0018` of
Zeilberger–Zudilin's `2020` `ZZ(2, 2, 3)` record `7.103205...`). -/
theorem zz_not_liouvilleWith_1421_div_200_pi : ¬ LiouvilleWith ((1421 : ℝ) / 200) Real.pi := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 10000 ≤ K := ⟨10000, le_rfl⟩
  exact zz_not_liouvilleWith_of_ge_10000 hK (zzExponent_lt_1421_div_200_of_ge hK)

/-- **PRE-REGISTERED TARGET `T_R5_pi_mu_lt_711_div_100` (`K = 10000` Windows):**
`¬ LiouvilleWith ((711 : ℝ) / 100) Real.pi` (`C1`+`C2`+`C4`-clean). -/
theorem zz_not_liouvilleWith_711_div_100_pi : ¬ LiouvilleWith ((711 : ℝ) / 100) Real.pi := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 10000 ≤ K := ⟨10000, le_rfl⟩
  exact zz_not_liouvilleWith_of_ge_10000 hK (zzExponent_lt_711_div_100_of_ge hK)

/-- Non-Liouville corollary from `ZZ(2, 2, 3)` (`0` `irrational_pi`, `0` `hasSum_zeta_two`). -/
theorem zz_not_liouville_pi : ¬ Liouville Real.pi :=
  not_liouville_of_not_liouvilleWith zz_not_liouvilleWith_711_div_100_pi

/-! ## Section 6: O3 Hypothesis-Necessity & Sharpness Witnesses + Master Package -/

/-- **O3 Witness 1 (Necessity of Prime-Window Sieving `K ≥ 1` to Beat `8`):**
Without prime-window removal (`K = 0`), the `ZZ(2, 2, 3)` exponent satisfies
`107 / 10 < zzExponent 0` (`10.7503 < zzExponent 0`), so window-free `ZZ(2, 2, 3)` CANNOT beat `8`
(or even `10.7`)! -/
theorem o3_zz_window_free_exceeds_107_div_10_and_8 :
    (107 : ℝ) / 10 < zzExponent 0 ∧ (8 : ℝ) < zzExponent 0 := by
  have h107 : (107 : ℝ) / 10 < zzExponent 0 := by
    unfold zzExponent zzLcmExp
    rw [zzWindowSum_zero]
    have hlogB := log_21852_gt
    have hnegRho_lo := neg_log_2947_div_100000_gt
    have hnegRho_hi := neg_log_2947_div_100000_lt
    have hln2_lo := Real.log_two_gt_d9
    have hln2_hi := Real.log_two_lt_d9
    have hτ : 0 < -Real.log ((2947 : ℝ) / 100000) - (4 - 0 - (5 : ℝ) / 2 * Real.log 2) := by
      linarith
    rw [show (107 : ℝ) / 10 = 1 + 97 / 10 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
    linarith
  exact ⟨h107, lt_trans (by norm_num) h107⟩

/-- **O3 Witness 2 (Single-Window `K = 1` Enclosure & Necessity of `K ≥ 2` for `< 15 / 2`):**
`15 / 2 < zzExponent 1 < 8` (`7.6915 < zzExponent 1 < 8`). -/
theorem o3_zz_k1_beats_8_exceeds_15_div_2 :
    (15 : ℝ) / 2 < zzExponent 1 ∧ zzExponent 1 < (8 : ℝ) := by
  refine ⟨?_, zzExponent_1_lt_8⟩
  unfold zzExponent zzLcmExp
  rw [zzWindowSum_one]
  have hlogB := log_21852_gt
  have hnegRho_lo := neg_log_2947_div_100000_gt
  have hnegRho_hi := neg_log_2947_div_100000_lt
  have hln2_lo := Real.log_two_gt_d9
  have hln2_hi := Real.log_two_lt_d9
  have hτ : 0 < -Real.log ((2947 : ℝ) / 100000) - (4 - (1 : ℝ) / 2 - (5 : ℝ) / 2 * Real.log 2) := by
    linarith
  rw [show (15 : ℝ) / 2 = 1 + 13 / 2 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
  linarith

/-- **O3 Witness 3 (Necessity of Deep Multi-Window Sieving `k ≥ 3` to Reach `< 7.11`):**
At `K = 3`, `73 / 10 < zzExponent 3 < 15 / 2` (`7.3102 < zzExponent 3 < 7.5`), so `K = 3` cannot
reach `711 / 100 = 7.11`. -/
theorem o3_zz_k3_beats_15_div_2_exceeds_711_div_100 :
    (73 : ℝ) / 10 < zzExponent 3 ∧ (711 : ℝ) / 100 < zzExponent 3 ∧ zzExponent 3 < (15 : ℝ) / 2 := by
  have h73 : (73 : ℝ) / 10 < zzExponent 3 := by
    unfold zzExponent zzLcmExp
    rw [zzWindowSum_three]
    have hlogB := log_21852_gt
    have hnegRho_lo := neg_log_2947_div_100000_gt
    have hnegRho_hi := neg_log_2947_div_100000_lt
    have hln2_lo := Real.log_two_gt_d9
    have hln2_hi := Real.log_two_lt_d9
    have hτ : 0 < -Real.log ((2947 : ℝ) / 100000) - (4 - (71 : ℝ) / 120 - (5 : ℝ) / 2 * Real.log 2) := by
      linarith
    rw [show (73 : ℝ) / 10 = 1 + 63 / 10 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
    linarith
  exact ⟨h73, lt_trans (by norm_num) h73, zzExponent_3_lt_15_div_2⟩

/-- **O3 Witness 4 (Necessity of `2^{⌊5n/2⌋ - 2}` `2`-Adic Cancellation Across ALL `K : ℕ`):**
For EVERY `K : ℕ`, `zzWindowSum K < 17 / 26`, and omitting the `(5 / 2) log 2` `2`-adic saving
(`L_no2 = 4 - zzWindowSum K`) leaves the denominator `-log (2947 / 100000) - L_no2` either
nonpositive or yields an exponent strictly exceeding `70 > 8`! -/
theorem o3_zz_two_adic_removal_necessary (K : ℕ) :
    zzWindowSum K < (17 : ℝ) / 26 ∧
    (∀ (_hpos : 0 < -Real.log ((2947 : ℝ) / 100000) - (4 - zzWindowSum K)),
      (70 : ℝ) < 1 + (Real.log 21852 + (4 - zzWindowSum K)) /
        (-Real.log ((2947 : ℝ) / 100000) - (4 - zzWindowSum K))) := by
  have hW := zzWindowSum_lt_17_div_26 K
  refine ⟨hW, fun hpos => ?_⟩
  have hlogB := log_21852_gt
  have hnegRho_hi := neg_log_2947_div_100000_lt
  rw [show (70 : ℝ) = 1 + 69 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hpos]
  linarith

/-- **Master `ZZ(2, 2, 3)` Stage-2 Irrationality Measure Package:**
Bundles `¬ LiouvilleWith 8 Real.pi` (`T_R5_pi_mu_lt_8`), `¬ LiouvilleWith (15 / 2) Real.pi`,
`¬ LiouvilleWith (711 / 100) Real.pi` (`T_R5_pi_mu_lt_711_div_100`), bonus record
`¬ LiouvilleWith (1421 / 200) Real.pi` (`< 7.105`), the discrete DFT circle bound
(`21852^n`), the calibrated parabola bound (`(2947 / 100000)^n`), and the O3 necessity witnesses. -/
theorem zudilin_zz_two_two_three_measure_master_package :
    ¬ LiouvilleWith (8 : ℝ) Real.pi ∧
    ¬ LiouvilleWith ((15 : ℝ) / 2) Real.pi ∧
    ¬ LiouvilleWith ((711 : ℝ) / 100) Real.pi ∧
    ¬ LiouvilleWith ((1421 : ℝ) / 200) Real.pi ∧
    ¬ Liouville Real.pi ∧
    (∀ n : ℕ, |(zzFourB n : ℝ)| ≤ ((35 : ℝ) / 24) * (21852 : ℝ) ^ n) ∧
    (∀ n : ℕ, |zzI n| ≤ ((5 : ℝ) / 3) * ((2947 : ℝ) / 100000) ^ n) ∧
    ((107 : ℝ) / 10 < zzExponent 0) ∧
    ((73 : ℝ) / 10 < zzExponent 3 ∧ zzExponent 3 < (15 : ℝ) / 2) :=
  ⟨zz_not_liouvilleWith_8_pi,
    zz_not_liouvilleWith_15_div_2_pi,
    zz_not_liouvilleWith_711_div_100_pi,
    zz_not_liouvilleWith_1421_div_200_pi,
    zz_not_liouville_pi,
    abs_zzFourB_le_21852_pow,
    abs_zzI_le_parabola,
    o3_zz_window_free_exceeds_107_div_10_and_8.1,
    ⟨o3_zz_k3_beats_15_div_2_exceeds_711_div_100.1,
      o3_zz_k3_beats_15_div_2_exceeds_711_div_100.2.2⟩⟩

end PiTower.ZudilinZzTwoTwoThreeMeasure
