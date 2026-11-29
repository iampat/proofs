import Mathlib.Analysis.Normed.Ring.InfiniteSum
import PiTower.Verified.FrozenRound5
import PiTower.Verified.HansonConstantFreeLcm
import PiTower.Verified.RiemannZetaThreeAndDstepMeasure
import PiTower.Verified.SzzbPiMeasurePntFree

/-!
# PNT-Free `SZZB(2,1,2)` Sharp Irrationality Measures (`< 10.7` & `< 10.5`) and Constant-Free `lcmUpto n * 25 ^ n ≤ 74 ^ n` (`2.96^n`)
(`PiTower.Verified.SzzbAndHansonPntFreeSharp`)

Clean-room, 100% unconditional, Prime-Number-Theorem-free (`C1`+`C2`+`C3`+`C3b`+`C4`-clean)
Lean 4 formalization proving:

1. **Part 1 — PNT-Free `SZZB(2,1,2)` Archimedean Sharpening & Pre-Registered Target `R5.pnt_free_pi_lt_107_div_10`:**
   - Discrete root-of-unity Cauchy circle bound `|(szzbFourB n : ℝ)| ≤ (5 / 3) * 183 ^ n` on
     `‖u‖ = 2 / 5` via a single-interval degree-6 nonnegative Bernstein polynomial certificate in
     `x = u.re ∈ [-2/5, 2/5]` (zero 2D contour integration, zero branch cuts).
   - Tightened 2-interval nonnegative Bernstein parabola certificate on `γ₁(y) = -(y²/4) + i y`
     (splitting `y² ∈ [0, 4]` at `17 / 7`) proving `|szzbI n| ≤ 2 * (131 / 2500) ^ n`.
   - Paired with `HansonConstantFreeLcm.lcmUpto_cast_le_149_div_50_pow` (`(149/50)^n = 2.98^n`) and
     `RiemannZetaThreeAndDstepMeasure.dstep_not_liouvilleWith` (`d = 3`), this yields
     `μ = 1 + log(183 * (149/50)²) / (-log((131/2500) * (149/50)²)) ≈ 10.664461 < 32 / 3 < 107 / 10`,
     discharging pre-registered `PiTower.FrozenRound5.T_R5_pnt_free_pi_lt_107_div_10`:
     * `szzb_pntFree_not_liouvilleWith_107_div_10_pi : ¬ LiouvilleWith ((107 : ℝ) / 10) Real.pi`
     * `szzb_pntFree_not_liouvilleWith_32_div_3_pi : ¬ LiouvilleWith ((32 : ℝ) / 3) Real.pi`
2. **Part 2 — Constant-Free `C = 1` Global `lcmUpto n * 25 ^ n ≤ 74 ^ n` (`2.96^n`) & Sub-`10.5` PNT-Free `π` Measure:**
   - Wallis central binomial bound `(3 * (n / 2) + 1) * (n.choose (n / 2)) ^ 2 ≤ 2 ^ (2 * n)` and
     3-term unimodal weighted binomial bound `2 * m.choose k * u ^ k ≤ (u + 1) ^ m`.
   - Pure-`(2, 3, 7)` weighted factorization of the 4-stage Sylvester–Chebyshev multinomial `chebMultinom n`
     at weights `(u₁, u₂, u₃, u₄) = (1, 2, 6, 27)` combined with `7 ^ 6 ≤ 2 * 3 ^ 10`,
     `2 ^ 84 ≤ 3 ^ 53`, `3 ^ 80 * 25 ^ 81 ≤ 74 ^ 81`, and the binary-splitting floating-point
     base-case verifier `checkLcmBound6144` (`n < 6144`), proving globally with `C = 1`:
     * `lcmUpto_mul_25_pow_le_74_pow : ∀ n : ℕ, lcmUpto n * 25 ^ n ≤ 74 ^ n` (`2.96^n`),
     * `lcmUpto_cast_le_74_div_25_pow : ∀ n : ℕ, (lcmUpto n : ℝ) ≤ ((74 : ℝ) / 25) ^ n`,
     * `cdtRank7Denom_mul_10_pow_le_143_pow : ∀ n : ℕ, cdtRank7Denom n * 10 ^ n ≤ 143 ^ n` (`14.3^n`),
     * `szzb_pntFree_not_liouvilleWith_105_div_10_pi : ¬ LiouvilleWith ((105 : ℝ) / 10) Real.pi`
       (`10.479958 < 10.5`).
3. **Part 3 — `O3` Sharpness & Hypothesis-Necessity Witnesses:**
   - Prime-power coprime product witnesses at `n = 61` (`(137/50)^61 < lcmUpto 61`), `n = 109`
     (`(14/5)^109 < lcmUpto 109`), and `n = 113` (`(113/40)^113 < lcmUpto 113`, base `2.825`),
     plus necessity witnesses confirming that archimedean sharpening is required for `< 10.7` and
     the `(74/25)^n` LCM bound is required for `< 10.5`.

## O5 Novelty & Literature Check (`2026-11-29`)
- **Novelty tag:** `re-formalization` as a mathematical bound on `μ(π)` (prior classical records:
  Mahler 1953 `42`, Mignotte 1974 `20`, Hata 1993 `8.02`, Salikhov 2008 `7.61`,
  Zeilberger–Zudilin 2020 `7.10`), and **`first formalization`** in Lean 4 of a Prime-Number-Theorem-free
  sub-`10.7` and sub-`10.5` irrationality measure for `π` (`¬ LiouvilleWith (107 / 10) Real.pi` and
  `¬ LiouvilleWith (105 / 10) Real.pi`) and of the constant-free `C = 1` global exponential bound
  `lcmUpto n * 25 ^ n ≤ 74 ^ n` (`(74/25)^n = 2.96^n`).
- **Evidence class:** `Lean kernel`
- **External / Human Gate:** `no`
-/

namespace PiTower.SzzbAndHansonPntFreeSharp

open Finset Filter Topology Complex
open scoped Polynomial PowerSeries
open PiTower.ArcsinDenominatorAndS6
open PiTower.HolonomyCauchyAndVandermonde
open PiTower.ChebyshevLcmBound
open PiTower.ChebyshevSubThreeLcm
open PiTower.HansonConstantFreeLcm
open PiTower.RiemannZetaThreeAndDstepMeasure
open PiTower.SzzbPiMeasurePntFree

/-! ## Section 1: Discrete Root-of-Unity Cauchy Circle Bound `|(szzbFourB n : ℝ)| ≤ (5 / 3) * 183 ^ n` -/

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

/-- Uniform tail bound for the negative-binomial partial sums on the circle `‖z‖ = r < 1`. -/
theorem norm_inv_one_sub_pow_sub_partialSum_le (K N : ℕ) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ = r) (hr1 : r < 1) :
    ‖(1 - z)⁻¹ ^ (K + 1) - ∑ k ∈ Finset.range N, (Nat.choose (K + k) k : ℂ) * z ^ k‖ ≤
      ∑' k : ℕ, (Nat.choose (K + (k + N)) (k + N) : ℝ) * r ^ (k + N) := by
  have hz1 : ‖z‖ < 1 := by linarith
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
  set M_n : ℝ := (183 * (7 / 5 : ℝ) ^ 2) ^ n
  have hMn_nn : 0 ≤ M_n := by positivity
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

/-! ## Section 2: Tightened Parabola Bound (`131 / 2500`) & Pre-Registered Target `¬ LiouvilleWith (107 / 10) Real.pi` -/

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

/-- **General PNT-Free `SZZB(2,1,2)` Bridge for Any Constant-Free `lcmUpto` Base `L`:**
Given `(lcmUpto m : ℝ) ≤ L ^ m` for all `m : ℕ` with `1 < L` and `(131 / 2500) * L ^ 2 < 1`,
any exponent `p > 1 + log (183 * L ^ 2) / (-log ((131 / 2500) * L ^ 2))` satisfies
`¬ LiouvilleWith p Real.pi`. -/
theorem szzb_pntFree_not_liouvilleWith_of_lcm_base (L p : ℝ)
    (hL1 : 1 < L)
    (hL_bound : ∀ m : ℕ, (lcmUpto m : ℝ) ≤ L ^ m)
    (hρL : ((131 : ℝ) / 2500) * L ^ 2 < 1)
    (hp : 1 + Real.log (183 * L ^ 2) / (-Real.log (((131 : ℝ) / 2500) * L ^ 2)) < p) :
    ¬ LiouvilleWith p Real.pi := by
  have hL_pos : 0 < L := by linarith
  set σ : ℝ := Real.log (183 * L ^ 2)
  set τ : ℝ := -Real.log (((131 : ℝ) / 2500) * L ^ 2)
  have hσ_pos : 0 < σ := Real.log_pos (by nlinarith)
  have hτ_pos : 0 < τ := by
    have hneg := Real.log_neg (by positivity) hρL
    linarith
  have hQ_bound : ∀ n : ℕ, |(szzbQ n : ℝ)| ≤ ((5 : ℝ) / 3) * Real.exp (σ * (n : ℝ)) := by
    intro n
    unfold szzbQ
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hexp : Real.exp (σ * (n : ℝ)) = (183 * L ^ 2) ^ n := by
      simp only [σ]
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hexp, mul_pow, ← pow_mul]
    calc (lcmUpto (2 * n) : ℝ) * |(szzbFourB n : ℝ)|
        ≤ (L ^ (2 * n)) * (((5 : ℝ) / 3) * (183 : ℝ) ^ n) :=
          mul_le_mul (hL_bound (2 * n)) (abs_szzbFourB_le_183_pow n) (abs_nonneg _) (by positivity)
      _ = ((5 : ℝ) / 3) * ((183 : ℝ) ^ n * L ^ (2 * n)) := by ring
  have hR_bound : ∀ n : ℕ,
      |(szzbQ n : ℝ) * Real.pi - (szzbP n : ℝ)| ≤ 8 * Real.exp (-τ * (n : ℝ)) := by
    intro n
    rw [szzb_cleared_linear_form, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (Nat.cast_nonneg _)]
    have hexp : Real.exp (-τ * (n : ℝ)) = (((131 : ℝ) / 2500) * L ^ 2) ^ n := by
      simp only [τ, neg_neg]
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hexp, mul_pow, ← pow_mul]
    calc 4 * (lcmUpto (2 * n) : ℝ) * |szzbI n|
        ≤ 4 * (L ^ (2 * n)) * (2 * ((131 : ℝ) / 2500) ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hL_bound (2 * n)) (by norm_num))
            (abs_szzbI_le_parabola_tight n) (abs_nonneg _) (by positivity)
      _ = 8 * (((131 : ℝ) / 2500) ^ n * L ^ (2 * n)) := by ring
  exact dstep_not_liouvilleWith (d := 3) Real.pi szzbP szzbQ szzbScaledRecC
    σ τ ((5 : ℝ) / 3) 8 p hσ_pos hτ_pos (by norm_num) (by norm_num)
    szzbScaledRecC_last_ne_zero szzbP_recurrence szzbQ_recurrence
    szzb_cleared_form_ne_zero_frequently hQ_bound hR_bound hp

/-- Sharpened PNT-free `SZZB(2,1,2)` exponent at base `149 / 50 = 2.98` (`≈ 10.664461 < 32 / 3 < 107 / 10`). -/
noncomputable def szzbPntFreeExponent149 : ℝ :=
  1 + Real.log (183 * ((149 : ℝ) / 50) ^ 2) /
    (-Real.log (((131 : ℝ) / 2500) * ((149 : ℝ) / 50) ^ 2))

/-- Certified exact rational inequality `szzbPntFreeExponent149 < 32 / 3` (`10.664461 < 10.666667`). -/
theorem szzbPntFreeExponent149_lt_32_div_3 :
    szzbPntFreeExponent149 < (32 : ℝ) / 3 := by
  have hlt : ((131 : ℝ) / 2500) * ((149 : ℝ) / 50) ^ 2 < 1 := by norm_num
  have hτ : 0 < -Real.log (((131 : ℝ) / 2500) * ((149 : ℝ) / 50) ^ 2) := by
    have hneg := Real.log_neg (by positivity) hlt
    linarith
  unfold szzbPntFreeExponent149
  rw [show (32 : ℝ) / 3 = 1 + 29 / 3 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
  have hprod :
      (183 * ((149 : ℝ) / 50) ^ 2) ^ (3 : ℕ) *
        ((((131 : ℝ) / 2500) * ((149 : ℝ) / 50) ^ 2)) ^ (29 : ℕ) < 1 := by
    norm_num
  have hlog := Real.log_neg (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Certified exact rational inequality `szzbPntFreeExponent149 < 107 / 10` (`10.664461 < 10.7`). -/
theorem szzbPntFreeExponent149_lt_107_div_10 :
    szzbPntFreeExponent149 < (107 : ℝ) / 10 :=
  lt_trans szzbPntFreeExponent149_lt_32_div_3 (by norm_num)

/-- **PNT-Free `SZZB(2,1,2)` Sub-`32/3` Irrationality Measure (`¬ LiouvilleWith (32 / 3) Real.pi`):**
Using `HansonConstantFreeLcm.lcmUpto_cast_le_149_div_50_pow` (`2.98^n`) and the sharpened
`183^n` & `(131/2500)^n` bounds (`10.664461 < 32 / 3`). -/
theorem szzb_pntFree_not_liouvilleWith_32_div_3_pi :
    ¬ LiouvilleWith ((32 : ℝ) / 3) Real.pi :=
  szzb_pntFree_not_liouvilleWith_of_lcm_base ((149 : ℝ) / 50) ((32 : ℝ) / 3)
    (by norm_num) PiTower.HansonConstantFreeLcm.lcmUpto_cast_le_149_div_50_pow
    (by norm_num) szzbPntFreeExponent149_lt_32_div_3

/-- **PART 1 HEADLINE — Discharging Pre-Registered `FrozenRound5.T_R5_pnt_free_pi_lt_107_div_10`
(`¬ LiouvilleWith (107 / 10) Real.pi`, 100% PNT-Free!):**
Kernel-defeq to `PiTower.FrozenRound5.T_R5_pnt_free_pi_lt_107_div_10`. -/
theorem szzb_pntFree_not_liouvilleWith_107_div_10_pi :
    ¬ LiouvilleWith ((107 : ℝ) / 10) Real.pi :=
  szzb_pntFree_not_liouvilleWith_of_lcm_base ((149 : ℝ) / 50) ((107 : ℝ) / 10)
    (by norm_num) PiTower.HansonConstantFreeLcm.lcmUpto_cast_le_149_div_50_pow
    (by norm_num) szzbPntFreeExponent149_lt_107_div_10

/-- Exact kernel-defeq check against `PiTower.FrozenRound5.T_R5_pnt_free_pi_lt_107_div_10`. -/
theorem frozen_T_R5_pnt_free_pi_lt_107_div_10 :
    PiTower.FrozenRound5.T_R5_pnt_free_pi_lt_107_div_10 :=
  szzb_pntFree_not_liouvilleWith_107_div_10_pi

/-! ## Section 3: Wallis Central Binomial Bound & 3-Term Weighted Binomial Inequality -/

/-- Step identity for central binomial coefficients:
`(2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k).choose k * (4 * k + 2)`. -/
theorem centralBinom_succ_mul (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k).choose k * (4 * k + 2) := by
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ (2 * k + 1) k]
  have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rwa [show 2 * k + 1 - k = k + 1 by omega] at hs
  have hstep : (2 * k + 1).choose k * (k + 1) = (2 * k).choose k * (2 * k + 1) := by
    have hpos : 0 < k.factorial * k.factorial := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega, Nat.factorial_succ k] at hc1
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at hc2
    calc (2 * k + 1).choose k * (k + 1) * (k.factorial * k.factorial)
        = (2 * k + 1).choose k * k.factorial * ((k + 1) * k.factorial) := by ring
      _ = (2 * k + 1).factorial := hc1
      _ = (2 * k + 1) * (2 * k).factorial := Nat.factorial_succ (2 * k)
      _ = (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by rw [← hc2]
      _ = (2 * k).choose k * (2 * k + 1) * (k.factorial * k.factorial) := by ring
  calc ((2 * k + 1).choose k + (2 * k + 1).choose (k + 1)) * (k + 1)
      = 2 * ((2 * k + 1).choose k * (k + 1)) := by rw [hsym]; ring
    _ = 2 * ((2 * k).choose k * (2 * k + 1)) := by rw [hstep]
    _ = (2 * k).choose k * (4 * k + 2) := by ring

/-- **Wallis Central Binomial Inequality (`(3k + 1) * C(2k, k)² ≤ 2^{4k}`):**
For every `k : ℕ`, `(3 * k + 1) * ((2 * k).choose k) ^ 2 ≤ 2 ^ (4 * k)`. -/
theorem three_mul_add_one_mul_centralBinom_sq_le (k : ℕ) :
    (3 * k + 1) * ((2 * k).choose k) ^ 2 ≤ 2 ^ (4 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < (k + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hmul := centralBinom_succ_mul k
    have hpoly : (3 * (k + 1) + 1) * (4 * k + 2) ^ 2 ≤ 16 * (3 * k + 1) * (k + 1) ^ 2 := by
      have hid : (3 * (k + 1) + 1) * (4 * k + 2) ^ 2 + 4 * k =
          16 * (3 * k + 1) * (k + 1) ^ 2 := by ring
      omega
    calc (3 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2 * (k + 1) ^ 2
        = (3 * (k + 1) + 1) * (((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2) := by ring
      _ = (3 * (k + 1) + 1) * (((2 * k).choose k * (4 * k + 2)) ^ 2) := by rw [hmul]
      _ = ((2 * k).choose k) ^ 2 * ((3 * (k + 1) + 1) * (4 * k + 2) ^ 2) := by ring
      _ ≤ ((2 * k).choose k) ^ 2 * (16 * (3 * k + 1) * (k + 1) ^ 2) :=
          Nat.mul_le_mul_left _ hpoly
      _ = 16 * ((3 * k + 1) * ((2 * k).choose k) ^ 2) * (k + 1) ^ 2 := by ring
      _ ≤ 16 * 2 ^ (4 * k) * (k + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 ih)
      _ = 2 ^ (4 * (k + 1)) * (k + 1) ^ 2 := by
          have h16 : 16 * 2 ^ (4 * k) = 2 ^ (4 * (k + 1)) := by
            rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, mul_comm]
            rfl
          rw [h16]

/-- **Universal Middle Binomial Inequality (`(3 * ⌊n/2⌋ + 1) * C(n, ⌊n/2⌋)² ≤ 2^{2n}`):**
Holds for EVERY `n : ℕ` (both even and odd). -/
theorem three_mul_half_add_one_mul_choose_half_sq_le (n : ℕ) :
    (3 * (n / 2) + 1) * (n.choose (n / 2)) ^ 2 ≤ 2 ^ (2 * n) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 2 * k / 2 = k := by omega
    rw [hk, ← mul_assoc]
    exact three_mul_add_one_mul_centralBinom_sq_le k
  · have hk : (2 * k + 1) / 2 = k := by omega
    rw [hk]
    have h2 : 2 * (2 * k + 1).choose k = (2 * (k + 1)).choose (k + 1) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.choose_succ_succ (2 * k + 1) k]
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        rwa [show 2 * k + 1 - k = k + 1 by omega] at hs
      rw [hsym, two_mul]
    have hmain := three_mul_add_one_mul_centralBinom_sq_le (k + 1)
    have hle : 4 * ((3 * k + 1) * ((2 * k + 1).choose k) ^ 2) ≤ 4 * 2 ^ (2 * (2 * k + 1)) := by
      calc 4 * ((3 * k + 1) * ((2 * k + 1).choose k) ^ 2)
          ≤ 4 * ((3 * (k + 1) + 1) * ((2 * k + 1).choose k) ^ 2) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))
        _ = (3 * (k + 1) + 1) * (2 * (2 * k + 1).choose k) ^ 2 := by ring
        _ = (3 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2 := by rw [h2]
        _ ≤ 2 ^ (4 * (k + 1)) := hmain
        _ = 4 * 2 ^ (2 * (2 * k + 1)) := by
            rw [show 4 * (k + 1) = 2 * (2 * k + 1) + 2 by omega, pow_add, mul_comm]
            rfl
    exact Nat.le_of_mul_le_mul_left hle (by decide)

/-- Corollary for `n ≥ 5462`: `(n.choose (n / 2)) ^ 2 * 2 ^ 13 ≤ 2 ^ (2 * n)`. -/
theorem choose_half_sq_mul_two_pow_13_le {n : ℕ} (hn : 5462 ≤ n) :
    (n.choose (n / 2)) ^ 2 * 2 ^ 13 ≤ 2 ^ (2 * n) := by
  have h13 : 2 ^ 13 ≤ 3 * (n / 2) + 1 := by omega
  calc (n.choose (n / 2)) ^ 2 * 2 ^ 13
      = 2 ^ 13 * (n.choose (n / 2)) ^ 2 := mul_comm _ _
    _ ≤ (3 * (n / 2) + 1) * (n.choose (n / 2)) ^ 2 := Nat.mul_le_mul_right _ h13
    _ ≤ 2 ^ (2 * n) := three_mul_half_add_one_mul_choose_half_sq_le n

/-- **3-Term Weighted Binomial Inequality (`2 * C(m, k) * u^k ≤ (u + 1)^m`):**
Whenever `1 ≤ k < m`, `k + 1 ≤ 2 * u * (m - k)`, and `u * (m - k + 1) ≤ 2 * k`,
summing the three terms `i ∈ {k - 1, k, k + 1}` of `(u + 1)^m` yields
`2 * (m.choose k * u ^ k) ≤ (u + 1) ^ m`. -/
theorem two_mul_choose_mul_pow_le_add_one_pow {m k u : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m)
    (hright : k + 1 ≤ 2 * u * (m - k))
    (hleft : u * (m - k + 1) ≤ 2 * k) :
    2 * (m.choose k * u ^ k) ≤ (u + 1) ^ m := by
  have hu_pos : 0 < u := by
    rcases eq_or_ne u 0 with rfl | hne
    · simp at hright
    · omega
  set f : ℕ → ℕ := fun i => u ^ i * 1 ^ (m - i) * m.choose i
  have hsub : ({k - 1, k, k + 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl | rfl <;> omega
  have hsum_le : f (k - 1) + f k + f (k + 1) ≤ (u + 1) ^ m := by
    rw [add_pow]
    have h3 : ∑ i ∈ ({k - 1, k, k + 1} : Finset ℕ), f i = f (k - 1) + f k + f (k + 1) := by
      have hne1 : k - 1 ∉ ({k, k + 1} : Finset ℕ) := by simp; omega
      have hne2 : k ∉ ({k + 1} : Finset ℕ) := by simp
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton, add_assoc]
    rw [← h3]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => Nat.zero_le (f i)
  have hfk : ∀ i, f i = m.choose i * u ^ i := fun i => by simp [f, mul_comm]
  rw [hfk (k - 1), hfk k, hfk (k + 1)] at hsum_le
  -- Right neighbor bound: m.choose k * u^k ≤ 2 * (m.choose (k + 1) * u^(k + 1))
  have hr_step : m.choose k * u ^ k ≤ 2 * (m.choose (k + 1) * u ^ (k + 1)) := by
    have hch := Nat.choose_succ_right_eq m k
    have hmul : (m.choose k * u ^ k) * (k + 1) ≤
        (2 * (m.choose (k + 1) * u ^ (k + 1))) * (k + 1) := by
      calc (m.choose k * u ^ k) * (k + 1)
          ≤ (m.choose k * u ^ k) * (2 * u * (m - k)) := Nat.mul_le_mul_left _ hright
        _ = 2 * (m.choose k * (m - k)) * u ^ (k + 1) := by rw [pow_succ]; ring
        _ = 2 * (m.choose (k + 1) * (k + 1)) * u ^ (k + 1) := by rw [hch]
        _ = (2 * (m.choose (k + 1) * u ^ (k + 1))) * (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
  -- Left neighbor bound: m.choose k * u^k ≤ 2 * (m.choose (k - 1) * u^(k - 1))
  have hl_step : m.choose k * u ^ k ≤ 2 * (m.choose (k - 1) * u ^ (k - 1)) := by
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hmk_eq : m - (k - 1) = m - k + 1 := by omega
    have hch := Nat.choose_succ_right_eq m (k - 1)
    rw [hk_eq, hmk_eq] at hch
    have hpos : 0 < u * (m - k + 1) := Nat.mul_pos hu_pos (by omega)
    have hmul : (m.choose k * u ^ k) * (u * (m - k + 1)) ≤
        (2 * (m.choose (k - 1) * u ^ (k - 1))) * (u * (m - k + 1)) := by
      calc (m.choose k * u ^ k) * (u * (m - k + 1))
          ≤ (m.choose k * u ^ k) * (2 * k) := Nat.mul_le_mul_left _ hleft
        _ = 2 * (m.choose k * k) * u ^ (k - 1 + 1) := by rw [hk_eq]; ring
        _ = 2 * (m.choose (k - 1) * (m - k + 1)) * (u ^ (k - 1) * u) := by
            rw [← hch, pow_succ]
        _ = (2 * (m.choose (k - 1) * u ^ (k - 1))) * (u * (m - k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos
  omega

/-! ## Section 4: Pure-`(2, 3, 7)` Bound on `chebMultinom n` & Global `lcmUpto n * 25 ^ n ≤ 74 ^ n` -/

/-- `(u = 6)` specialization of the 3-term weighted binomial inequality in pure powers of `2, 3, 7`:
`2 * m.choose k * 2 ^ k * 3 ^ k ≤ 7 ^ m`. -/
theorem two_mul_choose_mul_six_pow_le_seven_pow {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m)
    (hright : k + 1 ≤ 12 * (m - k))
    (hleft : 6 * (m - k + 1) ≤ 2 * k) :
    2 * m.choose k * 2 ^ k * 3 ^ k ≤ 7 ^ m := by
  have h := two_mul_choose_mul_pow_le_add_one_pow (u := 6) hk1 hkm
    (by simpa [mul_assoc] using hright) hleft
  have h6 : (6 : ℕ) ^ k = 2 ^ k * 3 ^ k := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, mul_pow]
  have h7 : (6 + 1 : ℕ) ^ m = 7 ^ m := rfl
  rw [h6, h7] at h
  linarith

/-- `(u = 27)` specialization of the 3-term weighted binomial inequality in pure powers of `2, 3, 7`:
`2 * m.choose k * 3 ^ (3 * k) ≤ 2 ^ (2 * m) * 7 ^ m` (since `27 = 3^3` and `27 + 1 = 28 = 2^2 * 7`). -/
theorem two_mul_choose_mul_three_pow_three_le_two_pow_two_mul_seven_pow {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m)
    (hright : k + 1 ≤ 54 * (m - k))
    (hleft : 27 * (m - k + 1) ≤ 2 * k) :
    2 * m.choose k * 3 ^ (3 * k) ≤ 2 ^ (2 * m) * 7 ^ m := by
  have h := two_mul_choose_mul_pow_le_add_one_pow (u := 27) hk1 hkm
    (by simpa [mul_assoc] using hright) hleft
  have h27 : (27 : ℕ) ^ k = 3 ^ (3 * k) := by rw [pow_mul]; norm_num
  have h28 : (27 + 1 : ℕ) ^ m = 2 ^ (2 * m) * 7 ^ m := by
    rw [pow_mul, ← mul_pow]; norm_num
  rw [h27, h28] at h
  linarith

/-- Mod-42 linear enclosure of `m4 = n - n / 2 - n / 3 - n / 7` (contains no `/ 43`, so `omega`
runs over `lcm(2, 3, 7) = 42` in `< 1 ms`). -/
theorem cheb_m4_mod42_bounds (n : ℕ) :
    n ≤ 42 * (n - n / 2 - n / 3 - n / 7) ∧
    42 * (n - n / 2 - n / 3 - n / 7) ≤ n + 85 := by
  omega

/-- Decoupled quotient inequality `n / 7 + 3 * (n / 43) ≤ n - n / 2`. -/
theorem div_seven_add_three_mul_div_43_le (n : ℕ) :
    n / 7 + 3 * (n / 43) ≤ n - n / 2 := by
  have h1 : n / 7 + n / 3 ≤ n - n / 2 := by omega
  have h2 : 3 * (n / 43) ≤ n / 3 := by omega
  exact le_trans (Nat.add_le_add_left h2 (n / 7)) h1

/-- **Sharpened Pure-`(2, 3, 7)` Square Upper Bound on `chebMultinom n` (`n ≥ 6106`):**
Combining the Wallis central binomial bound (`2^13`) on Factor 1 and the 3-term binomial bound (`2^2`)
on each of Factors 2 (`u₂ = 2`), 3 (`u₃ = 6`), and 4 (`u₄ = 27`) yields:
`(chebMultinom n) ^ 2 * 2 ^ 19 ≤
  (2 ^ (3 * n - 2 * (n / 2) - 3 * (n / 3) - 3 * (n / 7)) *
   3 ^ (n - n / 2 - n / 7 - 3 * (n / 43)) *
   7 ^ (2 * (n - n / 2 - n / 3) - n / 7)) ^ 2`. -/
theorem chebMultinom_sq_mul_two_pow_19_le {n : ℕ} (hn : 6106 ≤ n) :
    (chebMultinom n) ^ 2 * 2 ^ 19 ≤
      (2 ^ (3 * n - 2 * (n / 2) - 3 * (n / 3) - 3 * (n / 7)) *
        3 ^ (n - n / 2 - n / 7 - 3 * (n / 43)) *
        7 ^ (2 * (n - n / 2 - n / 3) - n / 7)) ^ 2 := by
  have h1 : (n.choose (n / 2)) ^ 2 * 2 ^ 13 ≤ (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2]
    exact choose_half_sq_mul_two_pow_13_le (by omega)
  have h2 : 2 * ((n - n / 2).choose (n / 3) * 2 ^ (n / 3)) ≤ 3 ^ (n - n / 2) :=
    two_mul_choose_mul_pow_le_add_one_pow (u := 2) (by omega) (by omega) (by omega) (by omega)
  have h3 : 2 * (n - n / 2 - n / 3).choose (n / 7) * 2 ^ (n / 7) * 3 ^ (n / 7) ≤
      7 ^ (n - n / 2 - n / 3) :=
    two_mul_choose_mul_six_pow_le_seven_pow (by omega) (by omega) (by omega) (by omega)
  have hm4 := cheb_m4_mod42_bounds n
  have h4 : 2 * (n - n / 2 - n / 3 - n / 7).choose (n / 43) * 3 ^ (3 * (n / 43)) ≤
      2 ^ (2 * (n - n / 2 - n / 3 - n / 7)) * 7 ^ (n - n / 2 - n / 3 - n / 7) := by
    generalize n - n / 2 - n / 3 - n / 7 = m4 at hm4 ⊢
    exact two_mul_choose_mul_three_pow_three_le_two_pow_two_mul_seven_pow
      (by omega) (by omega) (by omega) (by omega)
  set c1 := n.choose (n / 2)
  set c2 := (n - n / 2).choose (n / 3)
  set c3 := (n - n / 2 - n / 3).choose (n / 7)
  set c4 := (n - n / 2 - n / 3 - n / 7).choose (n / 43)
  have hprod234 :
      2 ^ 3 * (c2 * c3 * c4 * 2 ^ (n / 3 + n / 7) * 3 ^ (n / 7 + 3 * (n / 43))) ≤
      2 ^ (2 * (n - n / 2 - n / 3 - n / 7)) *
        3 ^ (n - n / 2) *
        7 ^ (2 * (n - n / 2 - n / 3) - n / 7) := by
    calc 2 ^ 3 * (c2 * c3 * c4 * 2 ^ (n / 3 + n / 7) * 3 ^ (n / 7 + 3 * (n / 43)))
        = (2 * (c2 * 2 ^ (n / 3))) *
          (2 * c3 * 2 ^ (n / 7) * 3 ^ (n / 7)) *
          (2 * c4 * 3 ^ (3 * (n / 43))) := by
            simp only [pow_add]; ring
      _ ≤ 3 ^ (n - n / 2) *
          7 ^ (n - n / 2 - n / 3) *
          (2 ^ (2 * (n - n / 2 - n / 3 - n / 7)) * 7 ^ (n - n / 2 - n / 3 - n / 7)) :=
            Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4
      _ = 2 ^ (2 * (n - n / 2 - n / 3 - n / 7)) *
          3 ^ (n - n / 2) *
          (7 ^ (n - n / 2 - n / 3) * 7 ^ (n - n / 2 - n / 3 - n / 7)) := by ring
      _ = 2 ^ (2 * (n - n / 2 - n / 3 - n / 7)) *
          3 ^ (n - n / 2) *
          7 ^ (2 * (n - n / 2 - n / 3) - n / 7) := by
            rw [← pow_add]
            congr 2
            omega
  set E2 := n / 3 + n / 7
  set E3 := n / 7 + 3 * (n / 43)
  set b2 := 3 * n - 2 * (n / 2) - 3 * (n / 3) - 3 * (n / 7)
  set b3 := n - n / 2 - n / 7 - 3 * (n / 43)
  set b7 := 2 * (n - n / 2 - n / 3) - n / 7
  have hb2_split : 2 ^ n * 2 ^ (2 * (n - n / 2 - n / 3 - n / 7)) = 2 ^ b2 * 2 ^ E2 := by
    simp only [← pow_add, b2, E2]
    congr 1
    omega
  have hb3_split : 3 ^ (n - n / 2) = 3 ^ b3 * 3 ^ E3 := by
    have h43 : E3 ≤ n - n / 2 := div_seven_add_three_mul_div_43_le n
    have hb3_add : b3 + E3 = n - n / 2 := by
      change (n - n / 2 - n / 7 - 3 * (n / 43)) + (n / 7 + 3 * (n / 43)) = n - n / 2
      rw [Nat.sub_sub, Nat.sub_add_cancel h43]
    rw [← pow_add, hb3_add]
  have hmul_sq :
      ((chebMultinom n) ^ 2 * 2 ^ 19) * (2 ^ E2 * 3 ^ E3) ^ 2 ≤
      (2 ^ b2 * 3 ^ b3 * 7 ^ b7) ^ 2 * (2 ^ E2 * 3 ^ E3) ^ 2 := by
    calc ((chebMultinom n) ^ 2 * 2 ^ 19) * (2 ^ E2 * 3 ^ E3) ^ 2
        = (c1 ^ 2 * 2 ^ 13) *
          (2 ^ 3 * (c2 * c3 * c4 * 2 ^ E2 * 3 ^ E3)) ^ 2 := by
            unfold chebMultinom
            change ((c1 * c2 * c3 * c4) ^ 2 * 2 ^ 19) * (2 ^ E2 * 3 ^ E3) ^ 2 = _
            ring
      _ ≤ (2 ^ n) ^ 2 *
          (2 ^ (2 * (n - n / 2 - n / 3 - n / 7)) * 3 ^ (n - n / 2) * 7 ^ b7) ^ 2 :=
            Nat.mul_le_mul h1 (Nat.pow_le_pow_left hprod234 2)
      _ = ((2 ^ n * 2 ^ (2 * (n - n / 2 - n / 3 - n / 7))) * 3 ^ (n - n / 2) * 7 ^ b7) ^ 2 := by
            ring
      _ = ((2 ^ b2 * 2 ^ E2) * (3 ^ b3 * 3 ^ E3) * 7 ^ b7) ^ 2 := by
            rw [hb2_split, hb3_split]
      _ = (2 ^ b2 * 3 ^ b3 * 7 ^ b7) ^ 2 * (2 ^ E2 * 3 ^ E3) ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul_sq (by positivity)

/-- Cancel `2 ^ 19` into the exponent of `2`: for `n ≥ 6106`,
`(chebMultinom n) ^ 2 ≤ 2 ^ (2 * b2 - 19) * 3 ^ (2 * b3) * 7 ^ (2 * b7)`. -/
theorem chebMultinom_sq_le_two_three_seven {n : ℕ} (hn : 6106 ≤ n) :
    let b2 := 3 * n - 2 * (n / 2) - 3 * (n / 3) - 3 * (n / 7)
    let b3 := n - n / 2 - n / 7 - 3 * (n / 43)
    let b7 := 2 * (n - n / 2 - n / 3) - n / 7
    (chebMultinom n) ^ 2 ≤ 2 ^ (2 * b2 - 19) * 3 ^ (2 * b3) * 7 ^ (2 * b7) := by
  intro b2 b3 b7
  have hmain := chebMultinom_sq_mul_two_pow_19_le hn
  have hb2_ge : 19 ≤ 2 * b2 := by simp only [b2]; omega
  have hrhs : (2 ^ b2 * 3 ^ b3 * 7 ^ b7) ^ 2 =
      (2 ^ (2 * b2 - 19) * 3 ^ (2 * b3) * 7 ^ (2 * b7)) * 2 ^ 19 := by
    have h2 : (2 ^ b2) ^ 2 = 2 ^ (2 * b2 - 19) * 2 ^ 19 := by
      rw [← pow_mul, mul_comm b2 2, ← pow_add, Nat.sub_add_cancel hb2_ge]
    calc (2 ^ b2 * 3 ^ b3 * 7 ^ b7) ^ 2
        = (2 ^ b2) ^ 2 * (3 ^ b3) ^ 2 * (7 ^ b7) ^ 2 := by ring
      _ = (2 ^ (2 * b2 - 19) * 2 ^ 19) * 3 ^ (2 * b3) * 7 ^ (2 * b7) := by
          rw [h2, ← pow_mul 3, mul_comm b3 2, ← pow_mul 7, mul_comm b7 2]
      _ = (2 ^ (2 * b2 - 19) * 3 ^ (2 * b3) * 7 ^ (2 * b7)) * 2 ^ 19 := by ring
  rw [hrhs] at hmain
  exact Nat.le_of_mul_le_mul_right hmain (by decide)

/-- Exact arithmetic comparison `7 ^ 6 ≤ 2 * 3 ^ 10` (`117649 ≤ 118098`). -/
theorem seven_pow_6_le_two_mul_three_pow_10 : 7 ^ 6 ≤ 2 * 3 ^ 10 := by
  decide

/-- Exact arithmetic comparison `2 ^ 84 ≤ 3 ^ 53`. -/
theorem two_pow_84_le_three_pow_53 : 2 ^ 84 ≤ 3 ^ 53 := by
  decide

/-- Exact arithmetic comparison `3 ^ 80 * 25 ^ 81 ≤ 74 ^ 81` (`3 ^ (80 / 81) ≈ 2.959585 < 2.96`). -/
theorem three_pow_80_mul_25_pow_81_le_74_pow_81 :
    3 ^ 80 * 25 ^ 81 ≤ 74 ^ 81 := by
  decide

/-- Mod-42 part of the linear-relaxation exponent step (contains ONLY `/ 2, / 3, / 7`, so `omega`
runs over `lcm(2, 3, 7) = 42` in `< 2 ms`). -/
theorem chebMultinom_ind_exp_74_mod42 (n : ℕ) (hn : 100 ≤ n) :
    let b2 := 3 * n - 2 * (n / 2) - 3 * (n / 3) - 3 * (n / 7)
    let b3_0 := n - n / 2 - n / 7
    let b7 := 2 * (n - n / 2 - n / 3) - n / 7
    7 * (81 * (53 * (3 * (2 * b2 - 19) + b7) + 84 * (6 * b3_0 + 10 * b7))) ≤
      282240 * (n / 2 + n / 3 + n / 7) + 26016 * n + 1866120 := by
  intro b2 b3_0 b7
  simp only [b2, b3_0, b7]
  omega

/-- Linear-relaxation exponent step for strong induction at `n ≥ 6106` (decoupled into mod-42 and
mod-43 so `omega` closes in `< 3 ms`). -/
theorem chebMultinom_ind_exp_74 (n : ℕ) (hn : 6106 ≤ n) :
    let b2 := 3 * n - 2 * (n / 2) - 3 * (n / 3) - 3 * (n / 7)
    let b3 := n - n / 2 - n / 7 - 3 * (n / 43)
    let b7 := 2 * (n - n / 2 - n / 3) - n / 7
    81 * (53 * (3 * (2 * b2 - 19) + b7) + 84 * (6 * b3 + 10 * b7)) ≤
      6 * 84 * 80 * (n / 2 + n / 3 + n / 7 + n / 43) := by
  intro b2 b3 b7
  have h42 := chebMultinom_ind_exp_74_mod42 n (by omega)
  dsimp only at h42
  have h43 : 26016 * n + 1866120 ≤ 7 * 162792 * (n / 43) := by omega
  have hb3_le : 3 * (n / 43) ≤ n - n / 2 - n / 7 :=
    Nat.le_sub_of_add_le' (div_seven_add_three_mul_div_43_le n)
  have hb3_def : b3 = (n - n / 2 - n / 7) - 3 * (n / 43) := rfl
  rw [hb3_def]
  generalize n - n / 2 - n / 7 = b3_0 at h42 hb3_le ⊢
  generalize n / 2 + n / 3 + n / 7 = m_0 at h42 ⊢
  generalize n / 43 = q43 at h43 hb3_le ⊢
  omega

/-- Inductive step on `chebMultinom n` for all `n ≥ 6106`:
`chebMultinom n * 25 ^ (n - chebRem n) ≤ 74 ^ (n - chebRem n)`. -/
theorem chebMultinom_mul_25_pow_le_74_pow {n : ℕ} (hn : 6106 ≤ n) :
    chebMultinom n * 25 ^ (n - chebRem n) ≤ 74 ^ (n - chebRem n) := by
  set b2 := 3 * n - 2 * (n / 2) - 3 * (n / 3) - 3 * (n / 7)
  set b3 := n - n / 2 - n / 7 - 3 * (n / 43)
  set b7 := 2 * (n - n / 2 - n / 3) - n / 7
  set m := n - chebRem n
  have hm_eq : m = n / 2 + n / 3 + n / 7 + n / 43 := by
    have h := chebRem_add_parts n
    omega
  have hexp : 81 * (53 * (3 * (2 * b2 - 19) + b7) + 84 * (6 * b3 + 10 * b7)) ≤
      6 * 84 * 80 * m := by
    rw [hm_eq]
    exact chebMultinom_ind_exp_74 n hn
  have hcm2 : (chebMultinom n) ^ 2 ≤ 2 ^ (2 * b2 - 19) * 3 ^ (2 * b3) * 7 ^ (2 * b7) :=
    chebMultinom_sq_le_two_three_seven hn
  have hcm6 : (chebMultinom n) ^ 6 ≤
      2 ^ (3 * (2 * b2 - 19) + b7) * 3 ^ (6 * b3 + 10 * b7) := by
    calc (chebMultinom n) ^ 6
        = ((chebMultinom n) ^ 2) ^ 3 := by rw [← pow_mul]
      _ ≤ (2 ^ (2 * b2 - 19) * 3 ^ (2 * b3) * 7 ^ (2 * b7)) ^ 3 :=
          Nat.pow_le_pow_left hcm2 3
      _ = 2 ^ (3 * (2 * b2 - 19)) * 3 ^ (6 * b3) * (7 ^ 6) ^ b7 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
            mul_comm (2 * b2 - 19) 3]
          have h23 : 2 * b3 * 3 = 6 * b3 := by omega
          have h27 : 2 * b7 * 3 = 6 * b7 := by omega
          rw [h23, h27]
      _ ≤ 2 ^ (3 * (2 * b2 - 19)) * 3 ^ (6 * b3) * (2 * 3 ^ 10) ^ b7 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left seven_pow_6_le_two_mul_three_pow_10 b7)
      _ = (2 ^ (3 * (2 * b2 - 19)) * 2 ^ b7) * (3 ^ (6 * b3) * 3 ^ (10 * b7)) := by
          rw [mul_pow, ← pow_mul 3 10 b7]; ring
      _ = 2 ^ (3 * (2 * b2 - 19) + b7) * 3 ^ (6 * b3 + 10 * b7) := by
          rw [← pow_add, ← pow_add]
  set A3 := 53 * (3 * (2 * b2 - 19) + b7) + 84 * (6 * b3 + 10 * b7)
  have hcm504 : (chebMultinom n) ^ (6 * 84) ≤ 3 ^ A3 := by
    calc (chebMultinom n) ^ (6 * 84)
        = ((chebMultinom n) ^ 6) ^ 84 := by rw [pow_mul]
      _ ≤ (2 ^ (3 * (2 * b2 - 19) + b7) * 3 ^ (6 * b3 + 10 * b7)) ^ 84 :=
          Nat.pow_le_pow_left hcm6 84
      _ = (2 ^ 84) ^ (3 * (2 * b2 - 19) + b7) * 3 ^ (84 * (6 * b3 + 10 * b7)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (3 * (2 * b2 - 19) + b7) 84, pow_mul,
            mul_comm (6 * b3 + 10 * b7) 84]
      _ ≤ (3 ^ 53) ^ (3 * (2 * b2 - 19) + b7) * 3 ^ (84 * (6 * b3 + 10 * b7)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two_pow_84_le_three_pow_53 _)
      _ = 3 ^ A3 := by
          rw [← pow_mul, ← pow_add]
  have hstep1 : (chebMultinom n) ^ (6 * 84 * 80) * 25 ^ (81 * A3) ≤ 74 ^ (81 * A3) := by
    calc (chebMultinom n) ^ (6 * 84 * 80) * 25 ^ (81 * A3)
        = ((chebMultinom n) ^ (6 * 84)) ^ 80 * (25 ^ 81) ^ A3 := by
          rw [pow_mul (chebMultinom n) (6 * 84) 80, pow_mul 25 81 A3]
      _ ≤ (3 ^ A3) ^ 80 * (25 ^ 81) ^ A3 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcm504 80)
      _ = (3 ^ 80 * 25 ^ 81) ^ A3 := by
          rw [← pow_mul, mul_comm A3 80, pow_mul, ← mul_pow]
      _ ≤ (74 ^ 81) ^ A3 :=
          Nat.pow_le_pow_left three_pow_80_mul_25_pow_81_le_74_pow_81 A3
      _ = 74 ^ (81 * A3) := by rw [← pow_mul]
  set E := 81 * A3
  set D := 6 * 84 * 80 * m - E
  have hED : E + D = 6 * 84 * 80 * m := Nat.add_sub_of_le hexp
  have h25_74 : 25 ^ D ≤ 74 ^ D := Nat.pow_le_pow_left (by decide) D
  have hne : 6 * 84 * 80 ≠ 0 := by decide
  rw [← Nat.pow_le_pow_iff_left hne]
  calc (chebMultinom n * 25 ^ m) ^ (6 * 84 * 80)
      = (chebMultinom n) ^ (6 * 84 * 80) * 25 ^ (6 * 84 * 80 * m) := by
        rw [mul_pow, ← pow_mul, mul_comm m (6 * 84 * 80)]
    _ = ((chebMultinom n) ^ (6 * 84 * 80) * 25 ^ E) * 25 ^ D := by
        rw [← hED, pow_add, ← mul_assoc]
    _ ≤ 74 ^ E * 74 ^ D := Nat.mul_le_mul hstep1 h25_74
    _ = 74 ^ (6 * 84 * 80 * m) := by rw [← pow_add, hED]
    _ = (74 ^ m) ^ (6 * 84 * 80) := by rw [← pow_mul, mul_comm m (6 * 84 * 80)]

/-- Combined binary-splitting verifier covering `0 ≤ n < 6144` (`2^12 + 2^11 = 6144 > 6105`)
at maximum recursion depth `12`, reusing `HansonConstantFreeLcm.checkLcmBoundPow2`. -/
def checkLcmBound6144 (S num den : ℕ) : Bool :=
  match checkLcmBoundPow2 S num den 12 0 S 0 with
  | none => false
  | some (m1, e1) => (checkLcmBoundPow2 S num den 11 4096 m1 e1).isSome

/-- Kernel-checked floating-point certificate covering `0 ≤ n < 6144` at base `74 / 25 = 2.96`. -/
theorem checkLcmBound_74_25_upto_6144 :
    checkLcmBound6144 1000000 74 25 = true := by
  decide

/-- Base-case certification for all `n ≤ 6105`: `lcmUpto n * 25 ^ n ≤ 74 ^ n`. -/
theorem lcmUpto_mul_25_pow_le_74_pow_of_le_6105 {n : ℕ} (hn : n ≤ 6105) :
    lcmUpto n * 25 ^ n ≤ 74 ^ n := by
  have hchk := checkLcmBound_74_25_upto_6144
  unfold checkLcmBound6144 at hchk
  cases h1 : checkLcmBoundPow2 1000000 74 25 12 0 1000000 0 with
  | none => simp [h1] at hchk
  | some p1 =>
    rcases p1 with ⟨m1, e1⟩
    simp only [h1] at hchk
    cases h2 : checkLcmBoundPow2 1000000 74 25 11 4096 m1 e1 with
    | none => simp [h2] at hchk
    | some p2 =>
      rcases p2 with ⟨m2, e2⟩
      have hinv0 : lcmUpto 0 * 1000000 * 25 ^ 0 * 2 ^ 0 ≤ 1000000 * 74 ^ 0 := by decide
      obtain ⟨hinv1, hbd1⟩ := checkLcmBoundPow2_sound (by decide) (by decide) hinv0 h1
      have h4096 : 0 + 2 ^ 12 = 4096 := by decide
      rw [h4096] at hinv1 hbd1
      obtain ⟨_, hbd2⟩ := checkLcmBoundPow2_sound (by decide) (by decide) hinv1 h2
      have h6144 : 4096 + 2 ^ 11 = 6144 := by decide
      rw [h6144] at hbd2
      by_cases hlt : n < 4096
      · exact hbd1 n (Nat.zero_le n) hlt
      · exact hbd2 n (Nat.le_of_not_lt hlt) (Nat.lt_of_le_of_lt hn (by decide))

/-- **PART 2 HEADLINE A — Constant-Free (`C = 1`) Global Base-`74/25 = 2.96` Bound
(`lcm[1..n] * 25^n ≤ 74^n`):**
For EVERY `n : ℕ`, `lcmUpto n * 25 ^ n ≤ 74 ^ n`. -/
theorem lcmUpto_mul_25_pow_le_74_pow (n : ℕ) :
    lcmUpto n * 25 ^ n ≤ 74 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 6105
    · exact lcmUpto_mul_25_pow_le_74_pow_of_le_6105 hn
    · have hn_ge : 6106 ≤ n := by omega
      have hrem_lt : chebRem n < n := chebRem_lt_self (by omega)
      have hrem_le : chebRem n ≤ n := hrem_lt.le
      have hih : lcmUpto (chebRem n) * 25 ^ (chebRem n) ≤ 74 ^ (chebRem n) :=
        ih (chebRem n) hrem_lt
      have hcm : chebMultinom n * 25 ^ (n - chebRem n) ≤ 74 ^ (n - chebRem n) :=
        chebMultinom_mul_25_pow_le_74_pow hn_ge
      calc lcmUpto n * 25 ^ n
          ≤ (lcmUpto (chebRem n) * chebMultinom n) * 25 ^ n :=
            Nat.mul_le_mul_right _ (lcmUpto_le_chebRem_mul_chebMultinom n)
        _ = (lcmUpto (chebRem n) * 25 ^ (chebRem n)) *
            (chebMultinom n * 25 ^ (n - chebRem n)) := by
            have hsplit : 25 ^ n = 25 ^ (chebRem n) * 25 ^ (n - chebRem n) := by
              rw [← pow_add, Nat.add_sub_of_le hrem_le]
            rw [hsplit]
            ring
        _ ≤ 74 ^ (chebRem n) * 74 ^ (n - chebRem n) :=
            Nat.mul_le_mul hih hcm
        _ = 74 ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hrem_le]

/-- **Real-Cast Constant-Free (`C = 1`) Global Base-`74/25 = 2.96` Bound:**
For every `n : ℕ`, `(lcmUpto n : ℝ) ≤ (74 / 25 : ℝ) ^ n`. -/
theorem lcmUpto_cast_le_74_div_25_pow (n : ℕ) :
    (lcmUpto n : ℝ) ≤ ((74 : ℝ) / 25) ^ n := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast lcmUpto_mul_25_pow_le_74_pow n

/-- **Tightened Constant-Free CDT §3.3 Rank-7 Denominator Bound (`cdtRank7Denom n * 10^n ≤ 143^n`, `14.3^n`):**
Improves `HansonConstantFreeLcm.cdtRank7Denom_mul_5_pow_le_73_pow` (`14.6^n`) to `14.3^n`
(`(74/25)^(49/20) ≈ 14.2779 < 14.3`) with unit prefactor `C = 1`. -/
theorem cdtRank7Denom_mul_10_pow_le_143_pow (n : ℕ) :
    cdtRank7Denom n * 10 ^ n ≤ 143 ^ n := by
  set S := ∑ i ∈ Finset.range 6, (n / (i + 1))
  have hprod : cdtRank7Denom n * 25 ^ S ≤ 74 ^ S := by
    unfold cdtRank7Denom
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => lcmUpto_mul_25_pow_le_74_pow (n / (i + 1))
  have hS20 : 20 * S ≤ 49 * n := by
    have h60 := sixty_mul_sum_div_range_six_le n
    change 60 * S ≤ 147 * n at h60
    omega
  have hkey : 74 ^ 49 * 10 ^ 20 ≤ 143 ^ 20 * 25 ^ 49 := by decide
  rw [← Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)]
  have hmul : (cdtRank7Denom n * 10 ^ n) ^ 20 * 25 ^ (49 * n) ≤
      (143 ^ n) ^ 20 * 25 ^ (49 * n) := by
    have hsplit : 25 ^ (49 * n) = 25 ^ (20 * S) * 25 ^ (49 * n - 20 * S) := by
      rw [← pow_add, Nat.add_sub_of_le hS20]
    have h74_split : 74 ^ (20 * S) * 25 ^ (49 * n - 20 * S) ≤ 74 ^ (49 * n) := by
      calc 74 ^ (20 * S) * 25 ^ (49 * n - 20 * S)
          ≤ 74 ^ (20 * S) * 74 ^ (49 * n - 20 * S) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = 74 ^ (49 * n) := by rw [← pow_add, Nat.add_sub_of_le hS20]
    calc (cdtRank7Denom n * 10 ^ n) ^ 20 * 25 ^ (49 * n)
        = ((cdtRank7Denom n * 25 ^ S) ^ 20 * 25 ^ (49 * n - 20 * S)) * (10 ^ 20) ^ n := by
          rw [hsplit, mul_pow, mul_pow, ← pow_mul 25 S 20, mul_comm S 20,
            ← pow_mul 10 n 20, mul_comm n 20, pow_mul 10 20 n]
          ring
      _ ≤ (74 ^ (20 * S) * 25 ^ (49 * n - 20 * S)) * (10 ^ 20) ^ n := by
          have hp20 : (cdtRank7Denom n * 25 ^ S) ^ 20 ≤ 74 ^ (20 * S) := by
            calc (cdtRank7Denom n * 25 ^ S) ^ 20
                ≤ (74 ^ S) ^ 20 := Nat.pow_le_pow_left hprod 20
              _ = 74 ^ (20 * S) := by rw [← pow_mul, mul_comm S 20]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp20)
      _ ≤ 74 ^ (49 * n) * (10 ^ 20) ^ n := Nat.mul_le_mul_right _ h74_split
      _ = (74 ^ 49 * 10 ^ 20) ^ n := by rw [pow_mul, ← mul_pow]
      _ ≤ (143 ^ 20 * 25 ^ 49) ^ n := Nat.pow_le_pow_left hkey n
      _ = (143 ^ n) ^ 20 * 25 ^ (49 * n) := by
          rw [mul_pow, ← pow_mul 143 20 n, mul_comm 20 n, pow_mul 143 n 20, ← pow_mul 25 49 n]
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Real-cast form of `cdtRank7Denom_mul_10_pow_le_143_pow`:
`(cdtRank7Denom n : ℝ) ≤ (143 / 10 : ℝ) ^ n`. -/
theorem cdtRank7Denom_cast_le_143_div_10_pow (n : ℕ) :
    (cdtRank7Denom n : ℝ) ≤ ((143 : ℝ) / 10) ^ n := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast cdtRank7Denom_mul_10_pow_le_143_pow n

/-! ## Section 5: Sub-`10.5` PNT-Free Irrationality Measure for `π` (`¬ LiouvilleWith (105 / 10) Real.pi`) -/

/-- Sharpened PNT-free `SZZB(2,1,2)` exponent at base `74 / 25 = 2.96` (`≈ 10.479958 < 105 / 10`). -/
noncomputable def szzbPntFreeExponent74 : ℝ :=
  1 + Real.log (183 * ((74 : ℝ) / 25) ^ 2) /
    (-Real.log (((131 : ℝ) / 2500) * ((74 : ℝ) / 25) ^ 2))

/-- Certified exact rational inequality `szzbPntFreeExponent74 < 105 / 10` (`10.479958 < 10.5`). -/
theorem szzbPntFreeExponent74_lt_105_div_10 :
    szzbPntFreeExponent74 < (105 : ℝ) / 10 := by
  have hlt : ((131 : ℝ) / 2500) * ((74 : ℝ) / 25) ^ 2 < 1 := by norm_num
  have hτ : 0 < -Real.log (((131 : ℝ) / 2500) * ((74 : ℝ) / 25) ^ 2) := by
    have hneg := Real.log_neg (by positivity) hlt
    linarith
  unfold szzbPntFreeExponent74
  rw [show (105 : ℝ) / 10 = 1 + 19 / 2 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
  have hprod :
      (183 * ((74 : ℝ) / 25) ^ 2) ^ (2 : ℕ) *
        ((((131 : ℝ) / 2500) * ((74 : ℝ) / 25) ^ 2)) ^ (19 : ℕ) < 1 := by
    norm_num
  have hlog := Real.log_neg (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **PART 2 HEADLINE B — PNT-Free Sub-`10.5` Irrationality Measure for `π`
(`¬ LiouvilleWith (105 / 10) Real.pi`):**
Combining `lcmUpto_cast_le_74_div_25_pow` (`2.96^n`), `abs_szzbFourB_le_183_pow` (`183^n`),
and `abs_szzbI_le_parabola_tight` (`(131/2500)^n`) yields `μ(π) ≤ 10.479958 < 105 / 10 = 10.5`
completely Prime-Number-Theorem-free! -/
theorem szzb_pntFree_not_liouvilleWith_105_div_10_pi :
    ¬ LiouvilleWith ((105 : ℝ) / 10) Real.pi :=
  szzb_pntFree_not_liouvilleWith_of_lcm_base ((74 : ℝ) / 25) ((105 : ℝ) / 10)
    (by norm_num) lcmUpto_cast_le_74_div_25_pow
    (by norm_num) szzbPntFreeExponent74_lt_105_div_10

/-! ## Section 6: O3 Sharpness & Hypothesis-Necessity Witnesses -/

/-- Prime-power witness list for `lcmUpto 61` (`(lcmUpto 61)^(1/61) ≈ 2.747136 > 137 / 50 = 2.74 > e`). -/
def primePowers61 : List ℕ :=
  [32, 27, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

theorem primePowers61_le_lcmUpto : primePowers61.prod ≤ lcmUpto 61 :=
  list_prod_le_lcmUpto_of_check (by decide)

/-- O3 sharpness witness at `n = 61` (`2.74 = 137 / 50 > e`):
`137 ^ 61 < lcmUpto 61 * 50 ^ 61`. -/
theorem o3_lcmUpto_gt_137_div_50_pow_61 : 137 ^ 61 < lcmUpto 61 * 50 ^ 61 := by
  have hlt : 137 ^ 61 < primePowers61.prod * 50 ^ 61 := by decide
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ primePowers61_le_lcmUpto)

/-- Prime-power witness list for `lcmUpto 109` (`(lcmUpto 109)^(1/109) ≈ 2.811089 > 14 / 5 = 2.8`). -/
def primePowers109 : List ℕ :=
  [64, 81, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

theorem primePowers109_le_lcmUpto : primePowers109.prod ≤ lcmUpto 109 :=
  list_prod_le_lcmUpto_of_check (by decide)

/-- O3 sharpness witness at `n = 109` (`2.8 = 14 / 5`):
`14 ^ 109 < lcmUpto 109 * 5 ^ 109`. -/
theorem o3_lcmUpto_gt_14_div_5_pow_109 : 14 ^ 109 < lcmUpto 109 * 5 ^ 109 := by
  have hlt : 14 ^ 109 < primePowers109.prod * 5 ^ 109 := by decide
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ primePowers109_le_lcmUpto)

/-- Sharpened O3 witness at `n = 113` (`2.825 = 113 / 40`, within `0.0009` of the global peak `2.825882`):
`113 ^ 113 < lcmUpto 113 * 40 ^ 113`. -/
theorem o3_lcmUpto_gt_113_div_40_pow_113 : 113 ^ 113 < lcmUpto 113 * 40 ^ 113 := by
  have hlt : 113 ^ 113 < primePowers113.prod * 40 ^ 113 := by decide
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ primePowers113_le_lcmUpto)

/-- Negated universal O3 witness: base `113 / 40 = 2.825` fails globally for `lcmUpto n`. -/
theorem o3_not_forall_lcmUpto_le_113_div_40_pow :
    ¬ (∀ n : ℕ, lcmUpto n * 40 ^ n ≤ 113 ^ n) := by
  intro h
  have h113 := h 113
  have hgt := o3_lcmUpto_gt_113_div_40_pow_113
  omega

/-- **O3 Necessity of Archimedean Tightening (`226 → 183` & `21/400 → 131/2500`) for `< 107 / 10`:**
Without the archimedean tightenings, the `(149/50)` SZZB exponent `1 + szzbSigma / szzbParabolaTau`
from `SzzbPiMeasurePntFree` strictly exceeds `107 / 10 = 10.7` (`10.965177 > 10.7`). -/
theorem o3_szzb_unsharpened_gt_107_div_10 :
    (107 : ℝ) / 10 < 1 + szzbSigma / szzbParabolaTau := by
  have hτ := szzbParabolaTau_pos
  rw [show (107 : ℝ) / 10 = 1 + 97 / 10 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
  unfold szzbSigma szzbParabolaTau
  set a : ℝ := 226 * ((149 : ℝ) / 50) ^ 2
  set b : ℝ := ((21 : ℝ) / 400) * ((149 : ℝ) / 50) ^ 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have h10 : (19 : ℝ) / 20 ≤ a * b ^ (10 : ℕ) := by simp only [a, b]; norm_num
  have h7 : (9 : ℝ) ≤ a * b ^ (7 : ℕ) := by simp only [a, b]; norm_num
  have hprod : (1 : ℝ) < (a * b ^ (10 : ℕ)) ^ (9 : ℕ) * (a * b ^ (7 : ℕ)) := by
    calc (1 : ℝ) < ((19 : ℝ) / 20) ^ (9 : ℕ) * 9 := by norm_num
      _ ≤ (a * b ^ (10 : ℕ)) ^ (9 : ℕ) * (a * b ^ (7 : ℕ)) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) h10 9) h7 (by norm_num) (by positivity)
  have hlog := Real.log_pos hprod
  have hexp :
      Real.log ((a * b ^ (10 : ℕ)) ^ (9 : ℕ) * (a * b ^ (7 : ℕ))) =
      10 * Real.log a + 97 * Real.log b := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul ha_pos.ne' (by positivity), Real.log_pow,
      Real.log_mul ha_pos.ne' (by positivity), Real.log_pow]
    push_cast; ring
  change 0 < Real.log ((a * b ^ (10 : ℕ)) ^ (9 : ℕ) * (a * b ^ (7 : ℕ))) at hlog
  rw [hexp] at hlog
  dsimp only [a, b] at hlog
  linarith

/-- **O3 Necessity of Tightening `lcmUpto` from `(149/50)^n` (`2.98^n`) to `(74/25)^n` (`2.96^n`)
for `< 105 / 10`:**
Even with the sharpened `183^n` and `(131/2500)^n` archimedean bounds, the `(149/50)^n` base gives
`szzbPntFreeExponent149 ≈ 10.664461 > 105 / 10 = 10.5`. -/
theorem o3_szzbPntFreeExponent149_gt_105_div_10 :
    (105 : ℝ) / 10 < szzbPntFreeExponent149 := by
  have hlt : ((131 : ℝ) / 2500) * ((149 : ℝ) / 50) ^ 2 < 1 := by norm_num
  have hτ : 0 < -Real.log (((131 : ℝ) / 2500) * ((149 : ℝ) / 50) ^ 2) := by
    have hneg := Real.log_neg (by positivity) hlt
    linarith
  unfold szzbPntFreeExponent149
  rw [show (105 : ℝ) / 10 = 1 + 19 / 2 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
  have hprod :
      (1 : ℝ) < (183 * ((149 : ℝ) / 50) ^ 2) ^ (2 : ℕ) *
        ((((131 : ℝ) / 2500) * ((149 : ℝ) / 50) ^ 2)) ^ (19 : ℕ) := by
    norm_num
  have hlog := Real.log_pos hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Master PNT-Free `SZZB(2,1,2)` & Constant-Free Hanson `2.96^n` Package:**
Bundles in one theorem:
1. `PiTower.FrozenRound5.T_R5_pnt_free_pi_lt_107_div_10` (`¬ LiouvilleWith (107 / 10) Real.pi`),
2. `¬ LiouvilleWith ((32 : ℝ) / 3) Real.pi` (`10.66446 < 10.66667`),
3. `∀ n : ℕ, lcmUpto n * 25 ^ n ≤ 74 ^ n` (`C = 1`, `2.96^n`),
4. `∀ n : ℕ, (lcmUpto n : ℝ) ≤ (74 / 25 : ℝ) ^ n`,
5. `∀ n : ℕ, cdtRank7Denom n * 10 ^ n ≤ 143 ^ n` (`C = 1`, `14.3^n`),
6. `¬ LiouvilleWith ((105 : ℝ) / 10) Real.pi` (`10.47996 < 10.5`),
7. `113 ^ 113 < lcmUpto 113 * 40 ^ 113` (`O3` sharpness witness at `2.825`),
8. `(105 : ℝ) / 10 < szzbPntFreeExponent149` (`O3` necessity of `2.96^n` for `< 10.5`). -/
theorem szzb_and_hanson_pnt_free_sharp_master_package :
    PiTower.FrozenRound5.T_R5_pnt_free_pi_lt_107_div_10 ∧
    ¬ LiouvilleWith ((32 : ℝ) / 3) Real.pi ∧
    (∀ n : ℕ, lcmUpto n * 25 ^ n ≤ 74 ^ n) ∧
    (∀ n : ℕ, (lcmUpto n : ℝ) ≤ ((74 : ℝ) / 25) ^ n) ∧
    (∀ n : ℕ, cdtRank7Denom n * 10 ^ n ≤ 143 ^ n) ∧
    ¬ LiouvilleWith ((105 : ℝ) / 10) Real.pi ∧
    (113 ^ 113 < lcmUpto 113 * 40 ^ 113) ∧
    ((105 : ℝ) / 10 < szzbPntFreeExponent149) :=
  ⟨frozen_T_R5_pnt_free_pi_lt_107_div_10,
    szzb_pntFree_not_liouvilleWith_32_div_3_pi,
    lcmUpto_mul_25_pow_le_74_pow,
    lcmUpto_cast_le_74_div_25_pow,
    cdtRank7Denom_mul_10_pow_le_143_pow,
    szzb_pntFree_not_liouvilleWith_105_div_10_pi,
    o3_lcmUpto_gt_113_div_40_pow_113,
    o3_szzbPntFreeExponent149_gt_105_div_10⟩

end PiTower.SzzbAndHansonPntFreeSharp
