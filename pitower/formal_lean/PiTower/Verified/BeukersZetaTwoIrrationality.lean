import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PiTower.Verified.ChebyshevSubThreeLcm
import PiTower.Verified.IrrationalityMeasureCertificate

/-!
# Unconditional, `irrational_pi`-Free Beukers Proof of `ζ(2) ∉ ℚ` & Effective Measure
(`PiTower.Verified.BeukersZetaTwoIrrationality`)

Clean-room Lean 4 formalization of Frits Beukers's (1979) shifted-Legendre double-integral proof
that `zetaTwo := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2` is irrational, together with a Prime-Number-
Theorem-free effective irrationality measure bound `μ(ζ(2)) < 22`, using **zero** dependency on
`irrational_pi`, `transcendental_pi`, `hasSum_zeta_two`, or `π² / 6`:

1. **Shifted Legendre Polynomials & Rodrigues Derivative Formula (`shiftedLegendre`):**
   - `shiftedLegendre n = ∑_{k=0}^n (-1)^k C(n,k) C(n+k,k) X^k ∈ ℤ[X]`.
   - `factorial_mul_shiftedLegendre_eval`: `(n! : ℝ) * P_n(x) = iteratedDeriv n (fun t => t^n * (1-t)^n) x`.
   - `iteratedDeriv_beukersPoly_zero` & `iteratedDeriv_beukersPoly_one`: boundary derivatives vanish
     for all `j < n`.
2. **Sum-of-Squares Kernel Bound `((√5 - 1)/2)^5`:**
   - Exact numerator inequality on all of `[0, 1] × [0, 1]` (zero division at `(1, 1)`):
     `x * (1 - x) * y * (1 - y) ≤ ((5 * √5 - 11) / 2) * (1 - x * y)` via `s = √(x * y)` and
     `((5√5 - 11)/2)(1 - s^2) - s^2(1 - s)^2 = (1 - s) * (s - (√5 - 1)/2)^2 * (s + √5 - 2) ≥ 0`.
3. **Tonelli/Fubini Monomial Integrals & `n`-Fold Integration by Parts:**
   - Evaluates `∫ x in 0..1, ∫ y in 0..1, x^r * y^s / (1 - x*y)` via `ℝ≥0∞` Tonelli (`lintegral_tsum`
     + `lintegral_prod`) and telescoping partial fractions (`r = s`, `s < r`, `r < s`).
   - Proves `0 < beukersZeta2Integral n` (explicit lower bound `(1/4) * (9/256)^n`), upper bound
     `beukersZeta2Integral n ≤ beukersZeta2Integral 0 * (((√5 - 1)/2)^5)^n`, and `n`-fold IBP
     `(-1)^n * beukersZeta2Integral n = ∫ x in 0..1, ∫ y in 0..1, P_n(x) * (1 - y)^n / (1 - x*y)`.
4. **Exact `lcmUpto n ^ 2` Linear Forms, Irrationality & PNT-Free Effective Measure:**
   - Extracts explicit integer sequences `beukersZeta2Denom n = (lcmUpto n)^2 * aperyZeta2B n` and
     `beukersZeta2Numer n` with
     `beukersZeta2Denom n * zetaTwo - beukersZeta2Numer n = (-1)^n * (lcmUpto n)^2 * beukersZeta2Integral n`.
   - Combines with `ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow` and
     `ChebyshevSubThreeLcm.zeta2_beukers_margin_pos_149_div_50` to prove `beukers_irrational_zeta_two`.
   - Uses sign alternation to prove `(beukersMatrix n).det ≠ 0` without Apéry's recurrence, proving
     `aperyZeta2B n ≤ φ^(5n)` and wiring into `IrrationalityMeasureCertificate.cmf_irrationality_measure_le`
     for an unconditional PNT-free effective measure bound `μ(ζ(2)) ≤ 1 + σ/τ < 22`.
5. **O3 Witnesses:**
   - Exact identities at `n = 0, 1, 2` (`125 / 76 < zetaTwo < 5 / 3`), sharpness of the kernel
     constant at `(φ⁻¹, φ⁻¹)`, rationality of every finite partial sum of `zetaTwo`, and failure
     of the unrefined `4^n` LCM base.
6. **Optional `irrational_pi`-Free `π²` & `π` Corollaries (Section 8):**
   - Combining `beukers_irrational_zeta_two` with Mathlib's Fourier/Bernoulli `hasSum_zeta_two`
     (leaving Sections 1–7 with zero `hasSum_zeta_two` dependency) yields independent,
     `irrational_pi`-free and `transcendental_pi`-free proofs of `irrational_pi_sq_beukers`,
     `irrational_pi_beukers`, and `beukers_pi_sq_irrationality_measure_lt_22` (`μ(π²) ≤ 22`).
-/

namespace PiTower.BeukersZetaTwoIrrationality

open Finset Filter MeasureTheory
open scoped Polynomial ENNReal

/-! ## Section 1: Shifted Legendre Polynomials & Rodrigues Derivative Identity -/

/-- The `k`-th integer coefficient `(-1)^k * C(n, k) * C(n + k, k)` of the `n`-th shifted
Legendre polynomial `P_n(x)`. -/
def shiftedLegendreCoeff (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ)

/-- The `n`-th shifted Legendre polynomial
`P_n(X) = ∑_{k=0}^n (-1)^k * C(n, k) * C(n + k, k) * X^k ∈ ℤ[X]`. -/
noncomputable def shiftedLegendre (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (shiftedLegendreCoeff n k) * Polynomial.X ^ k

/-- Evaluation of `shiftedLegendre n` over `ℝ`. -/
theorem shiftedLegendre_eval_real (n : ℕ) (x : ℝ) :
    ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose k : ℝ) * x ^ k := by
  unfold shiftedLegendre shiftedLegendreCoeff
  change Polynomial.evalRingHom x ((∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ)) *
      Polynomial.X ^ k).map (Int.castRingHom ℝ)) = _
  simp [Polynomial.map_sum]

/-- The Beukers Rodrigues polynomial `t ↦ t ^ n * (1 - t) ^ n`. -/
def beukersPoly (n : ℕ) (t : ℝ) : ℝ :=
  t ^ n * (1 - t) ^ n

/-- Monomial expansion of `t ^ n * (1 - t) ^ n`. -/
theorem beukersPoly_expand (n : ℕ) (t : ℝ) :
    beukersPoly n t =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * t ^ (n + k) := by
  unfold beukersPoly
  have h1 : (1 - t) ^ n = ∑ k ∈ Finset.range (n + 1), (-t) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
  ring

/-- `beukersPoly n` is `C^k` on `ℝ` for every `k : ℕ`. -/
theorem beukersPoly_contDiff (n k : ℕ) : ContDiff ℝ k (beukersPoly n) := by
  unfold beukersPoly
  fun_prop

/-- **Rodrigues Identity for Shifted Legendre Polynomials:**
For every `n : ℕ` and `x : ℝ`,
`(n! : ℝ) * P_n(x) = (d^n / dt^n) [t^n * (1 - t)^n]|_{t = x}`. -/
theorem factorial_mul_shiftedLegendre_eval (n : ℕ) (x : ℝ) :
    (n.factorial : ℝ) * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x =
      iteratedDeriv n (fun t : ℝ => t ^ n * (1 - t) ^ n) x := by
  have hfun : (fun t : ℝ => t ^ n * (1 - t) ^ n) =
      (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * t ^ (n + k)) := by
    funext t
    exact beukersPoly_expand n t
  rw [hfun, shiftedLegendre_eval_real, Finset.mul_sum]
  rw [iteratedDeriv_fun_sum (fun k _ => by fun_prop)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  have hsub : n + k - n = k := Nat.add_sub_cancel_left n k
  rw [hsub]
  have hdesc : (n + k).descFactorial n = n.factorial * (n + k).choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm_add]
  have hdescR : ((n + k).descFactorial n : ℝ) = (n.factorial : ℝ) * ((n + k).choose k : ℝ) := by
    exact_mod_cast hdesc
  rw [hdescR]
  ring

/-- Reflection symmetry `beukersPoly n (1 - t) = beukersPoly n t`. -/
theorem beukersPoly_one_sub (n : ℕ) (t : ℝ) :
    beukersPoly n (1 - t) = beukersPoly n t := by
  unfold beukersPoly
  ring

/-- Vanishing of lower-order derivatives of `t ^ n * (1 - t) ^ n` at `t = 0`. -/
theorem iteratedDeriv_beukersPoly_zero {n j : ℕ} (hj : j < n) :
    iteratedDeriv j (beukersPoly n) 0 = 0 := by
  have hmul : beukersPoly n = (fun t : ℝ => t ^ n) * (fun t : ℝ => (1 - t) ^ n) := rfl
  rw [hmul, iteratedDeriv_mul (by fun_prop) (by fun_prop)]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hni : n - i ≠ 0 := by omega
  rw [iteratedDeriv_pow, zero_pow hni]
  ring

/-- Vanishing of lower-order derivatives of `t ^ n * (1 - t) ^ n` at `t = 1`. -/
theorem iteratedDeriv_beukersPoly_one {n j : ℕ} (hj : j < n) :
    iteratedDeriv j (beukersPoly n) 1 = 0 := by
  have hsym : iteratedDeriv j (fun t : ℝ => beukersPoly n (1 - t)) 0 =
      (-1 : ℝ) ^ j • iteratedDeriv j (beukersPoly n) (1 - 0) :=
    congrFun (iteratedDeriv_comp_const_sub j (beukersPoly n) 1) 0
  have heq : (fun t : ℝ => beukersPoly n (1 - t)) = beukersPoly n := by
    funext t
    exact beukersPoly_one_sub n t
  rw [heq, sub_zero, smul_eq_mul, iteratedDeriv_beukersPoly_zero hj] at hsym
  have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  exact (mul_eq_zero.mp hsym.symm).resolve_left hne

/-! ## Section 2: `zetaTwo`, Elementary Summability & Sum-of-Squares `((√5 - 1)/2)^5` Kernel Bound -/

/-- The Basel series `ζ(2) = ∑_{m=0}^∞ 1 / (m + 1)^2` defined directly without `Real.pi`. -/
noncomputable def zetaTwo : ℝ :=
  ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2

/-- Elementary telescoping partial-sum upper bound for `ζ(2)`:
`∑_{m=0}^N 1 / (m + 1)^2 ≤ 2 - 1 / (N + 1)`. -/
theorem sum_range_zetaTwo_le (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), 1 / ((m : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero =>
    norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hstep : 1 / (((N + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((N : ℝ) + 1) - 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have hdiff : 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1) =
          1 / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) := by
        field_simp
        ring
      rw [hdiff]
      gcongr
      nlinarith
    linarith

/-- Elementary `Real.pi`-free summability of `∑ 1 / (m + 1)^2`. -/
theorem summable_zetaTwo : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  refine summable_of_sum_range_le (c := 2) (fun m => by positivity) (fun N => ?_)
  rcases N with _ | N
  · norm_num
  · have h := sum_range_zetaTwo_le N
    have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith

theorem zetaTwo_pos : 0 < zetaTwo := by
  unfold zetaTwo
  have h0 : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ 2 := by norm_num
  have hle : 1 / (((0 : ℕ) : ℝ) + 1) ^ 2 ≤ ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 :=
    summable_zetaTwo.le_tsum 0 (fun m _ => by positivity)
  linarith

theorem zetaTwo_le_two : zetaTwo ≤ 2 := by
  unfold zetaTwo
  refine summable_zetaTwo.tsum_le_of_sum_range_le fun N => ?_
  rcases N with _ | N
  · norm_num
  · have h := sum_range_zetaTwo_le N
    have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith

/-- Exact radical expansion `((√5 - 1) / 2)^5 = (5√5 - 11) / 2`. -/
theorem phiInv_pow_five :
    ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) = (5 * Real.sqrt 5 - 11) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination ((Real.sqrt 5 ^ 3 - 5 * Real.sqrt 5 ^ 2 + 15 * Real.sqrt 5 - 35) / 32) * h5

/-- Reciprocal golden-ratio identity `((√5 - 1) / 2) * ((1 + √5) / 2) = 1`. -/
theorem phiInv_mul_phi :
    ((Real.sqrt 5 - 1) / 2) * ((1 + Real.sqrt 5) / 2) = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h5

theorem sqrt_five_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem phiInv_pos : 0 < (Real.sqrt 5 - 1) / 2 := by
  have h := sqrt_five_gt_two
  linarith

/-- Exact algebraic sum-of-squares factorization on `s ∈ [0, 1]`:
`((5√5 - 11) / 2) * (1 - s^2) - s^2 * (1 - s)^2 = (1 - s) * (s - (√5 - 1)/2)^2 * (s + √5 - 2)`. -/
theorem beukers_kernel_sos_identity (s : ℝ) :
    ((5 * Real.sqrt 5 - 11) / 2) * (1 - s ^ 2) - s ^ 2 * (1 - s) ^ 2 =
      (1 - s) * ((s - (Real.sqrt 5 - 1) / 2) ^ 2 * (s + Real.sqrt 5 - 2)) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    rw [pow_succ, h5]
  ring_nf
  rw [h5_3, h5]
  ring

/-- **Beukers Numerator Kernel Inequality (Division-Free on All of `[0, 1] × [0, 1]`):**
For all `x, y ∈ [0, 1]`,
`x * (1 - x) * y * (1 - y) ≤ ((5 * √5 - 11) / 2) * (1 - x * y)`. -/
theorem beukers_kernel_numerator_bound {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x * (1 - x) * y * (1 - y) ≤ ((5 * Real.sqrt 5 - 11) / 2) * (1 - x * y) := by
  set s := Real.sqrt (x * y)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx0 hy0)
  have hxy_le : x * y ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hxy_le
  have hsqrt_mul : Real.sqrt x * Real.sqrt y = s := (Real.sqrt_mul hx0 y).symm
  have hamgm : 2 * s ≤ x + y := by
    have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
    have hx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
    have hy_sq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
    nlinarith
  have hprod : (1 - x) * (1 - y) ≤ (1 - s) ^ 2 := by
    nlinarith
  have hstep1 : x * (1 - x) * y * (1 - y) ≤ s ^ 2 * (1 - s) ^ 2 := by
    have heq : x * (1 - x) * y * (1 - y) = (x * y) * ((1 - x) * (1 - y)) := by ring
    rw [heq, ← hs_sq]
    exact mul_le_mul_of_nonneg_left hprod (sq_nonneg s)
  have hstep2 : s ^ 2 * (1 - s) ^ 2 ≤ ((5 * Real.sqrt 5 - 11) / 2) * (1 - s ^ 2) := by
    have hid := beukers_kernel_sos_identity s
    have h1s : 0 ≤ 1 - s := by linarith
    have hsq : 0 ≤ (s - (Real.sqrt 5 - 1) / 2) ^ 2 := sq_nonneg _
    have hpos : 0 ≤ s + Real.sqrt 5 - 2 := by linarith [sqrt_five_gt_two]
    have hnonneg : 0 ≤ (1 - s) * ((s - (Real.sqrt 5 - 1) / 2) ^ 2 * (s + Real.sqrt 5 - 2)) :=
      mul_nonneg h1s (mul_nonneg hsq hpos)
    linarith
  have hstep3 : s ^ 2 * (1 - s) ^ 2 ≤ ((5 * Real.sqrt 5 - 11) / 2) * (1 - x * y) := by
    rwa [← hs_sq]
  exact hstep1.trans hstep3

/-- **Pointwise Beukers Integrand Bound on `[0, 1]²` with `x * y < 1`:**
`(x * (1 - x) * y * (1 - y)) ^ n / (1 - x * y) ^ (n + 1) ≤ (((√5 - 1) / 2) ^ 5) ^ n * (1 / (1 - x * y))`. -/
theorem beukers_kernel_ratio_bound (n : ℕ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x * y < 1) :
    (x * (1 - x) * y * (1 - y)) ^ n / (1 - x * y) ^ (n + 1) ≤
      (((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n * (1 / (1 - x * y)) := by
  have hden : 0 < 1 - x * y := sub_pos.mpr hxy
  have hnum : 0 ≤ x * (1 - x) * y * (1 - y) := by
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have : 0 ≤ 1 - y := sub_nonneg.mpr hy1
    positivity
  have hbase : x * (1 - x) * y * (1 - y) / (1 - x * y) ≤ ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) := by
    rw [div_le_iff₀ hden, phiInv_pow_five]
    exact beukers_kernel_numerator_bound hx0 hx1 hy0 hy1
  have hpow : (x * (1 - x) * y * (1 - y) / (1 - x * y)) ^ n ≤
      (((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n :=
    pow_le_pow_left₀ (div_nonneg hnum hden.le) hbase n
  have heq : (x * (1 - x) * y * (1 - y)) ^ n / (1 - x * y) ^ (n + 1) =
      (x * (1 - x) * y * (1 - y) / (1 - x * y)) ^ n * (1 / (1 - x * y)) := by
    rw [div_pow, pow_succ, mul_one_div, div_div]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-! ## Section 3: Unit-Square Tonelli/Fubini Machinery & Partial-Series Monomial Integrals -/

/-- The half-open unit square `(0, 1] × (0, 1]` matching `intervalIntegral` on `0..1`. -/
def unitSquare : Set (ℝ × ℝ) :=
  Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1

/-- The open unit square `(0, 1) × (0, 1)`, where `0 < 1 - x * y` everywhere. -/
def openUnitSquare : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

theorem volume_restrict_openUnitSquare_eq :
    (volume : Measure (ℝ × ℝ)).restrict openUnitSquare =
      (volume : Measure (ℝ × ℝ)).restrict unitSquare := by
  unfold openUnitSquare unitSquare
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]

/-- Elementary FTC evaluation `∫ x in 0..1, x ^ k = 1 / (k + 1)` without importing `Real.pi`. -/
theorem integral_pow_zero_one (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ k = 1 / ((k : ℝ) + 1) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ (k + 1) / ((k : ℝ) + 1)) (x ^ k) x := by
    intro x _
    have hpow : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
      hasDerivAt_pow (k + 1) x
    have hdiv := hpow.div_const ((k : ℝ) + 1)
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    convert hdiv using 1
    push_cast
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => x ^ k) volume 0 1 :=
    (continuous_pow k).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [zero_pow (Nat.succ_ne_zero k)]

/-- Lebesgue integral `∫⁻ x in Ioc 0 1, ofReal (x ^ k) = ofReal (1 / (k + 1))`. -/
theorem lintegral_pow_Ioc_zero_one (k : ℕ) :
    ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ k) =
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (fun x : ℝ => x ^ k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact pow_nonneg hx.1.le k
  have hint : IntegrableOn (fun x : ℝ => x ^ k) (Set.Ioc (0 : ℝ) 1) :=
    ((continuous_pow k).intervalIntegrable 0 1).1
  have hboch : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ k =
      (∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ k)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable
  have hfin : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ k) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal hnonneg).mp hint.hasFiniteIntegral).ne
  have heval : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ k = 1 / ((k : ℝ) + 1) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_pow_zero_one k
  rw [heval] at hboch
  rw [← ENNReal.ofReal_toReal hfin, ← hboch]

/-- The `m`-th term `1 / ((r + m + 1) * (s + m + 1))` of the double-integral expansion. -/
noncomputable def monomialSeriesTerm (r s m : ℕ) : ℝ :=
  1 / (((r + m + 1 : ℕ) : ℝ) * ((s + m + 1 : ℕ) : ℝ))

theorem summable_monomialSeriesTerm (r s : ℕ) : Summable (monomialSeriesTerm r s) := by
  refine Summable.of_nonneg_of_le (fun m => by unfold monomialSeriesTerm; positivity) (fun m => ?_)
    summable_zetaTwo
  unfold monomialSeriesTerm
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hr : (m : ℝ) + 1 ≤ ((r + m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hs : (m : ℝ) + 1 ≤ ((s + m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hprod : ((m : ℝ) + 1) ^ 2 ≤ ((r + m + 1 : ℕ) : ℝ) * ((s + m + 1 : ℕ) : ℝ) := by
    rw [sq]
    exact mul_le_mul hr hs hm.le (by positivity)
  exact one_div_le_one_div_of_le (by positivity) hprod

/-- Tonelli evaluation of the monomial kernel `lintegral` over the unit square. -/
theorem lintegral_monomial_div_unitSquare (r s : ℕ) :
    ∫⁻ p in unitSquare, ENNReal.ofReal (p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) =
      ENNReal.ofReal (∑' m : ℕ, monomialSeriesTerm r s m) := by
  rw [← volume_restrict_openUnitSquare_eq]
  have hae : (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2))) =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict openUnitSquare]
      (fun p : ℝ × ℝ => ∑' m : ℕ, ENNReal.ofReal (p.1 ^ (r + m) * p.2 ^ (s + m))) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hxy0 : 0 ≤ p.1 * p.2 := mul_nonneg hx0.le hy0.le
    have hxy1 : p.1 * p.2 < 1 := by nlinarith
    have hgeom : HasSum (fun m : ℕ => (p.1 * p.2) ^ m) (1 - p.1 * p.2)⁻¹ :=
      hasSum_geometric_of_lt_one hxy0 hxy1
    have hmul : HasSum (fun m : ℕ => p.1 ^ r * p.2 ^ s * (p.1 * p.2) ^ m)
        (p.1 ^ r * p.2 ^ s * (1 - p.1 * p.2)⁻¹) := hgeom.mul_left _
    have hterm : (fun m : ℕ => p.1 ^ r * p.2 ^ s * (p.1 * p.2) ^ m) =
        (fun m : ℕ => p.1 ^ (r + m) * p.2 ^ (s + m)) := by
      funext m
      rw [mul_pow, pow_add, pow_add]
      ring
    rw [hterm, ← div_eq_mul_inv] at hmul
    rw [← hmul.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hmul.summable]
  rw [lintegral_congr_ae hae]
  rw [lintegral_tsum fun m => (by fun_prop : Measurable fun p : ℝ × ℝ =>
    ENNReal.ofReal (p.1 ^ (r + m) * p.2 ^ (s + m))).aemeasurable]
  have hterm_eq : ∀ m : ℕ,
      ∫⁻ p in openUnitSquare, ENNReal.ofReal (p.1 ^ (r + m) * p.2 ^ (s + m)) =
        ENNReal.ofReal (monomialSeriesTerm r s m) := by
    intro m
    rw [volume_restrict_openUnitSquare_eq]
    unfold unitSquare
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 ^ (r + m) * p.2 ^ (s + m))).aemeasurable]
    have hinner : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (r + m) * y ^ (s + m)) =
          ENNReal.ofReal (x ^ (r + m)) * ENNReal.ofReal (1 / ((s + m : ℝ) + 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_nonneg : 0 ≤ x ^ (r + m) := pow_nonneg hx.1.le _
      simp_rw [ENNReal.ofReal_mul hx_nonneg]
      rw [lintegral_const_mul _ (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (y ^ (s + m)))]
      rw [lintegral_pow_Ioc_zero_one (s + m)]
      push_cast
      rfl
    rw [lintegral_congr_ae hinner]
    rw [lintegral_mul_const _ (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (r + m)))]
    rw [lintegral_pow_Ioc_zero_one (r + m)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold monomialSeriesTerm
    rw [one_div_mul_one_div]
    congr 1
    push_cast
    ring
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by unfold monomialSeriesTerm; positivity)
    (summable_monomialSeriesTerm r s)]

/-- Every monomial kernel `x^r * y^s / (1 - x * y)` is integrable on the unit square. -/
theorem integrableOn_monomial_div_unitSquare (r s : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) unitSquare := by
  unfold IntegrableOn
  refine ⟨(by fun_prop : Measurable fun p : ℝ × ℝ =>
    p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)).aestronglyMeasurable, ?_⟩
  have hnonneg : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ)).restrict unitSquare]
      (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) := by
    rw [← volume_restrict_openUnitSquare_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hden : 0 < 1 - p.1 * p.2 := by nlinarith
    positivity
  rw [hasFiniteIntegral_iff_ofReal hnonneg, lintegral_monomial_div_unitSquare]
  exact ENNReal.ofReal_lt_top

/-- Exact series formula for the monomial double integral on `[0, 1]²`:
`∫ x in 0..1, ∫ y in 0..1, x^r * y^s / (1 - x*y) = ∑' m, 1 / ((r + m + 1) * (s + m + 1))`. -/
theorem integral_monomial_div_eq_tsum (r s : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y) =
      ∑' m : ℕ, monomialSeriesTerm r s m := by
  have hint := integrableOn_monomial_div_unitSquare r s
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hle]
  have hprod : ∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1, x ^ r * y ^ s / (1 - x * y) =
      ∫ p in unitSquare, p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2) := by
    unfold unitSquare
    rw [Measure.volume_eq_prod]
    exact (setIntegral_prod (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2))
      (by rwa [← Measure.volume_eq_prod])).symm
  rw [hprod]
  have hnonneg : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ)).restrict unitSquare]
      (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2)) := by
    rw [← volume_restrict_openUnitSquare_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hden : 0 < 1 - p.1 * p.2 := by nlinarith
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable,
    lintegral_monomial_div_unitSquare,
    ENNReal.toReal_ofReal (tsum_nonneg fun m => by unfold monomialSeriesTerm; positivity)]

/-- Symmetry of the monomial double integral under `r ↔ s`. -/
theorem integral_monomial_div_symm (r s : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ s * y ^ r / (1 - x * y) := by
  rw [integral_monomial_div_eq_tsum, integral_monomial_div_eq_tsum]
  congr 1
  funext m
  unfold monomialSeriesTerm
  ring

/-- **Diagonal Monomial Evaluation (`r = s`):**
`∫ x in 0..1, ∫ y in 0..1, x^r * y^r / (1 - x*y) = zetaTwo - ∑_{m < r} 1 / (m + 1)^2`. -/
theorem integral_monomial_div_diag (r : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ r / (1 - x * y) =
      zetaTwo - ∑ m ∈ Finset.range r, 1 / ((m : ℝ) + 1) ^ 2 := by
  rw [integral_monomial_div_eq_tsum]
  have hshift := summable_zetaTwo.sum_add_tsum_nat_add r
  have hterm : (fun m : ℕ => monomialSeriesTerm r r m) =
      (fun m : ℕ => 1 / (((m + r : ℕ) : ℝ) + 1) ^ 2) := by
    funext m
    unfold monomialSeriesTerm
    push_cast
    ring
  rw [hterm]
  unfold zetaTwo
  linarith

/-- Telescoping partial-sum identity for harmonic differences shifted by `d`:
`∑_{m < N} (a m - a (m + d)) = (∑_{k < d} a k) - (∑_{k < d} a (N + k))`. -/
theorem sum_range_sub_add_shift (a : ℕ → ℝ) (N d : ℕ) :
    ∑ m ∈ Finset.range N, (a m - a (m + d)) =
      (∑ k ∈ Finset.range d, a k) - (∑ k ∈ Finset.range d, a (N + k)) := by
  have h1 : (∑ m ∈ Finset.range N, a m) + (∑ k ∈ Finset.range d, a (N + k)) =
      ∑ m ∈ Finset.range (N + d), a m := (Finset.sum_range_add a N d).symm
  have h2 : (∑ k ∈ Finset.range d, a k) + (∑ m ∈ Finset.range N, a (d + m)) =
      ∑ m ∈ Finset.range (d + N), a m := (Finset.sum_range_add a d N).symm
  have h3 : ∑ m ∈ Finset.range (N + d), a m = ∑ m ∈ Finset.range (d + N), a m := by
    rw [add_comm]
  have h4 : ∑ m ∈ Finset.range N, a (m + d) = ∑ m ∈ Finset.range N, a (d + m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [add_comm]
  rw [Finset.sum_sub_distrib, h4]
  linarith

/-- **Off-Diagonal Monomial Evaluation (`s < r`):**
`∫ x in 0..1, ∫ y in 0..1, x^r * y^s / (1 - x*y) = (1 / (r - s)) * ∑_{m < r - s} 1 / (s + m + 1)`. -/
theorem integral_monomial_div_of_lt {r s : ℕ} (hsr : s < r) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y) =
      (1 / ((r - s : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (r - s), 1 / ((s + m + 1 : ℕ) : ℝ) := by
  rw [integral_monomial_div_eq_tsum]
  set d := r - s
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hsr
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hr_eq : r = s + d := by omega
  let a : ℕ → ℝ := fun k => 1 / ((s + k + 1 : ℕ) : ℝ)
  have hdecomp : ∀ m : ℕ, monomialSeriesTerm r s m = (1 / (d : ℝ)) * (a m - a (m + d)) := by
    intro m
    unfold monomialSeriesTerm
    simp only [a, hr_eq]
    have h1 : ((s + d + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((s + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : ((s + (m + d) + 1 : ℕ) : ℝ) = ((s + d + m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h3]
    field_simp
    push_cast
    ring
  have hnonneg : ∀ m : ℕ, 0 ≤ a m - a (m + d) := by
    intro m
    simp only [a]
    have hle : ((s + m + 1 : ℕ) : ℝ) ≤ ((s + (m + d) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show s + m + 1 ≤ s + (m + d) + 1 by omega)
    have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((s + m + 1 : ℕ) : ℝ)) hle
    linarith
  have htend_tail : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range d, a (N + k)) atTop (nhds 0) := by
    have hterm_tend : ∀ k : ℕ, Tendsto (fun N : ℕ => a (N + k)) atTop (nhds 0) := by
      intro k
      have hlin : Tendsto (fun N : ℕ => (N : ℝ) + ((s + k + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv := tendsto_inv_atTop_zero.comp hlin
      refine hinv.congr fun N => ?_
      simp only [Function.comp_apply, a, one_div]
      congr 1
      push_cast
      ring
    induction d with
    | zero =>
      simp
    | succ d' ih =>
      simp_rw [Finset.sum_range_succ]
      simpa using ih.add (hterm_tend d')
  have hhasSum_diff : HasSum (fun m : ℕ => a m - a (m + d)) (∑ k ∈ Finset.range d, a k) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    have ht : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range d, a k) - ∑ k ∈ Finset.range d, a (N + k))
        atTop (nhds ((∑ k ∈ Finset.range d, a k) - 0)) :=
      tendsto_const_nhds.sub htend_tail
    rw [sub_zero] at ht
    exact ht.congr fun N => (sum_range_sub_add_shift a N d).symm
  have hhasSum : HasSum (monomialSeriesTerm r s)
      ((1 / (d : ℝ)) * ∑ k ∈ Finset.range d, a k) := by
    have h := hhasSum_diff.mul_left (1 / (d : ℝ))
    exact h.congr_fun hdecomp
  exact hhasSum.tsum_eq

/-! ## Section 4: `beukersZeta2Integral`, Positivity, `((√5 - 1)/2)^(5n)` Bound & `n`-Fold IBP -/

/-- The `n`-th Beukers double integral for `ζ(2)`:
`I_n = ∫_0^1 ∫_0^1 (x(1-x)y(1-y))^n / (1 - xy)^(n+1) dy dx`. -/
noncomputable def beukersZeta2Integral (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    (x * (1 - x) * y * (1 - y)) ^ n / (1 - x * y) ^ (n + 1)

/-- The Beukers double-integral kernel is integrable on the unit square for every `n : ℕ`. -/
theorem integrableOn_beukersIntegrand (n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ =>
      (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n / (1 - p.1 * p.2) ^ (n + 1)) unitSquare := by
  have hdom : IntegrableOn (fun p : ℝ × ℝ =>
      (((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n * (1 / (1 - p.1 * p.2))) unitSquare := by
    have h0 := integrableOn_monomial_div_unitSquare 0 0
    have h0' : IntegrableOn (fun p : ℝ × ℝ => 1 / (1 - p.1 * p.2)) unitSquare := by
      simpa using h0
    exact h0'.const_mul _
  refine hdom.mono' (by fun_prop : Measurable fun p : ℝ × ℝ =>
    (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n / (1 - p.1 * p.2) ^ (n + 1)).aestronglyMeasurable ?_
  rw [← volume_restrict_openUnitSquare_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hxy : p.1 * p.2 < 1 := by nlinarith
  have hnonneg : 0 ≤ (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n / (1 - p.1 * p.2) ^ (n + 1) := by
    have h1 : 0 ≤ 1 - p.1 := by linarith
    have h2 : 0 ≤ 1 - p.2 := by linarith
    have h3 : 0 < 1 - p.1 * p.2 := by linarith
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact beukers_kernel_ratio_bound n hx0.le hx1.le hy0.le hy1.le hxy

/-- Set-integral representation of `beukersZeta2Integral n` over `unitSquare`. -/
theorem beukersZeta2Integral_eq_setIntegral (n : ℕ) :
    beukersZeta2Integral n =
      ∫ p in unitSquare, (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n / (1 - p.1 * p.2) ^ (n + 1) := by
  unfold beukersZeta2Integral
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hle]
  unfold unitSquare
  rw [Measure.volume_eq_prod]
  exact (setIntegral_prod
    (fun p : ℝ × ℝ => (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n / (1 - p.1 * p.2) ^ (n + 1))
    (by rw [← Measure.volume_eq_prod]; exact integrableOn_beukersIntegrand n)).symm

/-- Base evaluation `beukersZeta2Integral 0 = zetaTwo`. -/
theorem beukersZeta2Integral_zero : beukersZeta2Integral 0 = zetaTwo := by
  unfold beukersZeta2Integral
  have h0 := integral_monomial_div_diag 0
  simpa using h0

/-- Explicit positive lower bound `(1 / 4) * (9 / 256)^n ≤ beukersZeta2Integral n` obtained by
restricting to `[1/4, 3/4]²`. -/
theorem beukersZeta2Integral_ge_explicit (n : ℕ) :
    (1 / 4 : ℝ) * (9 / 256 : ℝ) ^ n ≤ beukersZeta2Integral n := by
  rw [beukersZeta2Integral_eq_setIntegral]
  let midSquare : Set (ℝ × ℝ) := Set.Ioc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Ioc (1 / 4 : ℝ) (3 / 4)
  have hsub : midSquare ⊆ unitSquare := by
    intro p hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hnonneg : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ)).restrict unitSquare]
      (fun p : ℝ × ℝ => (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n / (1 - p.1 * p.2) ^ (n + 1)) := by
    rw [← volume_restrict_openUnitSquare_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have h1 : 0 ≤ 1 - p.1 := by linarith
    have h2 : 0 ≤ 1 - p.2 := by linarith
    have h3 : 0 < 1 - p.1 * p.2 := by nlinarith
    positivity
  have hmono1 : ∫ p in midSquare,
        (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n / (1 - p.1 * p.2) ^ (n + 1) ≤
      ∫ p in unitSquare,
        (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n / (1 - p.1 * p.2) ^ (n + 1) :=
    setIntegral_mono_set (integrableOn_beukersIntegrand n) hnonneg (Eventually.of_forall hsub)
  have hmid_meas : MeasurableSet midSquare := measurableSet_Ioc.prod measurableSet_Ioc
  have hvol : (volume midSquare).toReal = 1 / 4 := by
    simp only [midSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    norm_num
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => (9 / 256 : ℝ) ^ n) midSquare := by
    refine integrableOn_const ?_
    simp only [midSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hmono2 : ∫ _p in midSquare, (9 / 256 : ℝ) ^ n ≤
      ∫ p in midSquare,
        (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n / (1 - p.1 * p.2) ^ (n + 1) := by
    refine setIntegral_mono_on hconst_int ((integrableOn_beukersIntegrand n).mono_set hsub)
      hmid_meas fun p hp => ?_
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hpx : (3 / 16 : ℝ) ≤ p.1 * (1 - p.1) := by nlinarith
    have hpy : (3 / 16 : ℝ) ≤ p.2 * (1 - p.2) := by nlinarith
    have hnum : (9 / 256 : ℝ) ≤ p.1 * (1 - p.1) * p.2 * (1 - p.2) := by
      have : (3 / 16 : ℝ) * (3 / 16 : ℝ) ≤ (p.1 * (1 - p.1)) * (p.2 * (1 - p.2)) :=
        mul_le_mul hpx hpy (by norm_num) (by linarith)
      linarith
    have hden_pos : 0 < 1 - p.1 * p.2 := by nlinarith
    have hden_le : 1 - p.1 * p.2 ≤ 1 := by nlinarith
    have hpow_le : (1 - p.1 * p.2) ^ (n + 1) ≤ 1 := pow_le_one₀ hden_pos.le hden_le
    have hpow_num : (9 / 256 : ℝ) ^ n ≤ (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n :=
      pow_le_pow_left₀ (by norm_num) hnum n
    rw [le_div_iff₀ (pow_pos hden_pos (n + 1))]
    calc (9 / 256 : ℝ) ^ n * (1 - p.1 * p.2) ^ (n + 1)
        ≤ (9 / 256 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (9 / 256 : ℝ) ^ n := mul_one _
      _ ≤ (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n := hpow_num
  have hconst_eval : ∫ _p in midSquare, (9 / 256 : ℝ) ^ n = (1 / 4 : ℝ) * (9 / 256 : ℝ) ^ n := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]
  linarith

/-- **Strict Positivity of the Beukers Double Integral:** `0 < beukersZeta2Integral n`. -/
theorem beukersZeta2Integral_pos (n : ℕ) : 0 < beukersZeta2Integral n := by
  have h := beukersZeta2Integral_ge_explicit n
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * (9 / 256 : ℝ) ^ n := by positivity
  linarith

/-- **Exponential Upper Bound on `beukersZeta2Integral n`:**
`beukersZeta2Integral n ≤ beukersZeta2Integral 0 * (((√5 - 1) / 2) ^ 5) ^ n`. -/
theorem beukersZeta2Integral_le_phiInv_pow (n : ℕ) :
    beukersZeta2Integral n ≤
      beukersZeta2Integral 0 * (((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n := by
  rw [beukersZeta2Integral_eq_setIntegral n, beukersZeta2Integral_eq_setIntegral 0]
  have h0_eq : ∫ p in unitSquare, (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ 0 / (1 - p.1 * p.2) ^ 1 =
      ∫ p in unitSquare, 1 / (1 - p.1 * p.2) := by
    simp
  rw [h0_eq, mul_comm, ← integral_const_mul]
  have hdom : IntegrableOn (fun p : ℝ × ℝ =>
      (((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n * (1 / (1 - p.1 * p.2))) unitSquare := by
    have h0 := integrableOn_monomial_div_unitSquare 0 0
    have h0' : IntegrableOn (fun p : ℝ × ℝ => 1 / (1 - p.1 * p.2)) unitSquare := by simpa using h0
    exact h0'.const_mul _
  refine integral_mono_ae (integrableOn_beukersIntegrand n) hdom ?_
  rw [← volume_restrict_openUnitSquare_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  exact beukers_kernel_ratio_bound n hx0.le hx1.le hy0.le hy1.le (by nlinarith)

/-- Auxiliary kernel `k! * y^k / (1 - x * y)^(k + 1)` appearing at stage `k` of `n`-fold IBP. -/
noncomputable def invKernelDeriv (y : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (k.factorial : ℝ) * y ^ k / (1 - x * y) ^ (k + 1)

theorem hasDerivAt_invKernelDeriv (y : ℝ) (k : ℕ) {x : ℝ} (hxy : 1 - x * y ≠ 0) :
    HasDerivAt (invKernelDeriv y k) (invKernelDeriv y (k + 1) x) x := by
  unfold invKernelDeriv
  have hlin : HasDerivAt (fun t : ℝ => 1 - t * y) (-y) x := by
    have h1 : HasDerivAt (fun t : ℝ => t * y) (1 * y) x := (hasDerivAt_id x).mul_const y
    have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t * y) (0 - 1 * y) x :=
      (hasDerivAt_const x (1 : ℝ)).sub h1
    simpa using h2
  have hpow : HasDerivAt (fun t : ℝ => (1 - t * y) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (1 - x * y) ^ k * (-y)) x := hlin.pow (k + 1)
  have hpow_ne : (1 - x * y) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hxy
  have hinv : HasDerivAt (fun t : ℝ => ((1 - t * y) ^ (k + 1))⁻¹)
      (-(((k + 1 : ℕ) : ℝ) * (1 - x * y) ^ k * (-y)) / ((1 - x * y) ^ (k + 1)) ^ 2) x :=
    hpow.inv hpow_ne
  have hmul : HasDerivAt (fun t : ℝ => (k.factorial : ℝ) * y ^ k * ((1 - t * y) ^ (k + 1))⁻¹)
      ((k.factorial : ℝ) * y ^ k *
        (-(((k + 1 : ℕ) : ℝ) * (1 - x * y) ^ k * (-y)) / ((1 - x * y) ^ (k + 1)) ^ 2)) x :=
    hinv.const_mul ((k.factorial : ℝ) * y ^ k)
  have heq_fun : (fun t : ℝ => (k.factorial : ℝ) * y ^ k * ((1 - t * y) ^ (k + 1))⁻¹) =
      (fun t : ℝ => (k.factorial : ℝ) * y ^ k / (1 - t * y) ^ (k + 1)) := by
    funext t
    rw [div_eq_mul_inv]
  rw [heq_fun] at hmul
  convert hmul using 1
  rw [Nat.factorial_succ]
  push_cast
  have hpow_ne2 : (1 - x * y) ^ (k + 1 + 1) ≠ 0 := pow_ne_zero _ hxy
  field_simp [hxy, hpow_ne, hpow_ne2]
  ring

theorem continuousOn_invKernelDeriv {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (k : ℕ) :
    ContinuousOn (invKernelDeriv y k) (Set.uIcc 0 1) := by
  unfold invKernelDeriv
  refine ContinuousOn.div continuousOn_const
    ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).pow (k + 1)) fun x hx => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  rcases hx with ⟨hx0, hx1⟩
  have hpos : 0 < 1 - x * y := by nlinarith
  exact pow_ne_zero (k + 1) hpos.ne'

/-- `m`-fold integration by parts in `x` on `[0, 1]` for any `m ≤ n` and fixed `y ∈ [0, 1)`. -/
theorem ibp_beukersPoly_step (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∀ m : ℕ, m ≤ n →
      ∫ x in (0 : ℝ)..1, iteratedDeriv n (beukersPoly n) x * invKernelDeriv y 0 x =
        (-1 : ℝ) ^ m *
          ∫ x in (0 : ℝ)..1, iteratedDeriv (n - m) (beukersPoly n) x * invKernelDeriv y m x := by
  intro m hm
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    have hsub_lt : n - (m + 1) < n := by omega
    have hsub_succ : n - m = (n - (m + 1)) + 1 := by omega
    rw [ih hm_le]
    let u : ℝ → ℝ := iteratedDeriv (n - (m + 1)) (beukersPoly n)
    let u' : ℝ → ℝ := iteratedDeriv (n - m) (beukersPoly n)
    have hu_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
      intro x _
      have hcd : ContDiff ℝ (n - (m + 1) + 1) (beukersPoly n) :=
        beukersPoly_contDiff n (n - (m + 1) + 1)
      have hdiff : DifferentiableAt ℝ u x :=
        (hcd.differentiable_iteratedDeriv' (n - (m + 1))).differentiableAt
      have hd : HasDerivAt u (deriv u x) x := hdiff.hasDerivAt
      have hdu : deriv u x = u' x := by
        simp only [u, u', hsub_succ, iteratedDeriv_succ]
      rwa [hdu] at hd
    have hv_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (invKernelDeriv y m) (invKernelDeriv y (m + 1) x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rcases hx with ⟨hx0, hx1⟩
      have hpos : 0 < 1 - x * y := by nlinarith
      exact hasDerivAt_invKernelDeriv y m hpos.ne'
    have hu'_int : IntervalIntegrable u' volume 0 1 := by
      have hcd : ContDiff ℝ (n - m) (beukersPoly n) := beukersPoly_contDiff n (n - m)
      have hcont : Continuous u' := hcd.continuous_iteratedDeriv' (n - m)
      exact hcont.intervalIntegrable 0 1
    have hv'_int : IntervalIntegrable (invKernelDeriv y (m + 1)) volume 0 1 :=
      (continuousOn_invKernelDeriv hy0 hy1 (m + 1)).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_deriv hu_deriv hv'_int hu'_int
    have hu1 : u 1 = 0 := iteratedDeriv_beukersPoly_one hsub_lt
    have hu0 : u 0 = 0 := iteratedDeriv_beukersPoly_zero hsub_lt
    have hcomm1 : ∫ x in (0 : ℝ)..1, u' x * invKernelDeriv y m x =
        ∫ x in (0 : ℝ)..1, invKernelDeriv y m x * u' x := by
      refine intervalIntegral.integral_congr fun x _ => mul_comm _ _
    have hcomm2 : ∫ x in (0 : ℝ)..1, invKernelDeriv y (m + 1) x * u x =
        ∫ x in (0 : ℝ)..1, u x * invKernelDeriv y (m + 1) x := by
      refine intervalIntegral.integral_congr fun x _ => mul_comm _ _
    rw [hcomm1, hibp, hu1, hu0, mul_zero, mul_zero, sub_zero, zero_sub, hcomm2, pow_succ]
    ring

/-- Full `n`-fold integration by parts in `x` for fixed `y ∈ [0, 1)`:
`∫ x in 0..1, P_n(x) / (1 - x*y) = (-1)^n * ∫ x in 0..1, x^n (1-x)^n y^n / (1 - x*y)^(n+1)`. -/
theorem integral_shiftedLegendre_div_eq (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∫ x in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / (1 - x * y) =
      (-1 : ℝ) ^ n *
        ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1) := by
  have hibp := ibp_beukersPoly_step n hy0 hy1 n le_rfl
  simp only [Nat.sub_self, iteratedDeriv_zero] at hibp
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hlhs : ∫ x in (0 : ℝ)..1, iteratedDeriv n (beukersPoly n) x * invKernelDeriv y 0 x =
      (n.factorial : ℝ) *
        ∫ x in (0 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / (1 - x * y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold beukersPoly invKernelDeriv
    rw [← factorial_mul_shiftedLegendre_eval]
    simp only [Nat.factorial_zero, pow_zero, zero_add, pow_one, Nat.cast_one, mul_one]
    ring
  have hrhs : ∫ x in (0 : ℝ)..1, beukersPoly n x * invKernelDeriv y n x =
      (n.factorial : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold beukersPoly invKernelDeriv
    ring
  rw [hlhs, hrhs] at hibp
  apply mul_left_cancel₀ hfac_ne
  linarith

/-- Finite sum of `IntegrableOn` functions is `IntegrableOn`. -/
theorem integrableOn_finset_sum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {f : ι → ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hf : ∀ i ∈ I, IntegrableOn (f i) s) :
    IntegrableOn (fun p => ∑ i ∈ I, f i p) s := by
  induction I using Finset.induction_on with
  | empty =>
    simp
  | @insert a I ha ih =>
    have hfun : (fun p : ℝ × ℝ => ∑ i ∈ insert a I, f i p) =
        (fun p : ℝ × ℝ => f a p + ∑ i ∈ I, f i p) := by
      funext p
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Product integrability of `P_n(x) * (1 - y)^n / (1 - x * y)` on the unit square. -/
theorem integrableOn_shiftedLegendre_div (n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ =>
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1 * (1 - p.2) ^ n / (1 - p.1 * p.2))
      unitSquare := by
  have hexpand : (fun p : ℝ × ℝ =>
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1 * (1 - p.2) ^ n / (1 - p.1 * p.2)) =
      (fun p : ℝ × ℝ =>
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          ((shiftedLegendreCoeff n r : ℝ) * ((-1 : ℝ) ^ s * (n.choose s : ℝ))) *
            (p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2))) := by
    funext p
    rw [shiftedLegendre_eval_real]
    have h1y : (1 - p.2) ^ n =
        ∑ s ∈ Finset.range (n + 1), (-1 : ℝ) ^ s * (n.choose s : ℝ) * p.2 ^ s := by
      have h := add_pow (-p.2) (1 : ℝ) n
      rw [add_comm, ← sub_eq_add_neg] at h
      rw [h]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [h1y, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold shiftedLegendreCoeff
    push_cast
    ring
  rw [hexpand]
  refine integrableOn_finset_sum _ fun r _ => ?_
  refine integrableOn_finset_sum _ fun s _ => ?_
  exact (integrableOn_monomial_div_unitSquare r s).const_mul _

/-- **Beukers `n`-Fold Integration-by-Parts Identity:**
`(-1)^n * beukersZeta2Integral n = ∫ x in 0..1, ∫ y in 0..1, P_n(x) * (1 - y)^n / (1 - x * y)`. -/
theorem neg_one_pow_mul_beukersZeta2Integral (n : ℕ) :
    (-1 : ℝ) ^ n * beukersZeta2Integral n =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * (1 - y) ^ n / (1 - x * y) := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  have hswap_beukers : beukersZeta2Integral n =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (x * (1 - x) * y * (1 - y)) ^ n / (1 - x * y) ^ (n + 1) := by
    unfold beukersZeta2Integral
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    rw [Set.uIoc_of_le hle]
    exact integrableOn_beukersIntegrand n
  have hswap_leg :
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * (1 - y) ^ n / (1 - x * y) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * (1 - y) ^ n / (1 - x * y) := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    rw [Set.uIoc_of_le hle]
    exact integrableOn_shiftedLegendre_div n
  rw [hswap_beukers, hswap_leg, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards with y hy
  rcases hy with ⟨hy0, hy1⟩
  have hleg_y : ∫ x in (0 : ℝ)..1,
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * (1 - y) ^ n / (1 - x * y) =
      (1 - y) ^ n * ∫ x in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / (1 - x * y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have hbeuk_y : (-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..1,
      (x * (1 - x) * y * (1 - y)) ^ n / (1 - x * y) ^ (n + 1) =
      (1 - y) ^ n * ((-1 : ℝ) ^ n * ∫ x in (0 : ℝ)..1,
        x ^ n * (1 - x) ^ n * y ^ n / (1 - x * y) ^ (n + 1)) := by
    rw [← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ n),
      ← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ n),
      ← intervalIntegral.integral_const_mul ((1 - y) ^ n)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [mul_pow, mul_pow, mul_pow]
    ring
  rw [hleg_y, hbeuk_y, integral_shiftedLegendre_div_eq n hy0.le hy1]

/-! ## Section 5: Exact `lcmUpto n ^ 2` Linear Forms & Apéry `ζ(2)` Numbers -/

/-- The `n`-th Apéry number for `ζ(2)`: `b_n = ∑_{k=0}^n C(n, k)^2 * C(n + k, k)`. -/
def aperyZeta2B (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * (n + k).choose k

theorem aperyZeta2B_pos (n : ℕ) : 0 < aperyZeta2B n := by
  unfold aperyZeta2B
  have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum (f := fun k => (n.choose k) ^ 2 * (n + k).choose k)
    (fun _ _ => Nat.zero_le _) hmem
  simp only [Nat.choose_zero_right, one_pow, mul_one] at hle
  omega

/-- Elementary sum-of-squares inequality for nonnegative finite sequences:
`∑ i ∈ s, (a i)^2 ≤ (∑ i ∈ s, a i)^2`. -/
theorem sum_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i) ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Sharp Prefactor-1 Golden-Ratio Upper Bound on the Apéry `ζ(2)` Numbers:**
For every `n : ℕ`, `(aperyZeta2B n : ℝ) ≤ (((1 + √5) / 2) ^ 5) ^ n`. -/
theorem aperyZeta2B_cast_le_phi_pow_five (n : ℕ) :
    (aperyZeta2B n : ℝ) ≤ (((1 + Real.sqrt 5) / 2) ^ (5 : ℕ)) ^ n := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_pos : 0 < φ := by positivity
  have hφ_sq : φ ^ 2 = φ + 1 := by
    simp only [φ]
    linear_combination (1 / 4 : ℝ) * h5
  have hφ_inv : 1 + φ⁻¹ = φ := by
    field_simp [hφ_pos.ne']
    linarith [hφ_sq]
  have hchoose_bound : ∀ k : ℕ, ((n + k).choose k : ℝ) ≤ φ ^ (n + 2 * k) := by
    intro k
    have hpow := add_pow (φ⁻¹) (1 : ℝ) (n + k)
    rw [add_comm, hφ_inv] at hpow
    have hmem : k ∈ Finset.range (n + k + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : (φ⁻¹) ^ k * (1 : ℝ) ^ (n + k - k) * ((n + k).choose k : ℝ) ≤
        ∑ m ∈ Finset.range (n + k + 1), (φ⁻¹) ^ m * (1 : ℝ) ^ (n + k - m) * ((n + k).choose m : ℝ) :=
      Finset.single_le_sum
        (f := fun m => (φ⁻¹) ^ m * (1 : ℝ) ^ (n + k - m) * ((n + k).choose m : ℝ))
        (fun m _ => by positivity) hmem
    rw [← hpow, one_pow, mul_one] at hsingle
    have hmul := mul_le_mul_of_nonneg_left hsingle (pow_nonneg hφ_pos.le k)
    have hcancel : φ ^ k * ((φ⁻¹) ^ k * ((n + k).choose k : ℝ)) = ((n + k).choose k : ℝ) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hφ_pos.ne', one_pow, one_mul]
    rw [hcancel] at hmul
    calc ((n + k).choose k : ℝ)
        ≤ φ ^ k * φ ^ (n + k) := hmul
      _ = φ ^ (n + 2 * k) := by rw [← pow_add]; congr 1; omega
  have hsum_le : (aperyZeta2B n : ℝ) ≤
      φ ^ n * ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * φ ^ k) ^ 2 := by
    unfold aperyZeta2B
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hchoose_bound k) (sq_nonneg (n.choose k : ℝ))
    calc (n.choose k : ℝ) ^ 2 * ((n + k).choose k : ℝ)
        ≤ (n.choose k : ℝ) ^ 2 * φ ^ (n + 2 * k) := h1
      _ = φ ^ n * ((n.choose k : ℝ) * φ ^ k) ^ 2 := by
          rw [mul_pow, pow_add, ← pow_mul, mul_comm 2 k, pow_mul]
          ring
  have hsq : ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * φ ^ k) ^ 2 ≤
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * φ ^ k) ^ 2 :=
    sum_sq_le_sq_sum _ fun k _ => by positivity
  have hbinom : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * φ ^ k = φ ^ (2 * n) := by
    have h := add_pow φ (1 : ℝ) n
    rw [← hφ_sq, ← pow_mul] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm]
  calc (aperyZeta2B n : ℝ)
      ≤ φ ^ n * ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * φ ^ k) ^ 2 := hsum_le
    _ ≤ φ ^ n * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * φ ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (pow_nonneg hφ_pos.le n)
    _ = φ ^ n * (φ ^ (2 * n)) ^ 2 := by rw [hbinom]
    _ = (φ ^ 5) ^ n := by rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega

/-- Helper: when `1 ≤ d ≤ n`, `(lcmUpto n : ℝ) * (1 / (d : ℝ)) = ((lcmUpto n / d : ℕ) : ℝ)`. -/
theorem lcmUpto_mul_one_div_eq_natDiv {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * (1 / (d : ℝ)) =
      ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / d : ℕ) : ℝ) := by
  have hdvd : d ∣ PiTower.ArcsinDenominatorAndS6.lcmUpto n :=
    PiTower.ArcsinDenominatorAndS6.dvd_lcmUpto_of_le hd1 hdn
  have hmul : d * (PiTower.ArcsinDenominatorAndS6.lcmUpto n / d) =
      PiTower.ArcsinDenominatorAndS6.lcmUpto n := Nat.mul_div_cancel' hdvd
  have hmulR : (d : ℝ) * ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / d : ℕ) : ℝ) =
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) := by exact_mod_cast hmul
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  rw [← hmulR]
  field_simp [hd_ne]

/-- Exact integer rational part of `(lcmUpto n)^2 * ∫_0^1 ∫_0^1 x^r y^s / (1 - xy) dy dx`
for `0 ≤ r, s ≤ n`. -/
def clearedMonomialRatPart (n r s : ℕ) : ℤ :=
  if r = s then
    -(∑ m ∈ Finset.range r, (((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (m + 1)) ^ 2 : ℕ) : ℤ))
  else if s < r then
    ∑ m ∈ Finset.range (r - s),
      (((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (r - s)) *
        (PiTower.ArcsinDenominatorAndS6.lcmUpto n / (s + m + 1)) : ℕ) : ℤ)
  else
    ∑ m ∈ Finset.range (s - r),
      (((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (s - r)) *
        (PiTower.ArcsinDenominatorAndS6.lcmUpto n / (r + m + 1)) : ℕ) : ℤ)

/-- Exact `(lcmUpto n)^2`-cleared evaluation of every monomial double integral for `r, s ≤ n`. -/
theorem lcmUpto_sq_mul_monomial_integral {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y)) =
      (if r = s then (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * zetaTwo else 0) +
        (clearedMonomialRatPart n r s : ℝ) := by
  by_cases hrs : r = s
  · subst hrs
    rw [integral_monomial_div_diag]
    simp only [↓reduceIte, clearedMonomialRatPart]
    push_cast
    rw [mul_sub, Finset.mul_sum, sub_eq_add_neg]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m < r := Finset.mem_range.mp hm
    have h1 := lcmUpto_mul_one_div_eq_natDiv (n := n) (d := m + 1) (by omega) (by omega)
    have hsq := congrArg (fun t : ℝ => t ^ 2) h1
    push_cast at hsq ⊢
    rw [mul_pow, one_div_pow] at hsq
    exact hsq
  · simp only [hrs, ↓reduceIte, zero_add, clearedMonomialRatPart]
    by_cases hlt : s < r
    · rw [integral_monomial_div_of_lt hlt]
      simp only [hlt, ↓reduceIte, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmd : m < r - s := Finset.mem_range.mp hm
      have h1 := lcmUpto_mul_one_div_eq_natDiv (n := n) (d := r - s) (by omega) (by omega)
      have h2 := lcmUpto_mul_one_div_eq_natDiv (n := n) (d := s + m + 1) (by omega) (by omega)
      have hprod := congrArg₂ (· * ·) h1 h2
      calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
            (1 / ((r - s : ℕ) : ℝ) * (1 / ((s + m + 1 : ℕ) : ℝ)))
          = ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * (1 / ((r - s : ℕ) : ℝ))) *
            ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * (1 / ((s + m + 1 : ℕ) : ℝ))) := by
              ring
        _ = ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (r - s) : ℕ) : ℝ) *
            ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (s + m + 1) : ℕ) : ℝ) := hprod
    · have hgt : r < s := by omega
      rw [integral_monomial_div_symm, integral_monomial_div_of_lt hgt]
      simp only [hlt, ↓reduceIte, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmd : m < s - r := Finset.mem_range.mp hm
      have h1 := lcmUpto_mul_one_div_eq_natDiv (n := n) (d := s - r) (by omega) (by omega)
      have h2 := lcmUpto_mul_one_div_eq_natDiv (n := n) (d := r + m + 1) (by omega) (by omega)
      have hprod := congrArg₂ (· * ·) h1 h2
      calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
            (1 / ((s - r : ℕ) : ℝ) * (1 / ((r + m + 1 : ℕ) : ℝ)))
          = ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * (1 / ((s - r : ℕ) : ℝ))) *
            ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * (1 / ((r + m + 1 : ℕ) : ℝ))) := by
              ring
        _ = ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (s - r) : ℕ) : ℝ) *
            ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (r + m + 1) : ℕ) : ℝ) := hprod

/-- Exact integer coefficient weight `(-1)^r C(n,r) C(n+r,r) * (-1)^s C(n,s)` in the
expansion of `P_n(x) * (1 - y)^n`. -/
def beukersPairWeight (n r s : ℕ) : ℤ :=
  shiftedLegendreCoeff n r * ((-1 : ℤ) ^ s * (n.choose s : ℤ))

/-- Computable integer denominator `Q_n = (lcmUpto n)^2 * aperyZeta2B n > 0` in the `n`-th
Beukers linear form for `ζ(2)`. -/
def beukersZeta2Denom (n : ℕ) : ℤ :=
  (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℤ) ^ 2 * (aperyZeta2B n : ℤ)

/-- Computable integer numerator `A_n` in the `n`-th Beukers linear form for `ζ(2)`. -/
def beukersZeta2Numer (n : ℕ) : ℤ :=
  -(∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
    beukersPairWeight n r s * clearedMonomialRatPart n r s)

theorem beukersZeta2Denom_pos (n : ℕ) : 0 < beukersZeta2Denom n := by
  unfold beukersZeta2Denom
  have h1 : 0 < PiTower.ArcsinDenominatorAndS6.lcmUpto n :=
    PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos n
  have h2 : 0 < aperyZeta2B n := aperyZeta2B_pos n
  positivity

/-- Finite sum linearity of `setIntegral` for `IntegrableOn` summands. -/
theorem setIntegral_finset_sum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {f : ι → ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hf : ∀ i ∈ I, IntegrableOn (f i) s) :
    ∫ p in s, ∑ i ∈ I, f i p = ∑ i ∈ I, ∫ p in s, f i p := by
  induction I using Finset.induction_on with
  | empty =>
    simp
  | @insert a I ha ih =>
    have hfun : (fun p : ℝ × ℝ => ∑ i ∈ insert a I, f i p) =
        (fun p : ℝ × ℝ => f a p + ∑ i ∈ I, f i p) := by
      funext p
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a I))
      (integrableOn_finset_sum I fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Expansion of the Legendre double integral into a finite sum of monomial double integrals. -/
theorem integral_shiftedLegendre_mul_eq_sum (n : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * (1 - y) ^ n / (1 - x * y) =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        (beukersPairWeight n r s : ℝ) *
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y)) := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  have hset_lhs :
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * (1 - y) ^ n / (1 - x * y) =
      ∫ p in unitSquare,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1 * (1 - p.2) ^ n / (1 - p.1 * p.2) := by
    simp_rw [intervalIntegral.integral_of_le hle]
    unfold unitSquare
    rw [Measure.volume_eq_prod]
    exact (setIntegral_prod
      (fun p : ℝ × ℝ => ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1 *
        (1 - p.2) ^ n / (1 - p.1 * p.2))
      (by rw [← Measure.volume_eq_prod]; exact integrableOn_shiftedLegendre_div n)).symm
  have hset_mon : ∀ r s : ℕ,
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y) =
      ∫ p in unitSquare, p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2) := by
    intro r s
    simp_rw [intervalIntegral.integral_of_le hle]
    unfold unitSquare
    rw [Measure.volume_eq_prod]
    exact (setIntegral_prod (fun p : ℝ × ℝ => p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2))
      (by rw [← Measure.volume_eq_prod]; exact integrableOn_monomial_div_unitSquare r s)).symm
  rw [hset_lhs]
  simp_rw [hset_mon]
  have hexpand : (fun p : ℝ × ℝ =>
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1 * (1 - p.2) ^ n / (1 - p.1 * p.2)) =
      (fun p : ℝ × ℝ =>
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          (beukersPairWeight n r s : ℝ) * (p.1 ^ r * p.2 ^ s / (1 - p.1 * p.2))) := by
    funext p
    rw [shiftedLegendre_eval_real]
    have h1y : (1 - p.2) ^ n =
        ∑ s ∈ Finset.range (n + 1), (-1 : ℝ) ^ s * (n.choose s : ℝ) * p.2 ^ s := by
      have h := add_pow (-p.2) (1 : ℝ) n
      rw [add_comm, ← sub_eq_add_neg] at h
      rw [h]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [h1y, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold beukersPairWeight shiftedLegendreCoeff
    push_cast
    ring
  rw [hexpand]
  rw [setIntegral_finset_sum _ fun r _ =>
    integrableOn_finset_sum _ fun s _ => (integrableOn_monomial_div_unitSquare r s).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [setIntegral_finset_sum _ fun s _ => (integrableOn_monomial_div_unitSquare r s).const_mul _]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_const_mul _ _

/-- **Exact `lcmUpto n ^ 2` Linear Form in `ζ(2)`:**
For every `n : ℕ`,
`(beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ) =
  (-1 : ℝ) ^ n * (lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n`. -/
theorem beukers_linear_form_eq (n : ℕ) :
    (beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ) =
      (-1 : ℝ) ^ n * (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
        beukersZeta2Integral n := by
  have hibp := neg_one_pow_mul_beukersZeta2Integral n
  rw [integral_shiftedLegendre_mul_eq_sum] at hibp
  have hmul := congrArg (fun t : ℝ => (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * t) hibp
  have hlhs_eq : (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
      ((-1 : ℝ) ^ n * beukersZeta2Integral n) =
      (-1 : ℝ) ^ n * (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
        beukersZeta2Integral n := by ring
  rw [hlhs_eq] at hmul
  rw [hmul, Finset.mul_sum]
  have hinner :
      ∑ r ∈ Finset.range (n + 1),
        (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
          ∑ s ∈ Finset.range (n + 1),
            (beukersPairWeight n r s : ℝ) *
              (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y)) =
      (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        (beukersPairWeight n r s : ℝ) *
          (if r = s then (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * zetaTwo else 0)) +
      (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        (beukersPairWeight n r s : ℝ) * (clearedMonomialRatPart n r s : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hclear := lcmUpto_sq_mul_monomial_integral hrn hsn
    calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
          ((beukersPairWeight n r s : ℝ) *
            (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y)))
        = (beukersPairWeight n r s : ℝ) *
          ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
            (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ r * y ^ s / (1 - x * y))) := by ring
      _ = (beukersPairWeight n r s : ℝ) *
          ((if r = s then (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * zetaTwo else 0) +
            (clearedMonomialRatPart n r s : ℝ)) := by rw [hclear]
      _ = _ := by ring
  rw [hinner]
  have hdiag :
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        (beukersPairWeight n r s : ℝ) *
          (if r = s then (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * zetaTwo else 0) =
      (beukersZeta2Denom n : ℝ) * zetaTwo := by
    have hstep : ∀ r ∈ Finset.range (n + 1),
        ∑ s ∈ Finset.range (n + 1),
          (beukersPairWeight n r s : ℝ) *
            (if r = s then (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * zetaTwo else 0) =
        (beukersPairWeight n r r : ℝ) *
          ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * zetaTwo) := by
      intro r hr
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq (Finset.range (n + 1)) r]
      simp only [hr, ↓reduceIte]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
    have hsum_b : ∑ r ∈ Finset.range (n + 1), (beukersPairWeight n r r : ℝ) = (aperyZeta2B n : ℝ) := by
      unfold aperyZeta2B beukersPairWeight shiftedLegendreCoeff
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← mul_pow]
        norm_num
      calc (-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ) *
            ((-1 : ℝ) ^ r * (n.choose r : ℝ))
          = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * ((n.choose r : ℝ) ^ 2 * ((n + r).choose r : ℝ)) := by
              ring
        _ = (n.choose r : ℝ) ^ 2 * ((n + r).choose r : ℝ) := by rw [hsign, one_mul]
    rw [hsum_b]
    unfold beukersZeta2Denom
    push_cast
    ring
  rw [hdiag]
  unfold beukersZeta2Numer
  push_cast
  ring

/-- Existential positive-sign form of `beukers_linear_form_eq`:
for every `n : ℕ`, there exist `q, p ∈ ℤ` with `q * zetaTwo - p = (lcmUpto n)^2 * I_n`. -/
theorem exists_lcmUpto_sq_linear_form (n : ℕ) :
    ∃ q p : ℤ, (q : ℝ) * zetaTwo - (p : ℝ) =
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n := by
  refine ⟨(-1 : ℤ) ^ n * beukersZeta2Denom n, (-1 : ℤ) ^ n * beukersZeta2Numer n, ?_⟩
  push_cast
  have h := beukers_linear_form_eq n
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc (-1 : ℝ) ^ n * (beukersZeta2Denom n : ℝ) * zetaTwo -
        (-1 : ℝ) ^ n * (beukersZeta2Numer n : ℝ)
      = (-1 : ℝ) ^ n * ((beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ)) := by ring
    _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
          (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n) := by rw [h]
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n) := by ring
    _ = (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n := by
          rw [hsign, one_mul]

/-! ## Section 6: Unconditional, `irrational_pi`-Free Irrationality & Effective Measure of `ζ(2)` -/

theorem beukers_linear_form_abs_eq (n : ℕ) :
    |(beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ)| =
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n := by
  rw [beukers_linear_form_eq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (beukersZeta2Integral_pos n)]

theorem beukers_linear_form_ne_zero (n : ℕ) :
    (beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ) ≠ 0 := by
  intro h0
  have habs := beukers_linear_form_abs_eq n
  rw [h0, abs_zero] at habs
  have hlcm : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 := by
    have : 0 < PiTower.ArcsinDenominatorAndS6.lcmUpto n :=
      PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos n
    positivity
  have hint := beukersZeta2Integral_pos n
  have hpos : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
      beukersZeta2Integral n := mul_pos hlcm hint
  linarith

/-- Geometric decay ratio `((149 / 50)^2 * ((√5 - 1)/2)^5) < 1` from `ChebyshevSubThreeLcm`. -/
theorem beukers_decay_ratio_lt_one :
    ((149 : ℝ) / 50) ^ (2 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) < 1 := by
  have hmargin := PiTower.ChebyshevSubThreeLcm.zeta2_beukers_margin_pos_149_div_50
  have hpos : 0 < ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) := pow_pos phiInv_pos 5
  have hmul := mul_lt_mul_of_pos_right hmargin hpos
  have hprod : ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) = 1 := by
    rw [← mul_pow, mul_comm, phiInv_mul_phi, one_pow]
  rwa [hprod] at hmul

/-- Explicit geometric upper bound on the `n`-th Beukers linear form using
`ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow`. -/
theorem beukers_linear_form_le_geom (n : ℕ) :
    |(beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ)| ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * zetaTwo *
        (((149 : ℝ) / 50) ^ (2 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n := by
  rw [beukers_linear_form_abs_eq]
  have hlcm := PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow n
  have hlcm_sq : (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 *
        (((149 : ℝ) / 50) ^ (2 : ℕ)) ^ n := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hlcm 2
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at h
    exact h
  have hint := beukersZeta2Integral_le_phiInv_pow n
  rw [beukersZeta2Integral_zero] at hint
  have hmul := mul_le_mul hlcm_sq hint (beukersZeta2Integral_pos n).le (by positivity)
  calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n
      ≤ ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 *
          (((149 : ℝ) / 50) ^ (2 : ℕ)) ^ n) *
          (zetaTwo * (((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n) := hmul
    _ = (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * zetaTwo *
          ((((149 : ℝ) / 50) ^ (2 : ℕ)) ^ n * (((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n) := by
          ring
    _ = (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * zetaTwo *
          (((149 : ℝ) / 50) ^ (2 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n := by
          rw [← mul_pow]

/-- The Beukers linear forms tend to `0` as `n → ∞`. -/
theorem beukers_linear_form_tendsto_zero :
    Tendsto (fun n : ℕ => |(beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ)|)
      atTop (nhds 0) := by
  set r : ℝ := ((149 : ℝ) / 50) ^ (2 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)
  have hr0 : 0 ≤ r := by
    have := phiInv_pos.le
    positivity
  have hr1 : r < 1 := beukers_decay_ratio_lt_one
  have hpow : Tendsto (fun n : ℕ => r ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hupper : Tendsto (fun n : ℕ =>
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * zetaTwo * r ^ n)
      atTop (nhds 0) := by
    simpa using hpow.const_mul ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * zetaTwo)
  exact squeeze_zero (fun n => abs_nonneg _) beukers_linear_form_le_geom hupper

/-- **Main Theorem (Unconditional, PNT-Free, `irrational_pi`-Free Irrationality of `ζ(2)`):**
`∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2` is irrational, proved purely from Beukers's (1979) shifted-
Legendre double integral and the elementary Sylvester–Chebyshev `2.98^n` LCM bound, with zero
dependency on `irrational_pi`, `transcendental_pi`, `hasSum_zeta_two`, or `π² / 6`. -/
theorem beukers_irrational_zeta_two : Irrational zetaTwo :=
  PiTower.IrrationalityMeasureCertificate.irrational_of_linear_forms
    zetaTwo beukersZeta2Numer beukersZeta2Denom
    (fun N => ⟨N, le_rfl, beukers_linear_form_ne_zero N⟩)
    beukers_linear_form_tendsto_zero

/-! ### Unconditional PNT-Free Effective Irrationality Measure of `ζ(2)` -/

/-- Consecutive `2 × 2` integer approximant matrix `[[A_n, Q_n], [A_{n+1}, Q_{n+1}]]`. -/
def beukersMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![beukersZeta2Numer n, beukersZeta2Denom n;
     beukersZeta2Numer (n + 1), beukersZeta2Denom (n + 1)]

/-- **Sign-Alternation Wronskian Non-Vanishing (`(beukersMatrix n).det ≠ 0`):**
Proved directly from the strict sign alternation `(-1)^n` of the Beukers remainders without
invoking Apéry's three-term recurrence. -/
theorem beukersMatrix_det_ne_zero (n : ℕ) : (beukersMatrix n).det ≠ 0 := by
  intro hdet
  rw [beukersMatrix, Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hdetR : (beukersZeta2Numer n : ℝ) * (beukersZeta2Denom (n + 1) : ℝ) -
      (beukersZeta2Denom n : ℝ) * (beukersZeta2Numer (n + 1) : ℝ) = 0 := by
    exact_mod_cast hdet
  have hrel : (beukersZeta2Denom (n + 1) : ℝ) *
        ((beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ)) =
      (beukersZeta2Denom n : ℝ) *
        ((beukersZeta2Denom (n + 1) : ℝ) * zetaTwo - (beukersZeta2Numer (n + 1) : ℝ)) := by
    linarith
  rw [beukers_linear_form_eq n, beukers_linear_form_eq (n + 1), pow_succ (-1 : ℝ) n] at hrel
  have hcancel : (-1 : ℝ) ^ n *
      ((beukersZeta2Denom (n + 1) : ℝ) *
          (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n +
        (beukersZeta2Denom n : ℝ) *
          (PiTower.ArcsinDenominatorAndS6.lcmUpto (n + 1) : ℝ) ^ 2 *
          beukersZeta2Integral (n + 1)) = 0 := by
    linarith
  have hsum0 := (mul_eq_zero.mp hcancel).resolve_left (pow_ne_zero n (by norm_num))
  have hQ0 : (0 : ℝ) < (beukersZeta2Denom n : ℝ) := by exact_mod_cast beukersZeta2Denom_pos n
  have hQ1 : (0 : ℝ) < (beukersZeta2Denom (n + 1) : ℝ) := by
    exact_mod_cast beukersZeta2Denom_pos (n + 1)
  have hd0 : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 := by
    have := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos n; positivity
  have hd1 : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto (n + 1) : ℝ) ^ 2 := by
    have := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (n + 1); positivity
  have hI0 := beukersZeta2Integral_pos n
  have hI1 := beukersZeta2Integral_pos (n + 1)
  have hpos : (0 : ℝ) < (beukersZeta2Denom (n + 1) : ℝ) *
        (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 * beukersZeta2Integral n +
      (beukersZeta2Denom n : ℝ) *
        (PiTower.ArcsinDenominatorAndS6.lcmUpto (n + 1) : ℝ) ^ 2 *
        beukersZeta2Integral (n + 1) := by positivity
  linarith

/-- PNT-free Beukers growth exponent `σ = 5 log φ + 2 log (149 / 50)`. -/
noncomputable def beukersSigma : ℝ :=
  5 * Real.log ((1 + Real.sqrt 5) / 2) + 2 * Real.log ((149 : ℝ) / 50)

/-- PNT-free Beukers decay exponent `τ = 5 log φ - 2 log (149 / 50) > 0`. -/
noncomputable def beukersTau : ℝ :=
  5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log ((149 : ℝ) / 50)

theorem beukersTau_pos : 0 < beukersTau :=
  PiTower.ChebyshevSubThreeLcm.zeta2_beukers_log_slope_pos_149_div_50

theorem beukersSigma_pos : 0 < beukersSigma := by
  unfold beukersSigma
  have hφ : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by linarith [sqrt_five_gt_two]
  have h1 : 0 < Real.log ((1 + Real.sqrt 5) / 2) := Real.log_pos hφ
  have h2 : 0 < Real.log ((149 : ℝ) / 50) := Real.log_pos (by norm_num)
  linarith

theorem beukersZeta2Denom_exp_bound (n : ℕ) :
    |(beukersZeta2Denom n : ℝ)| ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * Real.exp (beukersSigma * n) := by
  have hpos : (0 : ℝ) < (beukersZeta2Denom n : ℝ) := by exact_mod_cast beukersZeta2Denom_pos n
  rw [abs_of_pos hpos]
  have hlcm := PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow n
  have hlcm_sq : (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 *
        (((149 : ℝ) / 50) ^ (2 : ℕ)) ^ n := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hlcm 2
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at h
    exact h
  have hb := aperyZeta2B_cast_le_phi_pow_five n
  have hexp : Real.exp (beukersSigma * n) =
      (((1 + Real.sqrt 5) / 2) ^ (5 : ℕ)) ^ n * (((149 : ℝ) / 50) ^ (2 : ℕ)) ^ n := by
    unfold beukersSigma
    have hφ_pos : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by positivity
    rw [add_mul, Real.exp_add]
    have h1 : Real.exp (5 * Real.log ((1 + Real.sqrt 5) / 2) * n) =
        (((1 + Real.sqrt 5) / 2) ^ (5 : ℕ)) ^ n := by
      rw [show 5 * Real.log ((1 + Real.sqrt 5) / 2) * n =
          (n : ℝ) * ((5 : ℕ) * Real.log ((1 + Real.sqrt 5) / 2)) by push_cast; ring,
        ← Real.log_pow, Real.exp_nat_mul, Real.exp_log (pow_pos hφ_pos 5)]
    have h2 : Real.exp (2 * Real.log ((149 : ℝ) / 50) * n) =
        (((149 : ℝ) / 50) ^ (2 : ℕ)) ^ n := by
      rw [show 2 * Real.log ((149 : ℝ) / 50) * n =
          (n : ℝ) * ((2 : ℕ) * Real.log ((149 : ℝ) / 50)) by push_cast; ring,
        ← Real.log_pow, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h1, h2]
  rw [hexp]
  unfold beukersZeta2Denom
  push_cast
  have hmul := mul_le_mul hlcm_sq hb (Nat.cast_nonneg _) (by positivity)
  linarith

theorem beukers_rem_exp_bound (n : ℕ) :
    |(beukersZeta2Denom n : ℝ) * zetaTwo - (beukersZeta2Numer n : ℝ)| ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * zetaTwo *
        Real.exp (-beukersTau * n) := by
  have hexp : Real.exp (-beukersTau * n) =
      (((149 : ℝ) / 50) ^ (2 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ)) ^ n := by
    unfold beukersTau
    have hφ_pos : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by positivity
    have hinv_eq : ((Real.sqrt 5 - 1) / 2) = ((1 + Real.sqrt 5) / 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left phiInv_mul_phi
    have hbase : ((149 : ℝ) / 50) ^ (2 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) =
        Real.exp (- (5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log ((149 : ℝ) / 50))) := by
      rw [neg_sub, Real.exp_sub,
        show 2 * Real.log ((149 : ℝ) / 50) = ((2 : ℕ) : ℝ) * Real.log ((149 : ℝ) / 50) by norm_num,
        show 5 * Real.log ((1 + Real.sqrt 5) / 2) =
          ((5 : ℕ) : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) by norm_num,
        ← Real.log_pow, ← Real.log_pow, Real.exp_log (by norm_num),
        Real.exp_log (pow_pos hφ_pos 5), hinv_eq, inv_pow, div_eq_mul_inv]
      ring
    rw [hbase, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  exact beukers_linear_form_le_geom n

/-- **Full Bridge Discharge for `IrrationalityMeasureCertificate` on `ζ(2)`:**
Every hypothesis of `cmf_irrationality_measure_bound` and `cmf_irrationality_measure_le` holds
unconditionally for `θ = zetaTwo`, `P = beukersMatrix`, `σ = beukersSigma`, `τ = beukersTau`. -/
theorem beukers_zeta_two_satisfies_measure_bridge :
    0 < beukersSigma ∧ 0 < beukersTau ∧
    (1 : ℝ) ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * Real.exp beukersSigma ∧
    0 < (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * zetaTwo ∧
    (∀ n, (beukersMatrix n).det ≠ 0) ∧
    (∀ n (i : Fin 2), |(beukersMatrix n i 1 : ℝ)| ≤
      ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * Real.exp beukersSigma) *
        Real.exp (beukersSigma * n)) ∧
    (∀ n (i : Fin 2), |(beukersMatrix n i 1 : ℝ) * zetaTwo - (beukersMatrix n i 0 : ℝ)| ≤
      ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 * zetaTwo) *
        Real.exp (-beukersTau * n)) := by
  have hC1 : (1 : ℝ) ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 := by
    have : 1 ≤ PiTower.ChebyshevSubThreeLcm.chebSubThreeConst :=
      PiTower.ChebyshevSubThreeLcm.chebSubThreeConst_pos
    have : (1 : ℝ) ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) := by exact_mod_cast this
    nlinarith
  have hexp1 : (1 : ℝ) ≤ Real.exp beukersSigma := Real.one_le_exp beukersSigma_pos.le
  refine ⟨beukersSigma_pos, beukersTau_pos, by nlinarith,
    mul_pos (by linarith) zetaTwo_pos, beukersMatrix_det_ne_zero, ?_, ?_⟩
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, beukersMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := beukersZeta2Denom_exp_bound n
      have hle : Real.exp (beukersSigma * n) ≤
          Real.exp beukersSigma * Real.exp (beukersSigma * n) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hexp1
      calc |(beukersZeta2Denom n : ℝ)|
          ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 *
              Real.exp (beukersSigma * n) := h0
        _ ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 2 *
              (Real.exp beukersSigma * Real.exp (beukersSigma * n)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    · simp only [Fin.mk_one, beukersMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := beukersZeta2Denom_exp_bound (n + 1)
      have heq : Real.exp (beukersSigma * ((n + 1 : ℕ) : ℝ)) =
          Real.exp beukersSigma * Real.exp (beukersSigma * n) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [heq] at h1
      linarith
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, beukersMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact beukers_rem_exp_bound n
    · simp only [Fin.mk_one, beukersMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := beukers_rem_exp_bound (n + 1)
      have hle : Real.exp (-beukersTau * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-beukersTau * n) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith [beukersTau_pos]
      exact h1.trans (mul_le_mul_of_nonneg_left hle (mul_pos (by linarith) zetaTwo_pos).le)

/-- **Unconditional PNT-Free Effective Irrationality Measure of `ζ(2)`:**
`μ(ζ(2)) ≤ 1 + beukersSigma / beukersTau` (where `beukersSigma = 5 log φ + 2 log(149/50)` and
`beukersTau = 5 log φ - 2 log(149/50)`). -/
theorem beukers_zeta_two_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |zetaTwo - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + beukersSigma / beukersTau + ε)) →
        (b : ℝ) ≤ B := by
  obtain ⟨hσ, hτ, hCq, hCr, hdet, hden, hrem⟩ := beukers_zeta_two_satisfies_measure_bridge
  exact PiTower.IrrationalityMeasureCertificate.cmf_irrationality_measure_le
    zetaTwo beukersMatrix beukersSigma beukersTau _ _ hσ hτ hCq hCr hdet hden hrem ε hε

/-- Certified 8-term Taylor upper bound `Real.log (149 / 50) < 1092 / 1000`. -/
theorem log_149_div_50_lt : Real.log ((149 : ℝ) / 50) < (1092 : ℝ) / 1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1092 / 1000) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

/-- Explicit numerical upper bound `1 + beukersSigma / beukersTau < 22` (`≈ 21.6555`). -/
theorem beukers_zeta_two_exponent_lt_22 :
    1 + beukersSigma / beukersTau < 22 := by
  obtain ⟨hl1, hl2⟩ := PiTower.IrrationalityMeasureCertificate.log_goldenRatio_mem
  have hφ : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hφ] at hl1 hl2
  have hlog := log_149_div_50_lt
  have hσ_le : beukersSigma ≤ 45901 / 10000 := by
    unfold beukersSigma
    linarith
  have hτ_ge : 22205 / 100000 ≤ beukersTau := by
    unfold beukersTau
    linarith
  have hmon := PiTower.IrrationalityMeasureCertificate.exponent_le_of_interval
    beukersSigma beukersTau (45901 / 10000) (22205 / 100000)
    beukersSigma_pos.le hσ_le (by norm_num) hτ_ge
  linarith [show (1 : ℝ) + (45901 / 10000) / (22205 / 100000) < 22 by norm_num]

/-- **Concrete Unconditional PNT-Free Irrationality Measure Bound `μ(ζ(2)) ≤ 22`:**
Every rational `a / b` (`b > 0`) satisfying `|zetaTwo - a / b| < b ^ (-22)` has bounded
denominator `b ≤ B`. -/
theorem beukers_zeta_two_irrationality_measure_lt_22 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |zetaTwo - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(22 : ℝ)) → (b : ℝ) ≤ B := by
  set ε : ℝ := 22 - (1 + beukersSigma / beukersTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_zeta_two_exponent_lt_22]
  obtain ⟨B, hB⟩ := beukers_zeta_two_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(1 + beukersSigma / beukersTau + ε) = -(22 : ℝ) := by
    simp only [ε]; ring
  rwa [heq]

/-! ## Section 7: O3 Concrete Identities, Kernel Sharpness & Necessity Witnesses -/

/-- Exact integer evaluations of `(beukersZeta2Denom n, beukersZeta2Numer n)` at `n = 0, 1, 2`. -/
theorem beukers_small_coeffs :
    beukersZeta2Denom 0 = 1 ∧ beukersZeta2Numer 0 = 0 ∧
    beukersZeta2Denom 1 = 3 ∧ beukersZeta2Numer 1 = 5 ∧
    beukersZeta2Denom 2 = 76 ∧ beukersZeta2Numer 2 = 125 := by
  decide

/-- Exact Beukers integral evaluation at `n = 1`: `beukersZeta2Integral 1 = 5 - 3 * zetaTwo`. -/
theorem beukersZeta2Integral_one : beukersZeta2Integral 1 = 5 - 3 * zetaTwo := by
  have h := beukers_linear_form_eq 1
  obtain ⟨_, _, hd1, hn1, _, _⟩ := beukers_small_coeffs
  have hlcm1 : PiTower.ArcsinDenominatorAndS6.lcmUpto 1 = 1 :=
    PiTower.ChebyshevLcmBound.lcmUpto_one
  rw [hd1, hn1, hlcm1] at h
  norm_num at h
  linarith

/-- Exact Beukers integral evaluation at `n = 2`: `beukersZeta2Integral 2 = 19 * zetaTwo - 125 / 4`. -/
theorem beukersZeta2Integral_two : beukersZeta2Integral 2 = 19 * zetaTwo - 125 / 4 := by
  have h := beukers_linear_form_eq 2
  obtain ⟨_, _, _, _, hd2, hn2⟩ := beukers_small_coeffs
  have hlcm2 : PiTower.ArcsinDenominatorAndS6.lcmUpto 2 = 2 :=
    PiTower.ChebyshevLcmBound.lcmUpto_two
  rw [hd2, hn2, hlcm2] at h
  norm_num at h
  linarith

/-- Concrete rational enclosure `125 / 76 < zetaTwo < 5 / 3` (`1.64473... < ζ(2) < 1.66666...`)
directly from positivity of `beukersZeta2Integral 1` and `beukersZeta2Integral 2`. -/
theorem zetaTwo_bounds_from_beukers :
    (125 : ℝ) / 76 < zetaTwo ∧ zetaTwo < 5 / 3 := by
  have h1 := beukersZeta2Integral_pos 1
  have h2 := beukersZeta2Integral_pos 2
  rw [beukersZeta2Integral_one] at h1
  rw [beukersZeta2Integral_two] at h2
  constructor <;> linarith

/-- **O3 Kernel Sharpness Witness:**
At the golden-ratio point `x = y = (√5 - 1) / 2 ∈ (0, 1)`, the Beukers kernel inequality attains
exact equality, so no constant `c < (5√5 - 11) / 2` satisfies `x(1-x)y(1-y) ≤ c * (1 - xy)` on
`[0, 1] × [0, 1]`. -/
theorem O3_beukers_kernel_sharp_at_phiInv :
    let t : ℝ := (Real.sqrt 5 - 1) / 2
    0 < t ∧ t < 1 ∧
      t * (1 - t) * t * (1 - t) = ((5 * Real.sqrt 5 - 11) / 2) * (1 - t * t) ∧
      ∀ c : ℝ, c < (5 * Real.sqrt 5 - 11) / 2 →
        ¬ (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
          x * (1 - x) * y * (1 - y) ≤ c * (1 - x * y)) := by
  intro t
  have ht0 : 0 < t := phiInv_pos
  have h5_lt : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht1 : t < 1 := by simp only [t]; linarith
  have heq : t * (1 - t) * t * (1 - t) = ((5 * Real.sqrt 5 - 11) / 2) * (1 - t * t) := by
    have hsos := beukers_kernel_sos_identity t
    simp only [t] at hsos ⊢
    linarith [show t * (1 - t) * t * (1 - t) = t ^ 2 * (1 - t) ^ 2 by ring,
      show 1 - t * t = 1 - t ^ 2 by ring]
  refine ⟨ht0, ht1, heq, fun c hc hall => ?_⟩
  have hle := hall t t ht0.le ht1.le ht0.le ht1.le
  rw [heq] at hle
  have hden : 0 < 1 - t * t := by nlinarith
  nlinarith

/-- **O3 True-Negative Witness (Finite Partial Sums Are Rational):**
Unlike the infinite sum `zetaTwo`, every finite truncation `∑_{m<N} 1 / (m + 1)^2` is rational
(not irrational). -/
theorem O3_partial_sum_zetaTwo_not_irrational (N : ℕ) :
    ¬ Irrational (∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) ^ 2) := by
  intro hirr
  refine hirr ⟨∑ m ∈ Finset.range N, (1 / ((m : ℚ) + 1) ^ 2), ?_⟩
  push_cast
  rfl

/-- **O3 Sub-`3` LCM Necessity Witness:**
The unrefined Erdős–Chebyshev base `4` fails the Beukers `ζ(2)` convergence condition
(`((1 + √5) / 2)^5 < 4^2`), confirming that tightening `lcmUpto n` below `φ^(5/2) ≈ 3.3302`
(as done in `ChebyshevSubThreeLcm`) is strictly necessary. -/
theorem O3_beukers_four_base_fails :
    (1 : ℝ) < (4 : ℝ) ^ (2 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) := by
  have hfail := PiTower.ChebyshevSubThreeLcm.O3_four_base_fails_pi_zeta2_zeta3.2.1
  have hpos : 0 < ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) := pow_pos phiInv_pos 5
  have hmul := mul_lt_mul_of_pos_right hfail hpos
  have hprod : ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ) * ((Real.sqrt 5 - 1) / 2) ^ (5 : ℕ) = 1 := by
    rw [← mul_pow, mul_comm, phiInv_mul_phi, one_pow]
  rwa [hprod] at hmul

/-! ## Section 8: Optional `irrational_pi`-Free Corollaries for `π²` and `π` via `hasSum_zeta_two` -/

/-- Identification `zetaTwo = π² / 6` from Mathlib's Fourier/Bernoulli `hasSum_zeta_two`
(used only in Section 8; `beukers_irrational_zeta_two` and `beukers_zeta_two_irrationality_measure_*`
in Section 6 have zero dependency on `hasSum_zeta_two`). -/
theorem zetaTwo_eq_pi_sq_div_six : zetaTwo = Real.pi ^ 2 / 6 := by
  have h1 : HasSum (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).mpr hasSum_zeta_two
    simpa [Finset.sum_range_one] using h
  unfold zetaTwo
  have hfun : (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) =
      (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
    funext m
    push_cast
    rfl
  rw [hfun] at h1
  exact h1.tsum_eq

/-- **Independent Beukers Proof of `Irrational (Real.pi ^ 2)`:**
Zero transitive dependency on `irrational_pi` or `transcendental_pi`. -/
theorem irrational_pi_sq_beukers : Irrational (Real.pi ^ 2) := by
  have h : Irrational (Real.pi ^ 2 / 6) := by
    rw [← zetaTwo_eq_pi_sq_div_six]
    exact beukers_irrational_zeta_two
  have hmul : Irrational ((6 : ℚ) * (Real.pi ^ 2 / 6)) := h.ratCast_mul (by norm_num)
  have heq : ((6 : ℚ) : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 := by
    push_cast
    ring
  rwa [heq] at hmul

/-- **Independent Beukers Proof of `Irrational Real.pi`:**
Zero transitive dependency on Mathlib's `irrational_pi` or `transcendental_pi`. -/
theorem irrational_pi_beukers : Irrational Real.pi := by
  rintro ⟨q, hq⟩
  refine irrational_pi_sq_beukers ⟨q ^ 2, ?_⟩
  push_cast
  rw [hq]

/-- **Unconditional PNT-Free Effective Irrationality Measure for `π²` (`μ(π²) ≤ 22`):**
Transferred from `beukers_zeta_two_irrationality_measure_le` via `zetaTwo = π² / 6` with zero
dependency on `irrational_pi` or `transcendental_pi`. -/
theorem beukers_pi_sq_irrationality_measure_lt_22 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi ^ 2 - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(22 : ℝ)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (22 - (1 + beukersSigma / beukersTau)) / 2
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_zeta_two_exponent_lt_22]
  obtain ⟨B₀, hB₀⟩ := beukers_zeta_two_irrationality_measure_le ε hε
  refine ⟨max ((6 : ℝ) ^ (22 / ε)) (B₀ / 6), fun a b hb hlt => ?_⟩
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases hsmall : (b : ℝ) ≤ (6 : ℝ) ^ (22 / ε)
  · exact le_max_of_le_left hsmall
  · push Not at hsmall
    have h6_le : (6 : ℝ) ^ (22 : ℝ) ≤ (b : ℝ) ^ ε := by
      have h1 := Real.rpow_lt_rpow (by positivity) hsmall hε
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), div_mul_cancel₀ _ hε.ne'] at h1
      exact h1.le
    have h6_exp : (6 : ℝ) ^ (22 - ε) ≤ (6 : ℝ) ^ (22 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h6b_pos : (0 : ℝ) < ((6 * b : ℕ) : ℝ) := by positivity
    have hdenom_le : (6 : ℝ) ^ (22 - ε) * (b : ℝ) ^ (22 - ε) ≤ (b : ℝ) ^ (22 : ℝ) := by
      calc (6 : ℝ) ^ (22 - ε) * (b : ℝ) ^ (22 - ε)
          ≤ (b : ℝ) ^ ε * (b : ℝ) ^ (22 - ε) :=
            mul_le_mul_of_nonneg_right (h6_exp.trans h6_le) (by positivity)
        _ = (b : ℝ) ^ (ε + (22 - ε)) := (Real.rpow_add hbR _ _).symm
        _ = (b : ℝ) ^ (22 : ℝ) := by ring_nf
    have hinv_le : (b : ℝ) ^ (-(22 : ℝ)) / 6 < ((6 * b : ℕ) : ℝ) ^ (-(1 + beukersSigma / beukersTau + ε)) := by
      have hexp_eq : -(1 + beukersSigma / beukersTau + ε) = -(22 - ε) := by
        simp only [ε]; ring
      rw [hexp_eq, Real.rpow_neg h6b_pos.le, Real.rpow_neg hbR.le]
      have hcast : ((6 * b : ℕ) : ℝ) ^ (22 - ε) = (6 : ℝ) ^ (22 - ε) * (b : ℝ) ^ (22 - ε) := by
        push_cast
        exact Real.mul_rpow (by norm_num) hbR.le
      rw [hcast]
      have hb22_pos : (0 : ℝ) < (b : ℝ) ^ (22 : ℝ) := Real.rpow_pos_of_pos hbR _
      have hprod_pos : (0 : ℝ) < (6 : ℝ) ^ (22 - ε) * (b : ℝ) ^ (22 - ε) := by positivity
      have hstrict : (6 : ℝ) ^ (22 - ε) * (b : ℝ) ^ (22 - ε) < 6 * (b : ℝ) ^ (22 : ℝ) := by
        linarith
      rw [div_eq_mul_inv, ← mul_inv, mul_comm ((b : ℝ) ^ (22 : ℝ)) 6]
      exact inv_strictAnti₀ hprod_pos hstrict
    have hzeta_lt : |zetaTwo - (a : ℝ) / ((6 * b : ℕ) : ℝ)| <
        ((6 * b : ℕ) : ℝ) ^ (-(1 + beukersSigma / beukersTau + ε)) := by
      have heq : zetaTwo - (a : ℝ) / ((6 * b : ℕ) : ℝ) =
          (Real.pi ^ 2 - (a : ℝ) / (b : ℝ)) / 6 := by
        rw [zetaTwo_eq_pi_sq_div_six]
        push_cast
        field_simp [hbR.ne']
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hdiv_lt : |Real.pi ^ 2 - (a : ℝ) / (b : ℝ)| / 6 < (b : ℝ) ^ (-(22 : ℝ)) / 6 :=
        div_lt_div_of_pos_right hlt (by norm_num)
      exact hdiv_lt.trans hinv_le
    have h6b_le : ((6 * b : ℕ) : ℝ) ≤ B₀ := hB₀ a (6 * b) (by omega) hzeta_lt
    push_cast at h6b_le
    exact le_max_of_le_right (by linarith)

end PiTower.BeukersZetaTwoIrrationality
