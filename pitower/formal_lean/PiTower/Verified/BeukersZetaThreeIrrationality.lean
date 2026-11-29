import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PiTower.Verified.BeukersZetaTwoIrrationality
import PiTower.Verified.ChebyshevSubThreeLcm
import PiTower.Verified.IrrationalityMeasureCertificate

/-!
# Clean-Room, PNT-Free Beukers Triple-Integral Proof of Apéry's Theorem (`Irrational ζ(3)`) & Effective Measure
(`PiTower.Verified.BeukersZetaThreeIrrationality`)

Clean-room Lean 4 formalization of Frits Beukers's (1979) shifted-Legendre triple-integral proof
of Apéry's Theorem (1978) that `zetaThree := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3` is irrational,
together with a Prime-Number-Theorem-free effective irrationality measure bound
`μ(ζ(3)) ≤ 28.3 < 29`, using **zero** dependency on `irrational_pi`, `transcendental_pi`,
`hasSum_zeta_two`, or the Prime Number Theorem:

1. **Elementary `zetaThree` Summability & Two-Square `(√2 - 1)^4` Kernel Bound:**
   - Defines `zetaThree : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3` directly without `Real.pi`.
   - Proves the division-free 3D kernel bound on all of `[0, 1]³`:
     `x * (1 - x) * y * (1 - y) * z * (1 - z) ≤ (√2 - 1) ^ 4 * (1 - (1 - x * y) * z)`
     from TWO single-square identities with `s = √(x * y)`:
     `(1 - (1 - s^2) * z) - (1 + s)^2 * z * (1 - z) = ((1 - z) - s * z)^2 ≥ 0` and
     `(√2 - 1)^2 * (1 + s) - s * (1 - s) = (s - (√2 - 1))^2 ≥ 0`.
2. **Unit-Cube Tonelli/Fubini & Exact Monomial Triple Integrals:**
   - Evaluates `∫⁻ x in Ioc 0 1, ofReal (x^k * (-Real.log x)) = ofReal (1 / (k + 1)^2)` via
     pure finite-interval FTC (`∫ t in x..1, t⁻¹ = -log x`) and `lintegral_prod_symm` (no
     improper limits as `ε → 0`).
   - Evaluates `∫ x in 0..1, ∫ y in 0..1, ∫ w in 0..1, x^r * y^s / (1 - (1 - xy) w)` via
     FTC in `w` + geometric series + `ℝ≥0∞` Tonelli + telescoping partial fractions:
     * `r = s`: `2 * (zetaThree - ∑_{m < r} 1 / (m + 1)^3)`,
     * `s < r`: `(1 / (r - s)) * ∑_{m < r - s} 1 / (s + m + 1)^2`.
3. **`beukersZeta3Integral`, Positivity, `(√2 - 1)^(4n)` Bound & Strict Monotonicity:**
   - `beukersZeta3Integral n := ∫ x in 0..1, ∫ y in 0..1, ∫ z in 0..1, (x(1-x)y(1-y)z(1-z))^n / (1 - (1-xy)z)^(n+1)`.
   - Explicit `[1/4, 3/4]³` lower bound `(1/8) * (27/4096)^n ≤ beukersZeta3Integral n`,
     base value `beukersZeta3Integral 0 = 2 * zetaThree`, upper bound
     `beukersZeta3Integral n ≤ beukersZeta3Integral 0 * ((√2 - 1)^4)^n`, and step decay
     `beukersZeta3Integral (n + 1) ≤ (√2 - 1)^4 * beukersZeta3Integral n < beukersZeta3Integral n`.
4. **Two-Stage `n`-Fold IBP + Möbius Substitution `w = (1 - z) / (1 - (1 - xy) z)`:**
   - Proves a single reusable 1D `n`-fold IBP theorem for `P_n(t) / (b + a * t)` (`b > 0, a ≥ 0`)
     building directly on `BeukersZetaTwoIrrationality` (`shiftedLegendre`,
     `factorial_mul_shiftedLegendre_eval`, `iteratedDeriv_beukersPoly_zero`,
     `iteratedDeriv_beukersPoly_one`).
   - Chains `A_n = B_n` (`x`-IBP) `= C_n` (Möbius `w ↦ z` change of variables) `= D_n` (`y`-IBP)
     to prove `beukersZeta3Integral n = ∫ x in 0..1, ∫ y in 0..1, ∫ w in 0..1, P_n(x) * P_n(y) / (1 - (1 - xy) w)`.
5. **Exact `(lcmUpto n)^3` Apéry Linear Forms & Prefactor-1 Silver-Ratio Bound:**
   - Exploits `(r, s) ↔ (s, r)` symmetry to halve the cleared double sum and obtain exact
     classical Apéry denominators `Q_n = (lcmUpto n)^3 * a_n` (`a_n = ∑_{k=0}^n C(n,k)^2 C(n+k,k)^2`)
     and numerators `P_n ∈ ℤ` satisfying
     `(Q_n : ℝ) * zetaThree - (P_n : ℝ) = (lcmUpto n : ℝ)^3 * (beukersZeta3Integral n / 2)`.
   - Proves `(a_n : ℝ) ≤ ((1 + √2)^4)^n` (prefactor `1`) via the central Delannoy bound with
     optimal weight `u = 1 / √2` and `BeukersZetaTwoIrrationality.sum_sq_le_sq_sum`, plus
     strict monotonicity `a_n < a_{n+1}`.
6. **Apéry's Theorem (`beukers_irrational_zeta_three`) & PNT-Free Effective Measure:**
   - Combines with `ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow` and
     `ChebyshevSubThreeLcm.zeta3_apery_margin_pos_149_div_50` to prove `Irrational zetaThree`.
   - Proves `(beukersZeta3Matrix n).det ≠ 0` WITHOUT Apéry's three-term recurrence by canceling
     `(lcmUpto n)^3 * (lcmUpto (n+1))^3` from `a_n * I_{n+1} - a_{n+1} * I_n < 0`, discharging
     `IrrationalityMeasureCertificate.cmf_irrationality_measure_le` unconditionally for
     `μ(ζ(3)) ≤ 1 + (4 log(1 + √2) + 3 log(149/50)) / (4 log(1 + √2) - 3 log(149/50)) < 28.3 < 29`.
7. **O3 Concrete Identities, Sharpness & Necessity Witnesses:**
   - Exact integer evaluations at `n = 0, 1, 2` (`(1, 0)`, `(5, 6)`, `(584, 702)`),
     `351 / 292 < zetaThree < 5 / 4`, sharpness of `(√2 - 1)^4` at `(√2 - 1, √2 - 1, 1 / √2)`,
     rationality of finite partial sums, and failure of the unrefined `4^n` LCM base.

## O5 Novelty & Literature Check (`2026-11-29`)
- **Novelty tag:** `re-formalization (prior: Apéry 1978, Beukers 1979; Coq Mahboubi et al. arXiv:1912.06611; Isabelle AFP Eberl; Lean 4 Liu-Zhang-Zhi arXiv:2503.07625 using PNT — here clean-room PNT-free via 2.98^n ChebyshevSubThreeLcm)`
- **Evidence class:** `Lean kernel`
- **External / Human Gate:** `no`
-/

namespace PiTower.BeukersZetaThreeIrrationality

open Finset Filter MeasureTheory
open scoped Polynomial ENNReal
open PiTower.BeukersZetaTwoIrrationality

/-! ## Section 1: `zetaThree`, Elementary Summability & Two-Square `(√2 - 1)^4` Kernel Bound -/

/-- Apéry's constant `ζ(3) = ∑_{m=0}^∞ 1 / (m + 1)^3` defined directly without `Real.pi`. -/
noncomputable def zetaThree : ℝ :=
  ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3

/-- Elementary `Real.pi`-free summability of `∑ 1 / (m + 1)^3` by comparison with `zetaTwo`. -/
theorem summable_zetaThree : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 3) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) summable_zetaTwo
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpow : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) h1
  exact one_div_le_one_div_of_le (by positivity) hpow

theorem zetaThree_pos : 0 < zetaThree := by
  unfold zetaThree
  have h0 : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ 3 := by norm_num
  have hle : 1 / (((0 : ℕ) : ℝ) + 1) ^ 3 ≤ ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3 :=
    summable_zetaThree.le_tsum 0 (fun m _ => by positivity)
  linarith

theorem zetaThree_le_two : zetaThree ≤ 2 := by
  have hle : zetaThree ≤ zetaTwo := by
    unfold zetaThree zetaTwo
    refine summable_zetaThree.tsum_le_tsum (fun m => ?_) summable_zetaTwo
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpow : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 3 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (sq_nonneg _) h1
    exact one_div_le_one_div_of_le (by positivity) hpow
  exact hle.trans zetaTwo_le_two

theorem one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem silverInv_pos : 0 < Real.sqrt 2 - 1 := by
  linarith [one_lt_sqrt_two]

theorem silverInv_lt_one : Real.sqrt 2 - 1 < 1 := by
  have h2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Reciprocal silver-ratio identity `(√2 - 1) * (1 + √2) = 1`. -/
theorem silverInv_mul_silver : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h2

/-- Exact radical expansion `(√2 - 1)^2 = 3 - 2√2`. -/
theorem silverInv_sq : (Real.sqrt 2 - 1) ^ (2 : ℕ) = 3 - 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h2

/-- Exact radical expansion `(√2 - 1)^4 = 17 - 12√2`. -/
theorem silverInv_pow_four : (Real.sqrt 2 - 1) ^ (4 : ℕ) = 17 - 12 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.sqrt 2 ^ 2 - 4 * Real.sqrt 2 + 8) * h2

/-- First single-square identity in Beukers's 3D `ζ(3)` kernel bound:
`(1 - (1 - s^2) * z) - (1 + s)^2 * z * (1 - z) = ((1 - z) - s * z)^2`. -/
theorem beukers_zeta3_z_square_identity (s z : ℝ) :
    (1 - (1 - s ^ 2) * z) - (1 + s) ^ 2 * z * (1 - z) = ((1 - z) - s * z) ^ 2 := by
  ring

/-- Second single-square identity in Beukers's 3D `ζ(3)` kernel bound:
`(√2 - 1)^2 * (1 + s) - s * (1 - s) = (s - (√2 - 1))^2`. -/
theorem beukers_zeta3_s_square_identity (s : ℝ) :
    (Real.sqrt 2 - 1) ^ 2 * (1 + s) - s * (1 - s) = (s - (Real.sqrt 2 - 1)) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (s) * h2

/-- **Beukers 3D Numerator Kernel Inequality (Division-Free on All of `[0, 1]³`):**
For all `x, y, z ∈ [0, 1]`,
`x * (1 - x) * y * (1 - y) * z * (1 - z) ≤ (√2 - 1)^4 * (1 - (1 - x * y) * z)`. -/
theorem beukers_zeta3_kernel_numerator_bound {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    x * (1 - x) * y * (1 - y) * z * (1 - z) ≤
      (Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 - (1 - x * y) * z) := by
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
  have hprod : (1 - x) * (1 - y) ≤ (1 - s) ^ 2 := by nlinarith
  have hstep1 : x * (1 - x) * y * (1 - y) ≤ s ^ 2 * (1 - s) ^ 2 := by
    have heq : x * (1 - x) * y * (1 - y) = (x * y) * ((1 - x) * (1 - y)) := by ring
    rw [heq, ← hs_sq]
    exact mul_le_mul_of_nonneg_left hprod (sq_nonneg s)
  have hs_lin : s * (1 - s) ≤ (Real.sqrt 2 - 1) ^ 2 * (1 + s) := by
    have hid := beukers_zeta3_s_square_identity s
    have hsq : 0 ≤ (s - (Real.sqrt 2 - 1)) ^ 2 := sq_nonneg _
    linarith
  have hstep2 : s ^ 2 * (1 - s) ^ 2 ≤ (Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 + s) ^ 2 := by
    have hs_nonneg : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
    have hsq := pow_le_pow_left₀ hs_nonneg hs_lin 2
    have hlhs : (s * (1 - s)) ^ 2 = s ^ 2 * (1 - s) ^ 2 := by ring
    have hrhs : ((Real.sqrt 2 - 1) ^ 2 * (1 + s)) ^ 2 =
        (Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 + s) ^ 2 := by ring
    rwa [hlhs, hrhs] at hsq
  have hz_nonneg : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1)
  have hstep3 : (1 + s) ^ 2 * z * (1 - z) ≤ 1 - (1 - x * y) * z := by
    have hid := beukers_zeta3_z_square_identity s z
    have hsq : 0 ≤ ((1 - z) - s * z) ^ 2 := sq_nonneg _
    rw [← hs_sq]
    linarith
  have hcomb : x * (1 - x) * y * (1 - y) ≤ (Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 + s) ^ 2 :=
    hstep1.trans hstep2
  have hmulz : (x * (1 - x) * y * (1 - y)) * (z * (1 - z)) ≤
      ((Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 + s) ^ 2) * (z * (1 - z)) :=
    mul_le_mul_of_nonneg_right hcomb hz_nonneg
  have hmulc : (Real.sqrt 2 - 1) ^ (4 : ℕ) * ((1 + s) ^ 2 * z * (1 - z)) ≤
      (Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 - (1 - x * y) * z) :=
    mul_le_mul_of_nonneg_left hstep3 (pow_nonneg silverInv_pos.le 4)
  linarith

/-- **Pointwise Beukers 3D Integrand Bound on `[0, 1]³` where `0 < 1 - (1 - xy) z`:**
`(x(1-x)y(1-y)z(1-z))^n / (1 - (1-xy)z)^(n+1) ≤ ((√2 - 1)^4)^n * (1 / (1 - (1-xy)z))`. -/
theorem beukers_zeta3_kernel_ratio_bound (n : ℕ) {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hden : 0 < 1 - (1 - x * y) * z) :
    (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ≤
      ((Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n * (1 / (1 - (1 - x * y) * z)) := by
  have hnum : 0 ≤ x * (1 - x) * y * (1 - y) * z * (1 - z) := by
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have : 0 ≤ 1 - y := sub_nonneg.mpr hy1
    have : 0 ≤ 1 - z := sub_nonneg.mpr hz1
    positivity
  have hbase : x * (1 - x) * y * (1 - y) * z * (1 - z) / (1 - (1 - x * y) * z) ≤
      (Real.sqrt 2 - 1) ^ (4 : ℕ) := by
    rw [div_le_iff₀ hden]
    exact beukers_zeta3_kernel_numerator_bound hx0 hx1 hy0 hy1 hz0 hz1
  have hpow : (x * (1 - x) * y * (1 - y) * z * (1 - z) / (1 - (1 - x * y) * z)) ^ n ≤
      ((Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n :=
    pow_le_pow_left₀ (div_nonneg hnum hden.le) hbase n
  have heq : (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) =
      (x * (1 - x) * y * (1 - y) * z * (1 - z) / (1 - (1 - x * y) * z)) ^ n *
        (1 / (1 - (1 - x * y) * z)) := by
    rw [div_pow, pow_succ, mul_one_div, div_div]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-! ## Section 2: Unit-Cube Tonelli/Fubini Machinery & Exact Monomial Triple Integrals -/

/-- The half-open unit cube `((0, 1] × (0, 1]) × (0, 1]` matching iterated `intervalIntegral` on `0..1`. -/
def unitCube : Set ((ℝ × ℝ) × ℝ) :=
  unitSquare ×ˢ Set.Ioc (0 : ℝ) 1

/-- The open unit cube `((0, 1) × (0, 1)) × (0, 1)`, where `0 < 1 - (1 - xy) z` everywhere. -/
def openUnitCube : Set ((ℝ × ℝ) × ℝ) :=
  openUnitSquare ×ˢ Set.Ioo (0 : ℝ) 1

theorem volume_restrict_openUnitCube_eq :
    (volume : Measure ((ℝ × ℝ) × ℝ)).restrict openUnitCube =
      (volume : Measure ((ℝ × ℝ) × ℝ)).restrict unitCube := by
  unfold openUnitCube unitCube
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    volume_restrict_openUnitSquare_eq, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]

theorem measurableSet_openUnitCube : MeasurableSet openUnitCube :=
  (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo

theorem measurableSet_unitCube : MeasurableSet unitCube :=
  (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc

/-- Elementary strict positivity `0 < 1 - (1 - x * y) * z` for `x, y ∈ (0, 1)` and `z ∈ [0, 1]`. -/
theorem one_sub_one_sub_mul_pos {x y z : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) (_hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < 1 - (1 - x * y) * z := by
  have hxy0 : 0 < x * y := mul_pos hx0 hy0
  have hxy1 : x * y < 1 := by nlinarith
  have h1 : (1 - x * y) * z ≤ 1 - x * y := by nlinarith
  linarith

/-- Elementary upper bound `1 - (1 - x * y) * z ≤ 1` for `x, y ∈ [0, 1]` and `0 ≤ z`. -/
theorem one_sub_one_sub_mul_le_one {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) :
    1 - (1 - x * y) * z ≤ 1 := by
  have hxy1 : x * y ≤ 1 := by nlinarith
  have h1 : 0 ≤ (1 - x * y) * z := mul_nonneg (by linarith) hz0
  linarith

/-- Helper: `volume.restrict unitCube` splits as `(volume.restrict unitSquare).prod (volume.restrict (Ioc 0 1))`. -/
theorem volume_restrict_unitCube_eq_prod :
    (volume : Measure ((ℝ × ℝ) × ℝ)).restrict unitCube =
      ((volume : Measure (ℝ × ℝ)).restrict unitSquare).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
  unfold unitCube
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

/-- Fubini decomposition of a `unitCube` integral in `(x, y, z)` order. -/
theorem setIntegral_unitCube_eq_x_y_z {f : (ℝ × ℝ) × ℝ → ℝ} (hf : IntegrableOn f unitCube) :
    ∫ p in unitCube, f p =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f ((x, y), z) := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hle]
  have hf' : Integrable f
      (((volume : Measure (ℝ × ℝ)).restrict unitSquare).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) := by
    unfold IntegrableOn at hf
    rwa [volume_restrict_unitCube_eq_prod] at hf
  have h1 : ∫ p in unitCube, f p =
      ∫ q in unitSquare, ∫ z in Set.Ioc (0 : ℝ) 1, f (q, z) := by
    rw [volume_restrict_unitCube_eq_prod]
    exact MeasureTheory.integral_prod f hf'
  have houter : IntegrableOn (fun q : ℝ × ℝ => ∫ z in Set.Ioc (0 : ℝ) 1, f (q, z)) unitSquare :=
    hf'.integral_prod_left
  have h2 : ∫ q in unitSquare, ∫ z in Set.Ioc (0 : ℝ) 1, f (q, z) =
      ∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1, ∫ z in Set.Ioc (0 : ℝ) 1,
        f ((x, y), z) := by
    unfold unitSquare at houter ⊢
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod (fun q : ℝ × ℝ => ∫ z in Set.Ioc (0 : ℝ) 1, f (q, z))
      (by rwa [← Measure.volume_eq_prod])
  rw [h1, h2]

/-- Fubini decomposition of a `unitCube` integral as `∫ q in unitSquare, ∫ z in 0..1, f (q, z)`. -/
theorem setIntegral_unitCube_eq_xy_z {f : (ℝ × ℝ) × ℝ → ℝ} (hf : IntegrableOn f unitCube) :
    ∫ p in unitCube, f p =
      ∫ q in unitSquare, ∫ z in (0 : ℝ)..1, f (q, z) := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hle]
  have hf' : Integrable f
      (((volume : Measure (ℝ × ℝ)).restrict unitSquare).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) := by
    unfold IntegrableOn at hf
    rwa [volume_restrict_unitCube_eq_prod] at hf
  rw [volume_restrict_unitCube_eq_prod]
  exact MeasureTheory.integral_prod f hf'

/-- Fubini decomposition of a `unitCube` integral in `(z, y, x)` order (puts `x` innermost). -/
theorem setIntegral_unitCube_eq_z_y_x {f : (ℝ × ℝ) × ℝ → ℝ} (hf : IntegrableOn f unitCube) :
    ∫ p in unitCube, f p =
      ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f ((x, y), z) := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hle]
  have hf' : Integrable f
      (((volume : Measure (ℝ × ℝ)).restrict unitSquare).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) := by
    unfold IntegrableOn at hf
    rwa [volume_restrict_unitCube_eq_prod] at hf
  have h1 : ∫ p in unitCube, f p =
      ∫ z in Set.Ioc (0 : ℝ) 1, ∫ q in unitSquare, f (q, z) := by
    rw [volume_restrict_unitCube_eq_prod]
    exact MeasureTheory.integral_prod_symm f hf'
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hf'.prod_left_ae] with z hz
  have hz' : Integrable (fun q : ℝ × ℝ => f (q, z))
      (((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) := by
    unfold unitSquare at hz
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hz
  have hswap := MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ => f (q, z)) hz'
  unfold unitSquare
  rwa [Measure.volume_eq_prod, ← Measure.prod_restrict]

/-- Fubini decomposition of a `unitCube` integral in `(z, x, y)` order (puts `y` innermost). -/
theorem setIntegral_unitCube_eq_z_x_y {f : (ℝ × ℝ) × ℝ → ℝ} (hf : IntegrableOn f unitCube) :
    ∫ p in unitCube, f p =
      ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f ((x, y), z) := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hle]
  have hf' : Integrable f
      (((volume : Measure (ℝ × ℝ)).restrict unitSquare).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) := by
    unfold IntegrableOn at hf
    rwa [volume_restrict_unitCube_eq_prod] at hf
  have h1 : ∫ p in unitCube, f p =
      ∫ z in Set.Ioc (0 : ℝ) 1, ∫ q in unitSquare, f (q, z) := by
    rw [volume_restrict_unitCube_eq_prod]
    exact MeasureTheory.integral_prod_symm f hf'
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hf'.prod_left_ae] with z hz
  have hz' : Integrable (fun q : ℝ × ℝ => f (q, z))
      (((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) := by
    unfold unitSquare at hz
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hz
  have hprod := MeasureTheory.integral_prod (fun q : ℝ × ℝ => f (q, z)) hz'
  unfold unitSquare
  rwa [Measure.volume_eq_prod, ← Measure.prod_restrict]

/-- Compact-interval FTC: for `0 < x ≤ 1`, `∫ t in x..1, t⁻¹ = -Real.log x`. -/
theorem integral_inv_eq_neg_log {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∫ t in x..1, t⁻¹ = -Real.log x := by
  have hderiv : ∀ t ∈ Set.uIcc x 1, HasDerivAt Real.log t⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hx1] at ht
    exact Real.hasDerivAt_log (by linarith [ht.1])
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume x 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx1]
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_one, zero_sub]

/-- Compact-interval FTC: `∫ x in 0..t, x ^ k = t ^ (k + 1) / (k + 1)` for `0 ≤ t`. -/
theorem integral_pow_zero_to (k : ℕ) {t : ℝ} (_ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, x ^ k = t ^ (k + 1) / ((k : ℝ) + 1) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => u ^ (k + 1) / ((k : ℝ) + 1)) (x ^ k) x := by
    intro x _
    have hpow := hasDerivAt_pow (k + 1) x
    have hdiv := hpow.div_const ((k : ℝ) + 1)
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    convert hdiv using 1
    push_cast
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => x ^ k) volume 0 t :=
    (continuous_pow k).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [zero_pow (Nat.succ_ne_zero k)]

/-- Lebesgue integral `∫⁻ x in Ioc 0 t, ofReal (x^k) = ofReal (t^(k+1) / (k+1))` for `0 ≤ t`. -/
theorem lintegral_pow_Ioc_zero_to (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (x ^ k) =
      ENNReal.ofReal (t ^ (k + 1) / ((k : ℝ) + 1)) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) t)] (fun x : ℝ => x ^ k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact pow_nonneg hx.1.le k
  have hint : IntegrableOn (fun x : ℝ => x ^ k) (Set.Ioc (0 : ℝ) t) :=
    ((continuous_pow k).intervalIntegrable 0 t).1
  have hboch : ∫ x in Set.Ioc (0 : ℝ) t, x ^ k =
      (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (x ^ k)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable
  have hfin : ∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (x ^ k) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal hnonneg).mp hint.hasFiniteIntegral).ne
  have heval : ∫ x in Set.Ioc (0 : ℝ) t, x ^ k = t ^ (k + 1) / ((k : ℝ) + 1) := by
    rw [← intervalIntegral.integral_of_le ht]
    exact integral_pow_zero_to k ht
  rw [heval] at hboch
  rw [← ENNReal.ofReal_toReal hfin, ← hboch]

/-- **Pure-Tonelli Evaluation of `∫⁻ x in Ioc 0 1, ofReal (x^k * (-Real.log x))`:**
Rewrites `-Real.log x = ∫ t in x..1, t⁻¹` and swaps integration order via `lintegral_prod_symm`,
requiring zero improper-integral limits as `ε → 0`. -/
theorem lintegral_pow_mul_neg_log_Ioc_zero_one (k : ℕ) :
    ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ k * (-Real.log x)) =
      ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℝ × ℝ → ℝ≥0∞ :=
    ({p : ℝ × ℝ | p.1 < p.2}).indicator (fun p => ENNReal.ofReal (p.1 ^ k * p.2⁻¹))
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hF_meas : Measurable F :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ k * p.2⁻¹)).indicator hmeas_set
  have hlhs : ∫⁻ p, F p ∂μ.prod μ =
      ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ k * (-Real.log x)) := by
    rw [MeasureTheory.lintegral_prod F hF_meas.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rcases hx with ⟨hx0, hx1⟩
    -- Restrict inner integral on `Ioc 0 1` to `Ioc x 1`
    have hind_ae : (fun t : ℝ => F (x, t)) =ᵐ[μ]
        (Set.Ioc x 1).indicator (fun t : ℝ => ENNReal.ofReal (x ^ k * t⁻¹)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases hxt : x < t
      · simp [F, hxt, Set.mem_Ioc, ht.2]
      · simp [F, hxt, Set.mem_Ioc]
    rw [lintegral_congr_ae hind_ae]
    rw [lintegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht => ⟨lt_trans hx0 ht.1, ht.2⟩
    have hrest : μ.restrict (Set.Ioc x 1) = (volume : Measure ℝ).restrict (Set.Ioc x 1) := by
      simp only [μ, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    rw [hrest]
    have hxpow_nonneg : 0 ≤ x ^ k := pow_nonneg hx0.le k
    have hmul_eq : (fun t : ℝ => ENNReal.ofReal (x ^ k * t⁻¹)) =
        (fun t : ℝ => ENNReal.ofReal (x ^ k) * ENNReal.ofReal t⁻¹) := by
      funext t
      exact ENNReal.ofReal_mul hxpow_nonneg
    rw [hmul_eq, lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal t⁻¹)]
    have hinv_lint : ∫⁻ t in Set.Ioc x 1, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (-Real.log x) := by
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc x 1)] (fun t : ℝ => t⁻¹) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact inv_nonneg.mpr (lt_trans hx0 ht.1).le
      have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc x 1) := by
        have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc x 1) := by
          rw [Set.uIcc_of_le hx1]
          exact continuousOn_inv₀.mono fun t ht => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [ht.1]
        exact (hc.intervalIntegrable).1
      have hboch := integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable
      have hfin : ∫⁻ t in Set.Ioc x 1, ENNReal.ofReal t⁻¹ ≠ ⊤ :=
        ((hasFiniteIntegral_iff_ofReal hnn).mp hint.hasFiniteIntegral).ne
      have heval : ∫ t in Set.Ioc x 1, t⁻¹ = -Real.log x := by
        rw [← intervalIntegral.integral_of_le hx1]
        exact integral_inv_eq_neg_log hx0 hx1
      rw [heval] at hboch
      rw [← ENNReal.ofReal_toReal hfin, ← hboch]
    rw [hinv_lint, ← ENNReal.ofReal_mul hxpow_nonneg]
  have hrhs : ∫⁻ p, F p ∂μ.prod μ = ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [MeasureTheory.lintegral_prod_symm F hF_meas.aemeasurable]
    have hinner : ∀ᵐ t ∂μ,
        ∫⁻ x, F (x, t) ∂μ = ENNReal.ofReal (t ^ k * (1 / ((k : ℝ) + 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rcases ht with ⟨ht0, ht1⟩
      have hind_ae : (fun x : ℝ => F (x, t)) =ᵐ[μ]
          (Set.Ioo (0 : ℝ) t).indicator (fun x : ℝ => ENNReal.ofReal (x ^ k * t⁻¹)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        by_cases hxt : x < t
        · simp [F, hxt, Set.mem_Ioo, hx.1]
        · simp [F, hxt, Set.mem_Ioo]
      rw [lintegral_congr_ae hind_ae, lintegral_indicator measurableSet_Ioo]
      have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioc (0 : ℝ) 1 :=
        fun x hx => ⟨hx.1, hx.2.le.trans ht1⟩
      have hrest : μ.restrict (Set.Ioo (0 : ℝ) t) =
          (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t) := by
        simp only [μ, Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
        exact Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc
      rw [hrest]
      have htinv_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
      have hmul_eq : (fun x : ℝ => ENNReal.ofReal (x ^ k * t⁻¹)) =
          (fun x : ℝ => ENNReal.ofReal (x ^ k) * ENNReal.ofReal t⁻¹) := by
        funext x
        rw [mul_comm, ENNReal.ofReal_mul htinv_nn, mul_comm]
      rw [hmul_eq, lintegral_mul_const _ (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ k)),
        lintegral_pow_Ioc_zero_to k ht0.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have ht_ne : t ≠ 0 := ht0.ne'
      rw [pow_succ]
      field_simp [ht_ne]
    rw [lintegral_congr_ae hinner]
    have hconst_nn : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hmul_eq : (fun t : ℝ => ENNReal.ofReal (t ^ k * (1 / ((k : ℝ) + 1)))) =
        (fun t : ℝ => ENNReal.ofReal (t ^ k) * ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
      funext t
      rw [mul_comm, ENNReal.ofReal_mul hconst_nn, mul_comm]
    rw [hmul_eq, lintegral_mul_const _ (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ k)),
      lintegral_pow_Ioc_zero_one k, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div_mul_one_div, sq]
  rw [← hlhs, hrhs]

/-- Compact-interval FTC evaluation of the inner `w`-integral for `0 < x < 1` and `0 < y < 1`:
`∫ w in 0..1, 1 / (1 - (1 - x * y) * w) = (-Real.log x + -Real.log y) / (1 - x * y)`. -/
theorem integral_w_inv_kernel {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    ∫ w in (0 : ℝ)..1, 1 / (1 - (1 - x * y) * w) =
      (-Real.log x + -Real.log y) / (1 - x * y) := by
  have hxy0 : 0 < x * y := mul_pos hx0 hy0
  have hxy1 : x * y < 1 := by nlinarith
  have h1xy : 0 < 1 - x * y := sub_pos.mpr hxy1
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -Real.log (1 - (1 - x * y) * t) / (1 - x * y))
        (1 / (1 - (1 - x * y) * w)) w := by
    intro w hw
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hw
    have hden_pos : 0 < 1 - (1 - x * y) * w := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hw.1 hw.2
    have hlin : HasDerivAt (fun t : ℝ => 1 - (1 - x * y) * t) (-(1 - x * y)) w := by
      have h1 := ((hasDerivAt_id w).const_mul (1 - x * y)).const_sub (1 : ℝ)
      simpa using h1
    have hlog := (Real.hasDerivAt_log hden_pos.ne').comp w hlin
    have hneg := hlog.neg
    have hdiv := hneg.div_const (1 - x * y)
    convert hdiv using 1
    · funext t
      simp [Function.comp_apply]
    · field_simp [h1xy.ne', hden_pos.ne']
  have hint : IntervalIntegrable (fun w : ℝ => 1 / (1 - (1 - x * y) * w)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun w hw => ?_
    have hden_pos : 0 < 1 - (1 - x * y) * w := by nlinarith [hw.1, hw.2]
    exact hden_pos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : 1 - (1 - x * y) * 1 = x * y := by ring
  have h0 : 1 - (1 - x * y) * 0 = 1 := by ring
  rw [h1, h0, Real.log_one, neg_zero, zero_div, sub_zero, Real.log_mul hx0.ne' hy0.ne']
  ring

/-- The `m`-th term `1 / ((r+m+1)^2 * (s+m+1)) + 1 / ((r+m+1) * (s+m+1)^2)` of the triple
monomial integral expansion. -/
noncomputable def monomial3SeriesTerm (r s m : ℕ) : ℝ :=
  1 / (((r + m + 1 : ℕ) : ℝ) ^ 2 * ((s + m + 1 : ℕ) : ℝ)) +
    1 / (((r + m + 1 : ℕ) : ℝ) * ((s + m + 1 : ℕ) : ℝ) ^ 2)

theorem summable_monomial3SeriesTerm (r s : ℕ) : Summable (monomial3SeriesTerm r s) := by
  refine Summable.of_nonneg_of_le (fun m => by unfold monomial3SeriesTerm; positivity)
    (fun m => ?_) (summable_zetaThree.mul_left 2)
  unfold monomial3SeriesTerm
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hr : (m : ℝ) + 1 ≤ ((r + m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hs : (m : ℝ) + 1 ≤ ((s + m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h1 : ((m : ℝ) + 1) ^ 3 ≤ ((r + m + 1 : ℕ) : ℝ) ^ 2 * ((s + m + 1 : ℕ) : ℝ) := by
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ ((r + m + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ hm.le hr 2
    calc ((m : ℝ) + 1) ^ 3 = ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) := by ring
      _ ≤ ((r + m + 1 : ℕ) : ℝ) ^ 2 * ((s + m + 1 : ℕ) : ℝ) :=
        mul_le_mul hsq hs hm.le (by positivity)
  have h2 : ((m : ℝ) + 1) ^ 3 ≤ ((r + m + 1 : ℕ) : ℝ) * ((s + m + 1 : ℕ) : ℝ) ^ 2 := by
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ ((s + m + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ hm.le hs 2
    calc ((m : ℝ) + 1) ^ 3 = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 := by ring
      _ ≤ ((r + m + 1 : ℕ) : ℝ) * ((s + m + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul hr hsq (by positivity) (by positivity)
  have hd1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 3) h1
  have hd2 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 3) h2
  linarith

/-- **Tonelli Evaluation of the Monomial Triple Kernel `lintegral` over the Unit Cube:**
`∫⁻ p in unitCube, ofReal (x^r * y^s / (1 - (1 - xy) * w)) = ofReal (∑' m, monomial3SeriesTerm r s m)`. -/
theorem lintegral_monomial_div_unitCube (r s : ℕ) :
    ∫⁻ p in unitCube, ENNReal.ofReal (p.1.1 ^ r * p.1.2 ^ s / (1 - (1 - p.1.1 * p.1.2) * p.2)) =
      ENNReal.ofReal (∑' m : ℕ, monomial3SeriesTerm r s m) := by
  rw [volume_restrict_unitCube_eq_prod]
  rw [MeasureTheory.lintegral_prod _ (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
    ENNReal.ofReal (p.1.1 ^ r * p.1.2 ^ s / (1 - (1 - p.1.1 * p.1.2) * p.2))).aemeasurable]
  rw [← volume_restrict_openUnitSquare_eq]
  have hinner_w : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict openUnitSquare,
      ∫⁻ w in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (q.1 ^ r * q.2 ^ s / (1 - (1 - q.1 * q.2) * w)) =
        ∑' m : ℕ, (ENNReal.ofReal (q.1 ^ (r + m) * (-Real.log q.1) * q.2 ^ (s + m)) +
          ENNReal.ofReal (q.1 ^ (r + m) * (q.2 ^ (s + m) * (-Real.log q.2)))) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    rcases hq with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hpow_nn : 0 ≤ q.1 ^ r * q.2 ^ s := by positivity
    have hmul_w : (fun w : ℝ =>
        ENNReal.ofReal (q.1 ^ r * q.2 ^ s / (1 - (1 - q.1 * q.2) * w))) =
        (fun w : ℝ => ENNReal.ofReal (q.1 ^ r * q.2 ^ s) *
          ENNReal.ofReal (1 / (1 - (1 - q.1 * q.2) * w))) := by
      funext w
      rw [← ENNReal.ofReal_mul hpow_nn, mul_one_div]
    rw [hmul_w, lintegral_const_mul _ (by fun_prop : Measurable fun w : ℝ =>
      ENNReal.ofReal (1 / (1 - (1 - q.1 * q.2) * w)))]
    -- Evaluate the 1D `w`-lintegral via `integral_w_inv_kernel`
    have hw_lint : ∫⁻ w in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / (1 - (1 - q.1 * q.2) * w)) =
        ENNReal.ofReal ((-Real.log q.1 + -Real.log q.2) / (1 - q.1 * q.2)) := by
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun w : ℝ => 1 / (1 - (1 - q.1 * q.2) * w)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        have hden : 0 < 1 - (1 - q.1 * q.2) * w := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hw.1.le hw.2
        positivity
      have hint : IntegrableOn (fun w : ℝ => 1 / (1 - (1 - q.1 * q.2) * w)) (Set.Ioc (0 : ℝ) 1) := by
        have hc : ContinuousOn (fun w : ℝ => 1 / (1 - (1 - q.1 * q.2) * w)) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          refine ContinuousOn.div continuousOn_const
            (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun w hw => ?_
          have hden : 0 < 1 - (1 - q.1 * q.2) * w := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hw.1 hw.2
          exact hden.ne'
        exact hc.intervalIntegrable.1
      have hboch := integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable
      have hfin : ∫⁻ w in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (1 / (1 - (1 - q.1 * q.2) * w)) ≠ ⊤ :=
        ((hasFiniteIntegral_iff_ofReal hnn).mp hint.hasFiniteIntegral).ne
      have heval : ∫ w in Set.Ioc (0 : ℝ) 1, 1 / (1 - (1 - q.1 * q.2) * w) =
          (-Real.log q.1 + -Real.log q.2) / (1 - q.1 * q.2) := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact integral_w_inv_kernel hx0 hx1 hy0 hy1
      rw [heval] at hboch
      rw [← ENNReal.ofReal_toReal hfin, ← hboch]
    rw [hw_lint, ← ENNReal.ofReal_mul hpow_nn]
    -- Geometric series expansion of `1 / (1 - q.1 * q.2)`
    have hxy0 : 0 ≤ q.1 * q.2 := mul_nonneg hx0.le hy0.le
    have hxy1 : q.1 * q.2 < 1 := by nlinarith
    have hlog1 : 0 ≤ -Real.log q.1 := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1.le)
    have hlog2 : 0 ≤ -Real.log q.2 := neg_nonneg.mpr (Real.log_nonpos hy0.le hy1.le)
    have hgeom : HasSum (fun m : ℕ => (q.1 * q.2) ^ m) (1 - q.1 * q.2)⁻¹ :=
      hasSum_geometric_of_lt_one hxy0 hxy1
    have hmul := hgeom.mul_left (q.1 ^ r * q.2 ^ s * (-Real.log q.1 + -Real.log q.2))
    have hterm : (fun m : ℕ => q.1 ^ r * q.2 ^ s * (-Real.log q.1 + -Real.log q.2) *
          (q.1 * q.2) ^ m) =
        (fun m : ℕ => q.1 ^ (r + m) * (-Real.log q.1) * q.2 ^ (s + m) +
          q.1 ^ (r + m) * (q.2 ^ (s + m) * (-Real.log q.2))) := by
      funext m
      rw [mul_pow, pow_add, pow_add]
      ring
    have hsum_val : q.1 ^ r * q.2 ^ s * ((-Real.log q.1 + -Real.log q.2) / (1 - q.1 * q.2)) =
        q.1 ^ r * q.2 ^ s * (-Real.log q.1 + -Real.log q.2) * (1 - q.1 * q.2)⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    rw [hterm] at hmul
    rw [hsum_val, ← hmul.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hmul.summable]
    congr 1
    funext m
    exact ENNReal.ofReal_add (by positivity) (by positivity)
  rw [lintegral_congr_ae hinner_w]
  rw [lintegral_tsum fun m => (by fun_prop : Measurable fun q : ℝ × ℝ =>
    ENNReal.ofReal (q.1 ^ (r + m) * (-Real.log q.1) * q.2 ^ (s + m)) +
      ENNReal.ofReal (q.1 ^ (r + m) * (q.2 ^ (s + m) * (-Real.log q.2)))).aemeasurable]
  have hterm_eq : ∀ m : ℕ,
      ∫⁻ q in openUnitSquare,
          (ENNReal.ofReal (q.1 ^ (r + m) * (-Real.log q.1) * q.2 ^ (s + m)) +
            ENNReal.ofReal (q.1 ^ (r + m) * (q.2 ^ (s + m) * (-Real.log q.2)))) =
        ENNReal.ofReal (monomial3SeriesTerm r s m) := by
    intro m
    rw [volume_restrict_openUnitSquare_eq]
    rw [lintegral_add_left (by fun_prop : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (q.1 ^ (r + m) * (-Real.log q.1) * q.2 ^ (s + m)))]
    -- First term: `∫⁻ x, x^(r+m)(-log x) * ∫⁻ y, y^(s+m)`
    have hpart1 : ∫⁻ q in unitSquare,
          ENNReal.ofReal (q.1 ^ (r + m) * (-Real.log q.1) * q.2 ^ (s + m)) =
        ENNReal.ofReal (1 / (((r + m + 1 : ℕ) : ℝ) ^ 2 * ((s + m + 1 : ℕ) : ℝ))) := by
      unfold unitSquare
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [lintegral_prod _ (by fun_prop : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (q.1 ^ (r + m) * (-Real.log q.1) * q.2 ^ (s + m))).aemeasurable]
      have hi : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
          ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (r + m) * (-Real.log x) * y ^ (s + m)) =
            ENNReal.ofReal (x ^ (r + m) * (-Real.log x)) *
              ENNReal.ofReal (1 / ((s + m : ℝ) + 1)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx_nn : 0 ≤ x ^ (r + m) * (-Real.log x) :=
          mul_nonneg (pow_nonneg hx.1.le _) (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2))
        simp_rw [ENNReal.ofReal_mul hx_nn]
        rw [lintegral_const_mul _ (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (y ^ (s + m))),
          lintegral_pow_Ioc_zero_one (s + m)]
        push_cast
        rfl
      rw [lintegral_congr_ae hi,
        lintegral_mul_const _ (by fun_prop : Measurable fun x : ℝ =>
          ENNReal.ofReal (x ^ (r + m) * (-Real.log x))),
        lintegral_pow_mul_neg_log_Ioc_zero_one (r + m),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_div_mul_one_div]
      congr 1
      push_cast
      ring
    -- Second term: `∫⁻ x, x^(r+m) * ∫⁻ y, y^(s+m)(-log y)`
    have hpart2 : ∫⁻ q in unitSquare,
          ENNReal.ofReal (q.1 ^ (r + m) * (q.2 ^ (s + m) * (-Real.log q.2))) =
        ENNReal.ofReal (1 / (((r + m + 1 : ℕ) : ℝ) * ((s + m + 1 : ℕ) : ℝ) ^ 2)) := by
      unfold unitSquare
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [lintegral_prod _ (by fun_prop : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (q.1 ^ (r + m) * (q.2 ^ (s + m) * (-Real.log q.2)))).aemeasurable]
      have hi : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
          ∫⁻ y in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal (x ^ (r + m) * (y ^ (s + m) * (-Real.log y))) =
            ENNReal.ofReal (x ^ (r + m)) * ENNReal.ofReal (1 / ((s + m : ℝ) + 1) ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx_nn : 0 ≤ x ^ (r + m) := pow_nonneg hx.1.le _
        simp_rw [ENNReal.ofReal_mul hx_nn]
        rw [lintegral_const_mul _ (by fun_prop : Measurable fun y : ℝ =>
              ENNReal.ofReal (y ^ (s + m) * (-Real.log y))),
          lintegral_pow_mul_neg_log_Ioc_zero_one (s + m)]
        push_cast
        rfl
      rw [lintegral_congr_ae hi,
        lintegral_mul_const _ (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (r + m))),
        lintegral_pow_Ioc_zero_one (r + m),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_div_mul_one_div]
      congr 1
      push_cast
      ring
    rw [hpart1, hpart2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rfl
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by unfold monomial3SeriesTerm; positivity)
    (summable_monomial3SeriesTerm r s)]

/-- Every triple monomial kernel `x^r * y^s / (1 - (1 - xy) * w)` is integrable on `unitCube`. -/
theorem integrableOn_monomial_div_unitCube (r s : ℕ) :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
      p.1.1 ^ r * p.1.2 ^ s / (1 - (1 - p.1.1 * p.1.2) * p.2)) unitCube := by
  unfold IntegrableOn
  refine ⟨(by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
    p.1.1 ^ r * p.1.2 ^ s / (1 - (1 - p.1.1 * p.1.2) * p.2)).aestronglyMeasurable, ?_⟩
  have hnonneg : 0 ≤ᵐ[(volume : Measure ((ℝ × ℝ) × ℝ)).restrict unitCube]
      (fun p : (ℝ × ℝ) × ℝ => p.1.1 ^ r * p.1.2 ^ s / (1 - (1 - p.1.1 * p.1.2) * p.2)) := by
    rw [← volume_restrict_openUnitCube_eq]
    filter_upwards [ae_restrict_mem measurableSet_openUnitCube] with p hp
    rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hw0, hw1⟩⟩
    have hden : 0 < 1 - (1 - p.1.1 * p.1.2) * p.2 := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hw0.le hw1.le
    positivity
  rw [hasFiniteIntegral_iff_ofReal hnonneg, lintegral_monomial_div_unitCube]
  exact ENNReal.ofReal_lt_top

/-- Exact series formula for the monomial triple integral on `[0, 1]³`:
`∫ x in 0..1, ∫ y in 0..1, ∫ w in 0..1, x^r * y^s / (1 - (1 - xy) w) = ∑' m, monomial3SeriesTerm r s m`. -/
theorem integral_monomial3_div_eq_tsum (r s : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        x ^ r * y ^ s / (1 - (1 - x * y) * w) =
      ∑' m : ℕ, monomial3SeriesTerm r s m := by
  have hint := integrableOn_monomial_div_unitCube r s
  rw [← setIntegral_unitCube_eq_x_y_z hint]
  have hnonneg : 0 ≤ᵐ[(volume : Measure ((ℝ × ℝ) × ℝ)).restrict unitCube]
      (fun p : (ℝ × ℝ) × ℝ => p.1.1 ^ r * p.1.2 ^ s / (1 - (1 - p.1.1 * p.1.2) * p.2)) := by
    rw [← volume_restrict_openUnitCube_eq]
    filter_upwards [ae_restrict_mem measurableSet_openUnitCube] with p hp
    rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hw0, hw1⟩⟩
    have hden : 0 < 1 - (1 - p.1.1 * p.1.2) * p.2 := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hw0.le hw1.le
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable,
    lintegral_monomial_div_unitCube,
    ENNReal.toReal_ofReal (tsum_nonneg fun m => by unfold monomial3SeriesTerm; positivity)]

/-- Symmetry of the monomial triple integral under `r ↔ s`. -/
theorem integral_monomial3_div_symm (r s : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        x ^ r * y ^ s / (1 - (1 - x * y) * w) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        x ^ s * y ^ r / (1 - (1 - x * y) * w) := by
  rw [integral_monomial3_div_eq_tsum, integral_monomial3_div_eq_tsum]
  congr 1
  funext m
  unfold monomial3SeriesTerm
  ring

/-- **Diagonal Monomial Triple Integral (`r = s`):**
`∫ x in 0..1, ∫ y in 0..1, ∫ w in 0..1, x^r * y^r / (1 - (1 - xy) w) = 2 * (zetaThree - ∑_{m < r} 1 / (m + 1)^3)`. -/
theorem integral_monomial3_div_diag (r : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        x ^ r * y ^ r / (1 - (1 - x * y) * w) =
      2 * (zetaThree - ∑ m ∈ Finset.range r, 1 / ((m : ℝ) + 1) ^ 3) := by
  rw [integral_monomial3_div_eq_tsum]
  have hshift := summable_zetaThree.sum_add_tsum_nat_add r
  have hterm : (fun m : ℕ => monomial3SeriesTerm r r m) =
      (fun m : ℕ => 2 * (1 / (((m + r : ℕ) : ℝ) + 1) ^ 3)) := by
    funext m
    unfold monomial3SeriesTerm
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  unfold zetaThree
  linarith

/-- **Off-Diagonal Monomial Triple Integral (`s < r`):**
`∫ x in 0..1, ∫ y in 0..1, ∫ w in 0..1, x^r * y^s / (1 - (1 - xy) w) = (1 / (r - s)) * ∑_{m < r - s} 1 / (s + m + 1)^2`. -/
theorem integral_monomial3_div_of_lt {r s : ℕ} (hsr : s < r) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        x ^ r * y ^ s / (1 - (1 - x * y) * w) =
      (1 / ((r - s : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (r - s), 1 / ((s + m + 1 : ℕ) : ℝ) ^ 2 := by
  rw [integral_monomial3_div_eq_tsum]
  set d := r - s
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hsr
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hr_eq : r = s + d := by omega
  let a : ℕ → ℝ := fun k => 1 / ((s + k + 1 : ℕ) : ℝ) ^ 2
  have hdecomp : ∀ m : ℕ, monomial3SeriesTerm r s m = (1 / (d : ℝ)) * (a m - a (m + d)) := by
    intro m
    unfold monomial3SeriesTerm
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
    have hle : ((s + m + 1 : ℕ) : ℝ) ^ 2 ≤ ((s + (m + d) + 1 : ℕ) : ℝ) ^ 2 := by
      have hlin : ((s + m + 1 : ℕ) : ℝ) ≤ ((s + (m + d) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show s + m + 1 ≤ s + (m + d) + 1 by omega)
      exact pow_le_pow_left₀ (by positivity) hlin 2
    have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((s + m + 1 : ℕ) : ℝ) ^ 2) hle
    linarith
  have htend_tail : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range d, a (N + k)) atTop (nhds 0) := by
    have hterm_tend : ∀ k : ℕ, Tendsto (fun N : ℕ => a (N + k)) atTop (nhds 0) := by
      intro k
      have hlin : Tendsto (fun N : ℕ => (N : ℝ) + ((s + k + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv := tendsto_inv_atTop_zero.comp hlin
      have hsq : Tendsto (fun N : ℕ => ((N : ℝ) + ((s + k + 1 : ℕ) : ℝ))⁻¹ ^ 2) atTop (nhds (0 ^ 2)) :=
        hinv.pow 2
      rw [zero_pow (by norm_num)] at hsq
      refine hsq.congr fun N => ?_
      simp only [a, one_div, inv_pow]
      congr 2
      push_cast
      ring
    induction d with
    | zero => simp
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
  have hhasSum : HasSum (monomial3SeriesTerm r s)
      ((1 / (d : ℝ)) * ∑ k ∈ Finset.range d, a k) := by
    have h := hhasSum_diff.mul_left (1 / (d : ℝ))
    exact h.congr_fun hdecomp
  exact hhasSum.tsum_eq

/-! ## Section 3: `beukersZeta3Integral`, Explicit Positivity, `(√2 - 1)^(4n)` Bound & Step Decay -/

/-- The `n`-th Beukers triple integral for `ζ(3)`:
`I_n = ∫_0^1 ∫_0^1 ∫_0^1 (x(1-x)y(1-y)z(1-z))^n / (1 - (1 - xy) z)^(n+1) dz dy dx`. -/
noncomputable def beukersZeta3Integral (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
    (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1)

/-- The Beukers triple-integral kernel is integrable on `unitCube` for every `n : ℕ`. -/
theorem integrableOn_beukersZeta3Integrand (n : ℕ) :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
      (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
        (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) unitCube := by
  have hdom : IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
      ((Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n * (1 / (1 - (1 - p.1.1 * p.1.2) * p.2))) unitCube := by
    have h0 := integrableOn_monomial_div_unitCube 0 0
    have h0' : IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
        1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) unitCube := by simpa using h0
    exact h0'.const_mul _
  refine hdom.mono' (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
    (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
      (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)).aestronglyMeasurable ?_
  rw [← volume_restrict_openUnitCube_eq]
  filter_upwards [ae_restrict_mem measurableSet_openUnitCube] with p hp
  rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hz0, hz1⟩⟩
  have hden : 0 < 1 - (1 - p.1.1 * p.1.2) * p.2 := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hz0.le hz1.le
  have hnonneg : 0 ≤ (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
      (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
    have : 0 ≤ 1 - p.1.1 := by linarith
    have : 0 ≤ 1 - p.1.2 := by linarith
    have : 0 ≤ 1 - p.2 := by linarith
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact beukers_zeta3_kernel_ratio_bound n hx0.le hx1.le hy0.le hy1.le hz0.le hz1.le hden

/-- Set-integral representation of `beukersZeta3Integral n` over `unitCube`. -/
theorem beukersZeta3Integral_eq_setIntegral (n : ℕ) :
    beukersZeta3Integral n =
      ∫ p in unitCube,
        (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) :=
  (setIntegral_unitCube_eq_x_y_z (integrableOn_beukersZeta3Integrand n)).symm

/-- Base evaluation `beukersZeta3Integral 0 = 2 * zetaThree`. -/
theorem beukersZeta3Integral_zero : beukersZeta3Integral 0 = 2 * zetaThree := by
  unfold beukersZeta3Integral
  have h0 := integral_monomial3_div_diag 0
  simpa using h0

/-- Explicit positive lower bound `(1 / 8) * (27 / 4096)^n ≤ beukersZeta3Integral n` obtained by
restricting to `[1/4, 3/4]³`. -/
theorem beukersZeta3Integral_ge_explicit (n : ℕ) :
    (1 / 8 : ℝ) * (27 / 4096 : ℝ) ^ n ≤ beukersZeta3Integral n := by
  rw [beukersZeta3Integral_eq_setIntegral]
  let midCube : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Ioc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Ioc (1 / 4 : ℝ) (3 / 4)) ×ˢ Set.Ioc (1 / 4 : ℝ) (3 / 4)
  have hsub : midCube ⊆ unitCube := by
    intro p hp
    rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hz0, hz1⟩⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
  have hnonneg : 0 ≤ᵐ[(volume : Measure ((ℝ × ℝ) × ℝ)).restrict unitCube]
      (fun p : (ℝ × ℝ) × ℝ =>
        (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) := by
    rw [← volume_restrict_openUnitCube_eq]
    filter_upwards [ae_restrict_mem measurableSet_openUnitCube] with p hp
    rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hz0, hz1⟩⟩
    have : 0 ≤ 1 - p.1.1 := by linarith
    have : 0 ≤ 1 - p.1.2 := by linarith
    have : 0 ≤ 1 - p.2 := by linarith
    have : 0 < 1 - (1 - p.1.1 * p.1.2) * p.2 := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hz0.le hz1.le
    positivity
  have hmono1 : ∫ p in midCube,
        (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) ≤
      ∫ p in unitCube,
        (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) :=
    setIntegral_mono_set (integrableOn_beukersZeta3Integrand n) hnonneg (Eventually.of_forall hsub)
  have hmid_meas : MeasurableSet midCube :=
    (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  have hvol : (volume midCube).toReal = 1 / 8 := by
    simp only [midCube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    norm_num
  have hconst_int : IntegrableOn (fun _ : (ℝ × ℝ) × ℝ => (27 / 4096 : ℝ) ^ n) midCube := by
    refine integrableOn_const ?_
    simp only [midCube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top).ne
  have hmono2 : ∫ _p in midCube, (27 / 4096 : ℝ) ^ n ≤
      ∫ p in midCube,
        (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
    refine setIntegral_mono_on hconst_int ((integrableOn_beukersZeta3Integrand n).mono_set hsub)
      hmid_meas fun p hp => ?_
    rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hz0, hz1⟩⟩
    have hpx : (3 / 16 : ℝ) ≤ p.1.1 * (1 - p.1.1) := by nlinarith
    have hpy : (3 / 16 : ℝ) ≤ p.1.2 * (1 - p.1.2) := by nlinarith
    have hpz : (3 / 16 : ℝ) ≤ p.2 * (1 - p.2) := by nlinarith
    have hxy_num : (9 / 256 : ℝ) ≤ (p.1.1 * (1 - p.1.1)) * (p.1.2 * (1 - p.1.2)) := by
      have := mul_le_mul hpx hpy (by norm_num) (by linarith)
      linarith
    have hnum : (27 / 4096 : ℝ) ≤ p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) := by
      have := mul_le_mul hxy_num hpz (by norm_num) (by linarith)
      linarith
    have hden_pos : 0 < 1 - (1 - p.1.1 * p.1.2) * p.2 :=
      one_sub_one_sub_mul_pos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hden_le : 1 - (1 - p.1.1 * p.1.2) * p.2 ≤ 1 :=
      one_sub_one_sub_mul_le_one (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hpow_le : (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) ≤ 1 :=
      pow_le_one₀ hden_pos.le hden_le
    have hpow_num : (27 / 4096 : ℝ) ^ n ≤
        (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n :=
      pow_le_pow_left₀ (by norm_num) hnum n
    rw [le_div_iff₀ (pow_pos hden_pos (n + 1))]
    calc (27 / 4096 : ℝ) ^ n * (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)
        ≤ (27 / 4096 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (27 / 4096 : ℝ) ^ n := mul_one _
      _ ≤ (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n := hpow_num
  have hconst_eval : ∫ _p in midCube, (27 / 4096 : ℝ) ^ n = (1 / 8 : ℝ) * (27 / 4096 : ℝ) ^ n := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]
  linarith

/-- **Strict Positivity of the Beukers Triple Integral:** `0 < beukersZeta3Integral n`. -/
theorem beukersZeta3Integral_pos (n : ℕ) : 0 < beukersZeta3Integral n := by
  have h := beukersZeta3Integral_ge_explicit n
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) * (27 / 4096 : ℝ) ^ n := by positivity
  linarith

/-- **Exponential Upper Bound on `beukersZeta3Integral n`:**
`beukersZeta3Integral n ≤ beukersZeta3Integral 0 * ((√2 - 1)^4)^n`. -/
theorem beukersZeta3Integral_le_silverInv_pow (n : ℕ) :
    beukersZeta3Integral n ≤
      beukersZeta3Integral 0 * ((Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n := by
  rw [beukersZeta3Integral_eq_setIntegral n, beukersZeta3Integral_eq_setIntegral 0]
  have h0_eq : ∫ p in unitCube,
        (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ 0 /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ 1 =
      ∫ p in unitCube, 1 / (1 - (1 - p.1.1 * p.1.2) * p.2) := by
    simp
  rw [h0_eq, mul_comm, ← integral_const_mul]
  have hdom : IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
      ((Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n * (1 / (1 - (1 - p.1.1 * p.1.2) * p.2))) unitCube := by
    have h0 := integrableOn_monomial_div_unitCube 0 0
    have h0' : IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
        1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) unitCube := by simpa using h0
    exact h0'.const_mul _
  refine integral_mono_ae (integrableOn_beukersZeta3Integrand n) hdom ?_
  rw [← volume_restrict_openUnitCube_eq]
  filter_upwards [ae_restrict_mem measurableSet_openUnitCube] with p hp
  rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hz0, hz1⟩⟩
  exact beukers_zeta3_kernel_ratio_bound n hx0.le hx1.le hy0.le hy1.le hz0.le hz1.le
    (one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hz0.le hz1.le)

/-- **One-Step Geometric Contraction of `beukersZeta3Integral`:**
`beukersZeta3Integral (n + 1) ≤ (√2 - 1)^4 * beukersZeta3Integral n`. -/
theorem beukersZeta3Integral_succ_le (n : ℕ) :
    beukersZeta3Integral (n + 1) ≤ (Real.sqrt 2 - 1) ^ (4 : ℕ) * beukersZeta3Integral n := by
  rw [beukersZeta3Integral_eq_setIntegral (n + 1), beukersZeta3Integral_eq_setIntegral n,
    ← integral_const_mul]
  refine integral_mono_ae (integrableOn_beukersZeta3Integrand (n + 1))
    ((integrableOn_beukersZeta3Integrand n).const_mul _) ?_
  rw [← volume_restrict_openUnitCube_eq]
  filter_upwards [ae_restrict_mem measurableSet_openUnitCube] with p hp
  rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hz0, hz1⟩⟩
  have hden : 0 < 1 - (1 - p.1.1 * p.1.2) * p.2 := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hz0.le hz1.le
  have hbase : p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
      (1 - (1 - p.1.1 * p.1.2) * p.2) ≤ (Real.sqrt 2 - 1) ^ (4 : ℕ) := by
    rw [div_le_iff₀ hden]
    exact beukers_zeta3_kernel_numerator_bound hx0.le hx1.le hy0.le hy1.le hz0.le hz1.le
  have hker_nn : 0 ≤ (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
      (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
    have : 0 ≤ 1 - p.1.1 := by linarith
    have : 0 ≤ 1 - p.1.2 := by linarith
    have : 0 ≤ 1 - p.2 := by linarith
    positivity
  have hsplit :
      (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ (n + 1) /
        (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1 + 1) =
      (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
        (1 - (1 - p.1.1 * p.1.2) * p.2)) *
      ((p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
        (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) := by
    rw [pow_succ, pow_succ]
    field_simp [hden.ne']
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hbase hker_nn

/-- Strict decrease `beukersZeta3Integral (n + 1) < beukersZeta3Integral n` for every `n : ℕ`. -/
theorem beukersZeta3Integral_succ_lt (n : ℕ) :
    beukersZeta3Integral (n + 1) < beukersZeta3Integral n := by
  have h1 := beukersZeta3Integral_succ_le n
  have h2 : (Real.sqrt 2 - 1) ^ (4 : ℕ) < 1 := by
    have := pow_lt_one₀ silverInv_pos.le silverInv_lt_one (by norm_num : 4 ≠ 0)
    exact this
  have h3 := mul_lt_mul_of_pos_right h2 (beukersZeta3Integral_pos n)
  rw [one_mul] at h3
  exact lt_of_le_of_lt h1 h3

/-! ## Section 4: Two-Stage `n`-Fold IBP & Möbius Substitution `w = (1 - z) / (1 - (1 - xy) z)` -/

/-- Auxiliary affine kernel `(-1)^k * k! * a^k / (b + a * t)^(k + 1)` used in BOTH `n`-fold IBP
stages (`x`-IBP with `b = 1 - w, a = y * w` and `y`-IBP with `b = 1 - z, a = x * z`). -/
noncomputable def affineInvKernelDeriv (b a : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (k.factorial : ℝ) * a ^ k / (b + a * t) ^ (k + 1)

theorem hasDerivAt_affineInvKernelDeriv (b a : ℝ) (k : ℕ) {t : ℝ} (hden : b + a * t ≠ 0) :
    HasDerivAt (affineInvKernelDeriv b a k) (affineInvKernelDeriv b a (k + 1) t) t := by
  unfold affineInvKernelDeriv
  have hlin : HasDerivAt (fun u : ℝ => b + a * u) a t := by
    have h1 := ((hasDerivAt_id t).const_mul a).const_add b
    simpa using h1
  have hpow : HasDerivAt (fun u : ℝ => (b + a * u) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (b + a * t) ^ k * a) t := hlin.pow (k + 1)
  have hpow_ne : (b + a * t) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hden
  have hinv := hpow.inv hpow_ne
  have hmul := hinv.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ) * a ^ k)
  simp only [Pi.inv_apply] at hmul
  have heq_fun : (fun u : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * a ^ k *
        ((b + a * u) ^ (k + 1))⁻¹) =
      (fun u : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * a ^ k / (b + a * u) ^ (k + 1)) := by
    funext u
    rw [div_eq_mul_inv]
  rw [heq_fun] at hmul
  convert hmul using 1
  rw [Nat.factorial_succ, pow_succ, pow_succ]
  push_cast
  have hpow_ne2 : (b + a * t) ^ (k + 1 + 1) ≠ 0 := pow_ne_zero _ hden
  field_simp [hden, hpow_ne, hpow_ne2]
  ring

theorem continuousOn_affineInvKernelDeriv {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (k : ℕ) :
    ContinuousOn (affineInvKernelDeriv b a k) (Set.uIcc 0 1) := by
  unfold affineInvKernelDeriv
  refine ContinuousOn.div continuousOn_const
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow (k + 1)) fun t ht => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hpos : 0 < b + a * t := by nlinarith [ht.1]
  exact pow_ne_zero (k + 1) hpos.ne'

/-- `m`-fold integration by parts for `iteratedDeriv n (beukersPoly n) * (b + a * t)⁻¹`
on `[0, 1]` with `b > 0` and `a ≥ 0`. -/
theorem ibp_beukersPoly_affine_step (n : ℕ) {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) :
    ∀ m : ℕ, m ≤ n →
      ∫ t in (0 : ℝ)..1, iteratedDeriv n (beukersPoly n) t * affineInvKernelDeriv b a 0 t =
        (-1 : ℝ) ^ m *
          ∫ t in (0 : ℝ)..1,
            iteratedDeriv (n - m) (beukersPoly n) t * affineInvKernelDeriv b a m t := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    have hsub_lt : n - (m + 1) < n := by omega
    have hsub_succ : n - m = (n - (m + 1)) + 1 := by omega
    rw [ih hm_le]
    let u : ℝ → ℝ := iteratedDeriv (n - (m + 1)) (beukersPoly n)
    let u' : ℝ → ℝ := iteratedDeriv (n - m) (beukersPoly n)
    have hu_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have hcd : ContDiff ℝ (n - (m + 1) + 1) (beukersPoly n) :=
        beukersPoly_contDiff n (n - (m + 1) + 1)
      have hdiff : DifferentiableAt ℝ u t :=
        (hcd.differentiable_iteratedDeriv' (n - (m + 1))).differentiableAt
      have hd : HasDerivAt u (deriv u t) t := hdiff.hasDerivAt
      have hdu : deriv u t = u' t := by
        simp only [u, u', hsub_succ, iteratedDeriv_succ]
      rwa [hdu] at hd
    have hv_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (affineInvKernelDeriv b a m) (affineInvKernelDeriv b a (m + 1) t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpos : 0 < b + a * t := by nlinarith [ht.1]
      exact hasDerivAt_affineInvKernelDeriv b a m hpos.ne'
    have hu'_int : IntervalIntegrable u' volume 0 1 := by
      have hcd : ContDiff ℝ (n - m) (beukersPoly n) := beukersPoly_contDiff n (n - m)
      exact (hcd.continuous_iteratedDeriv' (n - m)).intervalIntegrable 0 1
    have hv'_int : IntervalIntegrable (affineInvKernelDeriv b a (m + 1)) volume 0 1 :=
      (continuousOn_affineInvKernelDeriv hb ha (m + 1)).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_deriv hu_deriv hv'_int hu'_int
    have hu1 : u 1 = 0 := iteratedDeriv_beukersPoly_one hsub_lt
    have hu0 : u 0 = 0 := iteratedDeriv_beukersPoly_zero hsub_lt
    have hcomm1 : ∫ t in (0 : ℝ)..1, u' t * affineInvKernelDeriv b a m t =
        ∫ t in (0 : ℝ)..1, affineInvKernelDeriv b a m t * u' t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    have hcomm2 : ∫ t in (0 : ℝ)..1, affineInvKernelDeriv b a (m + 1) t * u t =
        ∫ t in (0 : ℝ)..1, u t * affineInvKernelDeriv b a (m + 1) t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hcomm1, hibp, hu1, hu0, mul_zero, mul_zero, sub_zero, zero_sub, hcomm2, pow_succ]
    ring

/-- **Unified 1D `n`-Fold IBP Theorem for Affine Rational Kernels (`b > 0, a ≥ 0`):**
`∫ t in 0..1, P_n(t) / (b + a * t) = ∫ t in 0..1, t^n * (1 - t)^n * a^n / (b + a * t)^(n + 1)`.
Notice `(-1)^n * (-1)^n = +1`, so the sign is unconditionally positive. -/
theorem integral_shiftedLegendre_div_affine (n : ℕ) {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) :
    ∫ t in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval t / (b + a * t) =
      ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n * a ^ n / (b + a * t) ^ (n + 1) := by
  have hibp := ibp_beukersPoly_affine_step n hb ha n le_rfl
  simp only [Nat.sub_self, iteratedDeriv_zero] at hibp
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hlhs : ∫ t in (0 : ℝ)..1,
        iteratedDeriv n (beukersPoly n) t * affineInvKernelDeriv b a 0 t =
      (n.factorial : ℝ) *
        ∫ t in (0 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval t / (b + a * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold beukersPoly affineInvKernelDeriv
    rw [← factorial_mul_shiftedLegendre_eval]
    simp only [Nat.factorial_zero, pow_zero, zero_add, pow_one, Nat.cast_one, mul_one]
    ring
  have hrhs : (-1 : ℝ) ^ n *
        ∫ t in (0 : ℝ)..1, beukersPoly n t * affineInvKernelDeriv b a n t =
      (n.factorial : ℝ) *
        ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n * a ^ n / (b + a * t) ^ (n + 1) := by
    rw [← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ n),
      ← intervalIntegral.integral_const_mul (n.factorial : ℝ)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold beukersPoly affineInvKernelDeriv
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ n * (t ^ n * (1 - t) ^ n *
            ((-1 : ℝ) ^ n * (n.factorial : ℝ) * a ^ n / (b + a * t) ^ (n + 1)))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            ((n.factorial : ℝ) * (t ^ n * (1 - t) ^ n * a ^ n / (b + a * t) ^ (n + 1))) := by ring
      _ = (n.factorial : ℝ) * (t ^ n * (1 - t) ^ n * a ^ n / (b + a * t) ^ (n + 1)) := by
            rw [hsign, one_mul]
  rw [hlhs, hrhs] at hibp
  exact mul_left_cancel₀ hfac_ne hibp

/-- **1D Möbius Substitution Lemma (`w = (1 - z) / (1 - (1 - xy) z)`):**
For fixed `0 < x < 1` and `0 < y < 1`,
`∫ w in 0..1, x^n * y^n * w^n / (1 - (1 - xy) * w)^(n + 1) = ∫ z in 0..1, (1 - z)^n / (1 - (1 - xy) * z)`. -/
theorem integral_mobius_w_to_z (n : ℕ) {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    ∫ w in (0 : ℝ)..1, x ^ n * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1) =
      ∫ z in (0 : ℝ)..1, (1 - z) ^ n / (1 - (1 - x * y) * z) := by
  have hxy0 : 0 < x * y := mul_pos hx0 hy0
  have hxy1 : x * y < 1 := by nlinarith
  let φ : ℝ → ℝ := fun z => (1 - z) / (1 - (1 - x * y) * z)
  let φ' : ℝ → ℝ := fun z => -(x * y) / (1 - (1 - x * y) * z) ^ 2
  let g : ℝ → ℝ := fun w => x ^ n * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1)
  have hden_pos : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - (1 - x * y) * z := by
    intro z hz
    nlinarith [hz.1, hz.2]
  have hφ_deriv : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' z) z := by
    intro z hz
    have hd := hden_pos z hz
    have hnum : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) z := by
      simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have hden : HasDerivAt (fun t : ℝ => 1 - (1 - x * y) * t) (-(1 - x * y)) z := by
      simpa using ((hasDerivAt_id z).const_mul (1 - x * y)).const_sub (1 : ℝ)
    have hq := hnum.div hden hd.ne'
    convert hq using 1
    simp only [φ']
    field_simp [hd.ne']
    ring
  have hφ_cont : ContinuousOn φ (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun z hz =>
      (hden_pos z hz).ne'
  have hφ'_cont : ContinuousOn φ' (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2) fun z hz =>
      pow_ne_zero 2 (hden_pos z hz).ne'
  have hφ_maps : φ '' Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro w ⟨z, hz, rfl⟩
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    have hd := hden_pos z hz
    constructor
    · exact div_nonneg (sub_nonneg.mpr hz.2) hd.le
    · rw [div_le_one hd]
      nlinarith [hz.1, hz.2]
  have hg_cont : ContinuousOn g (φ '' Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.mono ?_ hφ_maps
    refine ContinuousOn.div (continuousOn_const.mul (continuousOn_id.pow n))
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow (n + 1)) fun w hw => ?_
    have hdw := hden_pos w hw
    exact pow_ne_zero (n + 1) hdw.ne'
  have hcomp := intervalIntegral.integral_comp_mul_deriv'' (a := (0 : ℝ)) (b := 1)
    hφ_cont (fun z hz => by
      simp only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at hz
      exact (hφ_deriv z ⟨hz.1.le, hz.2.le⟩).hasDerivWithinAt)
    hφ'_cont hg_cont
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ1 : φ 1 = 0 := by simp [φ]
  rw [hφ0, hφ1, intervalIntegral.integral_symm 0 1] at hcomp
  have hsimp : ∫ z in (0 : ℝ)..1, (g ∘ φ) z * φ' z =
      -∫ z in (0 : ℝ)..1, (1 - z) ^ n / (1 - (1 - x * y) * z) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    have hd := hden_pos z hz
    set D : ℝ := 1 - (1 - x * y) * z
    have hD_ne : D ≠ 0 := hd.ne'
    have hdenom_sub : 1 - (1 - x * y) * φ z = x * y / D := by
      simp only [φ]
      rw [show 1 - (1 - x * y) * z = D from rfl]
      field_simp [hD_ne]
      simp only [D]
      ring
    simp only [Function.comp_apply, g, φ', hdenom_sub]
    have hφ_eq : φ z = (1 - z) / D := rfl
    rw [hφ_eq, show 1 - (1 - x * y) * z = D from rfl]
    rw [div_pow, div_pow, pow_succ (x * y), pow_succ D, ← mul_pow x y n]
    have hxy_pow_ne : (x * y) ^ n ≠ 0 := pow_ne_zero n hxy0.ne'
    have hD_pow_ne : D ^ n ≠ 0 := pow_ne_zero n hD_ne
    field_simp [hD_ne, hxy0.ne', hxy_pow_ne, hD_pow_ne]
  linarith

/-- Uniform polynomial bound on `P_n(y)` over `y ∈ [0, 1]`. -/
def shiftedLegendreMaxBound (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), |(shiftedLegendreCoeff n k : ℝ)|

theorem abs_shiftedLegendre_eval_le (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |((shiftedLegendre n).map (Int.castRingHom ℝ)).eval y| ≤ shiftedLegendreMaxBound n := by
  rw [shiftedLegendre_eval_real]
  unfold shiftedLegendreMaxBound shiftedLegendreCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hy_pow : |y ^ k| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hy0 k)]
    exact pow_le_one₀ hy0 hy1
  push_cast
  calc |(-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose k : ℝ) * y ^ k|
      = |(-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose k : ℝ)| * |y ^ k| := abs_mul _ _
    _ ≤ |(-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose k : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left hy_pow (abs_nonneg _)
    _ = |(-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose k : ℝ)| := mul_one _

/-- Finite sum of `IntegrableOn` functions on `unitCube` is `IntegrableOn`. -/
theorem integrableOn_unitCube_finset_sum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {f : ι → (ℝ × ℝ) × ℝ → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) unitCube) :
    IntegrableOn (fun p => ∑ i ∈ I, f i p) unitCube := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hfun : (fun p : (ℝ × ℝ) × ℝ => ∑ i ∈ insert a I, f i p) =
        (fun p : (ℝ × ℝ) × ℝ => f a p + ∑ i ∈ I, f i p) := by
      funext p
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite sum linearity of `setIntegral` on `unitCube`. -/
theorem setIntegral_unitCube_finset_sum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {f : ι → (ℝ × ℝ) × ℝ → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) unitCube) :
    ∫ p in unitCube, ∑ i ∈ I, f i p = ∑ i ∈ I, ∫ p in unitCube, f i p := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hfun : (fun p : (ℝ × ℝ) × ℝ => ∑ i ∈ insert a I, f i p) =
        (fun p : (ℝ × ℝ) × ℝ => f a p + ∑ i ∈ I, f i p) := by
      funext p
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a I))
      (integrableOn_unitCube_finset_sum I fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Stage A integrand `P_n(x) * P_n(y) / (1 - (1 - xy) * w)` is integrable on `unitCube`. -/
theorem integrableOn_stageA (n : ℕ) :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.1 *
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 /
        (1 - (1 - p.1.1 * p.1.2) * p.2)) unitCube := by
  have hexpand : (fun p : (ℝ × ℝ) × ℝ =>
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.1 *
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 /
        (1 - (1 - p.1.1 * p.1.2) * p.2)) =
      (fun p : (ℝ × ℝ) × ℝ =>
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          ((shiftedLegendreCoeff n r : ℝ) * (shiftedLegendreCoeff n s : ℝ)) *
            (p.1.1 ^ r * p.1.2 ^ s / (1 - (1 - p.1.1 * p.1.2) * p.2))) := by
    funext p
    rw [shiftedLegendre_eval_real, shiftedLegendre_eval_real, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold shiftedLegendreCoeff
    push_cast
    ring
  rw [hexpand]
  refine integrableOn_unitCube_finset_sum _ fun r _ => ?_
  refine integrableOn_unitCube_finset_sum _ fun s _ => ?_
  exact (integrableOn_monomial_div_unitCube r s).const_mul _

/-- Stage B integrand `x^n (1-x)^n P_n(y) y^n w^n / (1 - (1 - xy) w)^(n+1)` is integrable on
`unitCube` (dominated by `shiftedLegendreMaxBound n / (1 - (1 - xy) w)` since `xyw ≤ 1 - w + xyw`). -/
theorem integrableOn_stageB (n : ℕ) :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
      p.1.1 ^ n * (1 - p.1.1) ^ n *
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 *
        p.1.2 ^ n * p.2 ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) unitCube := by
  have hdom : IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
      shiftedLegendreMaxBound n * (1 / (1 - (1 - p.1.1 * p.1.2) * p.2))) unitCube := by
    have h0 := integrableOn_monomial_div_unitCube 0 0
    have h0' : IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
        1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) unitCube := by simpa using h0
    exact h0'.const_mul _
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        p.1.1 ^ n * (1 - p.1.1) ^ n *
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose k : ℝ) * p.1.2 ^ k) *
          p.1.2 ^ n * p.2 ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) := by
      fun_prop
    refine hm.aestronglyMeasurable.congr (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [shiftedLegendre_eval_real]
  · rw [← volume_restrict_openUnitCube_eq]
    filter_upwards [ae_restrict_mem measurableSet_openUnitCube] with p hp
    rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hw0, hw1⟩⟩
    have hden : 0 < 1 - (1 - p.1.1 * p.1.2) * p.2 := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hw0.le hw1.le
    have hxyw_le : p.1.1 * p.1.2 * p.2 ≤ 1 - (1 - p.1.1 * p.1.2) * p.2 := by
      have : 1 - (1 - p.1.1 * p.1.2) * p.2 = (1 - p.2) + p.1.1 * p.1.2 * p.2 := by ring
      linarith
    have hratio_le : (p.1.1 * p.1.2 * p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ n ≤ 1 := by
      rw [div_le_one (pow_pos hden n)]
      exact pow_le_pow_left₀ (by positivity) hxyw_le n
    have h1x_le : (1 - p.1.1) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hP_le := abs_shiftedLegendre_eval_le n hy0.le hy1.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hden (n + 1))]
    have hsplit :
        |p.1.1 ^ n * (1 - p.1.1) ^ n *
            ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 *
            p.1.2 ^ n * p.2 ^ n| / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) =
        |((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2| *
          (1 - p.1.1) ^ n *
          ((p.1.1 * p.1.2 * p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ n) *
          (1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) := by
      have h1 : p.1.1 ^ n * (1 - p.1.1) ^ n *
            ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 *
            p.1.2 ^ n * p.2 ^ n =
          ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 *
            ((1 - p.1.1) ^ n * (p.1.1 * p.1.2 * p.2) ^ n) := by
        rw [mul_pow, mul_pow]; ring
      have hpos_rhs : 0 ≤ (1 - p.1.1) ^ n * (p.1.1 * p.1.2 * p.2) ^ n := by
        have : 0 ≤ 1 - p.1.1 := by linarith
        positivity
      rw [h1, abs_mul, abs_of_nonneg hpos_rhs, pow_succ]
      field_simp [hden.ne', (pow_pos hden n).ne']
    rw [hsplit]
    have hprod_le : |((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2| *
          (1 - p.1.1) ^ n *
          ((p.1.1 * p.1.2 * p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ n) ≤
        shiftedLegendreMaxBound n := by
      have h1 : |((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2| * (1 - p.1.1) ^ n ≤
          shiftedLegendreMaxBound n * 1 :=
        mul_le_mul hP_le h1x_le (pow_nonneg (by linarith) n)
          (le_trans (abs_nonneg _) hP_le)
      rw [mul_one] at h1
      calc |((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2| * (1 - p.1.1) ^ n *
            ((p.1.1 * p.1.2 * p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ n)
          ≤ shiftedLegendreMaxBound n * 1 :=
            mul_le_mul h1 hratio_le (by positivity) (le_trans (abs_nonneg _) hP_le)
        _ = shiftedLegendreMaxBound n := mul_one _
    exact mul_le_mul_of_nonneg_right hprod_le (by positivity)

/-- Stage C integrand `(1 - x)^n * P_n(y) * (1 - z)^n / (1 - (1 - xy) * z)` is integrable on `unitCube`. -/
theorem integrableOn_stageC (n : ℕ) :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
      (1 - p.1.1) ^ n * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 *
        (1 - p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2)) unitCube := by
  have hdom : IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
      shiftedLegendreMaxBound n * (1 / (1 - (1 - p.1.1 * p.1.2) * p.2))) unitCube := by
    have h0 := integrableOn_monomial_div_unitCube 0 0
    have h0' : IntegrableOn (fun p : (ℝ × ℝ) × ℝ =>
        1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) unitCube := by simpa using h0
    exact h0'.const_mul _
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        (1 - p.1.1) ^ n *
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n + k).choose k : ℝ) * p.1.2 ^ k) *
          (1 - p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2)) := by
      fun_prop
    refine hm.aestronglyMeasurable.congr (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [shiftedLegendre_eval_real]
  · rw [← volume_restrict_openUnitCube_eq]
    filter_upwards [ae_restrict_mem measurableSet_openUnitCube] with p hp
    rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ⟨hz0, hz1⟩⟩
    have hden : 0 < 1 - (1 - p.1.1 * p.1.2) * p.2 := one_sub_one_sub_mul_pos hx0 hx1 hy0 hy1 hz0.le hz1.le
    have h1x : (1 - p.1.1) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h1z : (1 - p.2) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h1x_nn : 0 ≤ (1 - p.1.1) ^ n := pow_nonneg (by linarith) n
    have h1z_nn : 0 ≤ (1 - p.2) ^ n := pow_nonneg (by linarith) n
    have hP := abs_shiftedLegendre_eval_le n hy0.le hy1.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, abs_mul, abs_mul,
      abs_of_nonneg h1x_nn, abs_of_nonneg h1z_nn, div_eq_mul_inv, mul_one_div]
    have hnum : (1 - p.1.1) ^ n *
          |((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2| * (1 - p.2) ^ n ≤
        shiftedLegendreMaxBound n := by
      have h1 : (1 - p.1.1) ^ n * |((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2| ≤
          1 * shiftedLegendreMaxBound n :=
        mul_le_mul h1x hP (abs_nonneg _) zero_le_one
      rw [one_mul] at h1
      calc (1 - p.1.1) ^ n * |((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2| *
              (1 - p.2) ^ n
          ≤ shiftedLegendreMaxBound n * 1 :=
            mul_le_mul h1 h1z (pow_nonneg (by linarith) n) (le_trans (abs_nonneg _) hP)
        _ = shiftedLegendreMaxBound n := mul_one _
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden.le)

/-- **Beukers Two-Stage IBP + Möbius Substitution Identity for `ζ(3)`:**
`beukersZeta3Integral n = ∫ x in 0..1, ∫ y in 0..1, ∫ w in 0..1, P_n(x) * P_n(y) / (1 - (1 - xy) * w)`. -/
theorem beukersZeta3Integral_eq_legendre (n : ℕ) :
    beukersZeta3Integral n =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x *
          ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval y /
          (1 - (1 - x * y) * w) := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  rw [beukersZeta3Integral_eq_setIntegral, ← setIntegral_unitCube_eq_x_y_z (integrableOn_stageA n)]
  -- Step 1 (`Stage A = Stage B`): `n`-fold IBP in `x` with `b = 1 - w > 0, a = y * w ≥ 0`
  have hAB :
      ∫ p in unitCube,
          ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.1 *
            ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 /
            (1 - (1 - p.1.1 * p.1.2) * p.2) =
      ∫ p in unitCube,
          p.1.1 ^ n * (1 - p.1.1) ^ n *
            ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 *
            p.1.2 ^ n * p.2 ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
    rw [setIntegral_unitCube_eq_z_y_x (integrableOn_stageA n),
      setIntegral_unitCube_eq_z_y_x (integrableOn_stageB n)]
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun w hw => ?_)
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun y hy => ?_)
    have hbw : 0 < 1 - w := sub_pos.mpr hw.2
    have haw : 0 ≤ y * w := mul_nonneg hy.1.le hw.1.le
    have hibp := integral_shiftedLegendre_div_affine n hbw haw
    let hpy := ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval y
    dsimp only
    have hlhs : ∫ x in (0 : ℝ)..1,
          ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * hpy / (1 - (1 - x * y) * w) =
        hpy * ∫ x in (0 : ℝ)..1,
          ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / ((1 - w) + (y * w) * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hden : 1 - (1 - x * y) * w = (1 - w) + (y * w) * x := by ring
      rw [hden]; ring
    have hrhs : ∫ x in (0 : ℝ)..1,
          x ^ n * (1 - x) ^ n * hpy * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1) =
        hpy * ∫ x in (0 : ℝ)..1,
          x ^ n * (1 - x) ^ n * (y * w) ^ n / ((1 - w) + (y * w) * x) ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hden : 1 - (1 - x * y) * w = (1 - w) + (y * w) * x := by ring
      rw [hden, mul_pow]; ring
    rw [hlhs, hrhs, hibp]
  -- Step 2 (`Stage B = Stage C`): Möbius substitution `w = (1 - z) / (1 - (1 - xy) * z)`
  have hBC :
      ∫ p in unitCube,
          p.1.1 ^ n * (1 - p.1.1) ^ n *
            ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 *
            p.1.2 ^ n * p.2 ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) =
      ∫ p in unitCube,
          (1 - p.1.1) ^ n * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 *
            (1 - p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) := by
    rw [setIntegral_unitCube_eq_xy_z (integrableOn_stageB n),
      setIntegral_unitCube_eq_xy_z (integrableOn_stageC n)]
    rw [← volume_restrict_openUnitSquare_eq]
    refine setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo)
      (Eventually.of_forall fun q hq => ?_)
    rcases hq with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hmob := integral_mobius_w_to_z n hx0 hx1 hy0 hy1
    let c := (1 - q.1) ^ n * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval q.2
    have hlhs : ∫ w in (0 : ℝ)..1,
          q.1 ^ n * (1 - q.1) ^ n * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval q.2 *
            q.2 ^ n * w ^ n / (1 - (1 - q.1 * q.2) * w) ^ (n + 1) =
        c * ∫ w in (0 : ℝ)..1,
          q.1 ^ n * q.2 ^ n * w ^ n / (1 - (1 - q.1 * q.2) * w) ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => ?_
      simp only [c]; ring
    have hrhs : ∫ z in (0 : ℝ)..1,
          (1 - q.1) ^ n * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval q.2 *
            (1 - z) ^ n / (1 - (1 - q.1 * q.2) * z) =
        c * ∫ z in (0 : ℝ)..1, (1 - z) ^ n / (1 - (1 - q.1 * q.2) * z) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => ?_
      simp only [c]; ring
    rw [hlhs, hrhs, hmob]
  -- Step 3 (`Stage C = Stage D`): `n`-fold IBP in `y` with `b = 1 - z > 0, a = x * z ≥ 0`
  have hCD :
      ∫ p in unitCube,
          (1 - p.1.1) ^ n * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 *
            (1 - p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) =
      ∫ p in unitCube,
          (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2)) ^ n /
            (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
    rw [setIntegral_unitCube_eq_z_x_y (integrableOn_stageC n),
      setIntegral_unitCube_eq_z_x_y (integrableOn_beukersZeta3Integrand n)]
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun z hz => ?_)
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun x hx => ?_)
    have hbz : 0 < 1 - z := sub_pos.mpr hz.2
    have haz : 0 ≤ x * z := mul_nonneg hx.1.le hz.1.le
    have hibp := integral_shiftedLegendre_div_affine n hbz haz
    let c := (1 - x) ^ n * (1 - z) ^ n
    have hlhs : ∫ y in (0 : ℝ)..1,
          (1 - x) ^ n * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval y * (1 - z) ^ n /
            (1 - (1 - x * y) * z) =
        c * ∫ y in (0 : ℝ)..1,
          ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval y / ((1 - z) + (x * z) * y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hden : 1 - (1 - x * y) * z = (1 - z) + (x * z) * y := by ring
      simp only [c]; rw [hden]; ring
    have hrhs : ∫ y in (0 : ℝ)..1,
          (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) =
        c * ∫ y in (0 : ℝ)..1,
          y ^ n * (1 - y) ^ n * (x * z) ^ n / ((1 - z) + (x * z) * y) ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hden : 1 - (1 - x * y) * z = (1 - z) + (x * z) * y := by ring
      simp only [c]; rw [hden, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    rw [hlhs, hrhs, hibp]
  exact (hAB.trans hBC |>.trans hCD).symm

/-! ## Section 5: Exact `(lcmUpto n)^3` Apéry Linear Forms & Prefactor-1 Silver-Ratio Bound -/

/-- The `n`-th classical Apéry number for `ζ(3)`:
`a_n = ∑_{k=0}^n C(n, k)^2 * C(n + k, k)^2` (`1, 5, 73, 1445, 33001, ...`). -/
def aperyZeta3A (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) ^ 2

theorem aperyZeta3A_pos (n : ℕ) : 0 < aperyZeta3A n := by
  unfold aperyZeta3A
  have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum (f := fun k => (n.choose k) ^ 2 * ((n + k).choose k) ^ 2)
    (fun _ _ => Nat.zero_le _) hmem
  simp only [Nat.choose_zero_right, one_pow, mul_one] at hle
  omega

/-- Strict monotonicity `aperyZeta3A n < aperyZeta3A (n + 1)` for every `n : ℕ`. -/
theorem aperyZeta3A_strictMono (n : ℕ) : aperyZeta3A n < aperyZeta3A (n + 1) := by
  unfold aperyZeta3A
  rw [Finset.sum_range_succ (fun k => ((n + 1).choose k) ^ 2 * ((n + 1 + k).choose k) ^ 2) (n + 1)]
  have hsum_le : ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) ^ 2 ≤
      ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k) ^ 2 * ((n + 1 + k).choose k) ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : n.choose k ≤ (n + 1).choose k := Nat.choose_le_choose k (Nat.le_succ n)
    have h2 : (n + k).choose k ≤ (n + 1 + k).choose k :=
      Nat.choose_le_choose k (by omega)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_left h2 2)
  have hlast_pos : 0 < ((n + 1).choose (n + 1)) ^ 2 * ((n + 1 + (n + 1)).choose (n + 1)) ^ 2 := by
    have h1 : 0 < (n + 1).choose (n + 1) := Nat.choose_pos le_rfl
    have h2 : 0 < (n + 1 + (n + 1)).choose (n + 1) := Nat.choose_pos (by omega)
    positivity
  omega

/-- **Sharp Prefactor-1 Silver-Ratio Upper Bound on the Apéry `ζ(3)` Numbers:**
For every `n : ℕ`, `(aperyZeta3A n : ℝ) ≤ ((1 + √2) ^ 4) ^ n`, proved via the central Delannoy
weighted binomial bound at the AM-GM optimal weight `u = 1 / √2` and `sum_sq_le_sq_sum`. -/
theorem aperyZeta3A_cast_le_silver_pow_four (n : ℕ) :
    (aperyZeta3A n : ℝ) ≤ ((1 + Real.sqrt 2) ^ (4 : ℕ)) ^ n := by
  set u : ℝ := (Real.sqrt 2)⁻¹
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < u := inv_pos.mpr hs2_pos
  have hchoose_bound : ∀ k : ℕ,
      ((n + k).choose k : ℝ) ≤ (1 + u) ^ n * ((1 + u) / u) ^ k := by
    intro k
    have hpow := add_pow u (1 : ℝ) (n + k)
    rw [add_comm] at hpow
    have hmem : k ∈ Finset.range (n + k + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : u ^ k * (1 : ℝ) ^ (n + k - k) * ((n + k).choose k : ℝ) ≤
        ∑ m ∈ Finset.range (n + k + 1), u ^ m * (1 : ℝ) ^ (n + k - m) * ((n + k).choose m : ℝ) :=
      Finset.single_le_sum
        (f := fun m => u ^ m * (1 : ℝ) ^ (n + k - m) * ((n + k).choose m : ℝ))
        (fun m _ => by positivity) hmem
    rw [← hpow, one_pow, mul_one] at hsingle
    have hdiv := div_le_div_of_nonneg_right hsingle (pow_nonneg hu_pos.le k)
    have hcancel : u ^ k * ((n + k).choose k : ℝ) / u ^ k = ((n + k).choose k : ℝ) := by
      field_simp [hu_pos.ne']
    rw [hcancel] at hdiv
    calc ((n + k).choose k : ℝ)
        ≤ (1 + u) ^ (n + k) / u ^ k := hdiv
      _ = (1 + u) ^ n * ((1 + u) / u) ^ k := by rw [pow_add, div_pow, mul_div_assoc]
  have hdelannoy : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n + k).choose k : ℝ) ≤
      ((1 + Real.sqrt 2) ^ (2 : ℕ)) ^ n := by
    have hsum1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n + k).choose k : ℝ) ≤
        (1 + u) ^ n * ∑ k ∈ Finset.range (n + 1), ((1 + u) / u) ^ k * (n.choose k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hchoose_bound k) (Nat.cast_nonneg (n.choose k))
      linarith
    have hbinom : ∑ k ∈ Finset.range (n + 1), ((1 + u) / u) ^ k * (n.choose k : ℝ) =
        ((1 + u) / u + 1) ^ n := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one]
    have hbase : (1 + u) * ((1 + u) / u + 1) = (1 + Real.sqrt 2) ^ (2 : ℕ) := by
      simp only [u]
      field_simp [hs2_pos.ne']
      have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
      ring_nf
      rw [h2_3, h2]
      ring
    calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n + k).choose k : ℝ)
        ≤ (1 + u) ^ n * ∑ k ∈ Finset.range (n + 1), ((1 + u) / u) ^ k * (n.choose k : ℝ) := hsum1
      _ = (1 + u) ^ n * ((1 + u) / u + 1) ^ n := by rw [hbinom]
      _ = ((1 + u) * ((1 + u) / u + 1)) ^ n := (mul_pow _ _ n).symm
      _ = ((1 + Real.sqrt 2) ^ (2 : ℕ)) ^ n := by rw [hbase]
  have hsq : (aperyZeta3A n : ℝ) ≤
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n + k).choose k : ℝ)) ^ 2 := by
    have hcast : (aperyZeta3A n : ℝ) =
        ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * ((n + k).choose k : ℝ)) ^ 2 := by
      unfold aperyZeta3A
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hcast]
    exact sum_sq_le_sq_sum _ fun k _ => by positivity
  have hdel_sq := pow_le_pow_left₀
    (Finset.sum_nonneg fun k _ => by positivity) hdelannoy 2
  calc (aperyZeta3A n : ℝ)
      ≤ (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n + k).choose k : ℝ)) ^ 2 := hsq
    _ ≤ (((1 + Real.sqrt 2) ^ (2 : ℕ)) ^ n) ^ 2 := hdel_sq
    _ = ((1 + Real.sqrt 2) ^ (4 : ℕ)) ^ n := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring

/-- Exact integer rational part of `(lcmUpto n)^3 * M(r, s)` for `0 ≤ r, s ≤ n`
(halved on the diagonal `r = s` so that `r = s` contributes `2 * (lcmUpto n)^3 * ζ(3) + 2 * diagPart`,
and off-diagonal pairs `(r, s)` and `(s, r)` pair up symmetrically). -/
def clearedMonomial3DiagPart (n r : ℕ) : ℤ :=
  -(∑ m ∈ Finset.range r, (((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (m + 1)) ^ 3 : ℕ) : ℤ))

/-- Exact integer rational part of `(lcmUpto n)^3 * M(r, s)` for `s < r ≤ n`. -/
def clearedMonomial3OffDiagPart (n r s : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (r - s),
    (((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (r - s)) *
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n / (s + m + 1)) ^ 2 : ℕ) : ℤ)

/-- Exact `(lcmUpto n)^3`-cleared evaluation of the diagonal monomial triple integral (`r ≤ n`). -/
theorem lcmUpto_cube_mul_monomial3_diag {n r : ℕ} (hr : r ≤ n) :
    (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 *
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
          x ^ r * y ^ r / (1 - (1 - x * y) * w)) =
      2 * ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * zetaThree +
        (clearedMonomial3DiagPart n r : ℝ)) := by
  rw [integral_monomial3_div_diag]
  unfold clearedMonomial3DiagPart
  push_cast
  rw [show (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 *
        (2 * (zetaThree - ∑ m ∈ Finset.range r, 1 / ((m : ℝ) + 1) ^ 3)) =
      2 * ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * zetaThree +
        -(∑ m ∈ Finset.range r,
          (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * (1 / ((m : ℝ) + 1) ^ 3))) by
    rw [← Finset.mul_sum]; ring]
  congr 3
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmr : m < r := Finset.mem_range.mp hm
  have h1 := lcmUpto_mul_one_div_eq_natDiv (n := n) (d := m + 1) (by omega) (by omega)
  have hcube := congrArg (fun t : ℝ => t ^ 3) h1
  push_cast at hcube ⊢
  rw [mul_pow, one_div_pow] at hcube
  exact hcube

/-- Exact `(lcmUpto n)^3`-cleared evaluation of the off-diagonal monomial triple integral (`s < r ≤ n`). -/
theorem lcmUpto_cube_mul_monomial3_of_lt {n r s : ℕ} (hr : r ≤ n) (hsr : s < r) :
    (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 *
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
          x ^ r * y ^ s / (1 - (1 - x * y) * w)) =
      (clearedMonomial3OffDiagPart n r s : ℝ) := by
  rw [integral_monomial3_div_of_lt hsr]
  unfold clearedMonomial3OffDiagPart
  simp only [Int.cast_sum]
  simp only [Int.cast_natCast]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : m < r - s := Finset.mem_range.mp hm
  have h1 := lcmUpto_mul_one_div_eq_natDiv (n := n) (d := r - s) (by omega) (by omega)
  have h2 := lcmUpto_mul_one_div_eq_natDiv (n := n) (d := s + m + 1) (by omega) (by omega)
  have h2sq := congrArg (fun t : ℝ => t ^ 2) h2
  rw [mul_pow, one_div_pow] at h2sq
  have hprod := congrArg₂ (· * ·) h1 h2sq
  calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 *
        (1 / ((r - s : ℕ) : ℝ) * (1 / ((s + m + 1 : ℕ) : ℝ) ^ 2))
      = ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * (1 / ((r - s : ℕ) : ℝ))) *
        ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 2 *
          (1 / ((s + m + 1 : ℕ) : ℝ) ^ 2)) := by ring
    _ = ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (r - s) : ℕ) : ℝ) *
        ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (s + m + 1) : ℕ) : ℝ) ^ 2 := hprod

/-- Symmetric double-sum halving identity on `Finset.range m × Finset.range m`:
for any symmetric `F : ℕ → ℕ → ℝ`,
`∑ r < m, ∑ s < m, F r s = ∑ r < m, F r r + 2 * ∑ r < m, ∑ s < r, F r s`. -/
theorem sum_square_symm (m : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ r s, F r s = F s r) :
    ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, F r s =
      (∑ r ∈ Finset.range m, F r r) +
        2 * ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range r, F r s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range (m + 1), F r s =
        (∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, F r s) +
          ∑ r ∈ Finset.range m, F r m := by
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib]
    have hlast : ∑ s ∈ Finset.range (m + 1), F m s =
        (∑ s ∈ Finset.range m, F m s) + F m m := Finset.sum_range_succ _ _
    have hsym : ∑ r ∈ Finset.range m, F r m = ∑ s ∈ Finset.range m, F m s :=
      Finset.sum_congr rfl fun r _ => hF r m
    rw [Finset.sum_range_succ (fun r => ∑ s ∈ Finset.range (m + 1), F r s) m,
      Finset.sum_range_succ (fun r => F r r) m,
      Finset.sum_range_succ (fun r => ∑ s ∈ Finset.range r, F r s) m,
      hsplit, hlast, hsym, ih]
    ring

/-- Exact symmetric integer weight `P_{n,r} * P_{n,s}` in `P_n(x) * P_n(y)`. -/
def beukersZeta3PairWeight (n r s : ℕ) : ℤ :=
  shiftedLegendreCoeff n r * shiftedLegendreCoeff n s

/-- Computable classical Apéry integer denominator `Q_n = (lcmUpto n)^3 * aperyZeta3A n > 0`. -/
def beukersZeta3Denom (n : ℕ) : ℤ :=
  (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℤ) ^ 3 * (aperyZeta3A n : ℤ)

/-- Computable classical Apéry integer numerator `P_n` in `Q_n * ζ(3) - P_n = (lcmUpto n)^3 * I_n / 2`. -/
def beukersZeta3Numer (n : ℕ) : ℤ :=
  -(∑ r ∈ Finset.range (n + 1), beukersZeta3PairWeight n r r * clearedMonomial3DiagPart n r) -
    (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range r,
      beukersZeta3PairWeight n r s * clearedMonomial3OffDiagPart n r s)

theorem beukersZeta3Denom_pos (n : ℕ) : 0 < beukersZeta3Denom n := by
  unfold beukersZeta3Denom
  have h1 : 0 < PiTower.ArcsinDenominatorAndS6.lcmUpto n :=
    PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos n
  have h2 : 0 < aperyZeta3A n := aperyZeta3A_pos n
  positivity

/-- Expansion of the Legendre triple integral into a finite sum of monomial triple integrals. -/
theorem integral_stageA_eq_sum (n : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x *
          ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval y /
          (1 - (1 - x * y) * w) =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        (beukersZeta3PairWeight n r s : ℝ) *
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
            x ^ r * y ^ s / (1 - (1 - x * y) * w)) := by
  rw [← setIntegral_unitCube_eq_x_y_z (integrableOn_stageA n)]
  have hmon : ∀ r s : ℕ,
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
          x ^ r * y ^ s / (1 - (1 - x * y) * w) =
        ∫ p in unitCube, p.1.1 ^ r * p.1.2 ^ s / (1 - (1 - p.1.1 * p.1.2) * p.2) :=
    fun r s => (setIntegral_unitCube_eq_x_y_z (integrableOn_monomial_div_unitCube r s)).symm
  simp_rw [hmon]
  have hexpand : (fun p : (ℝ × ℝ) × ℝ =>
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.1 *
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval p.1.2 /
        (1 - (1 - p.1.1 * p.1.2) * p.2)) =
      (fun p : (ℝ × ℝ) × ℝ =>
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          (beukersZeta3PairWeight n r s : ℝ) *
            (p.1.1 ^ r * p.1.2 ^ s / (1 - (1 - p.1.1 * p.1.2) * p.2))) := by
    funext p
    rw [shiftedLegendre_eval_real, shiftedLegendre_eval_real, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold beukersZeta3PairWeight shiftedLegendreCoeff
    push_cast
    ring
  rw [hexpand]
  rw [setIntegral_unitCube_finset_sum _ fun r _ =>
    integrableOn_unitCube_finset_sum _ fun s _ => (integrableOn_monomial_div_unitCube r s).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [setIntegral_unitCube_finset_sum _ fun s _ => (integrableOn_monomial_div_unitCube r s).const_mul _]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_const_mul _ _

/-- **Exact `(lcmUpto n)^3` Apéry Linear Form in `ζ(3)`:**
For every `n : ℕ`,
`(beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ) =
  (lcmUpto n : ℝ)^3 * (beukersZeta3Integral n / 2)`. -/
theorem beukers_zeta3_linear_form_eq (n : ℕ) :
    (beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ) =
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * (beukersZeta3Integral n / 2) := by
  have hleg := beukersZeta3Integral_eq_legendre n
  rw [integral_stageA_eq_sum] at hleg
  let F : ℕ → ℕ → ℝ := fun r s =>
    (beukersZeta3PairWeight n r s : ℝ) *
      ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 *
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
          x ^ r * y ^ s / (1 - (1 - x * y) * w)))
  have hF_symm : ∀ r s, F r s = F s r := by
    intro r s
    simp only [F, beukersZeta3PairWeight]
    rw [mul_comm (shiftedLegendreCoeff n r) (shiftedLegendreCoeff n s),
      integral_monomial3_div_symm r s]
  have hmul : (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * beukersZeta3Integral n =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), F r s := by
    rw [hleg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [F]
    ring
  rw [sum_square_symm (n + 1) F hF_symm] at hmul
  have hdiag : ∑ r ∈ Finset.range (n + 1), F r r =
      2 * ((beukersZeta3Denom n : ℝ) * zetaThree +
        ∑ r ∈ Finset.range (n + 1),
          (beukersZeta3PairWeight n r r : ℝ) * (clearedMonomial3DiagPart n r : ℝ)) := by
    have hterm : ∀ r ∈ Finset.range (n + 1),
        F r r = 2 * ((beukersZeta3PairWeight n r r : ℝ) *
          ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * zetaThree) +
          (beukersZeta3PairWeight n r r : ℝ) * (clearedMonomial3DiagPart n r : ℝ)) := by
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [F]
      rw [lcmUpto_cube_mul_monomial3_diag hrn]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsum_a : ∑ r ∈ Finset.range (n + 1), (beukersZeta3PairWeight n r r : ℝ) =
        (aperyZeta3A n : ℝ) := by
      unfold aperyZeta3A beukersZeta3PairWeight shiftedLegendreCoeff
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ) *
            ((-1 : ℝ) ^ r * (n.choose r : ℝ) * ((n + r).choose r : ℝ))
          = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) *
              ((n.choose r : ℝ) ^ 2 * ((n + r).choose r : ℝ) ^ 2) := by ring
        _ = (n.choose r : ℝ) ^ 2 * ((n + r).choose r : ℝ) ^ 2 := by rw [hsign, one_mul]
    rw [hsum_a]
    unfold beukersZeta3Denom
    push_cast
    ring
  have hoff : ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range r, F r s =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range r,
        (beukersZeta3PairWeight n r s : ℝ) * (clearedMonomial3OffDiagPart n r s : ℝ) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    refine Finset.sum_congr rfl fun s hs => ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsr : s < r := Finset.mem_range.mp hs
    simp only [F]
    rw [lcmUpto_cube_mul_monomial3_of_lt hrn hsr]
  rw [hdiag, hoff] at hmul
  unfold beukersZeta3Numer
  push_cast
  linarith

/-! ## Section 6: Apéry's Theorem (`Irrational zetaThree`) & PNT-Free Effective Measure -/

theorem beukers_zeta3_linear_form_pos (n : ℕ) :
    0 < (beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ) := by
  rw [beukers_zeta3_linear_form_eq]
  have hlcm : 0 < PiTower.ArcsinDenominatorAndS6.lcmUpto n :=
    PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos n
  have hint := beukersZeta3Integral_pos n
  positivity

theorem beukers_zeta3_linear_form_ne_zero (n : ℕ) :
    (beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ) ≠ 0 :=
  (beukers_zeta3_linear_form_pos n).ne'

theorem beukers_zeta3_linear_form_abs_eq (n : ℕ) :
    |(beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ)| =
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * (beukersZeta3Integral n / 2) := by
  rw [abs_of_pos (beukers_zeta3_linear_form_pos n), beukers_zeta3_linear_form_eq]

/-- Geometric decay ratio `((149 / 50)^3 * (√2 - 1)^4) < 1` from `ChebyshevSubThreeLcm`. -/
theorem beukers_zeta3_decay_ratio_lt_one :
    ((149 : ℝ) / 50) ^ (3 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ) < 1 := by
  have hmargin := PiTower.ChebyshevSubThreeLcm.zeta3_apery_margin_pos_149_div_50
  have hpos : 0 < (Real.sqrt 2 - 1) ^ (4 : ℕ) := pow_pos silverInv_pos 4
  have hmul := mul_lt_mul_of_pos_right hmargin hpos
  have hprod : (1 + Real.sqrt 2) ^ (4 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ) = 1 := by
    rw [← mul_pow, mul_comm, silverInv_mul_silver, one_pow]
  rwa [hprod] at hmul

/-- Explicit geometric upper bound on the `n`-th Beukers `ζ(3)` linear form using
`ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow`. -/
theorem beukers_zeta3_linear_form_le_geom (n : ℕ) :
    |(beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ)| ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * zetaThree *
        (((149 : ℝ) / 50) ^ (3 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n := by
  rw [beukers_zeta3_linear_form_abs_eq]
  have hlcm := PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow n
  have hlcm_cube : (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 *
        (((149 : ℝ) / 50) ^ (3 : ℕ)) ^ n := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hlcm 3
    rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul] at h
    exact h
  have hint := beukersZeta3Integral_le_silverInv_pow n
  rw [beukersZeta3Integral_zero] at hint
  have hint_half : beukersZeta3Integral n / 2 ≤
      zetaThree * ((Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n := by
    linarith
  have hmul := mul_le_mul hlcm_cube hint_half
    (div_nonneg (beukersZeta3Integral_pos n).le (by norm_num)) (by positivity)
  calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 * (beukersZeta3Integral n / 2)
      ≤ ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 *
          (((149 : ℝ) / 50) ^ (3 : ℕ)) ^ n) *
          (zetaThree * ((Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n) := hmul
    _ = (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * zetaThree *
          ((((149 : ℝ) / 50) ^ (3 : ℕ)) ^ n * ((Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n) := by ring
    _ = (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * zetaThree *
          (((149 : ℝ) / 50) ^ (3 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n := by rw [← mul_pow]

/-- The Beukers `ζ(3)` linear forms tend to `0` as `n → ∞`. -/
theorem beukers_zeta3_linear_form_tendsto_zero :
    Tendsto (fun n : ℕ => |(beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ)|)
      atTop (nhds 0) := by
  set r : ℝ := ((149 : ℝ) / 50) ^ (3 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ)
  have hr0 : 0 ≤ r := by
    have := silverInv_pos.le
    positivity
  have hr1 : r < 1 := beukers_zeta3_decay_ratio_lt_one
  have hpow : Tendsto (fun n : ℕ => r ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hupper : Tendsto (fun n : ℕ =>
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * zetaThree * r ^ n)
      atTop (nhds 0) := by
    simpa using hpow.const_mul
      ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * zetaThree)
  exact squeeze_zero (fun n => abs_nonneg _) beukers_zeta3_linear_form_le_geom hupper

/-- **Main Theorem (Apéry's Theorem, Unconditional, Clean-Room, PNT-Free):**
`zetaThree = ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3` is irrational, proved purely from Beukers's (1979)
shifted-Legendre triple integral and the elementary Sylvester–Chebyshev `2.98^n` LCM bound
(`ChebyshevSubThreeLcm`), with zero dependency on the Prime Number Theorem, `irrational_pi`,
`transcendental_pi`, or `hasSum_zeta_two`. -/
theorem beukers_irrational_zeta_three : Irrational zetaThree :=
  PiTower.IrrationalityMeasureCertificate.irrational_of_linear_forms
    zetaThree beukersZeta3Numer beukersZeta3Denom
    (fun N => ⟨N, le_rfl, beukers_zeta3_linear_form_ne_zero N⟩)
    beukers_zeta3_linear_form_tendsto_zero

/-! ### Unconditional PNT-Free Effective Irrationality Measure of `ζ(3)` (`μ(ζ(3)) < 28.3 < 29`) -/

/-- Consecutive `2 × 2` integer approximant matrix `[[P_n, Q_n], [P_{n+1}, Q_{n+1}]]` for `ζ(3)`. -/
def beukersZeta3Matrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![beukersZeta3Numer n, beukersZeta3Denom n;
     beukersZeta3Numer (n + 1), beukersZeta3Denom (n + 1)]

/-- **Monotonicity Wronskian Non-Vanishing (`(beukersZeta3Matrix n).det ≠ 0`):**
Proved directly WITHOUT Apéry's three-term recurrence! Since
`P_n * Q_{n+1} - Q_n * P_{n+1} = (d_n^3 * d_{n+1}^3 / 2) * (a_n * I_{n+1} - a_{n+1} * I_n)`,
the LCM cubes factor out cleanly, and `0 < a_n < a_{n+1}` together with `0 < I_{n+1} < I_n`
forces the determinant to be strictly negative for every `n : ℕ`. -/
theorem beukersZeta3Matrix_det_ne_zero (n : ℕ) : (beukersZeta3Matrix n).det ≠ 0 := by
  intro hdet
  rw [beukersZeta3Matrix, Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hdetR : (beukersZeta3Numer n : ℝ) * (beukersZeta3Denom (n + 1) : ℝ) -
      (beukersZeta3Denom n : ℝ) * (beukersZeta3Numer (n + 1) : ℝ) = 0 := by
    exact_mod_cast hdet
  have hrel : (beukersZeta3Denom n : ℝ) *
        ((beukersZeta3Denom (n + 1) : ℝ) * zetaThree - (beukersZeta3Numer (n + 1) : ℝ)) =
      (beukersZeta3Denom (n + 1) : ℝ) *
        ((beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ)) := by
    linarith
  rw [beukers_zeta3_linear_form_eq n, beukers_zeta3_linear_form_eq (n + 1)] at hrel
  unfold beukersZeta3Denom at hrel
  push_cast at hrel
  have hd0 : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 := by
    have := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos n; positivity
  have hd1 : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto (n + 1) : ℝ) ^ 3 := by
    have := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (n + 1); positivity
  have hfactor : ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 *
        (PiTower.ArcsinDenominatorAndS6.lcmUpto (n + 1) : ℝ) ^ 3 / 2) *
      ((aperyZeta3A n : ℝ) * beukersZeta3Integral (n + 1) -
        (aperyZeta3A (n + 1) : ℝ) * beukersZeta3Integral n) = 0 := by
    linarith
  have hfac_pos : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 *
      (PiTower.ArcsinDenominatorAndS6.lcmUpto (n + 1) : ℝ) ^ 3 / 2 := by positivity
  have hdiff0 := (mul_eq_zero.mp hfactor).resolve_left hfac_pos.ne'
  have ha_lt : (aperyZeta3A n : ℝ) < (aperyZeta3A (n + 1) : ℝ) := by
    exact_mod_cast aperyZeta3A_strictMono n
  have ha_pos : (0 : ℝ) < (aperyZeta3A n : ℝ) := by exact_mod_cast aperyZeta3A_pos n
  have hI_lt : beukersZeta3Integral (n + 1) < beukersZeta3Integral n :=
    beukersZeta3Integral_succ_lt n
  have hI_pos : 0 < beukersZeta3Integral (n + 1) := beukersZeta3Integral_pos (n + 1)
  have hprod_lt : (aperyZeta3A n : ℝ) * beukersZeta3Integral (n + 1) <
      (aperyZeta3A (n + 1) : ℝ) * beukersZeta3Integral n :=
    mul_lt_mul'' ha_lt hI_lt ha_pos.le hI_pos.le
  linarith

/-- PNT-free Beukers `ζ(3)` growth exponent `σ = 4 log (1 + √2) + 3 log (149 / 50)`. -/
noncomputable def beukersZeta3Sigma : ℝ :=
  4 * Real.log (1 + Real.sqrt 2) + 3 * Real.log ((149 : ℝ) / 50)

/-- PNT-free Beukers `ζ(3)` decay exponent `τ = 4 log (1 + √2) - 3 log (149 / 50) > 0`. -/
noncomputable def beukersZeta3Tau : ℝ :=
  4 * Real.log (1 + Real.sqrt 2) - 3 * Real.log ((149 : ℝ) / 50)

theorem beukersZeta3Tau_pos : 0 < beukersZeta3Tau :=
  PiTower.ChebyshevSubThreeLcm.zeta3_apery_log_slope_pos_149_div_50

theorem beukersZeta3Sigma_pos : 0 < beukersZeta3Sigma := by
  unfold beukersZeta3Sigma
  have h1 : 0 < Real.log (1 + Real.sqrt 2) := Real.log_pos (by linarith [one_lt_sqrt_two])
  have h2 : 0 < Real.log ((149 : ℝ) / 50) := Real.log_pos (by norm_num)
  linarith

theorem beukersZeta3Denom_exp_bound (n : ℕ) :
    |(beukersZeta3Denom n : ℝ)| ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 *
        Real.exp (beukersZeta3Sigma * n) := by
  have hpos : (0 : ℝ) < (beukersZeta3Denom n : ℝ) := by exact_mod_cast beukersZeta3Denom_pos n
  rw [abs_of_pos hpos]
  have hlcm := PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow n
  have hlcm_cube : (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) ^ 3 ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 *
        (((149 : ℝ) / 50) ^ (3 : ℕ)) ^ n := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hlcm 3
    rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul] at h
    exact h
  have ha := aperyZeta3A_cast_le_silver_pow_four n
  have hexp : Real.exp (beukersZeta3Sigma * n) =
      ((1 + Real.sqrt 2) ^ (4 : ℕ)) ^ n * (((149 : ℝ) / 50) ^ (3 : ℕ)) ^ n := by
    unfold beukersZeta3Sigma
    have hδ_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
    rw [add_mul, Real.exp_add]
    have h1 : Real.exp (4 * Real.log (1 + Real.sqrt 2) * n) =
        ((1 + Real.sqrt 2) ^ (4 : ℕ)) ^ n := by
      rw [show 4 * Real.log (1 + Real.sqrt 2) * n =
          (n : ℝ) * ((4 : ℕ) * Real.log (1 + Real.sqrt 2)) by push_cast; ring,
        ← Real.log_pow, Real.exp_nat_mul, Real.exp_log (pow_pos hδ_pos 4)]
    have h2 : Real.exp (3 * Real.log ((149 : ℝ) / 50) * n) =
        (((149 : ℝ) / 50) ^ (3 : ℕ)) ^ n := by
      rw [show 3 * Real.log ((149 : ℝ) / 50) * n =
          (n : ℝ) * ((3 : ℕ) * Real.log ((149 : ℝ) / 50)) by push_cast; ring,
        ← Real.log_pow, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h1, h2]
  rw [hexp]
  unfold beukersZeta3Denom
  push_cast
  have hmul := mul_le_mul hlcm_cube ha (Nat.cast_nonneg _) (by positivity)
  linarith

theorem beukers_zeta3_rem_exp_bound (n : ℕ) :
    |(beukersZeta3Denom n : ℝ) * zetaThree - (beukersZeta3Numer n : ℝ)| ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * zetaThree *
        Real.exp (-beukersZeta3Tau * n) := by
  have hexp : Real.exp (-beukersZeta3Tau * n) =
      (((149 : ℝ) / 50) ^ (3 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n := by
    unfold beukersZeta3Tau
    have hδ_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
    have hinv_eq : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left silverInv_mul_silver
    have hbase : ((149 : ℝ) / 50) ^ (3 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ) =
        Real.exp (-(4 * Real.log (1 + Real.sqrt 2) - 3 * Real.log ((149 : ℝ) / 50))) := by
      rw [neg_sub, Real.exp_sub,
        show 3 * Real.log ((149 : ℝ) / 50) = ((3 : ℕ) : ℝ) * Real.log ((149 : ℝ) / 50) by norm_num,
        show 4 * Real.log (1 + Real.sqrt 2) = ((4 : ℕ) : ℝ) * Real.log (1 + Real.sqrt 2) by norm_num,
        ← Real.log_pow, ← Real.log_pow, Real.exp_log (by norm_num),
        Real.exp_log (pow_pos hδ_pos 4), hinv_eq, inv_pow, div_eq_mul_inv]
      ring
    rw [hbase, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  exact beukers_zeta3_linear_form_le_geom n

/-- **Full Bridge Discharge for `IrrationalityMeasureCertificate` on `ζ(3)`:**
Every hypothesis of `cmf_irrationality_measure_bound` and `cmf_irrationality_measure_le` holds
unconditionally for `θ = zetaThree`, `P = beukersZeta3Matrix`, `σ = beukersZeta3Sigma`,
`τ = beukersZeta3Tau`. -/
theorem beukers_zeta_three_satisfies_measure_bridge :
    0 < beukersZeta3Sigma ∧ 0 < beukersZeta3Tau ∧
    (1 : ℝ) ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 *
      Real.exp beukersZeta3Sigma ∧
    0 < (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * zetaThree ∧
    (∀ n, (beukersZeta3Matrix n).det ≠ 0) ∧
    (∀ n (i : Fin 2), |(beukersZeta3Matrix n i 1 : ℝ)| ≤
      ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 *
        Real.exp beukersZeta3Sigma) * Real.exp (beukersZeta3Sigma * n)) ∧
    (∀ n (i : Fin 2), |(beukersZeta3Matrix n i 1 : ℝ) * zetaThree -
        (beukersZeta3Matrix n i 0 : ℝ)| ≤
      ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * zetaThree) *
        Real.exp (-beukersZeta3Tau * n)) := by
  have hC1 : (1 : ℝ) ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 := by
    have : 1 ≤ PiTower.ChebyshevSubThreeLcm.chebSubThreeConst :=
      PiTower.ChebyshevSubThreeLcm.chebSubThreeConst_pos
    have h1 : (1 : ℝ) ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) := by exact_mod_cast this
    have h2 : (1 : ℝ) ^ 3 ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 :=
      pow_le_pow_left₀ zero_le_one h1 3
    simpa using h2
  have hexp1 : (1 : ℝ) ≤ Real.exp beukersZeta3Sigma := Real.one_le_exp beukersZeta3Sigma_pos.le
  refine ⟨beukersZeta3Sigma_pos, beukersZeta3Tau_pos, by nlinarith,
    mul_pos (by linarith) zetaThree_pos, beukersZeta3Matrix_det_ne_zero, ?_, ?_⟩
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, beukersZeta3Matrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := beukersZeta3Denom_exp_bound n
      have hle : Real.exp (beukersZeta3Sigma * n) ≤
          Real.exp beukersZeta3Sigma * Real.exp (beukersZeta3Sigma * n) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hexp1
      calc |(beukersZeta3Denom n : ℝ)|
          ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 *
              Real.exp (beukersZeta3Sigma * n) := h0
        _ ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 *
              (Real.exp beukersZeta3Sigma * Real.exp (beukersZeta3Sigma * n)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    · simp only [Fin.mk_one, beukersZeta3Matrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := beukersZeta3Denom_exp_bound (n + 1)
      have heq : Real.exp (beukersZeta3Sigma * ((n + 1 : ℕ) : ℝ)) =
          Real.exp beukersZeta3Sigma * Real.exp (beukersZeta3Sigma * n) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [heq] at h1
      linarith
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, beukersZeta3Matrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact beukers_zeta3_rem_exp_bound n
    · simp only [Fin.mk_one, beukersZeta3Matrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := beukers_zeta3_rem_exp_bound (n + 1)
      have hle : Real.exp (-beukersZeta3Tau * ((n + 1 : ℕ) : ℝ)) ≤
          Real.exp (-beukersZeta3Tau * n) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [beukersZeta3Tau_pos]
      exact h1.trans (mul_le_mul_of_nonneg_left hle (mul_nonneg (by positivity) zetaThree_pos.le))

/-- **Unconditional PNT-Free Effective Irrationality Measure for `ζ(3)`:**
`μ(ζ(3)) ≤ 1 + beukersZeta3Sigma / beukersZeta3Tau` (`≈ 28.2351`). -/
theorem beukers_zeta_three_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |zetaThree - (a : ℝ) / (b : ℝ)| <
          (b : ℝ) ^ (-(1 + beukersZeta3Sigma / beukersZeta3Tau + ε)) →
        (b : ℝ) ≤ B := by
  obtain ⟨hσ, hτ, hCq, hCr, hdet, hden, hrem⟩ := beukers_zeta_three_satisfies_measure_bridge
  exact PiTower.IrrationalityMeasureCertificate.cmf_irrationality_measure_le
    zetaThree beukersZeta3Matrix beukersZeta3Sigma beukersZeta3Tau
    ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * Real.exp beukersZeta3Sigma)
    ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) ^ 3 * zetaThree)
    hσ hτ hCq hCr hdet hden hrem ε hε

/-- Explicit numerical upper bound `1 + beukersZeta3Sigma / beukersZeta3Tau < 283 / 10` (`28.3 < 29`). -/
theorem beukers_zeta_three_exponent_lt_283_div_10 :
    1 + beukersZeta3Sigma / beukersZeta3Tau < (283 : ℝ) / 10 := by
  obtain ⟨hl1, hl2⟩ := PiTower.IrrationalityMeasureCertificate.log_one_add_sqrt_two_mem
  have hlog := log_149_div_50_lt
  have hσ_le : beukersZeta3Sigma ≤ 68016 / 10000 := by
    unfold beukersZeta3Sigma
    linarith
  have hτ_ge : 2492 / 10000 ≤ beukersZeta3Tau := by
    unfold beukersZeta3Tau
    linarith
  have hmon := PiTower.IrrationalityMeasureCertificate.exponent_le_of_interval
    beukersZeta3Sigma beukersZeta3Tau (68016 / 10000) (2492 / 10000)
    beukersZeta3Sigma_pos.le hσ_le (by norm_num) hτ_ge
  linarith [show (1 : ℝ) + (68016 / 10000) / (2492 / 10000) < 283 / 10 by norm_num]

/-- **Concrete Unconditional PNT-Free Irrationality Measure Bound `μ(ζ(3)) ≤ 29`:**
Every rational `a / b` (`b > 0`) satisfying `|zetaThree - a / b| < b ^ (-29)` has bounded
denominator `b ≤ B`. -/
theorem beukers_zeta_three_irrationality_measure_lt_29 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |zetaThree - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(29 : ℝ)) → (b : ℝ) ≤ B := by
  set ε : ℝ := 29 - (1 + beukersZeta3Sigma / beukersZeta3Tau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_zeta_three_exponent_lt_283_div_10]
  obtain ⟨B, hB⟩ := beukers_zeta_three_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(1 + beukersZeta3Sigma / beukersZeta3Tau + ε) = -(29 : ℝ) := by
    simp only [ε]; ring
  rwa [heq]

/-! ## Section 7: O3 Concrete Identities, Kernel Sharpness & Necessity Witnesses -/

/-- Exact classical Apéry integer evaluations of `(beukersZeta3Denom n, beukersZeta3Numer n)`
at `n = 0, 1, 2`. -/
theorem beukers_zeta3_small_coeffs :
    beukersZeta3Denom 0 = 1 ∧ beukersZeta3Numer 0 = 0 ∧
    beukersZeta3Denom 1 = 5 ∧ beukersZeta3Numer 1 = 6 ∧
    beukersZeta3Denom 2 = 584 ∧ beukersZeta3Numer 2 = 702 := by
  decide

/-- Exact Beukers triple integral at `n = 1`: `beukersZeta3Integral 1 = 10 * zetaThree - 12`. -/
theorem beukersZeta3Integral_one : beukersZeta3Integral 1 = 10 * zetaThree - 12 := by
  have h := beukers_zeta3_linear_form_eq 1
  obtain ⟨_, _, hd1, hn1, _, _⟩ := beukers_zeta3_small_coeffs
  have hlcm1 : PiTower.ArcsinDenominatorAndS6.lcmUpto 1 = 1 :=
    PiTower.ChebyshevLcmBound.lcmUpto_one
  rw [hd1, hn1, hlcm1] at h
  norm_num at h
  linarith

/-- Exact Beukers triple integral at `n = 2`: `beukersZeta3Integral 2 = 146 * zetaThree - 351 / 2`. -/
theorem beukersZeta3Integral_two : beukersZeta3Integral 2 = 146 * zetaThree - 351 / 2 := by
  have h := beukers_zeta3_linear_form_eq 2
  obtain ⟨_, _, _, _, hd2, hn2⟩ := beukers_zeta3_small_coeffs
  have hlcm2 : PiTower.ArcsinDenominatorAndS6.lcmUpto 2 = 2 :=
    PiTower.ChebyshevLcmBound.lcmUpto_two
  rw [hd2, hn2, hlcm2] at h
  norm_num at h
  linarith

/-- Concrete rational lower enclosure `351 / 292 < zetaThree` (`1.20205479... < ζ(3)`) directly
from positivity of `beukersZeta3Integral 2`, paired with `zetaThree < 5 / 4` from
`beukersZeta3Integral_succ_le 0`. -/
theorem zetaThree_bounds_from_beukers :
    (351 : ℝ) / 292 < zetaThree ∧ zetaThree < 5 / 4 := by
  have h2 := beukersZeta3Integral_pos 2
  rw [beukersZeta3Integral_two] at h2
  have h1_le := beukersZeta3Integral_succ_le 0
  rw [beukersZeta3Integral_one, beukersZeta3Integral_zero, silverInv_pow_four] at h1_le
  have hs2 : (7 : ℝ) / 5 < Real.sqrt 2 := PiTower.ChebyshevSubThreeLcm.seven_div_five_lt_sqrt_two
  constructor
  · linarith
  · nlinarith [zetaThree_pos]

/-- **O3 Kernel Sharpness Witness:**
At the silver-ratio point `(x, y, z) = (√2 - 1, √2 - 1, 1 / √2) ∈ (0, 1)³`, BOTH single-square
remainders vanish simultaneously, so the 3D Beukers kernel inequality attains exact equality and
no constant `c < (√2 - 1)^4` satisfies `x(1-x)y(1-y)z(1-z) ≤ c * (1 - (1 - xy) z)` on `[0, 1]³`. -/
theorem O3_zeta3_kernel_sharp_at_silver :
    let t : ℝ := Real.sqrt 2 - 1
    let z0 : ℝ := (Real.sqrt 2)⁻¹
    0 < t ∧ t < 1 ∧ 0 < z0 ∧ z0 < 1 ∧
      t * (1 - t) * t * (1 - t) * z0 * (1 - z0) =
        (Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 - (1 - t * t) * z0) ∧
      ∀ c : ℝ, c < (Real.sqrt 2 - 1) ^ (4 : ℕ) →
        ¬ (∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
          x * (1 - x) * y * (1 - y) * z * (1 - z) ≤ c * (1 - (1 - x * y) * z)) := by
  intro t z0
  have ht0 : 0 < t := silverInv_pos
  have ht1 : t < 1 := silverInv_lt_one
  have hs2 : (1 : ℝ) < Real.sqrt 2 := one_lt_sqrt_two
  have hz0 : 0 < z0 := inv_pos.mpr (by linarith)
  have hz1 : z0 < 1 := inv_lt_one_of_one_lt₀ hs2
  have heq : t * (1 - t) * t * (1 - t) * z0 * (1 - z0) =
      (Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 - (1 - t * t) * z0) := by
    have hs_eq : t * (1 - t) = (Real.sqrt 2 - 1) ^ 2 * (1 + t) := by
      have hid := beukers_zeta3_s_square_identity t
      simp only [t, sub_self, zero_pow (by norm_num : 2 ≠ 0)] at hid
      linarith
    have hz_eq : (1 + t) ^ 2 * z0 * (1 - z0) = 1 - (1 - t ^ 2) * z0 := by
      have hid := beukers_zeta3_z_square_identity t z0
      have hzero : (1 - z0) - t * z0 = 0 := by
        simp only [t, z0]
        have hs_ne : Real.sqrt 2 ≠ 0 := by linarith
        field_simp [hs_ne]
        ring
      rw [hzero, zero_pow (by norm_num : 2 ≠ 0)] at hid
      linarith
    calc t * (1 - t) * t * (1 - t) * z0 * (1 - z0)
        = (t * (1 - t)) ^ 2 * (z0 * (1 - z0)) := by ring
      _ = ((Real.sqrt 2 - 1) ^ 2 * (1 + t)) ^ 2 * (z0 * (1 - z0)) := by rw [hs_eq]
      _ = (Real.sqrt 2 - 1) ^ (4 : ℕ) * ((1 + t) ^ 2 * z0 * (1 - z0)) := by ring
      _ = (Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 - (1 - t ^ 2) * z0) := by rw [hz_eq]
      _ = (Real.sqrt 2 - 1) ^ (4 : ℕ) * (1 - (1 - t * t) * z0) := by ring
  refine ⟨ht0, ht1, hz0, hz1, heq, fun c hc hall => ?_⟩
  have hle := hall t t z0 ht0.le ht1.le ht0.le ht1.le hz0.le hz1.le
  rw [heq] at hle
  have hden : 0 < 1 - (1 - t * t) * z0 := by nlinarith
  nlinarith

/-- **O3 True-Negative Witness (Finite Partial Sums Are Rational):**
Unlike the infinite sum `zetaThree`, every finite truncation `∑_{m<N} 1 / (m + 1)^3` is rational
(not irrational). -/
theorem O3_partial_sum_zetaThree_not_irrational (N : ℕ) :
    ¬ Irrational (∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 1) ^ 3) := by
  intro hirr
  refine hirr ⟨∑ m ∈ Finset.range N, (1 / ((m : ℚ) + 1) ^ 3), ?_⟩
  push_cast
  rfl

/-- **O3 Sub-`3` LCM Necessity Witness:**
The unrefined Erdős–Chebyshev base `4` fails the Beukers `ζ(3)` convergence condition
(`(1 + √2)^4 < 4^3`), confirming that tightening `lcmUpto n` below `(1 + √2)^(4/3) ≈ 3.2387`
(as done in `ChebyshevSubThreeLcm`) is strictly necessary. -/
theorem O3_zeta3_four_base_fails :
    (1 : ℝ) < (4 : ℝ) ^ (3 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ) := by
  have hfail := PiTower.ChebyshevSubThreeLcm.O3_four_base_fails_pi_zeta2_zeta3.2.2
  have hpos : 0 < (Real.sqrt 2 - 1) ^ (4 : ℕ) := pow_pos silverInv_pos 4
  have hmul := mul_lt_mul_of_pos_right hfail hpos
  have hprod : (1 + Real.sqrt 2) ^ (4 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ) = 1 := by
    rw [← mul_pow, mul_comm, silverInv_mul_silver, one_pow]
  rwa [hprod] at hmul

end PiTower.BeukersZetaThreeIrrationality
