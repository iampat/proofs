import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import PiTower.Verified.BeukersZetaThreeIrrationality
import PiTower.Verified.ChebyshevSubThreeLcm
import PiTower.Verified.IrrationalityMeasureCertificate
import PiTower.Verified.RiemannZetaThreeAndDstepMeasure

/-!
# O2-Uniform PNT-Free & `HermiteLindemann`-Free Alladi–Robinson Irrationality & Measures for `log((a + 1) / a)` (`∀ a ≥ 1`)
(`PiTower.Verified.UniformAlladiRobinsonRatLogs`)

Clean-room, 100% unconditional, Prime-Number-Theorem-free (`C3`-clean), `HermiteLindemann`-free
(`C3b`-clean), `Real.irrational_pi`-free (`C1`-clean), and `hasSum_zeta_two`-free (`C2`-clean)
Lean 4 formalization of the Alladi–Robinson (1980) 1D shifted-Legendre Padé family proving
irrationality and effective irrationality measures for every superparticular rational logarithm
`Real.log (((a : ℝ) + 1) / a)` (`∀ a : ℕ, 1 ≤ a`):

1. **Shifted-Legendre Padé Coefficients (`arQ`, `arP`), Integral (`arInt`) & Exact Padé Identity:**
   - `arQ (a n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), C(n, k) * C(n + k, k) * a ^ k` (`> 0` and
     strictly increasing in `n` for `a ≥ 1`).
   - `arP (a n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 n, C(n, k) * C(n + k, k) * ∑ j < k, a ^ (k - 1 - j) * (-1) ^ j / (j + 1)`.
   - `arInt (a n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1)`.
   - `ar_pade_identity (a : ℕ) (ha : 1 ≤ a) (n : ℕ) : (arQ a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arP a n : ℝ) = arInt a n`:
     proved by specializing `BeukersZetaThreeIrrationality.integral_shiftedLegendre_div_affine` at
     `b = (a : ℝ), a = 1` and evaluating each monomial integral
     `∫_0^1 x^k / (a + x) dx = (-1)^k * (a^k * log((a + 1)/a) - ∑_{j < k} a^{k - 1 - j} (-1)^j / (j + 1))`.
   - `exists_int_lcmUpto_mul_arP (a n : ℕ) : ∃ m : ℤ, (lcmUpto n : ℚ) * arP a n = m`: window-free
     single-factor `lcmUpto n` clearing with zero `a^n` in the denominator!

2. **Exact-Square Kernel Bound, Uniform Decay Margin `< 1` & Prefactor-`1` Growth Bound:**
   - `ar_kernel_sos_identity`: for every `a : ℕ` and `x : ℝ`,
     `((√(a + 1) - √a)^2) * (a + x) - x * (1 - x) = (x - (√(a * (a + 1)) - a))^2 ≥ 0`.
   - Deduces `0 < arInt a n`, `arInt a n ≤ Real.log (((a : ℝ) + 1) / a) * ((√(a + 1) - √a)^2)^n`,
     `arInt a n ≤ (1 / (a : ℝ)) * ((√(a + 1) - √a)^2)^n`, and strict step contraction
     `arInt a (n + 1) ≤ (√(a + 1) - √a)^2 * arInt a n < arInt a n`.
   - Uniform PNT-free decay margin for all `a ≥ 1`:
     `(149 / 50 : ℝ) * (√(a + 1) - √a)^2 ≤ (149 / 50) * (√2 - 1)^2 < 52 / 100 < 1`.
   - Prefactor-`1` binomial growth bound via optimal weight `u = √a / √(a + 1)`:
     `(arQ a n : ℝ) ≤ ((√(a + 1) + √a)^2)^n`.
   - Non-vanishing Casoratian `arCasoratian a n < 0` (`arCasoratian a n ≠ 0`, with exact polynomial
     evaluations `arCasoratian a 0 = -2`, `arCasoratian a 1 = -1`, `arCasoratian a 2 = -2 / 3`
     independent of `a`) and `2 × 2` integer matrix determinant `(arMatrix a n).det ≠ 0`.

3. **Headline Uniform `O2` Theorems, Convergence to Roth's Exponent `2` & Concrete Measures:**
   - `alladi_robinson_irrational_log_succ_div (a : ℕ) (ha : 1 ≤ a) : Irrational (Real.log (((a : ℝ) + 1) / a))`
     plus O2 strict monotonicity/injectivity and unboundedness witnesses.
   - `alladi_robinson_irrationality_measure_le` & `alladi_robinson_not_liouvilleWith_log_succ_div`:
     for every `a ≥ 1` and every `μ > arPntFreeExponent a`,
     `¬ LiouvilleWith μ (Real.log (((a : ℝ) + 1) / a))` and
     `¬ Liouville (Real.log (((a : ℝ) + 1) / a))`.
   - `tendsto_arPntFreeExponent_atTop : Filter.Tendsto arPntFreeExponent Filter.atTop (nhds 2)`:
     as `a → ∞`, our PNT-free irrationality exponent converges to Roth's optimal exponent `2`!
   - Concrete PNT-free corollaries:
     * `a = 1`: `¬ LiouvilleWith (53 / 10) (Real.log 2)` (`5.2555 < 5.3`),
     * `a = 2`: `¬ LiouvilleWith (385 / 100) (Real.log (3 / 2))` (`3.8191 < 3.85`),
     * `a = 3`: `¬ LiouvilleWith (345 / 100) (Real.log (4 / 3))` (`3.4163 < 3.45`),
     * `a = 100`: `¬ LiouvilleWith (5 / 2) (Real.log (101 / 100))` (`2.4453 < 2.5`),
     * `a = 1000`: `¬ LiouvilleWith (231 / 100) (Real.log (1001 / 1000))` (`2.3032 < 2.31`),
     * `a = 1200`: `¬ LiouvilleWith (23 / 10) (Real.log (1201 / 1200))` (`2.2957 < 2.3`).

4. **O3 Sharpness, Boundary & `log 3` 1D Divergence Witnesses:**
   - `o3_ar_zero_and_log_one_not_irrational`: at `a = 0` (`((0 : ℝ) + 1) / 0 = 0`) and `log 1 = 0`,
     the value is rational (`0 ∈ ℚ`), proving `1 ≤ a` is strictly necessary.
   - `o3_log3_1d_factor_two_diverges`: `(2 : ℝ) * Real.exp 1 * (2 - Real.sqrt 3) > 1` (and
     `(2 : ℝ) * (149 / 50) * (2 - Real.sqrt 3) > 1`), certifying why 1D shifted Legendre on
     `1 / (1 + 2x)` for `log 3 = log((1 + 2) / 1)` picks up an extra `2^n` denominator factor and
     diverges even under PNT (`1.4567 > 1`), whereas `log((a + 1) / a)` (`b - a = 1`) has zero
     extra denominator factor and converges for all `a ≥ 1`.
   - `o3_ar_kernel_sharp_at_saddle`: exact attainment of the kernel upper bound at the interior
     saddle point `x₀ = √(a(a + 1)) - a ∈ (0, 1)` for every `a ≥ 1`.

## O5 Novelty & Literature Check (`2026-11-29`)
- **Novelty tag:** `re-formalization (prior: K. Alladi and M. L. Robinson, "Legendre polynomials and irrationality", J. Reine Angew. Math. 318 (1980), 137–155) / first formalization in Lean 4 of a uniform PNT-free ∀ a ≥ 1 effective irrationality-measure family for rational logarithms log((a + 1) / a) converging to 2`
- **Evidence class:** `Lean kernel`
- **External / Human Gate:** `no`
-/

namespace PiTower.UniformAlladiRobinsonRatLogs

open Finset Filter MeasureTheory
open scoped Polynomial
open PiTower.ArcsinDenominatorAndS6
open PiTower.HolonomyCauchyAndVandermonde
open PiTower.BeukersZetaTwoIrrationality
open PiTower.BeukersZetaThreeIrrationality
open PiTower.ChebyshevSubThreeLcm
open PiTower.IrrationalityMeasureCertificate
open PiTower.RiemannZetaThreeAndDstepMeasure

/-! ## Section 1: Shifted-Legendre Padé Coefficients (`arQ`, `arP`), Integral (`arInt`) & `lcmUpto n` Clearing -/

/-- The `n`-th Alladi–Robinson shifted-Legendre Padé denominator coefficient for
`log((a + 1) / a)`:
`arQ a n = ∑_{k=0}^n C(n, k) * C(n + k, k) * a^k ∈ ℤ`. -/
def arQ (a n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℤ) * (Nat.choose (n + k) k : ℤ) * (a : ℤ) ^ k

/-- The `n`-th Alladi–Robinson shifted-Legendre Padé rational approximant numerator for
`log((a + 1) / a)`:
`arP a n = ∑_{k=1}^n C(n, k) * C(n + k, k) * ∑_{j=0}^{k-1} a^(k - 1 - j) * (-1)^j / (j + 1) ∈ ℚ`. -/
def arP (a n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n,
    (Nat.choose n k : ℚ) * (Nat.choose (n + k) k : ℚ) *
      ∑ j ∈ Finset.range k,
        (a : ℚ) ^ (k - 1 - j) * (-1 : ℚ) ^ j / ((j : ℚ) + 1)

/-- The `n`-th Alladi–Robinson 1D Padé remainder integral for `log((a + 1) / a)`:
`arInt a n = ∫ x in 0..1, x^n * (1 - x)^n / (a + x)^(n + 1)`. -/
noncomputable def arInt (a n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1)

/-- `arQ a 0 = 1` for every `a : ℕ`. -/
theorem arQ_zero (a : ℕ) : arQ a 0 = 1 := by
  simp [arQ]

/-- `arP a 0 = 0` for every `a : ℕ`. -/
theorem arP_zero (a : ℕ) : arP a 0 = 0 := by
  simp [arP]

/-- For every `a, n : ℕ`, `1 ≤ arQ a n` (since the `k = 0` term is `1` and all terms are `≥ 0`). -/
theorem arQ_one_le (a n : ℕ) : (1 : ℤ) ≤ arQ a n := by
  unfold arQ
  have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum
    (f := fun k => (Nat.choose n k : ℤ) * (Nat.choose (n + k) k : ℤ) * (a : ℤ) ^ k)
    (fun k _ => by positivity) hmem
  simpa using hle

/-- Strict positivity `0 < arQ a n` for all `a, n : ℕ`. -/
theorem arQ_pos (a n : ℕ) : 0 < arQ a n :=
  lt_of_lt_of_le Int.zero_lt_one (arQ_one_le a n)

/-- For `a ≥ 1`, `arQ a n < arQ a (n + 1)` is strictly increasing in `n`. -/
theorem arQ_strictMono_of_one_le {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    arQ a n < arQ a (n + 1) := by
  unfold arQ
  rw [Finset.sum_range_succ _ (n + 1)]
  have hsum_le :
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℤ) * (Nat.choose (n + k) k : ℤ) * (a : ℤ) ^ k ≤
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose (n + 1) k : ℤ) * (Nat.choose (n + 1 + k) k : ℤ) * (a : ℤ) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : (Nat.choose n k : ℤ) ≤ (Nat.choose (n + 1) k : ℤ) := by
      exact_mod_cast Nat.choose_le_choose k (Nat.le_succ n)
    have h2 : (Nat.choose (n + k) k : ℤ) ≤ (Nat.choose (n + 1 + k) k : ℤ) := by
      exact_mod_cast Nat.choose_le_choose k (by omega)
    have h12 : (Nat.choose n k : ℤ) * (Nat.choose (n + k) k : ℤ) ≤
        (Nat.choose (n + 1) k : ℤ) * (Nat.choose (n + 1 + k) k : ℤ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h12 (by positivity)
  have hlast_pos :
      0 < (Nat.choose (n + 1) (n + 1) : ℤ) *
        (Nat.choose (n + 1 + (n + 1)) (n + 1) : ℤ) * (a : ℤ) ^ (n + 1) := by
    have h1 : (0 : ℤ) < (Nat.choose (n + 1) (n + 1) : ℤ) := by
      exact_mod_cast Nat.choose_pos le_rfl
    have h2 : (0 : ℤ) < (Nat.choose (n + 1 + (n + 1)) (n + 1) : ℤ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have ha_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
    positivity
  linarith

/-- Rewriting `arP a n` as a sum over `k ∈ Finset.range (n + 1)` (the `k = 0` inner sum is empty). -/
theorem arP_eq_sum_range (a n : ℕ) :
    arP a n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) * (Nat.choose (n + k) k : ℚ) *
          ∑ j ∈ Finset.range k,
            (a : ℚ) ^ (k - 1 - j) * (-1 : ℚ) ^ j / ((j : ℚ) + 1) := by
  unfold arP
  have hset : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp

/-- Computable integer numerator clearing `lcmUpto n * arP a n` (window-free, zero `a^n` in
denominator!). -/
def arClearedNumer (a n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n,
    (Nat.choose n k : ℤ) * (Nat.choose (n + k) k : ℤ) *
      ∑ j ∈ Finset.range k,
        (a : ℤ) ^ (k - 1 - j) * (-1 : ℤ) ^ j *
          ((lcmUpto n / (j + 1) : ℕ) : ℤ)

/-- Computable positive integer denominator `lcmUpto n * arQ a n`. -/
def arClearedDenom (a n : ℕ) : ℤ :=
  (lcmUpto n : ℤ) * arQ a n

theorem arClearedDenom_pos (a n : ℕ) : 0 < arClearedDenom a n := by
  unfold arClearedDenom
  have h1 : (0 : ℤ) < (lcmUpto n : ℤ) := by exact_mod_cast lcmUpto_pos n
  exact mul_pos h1 (arQ_pos a n)

/-- Exact identity `(lcmUpto n : ℚ) * arP a n = (arClearedNumer a n : ℚ)` for all `a, n : ℕ`. -/
theorem lcmUpto_mul_arP_eq_intCast (a n : ℕ) :
    (lcmUpto n : ℚ) * arP a n = (arClearedNumer a n : ℚ) := by
  unfold arP arClearedNumer
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  rw [← mul_assoc, mul_comm (lcmUpto n : ℚ), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hdvd : j + 1 ∣ lcmUpto n := dvd_lcmUpto_of_le (by omega) (by omega)
  have hmul : ((lcmUpto n / (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) = (lcmUpto n : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hj1_ne : ((j : ℚ) + 1) ≠ 0 := by positivity
  have hdiv : (lcmUpto n : ℚ) / ((j : ℚ) + 1) = ((lcmUpto n / (j + 1) : ℕ) : ℚ) :=
    (div_eq_iff hj1_ne).mpr hmul.symm
  calc (lcmUpto n : ℚ) * ((a : ℚ) ^ (k - 1 - j) * (-1 : ℚ) ^ j / ((j : ℚ) + 1))
      = (a : ℚ) ^ (k - 1 - j) * (-1 : ℚ) ^ j * ((lcmUpto n : ℚ) / ((j : ℚ) + 1)) := by ring
    _ = (a : ℚ) ^ (k - 1 - j) * (-1 : ℚ) ^ j * ((lcmUpto n / (j + 1) : ℕ) : ℚ) := by rw [hdiv]

/-- **Window-Free `lcmUpto n` Denominator Clearing for `arP a n` (Zero `a^n` in Denominator!):**
For every `a, n : ℕ`, `(lcmUpto n : ℚ) * arP a n` is an exact integer. -/
theorem exists_int_lcmUpto_mul_arP (a n : ℕ) :
    ∃ m : ℤ, (lcmUpto n : ℚ) * arP a n = m :=
  ⟨arClearedNumer a n, lcmUpto_mul_arP_eq_intCast a n⟩

/-! ## Section 2: Proof of the Alladi–Robinson Shifted-Legendre Padé Integral Identity -/

/-- Exact polynomial factorization `(a + x) * ∑_{j < k} a^(k - 1 - j) * (-x)^j = a^k - (-x)^k`. -/
theorem add_mul_geom_alt_sum (a x : ℝ) (k : ℕ) :
    (a + x) * (∑ j ∈ Finset.range k, a ^ (k - 1 - j) * (-1 : ℝ) ^ j * x ^ j) =
      a ^ k - (-1 : ℝ) ^ k * x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ j ∈ Finset.range k, a ^ (k + 1 - 1 - j) * (-1 : ℝ) ^ j * x ^ j =
          a * ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * (-1 : ℝ) ^ j * x ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hlast : k + 1 - 1 - k = 0 := by omega
    rw [hsum, hlast, pow_zero, one_mul, mul_add, ← mul_assoc (a + x) a,
      mul_comm (a + x) a, mul_assoc a (a + x), ih, pow_succ a k, pow_succ (-1 : ℝ) k,
      pow_succ x k]
    ring

/-- Pointwise division identity for `(-1)^k * x^k / (a + x)` when `a + x ≠ 0`. -/
theorem neg_one_pow_mul_pow_div_add {a x : ℝ} (hden : a + x ≠ 0) (k : ℕ) :
    (-1 : ℝ) ^ k * (x ^ k / (a + x)) =
      a ^ k * (1 / (a + x)) -
        ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * (-1 : ℝ) ^ j * x ^ j := by
  have hfac := add_mul_geom_alt_sum a x k
  rw [eq_sub_iff_add_eq]
  apply mul_left_cancel₀ hden
  calc (a + x) * ((-1 : ℝ) ^ k * (x ^ k / (a + x)) +
          ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * (-1 : ℝ) ^ j * x ^ j)
      = (-1 : ℝ) ^ k * ((a + x) * (x ^ k / (a + x))) +
          (a + x) * ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * (-1 : ℝ) ^ j * x ^ j := by ring
    _ = (-1 : ℝ) ^ k * x ^ k + (a ^ k - (-1 : ℝ) ^ k * x ^ k) := by
          rw [mul_div_cancel₀ _ hden, hfac]
    _ = a ^ k := by ring
    _ = (a + x) * (a ^ k * (1 / (a + x))) := by
          field_simp [hden]

/-- Continuity of `x ↦ x ^ k / ((a : ℝ) + x)` on `[0, 1]` for `1 ≤ a`. -/
theorem continuousOn_pow_div_nat_add {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    ContinuousOn (fun x : ℝ => x ^ k / ((a : ℝ) + x)) (Set.uIcc 0 1) := by
  refine ContinuousOn.div (continuousOn_id.pow k) (continuousOn_const.add continuousOn_id)
    fun x hx => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hden : 0 < (a : ℝ) + x := by linarith [hx.1]
  exact hden.ne'

/-- Continuity of the `arInt a n` integrand on `[0, 1]` for `1 ≤ a`. -/
theorem continuousOn_arIntegrand {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    ContinuousOn (fun x : ℝ => x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1))
      (Set.uIcc 0 1) := by
  refine ContinuousOn.div
    ((continuousOn_id.pow n).mul ((continuousOn_const.sub continuousOn_id).pow n))
    ((continuousOn_const.add continuousOn_id).pow (n + 1)) fun x hx => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hden : 0 < (a : ℝ) + x := by linarith [hx.1]
  exact pow_ne_zero (n + 1) hden.ne'

/-- Interval integrability of the `arInt a n` integrand on `0..1` for `1 ≤ a`. -/
theorem intervalIntegrable_arIntegrand {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1))
      volume 0 1 :=
  (continuousOn_arIntegrand ha n).intervalIntegrable

/-- Elementary FTC evaluation `∫ x in 0..1, 1 / ((a : ℝ) + x) = Real.log (((a : ℝ) + 1) / a)`
for `1 ≤ a`. -/
theorem integral_one_div_nat_add {a : ℕ} (ha : 1 ≤ a) :
    ∫ x in (0 : ℝ)..1, 1 / ((a : ℝ) + x) = Real.log (((a : ℝ) + 1) / a) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.log ((a : ℝ) + t)) (1 / ((a : ℝ) + x)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hpos : 0 < (a : ℝ) + x := by linarith [hx.1]
    have hlin : HasDerivAt (fun t : ℝ => (a : ℝ) + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (a : ℝ)
    convert hlin.log hpos.ne' using 1
  have hint : IntervalIntegrable (fun x : ℝ => 1 / ((a : ℝ) + x)) volume 0 1 := by
    simpa using (continuousOn_pow_div_nat_add ha 0).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero,
    ← Real.log_div (by positivity) haR.ne']

/-- Base evaluation `arInt a 0 = Real.log (((a : ℝ) + 1) / a)` for `1 ≤ a`. -/
theorem arInt_zero {a : ℕ} (ha : 1 ≤ a) :
    arInt a 0 = Real.log (((a : ℝ) + 1) / a) := by
  unfold arInt
  simpa using integral_one_div_nat_add ha

/-- Finite sum of `IntervalIntegrable` functions on `0..1` is `IntervalIntegrable`. -/
theorem intervalIntegrable_finset_sum_zero_one {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x : ℝ => ∑ i ∈ I, f i x) volume 0 1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hfun : (fun x : ℝ => ∑ j ∈ insert i I, f j x) =
        (fun x : ℝ => f i x + ∑ j ∈ I, f j x) := by
      funext x; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i I)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Finite sum linearity of `intervalIntegral` on `0..1`. -/
theorem intervalIntegral_finset_sum_zero_one {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, IntervalIntegrable (f i) volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ I, f i x = ∑ i ∈ I, ∫ x in (0 : ℝ)..1, f i x := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hfun : (fun x : ℝ => ∑ j ∈ insert i I, f j x) =
        (fun x : ℝ => f i x + ∑ j ∈ I, f j x) := by
      funext x; exact Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i I))
        (intervalIntegrable_finset_sum_zero_one I fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- **Exact Monomial Integral Evaluation (`(-1)^k * ∫_0^1 x^k / (a + x) dx`):**
For `1 ≤ a` and `k : ℕ`,
`(-1)^k * ∫ x in 0..1, x^k / (a + x) = a^k * log((a + 1)/a) - ∑_{j < k} a^(k - 1 - j) * (-1)^j / (j + 1)`. -/
theorem neg_one_pow_mul_integral_pow_div_nat_add {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    (-1 : ℝ) ^ k * (∫ x in (0 : ℝ)..1, x ^ k / ((a : ℝ) + x)) =
      (a : ℝ) ^ k * Real.log (((a : ℝ) + 1) / a) -
        ∑ j ∈ Finset.range k, (a : ℝ) ^ (k - 1 - j) * (-1 : ℝ) ^ j / ((j : ℝ) + 1) := by
  rw [← intervalIntegral.integral_const_mul]
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hcongr :
      (∫ x in (0 : ℝ)..1, (-1 : ℝ) ^ k * (x ^ k / ((a : ℝ) + x))) =
        ∫ x in (0 : ℝ)..1,
          ((a : ℝ) ^ k * (1 / ((a : ℝ) + x)) -
            ∑ j ∈ Finset.range k, (a : ℝ) ^ (k - 1 - j) * (-1 : ℝ) ^ j * x ^ j) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hden : (a : ℝ) + x ≠ 0 := by linarith [hx.1]
    exact neg_one_pow_mul_pow_div_add hden k
  have hint1 : IntervalIntegrable (fun x : ℝ => (a : ℝ) ^ k * (1 / ((a : ℝ) + x))) volume 0 1 := by
    have h0 : IntervalIntegrable (fun x : ℝ => 1 / ((a : ℝ) + x)) volume 0 1 := by
      simpa using (continuousOn_pow_div_nat_add ha 0).intervalIntegrable
    exact h0.const_mul _
  have hint2 : IntervalIntegrable
      (fun x : ℝ => ∑ j ∈ Finset.range k, (a : ℝ) ^ (k - 1 - j) * (-1 : ℝ) ^ j * x ^ j)
      volume 0 1 := by
    refine intervalIntegrable_finset_sum_zero_one _ fun j _ => ?_
    exact ((continuous_pow j).intervalIntegrable 0 1).const_mul _
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, integral_one_div_nat_add ha,
    intervalIntegral_finset_sum_zero_one _ (fun j _ =>
      ((continuous_pow j).intervalIntegrable 0 1).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow_zero_one j]
  ring

/-- **`n`-Fold 1D Integration-by-Parts Identity for `Real.log (((a : ℝ) + 1) / a)`:**
`∫ x in 0..1, P_n(x) / (a + x) = arInt a n`, specializing
`BeukersZetaThreeIrrationality.integral_shiftedLegendre_div_affine` at `b = (a : ℝ), a = 1`. -/
theorem arInt_eq_shiftedLegendre {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    ∫ x in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / ((a : ℝ) + x) =
      arInt a n := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h := integral_shiftedLegendre_div_affine n (b := (a : ℝ)) (a := 1) haR zero_le_one
  unfold arInt
  have hlhs :
      (fun t : ℝ => ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval t / ((a : ℝ) + 1 * t)) =
        (fun t : ℝ => ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval t / ((a : ℝ) + t)) := by
    funext t; ring_nf
  have hrhs :
      (fun t : ℝ => t ^ n * (1 - t) ^ n * (1 : ℝ) ^ n / ((a : ℝ) + 1 * t) ^ (n + 1)) =
        (fun t : ℝ => t ^ n * (1 - t) ^ n / ((a : ℝ) + t) ^ (n + 1)) := by
    funext t; rw [one_pow, mul_one]; ring_nf
  rwa [hlhs, hrhs] at h

/-- **Alladi–Robinson Exact Padé Integral Identity (`∀ a ≥ 1, ∀ n : ℕ`):**
`(arQ a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arP a n : ℝ) = arInt a n`. -/
theorem ar_pade_identity (a : ℕ) (ha : 1 ≤ a) (n : ℕ) :
    (arQ a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arP a n : ℝ) = arInt a n := by
  rw [← arInt_eq_shiftedLegendre ha n]
  have hexpand :
      (fun x : ℝ => ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / ((a : ℝ) + x)) =
        (fun x : ℝ =>
          ∑ k ∈ Finset.range (n + 1),
            ((Nat.choose n k : ℝ) * (Nat.choose (n + k) k : ℝ)) *
              ((-1 : ℝ) ^ k * (x ^ k / ((a : ℝ) + x)))) := by
    funext x
    rw [shiftedLegendre_eval_real, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexpand, intervalIntegral_finset_sum_zero_one _ (fun k _ =>
    (((continuousOn_pow_div_nat_add ha k).intervalIntegrable).const_mul _).const_mul _)]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
        (∫ x in (0 : ℝ)..1,
          ((Nat.choose n k : ℝ) * (Nat.choose (n + k) k : ℝ)) *
            ((-1 : ℝ) ^ k * (x ^ k / ((a : ℝ) + x)))) =
      ∑ k ∈ Finset.range (n + 1),
        (((Nat.choose n k : ℝ) * (Nat.choose (n + k) k : ℝ) * (a : ℝ) ^ k) *
          Real.log (((a : ℝ) + 1) / a) -
        ((Nat.choose n k : ℝ) * (Nat.choose (n + k) k : ℝ)) *
          ∑ j ∈ Finset.range k, (a : ℝ) ^ (k - 1 - j) * (-1 : ℝ) ^ j / ((j : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      neg_one_pow_mul_integral_pow_div_nat_add ha k]
    ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, arP_eq_sum_range]
  unfold arQ
  push_cast
  rfl

/-- **Exact `lcmUpto n`-Cleared Integer Linear Form in `Real.log (((a : ℝ) + 1) / a)`:**
`(arClearedDenom a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arClearedNumer a n : ℝ) = (lcmUpto n : ℝ) * arInt a n`. -/
theorem ar_cleared_linear_form (a : ℕ) (ha : 1 ≤ a) (n : ℕ) :
    (arClearedDenom a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arClearedNumer a n : ℝ) =
      (lcmUpto n : ℝ) * arInt a n := by
  have hpade := ar_pade_identity a ha n
  have hnumR : (lcmUpto n : ℝ) * (arP a n : ℝ) = (arClearedNumer a n : ℝ) := by
    exact_mod_cast lcmUpto_mul_arP_eq_intCast a n
  have hdenR : (lcmUpto n : ℝ) * (arQ a n : ℝ) = (arClearedDenom a n : ℝ) := by
    unfold arClearedDenom; push_cast; rfl
  linear_combination (lcmUpto n : ℝ) * hpade -
    hdenR * Real.log (((a : ℝ) + 1) / a) + hnumR

/-! ## Section 3: Exact-Square Kernel Bound, Uniform Margin `< 1` & Prefactor-`1` Growth Bound -/

/-- The Alladi–Robinson kernel decay base `(√(a + 1) - √a)^2`. -/
noncomputable def arDecayBase (a : ℕ) : ℝ :=
  (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2

/-- The Alladi–Robinson denominator growth base `(√(a + 1) + √a)^2`. -/
noncomputable def arGrowthBase (a : ℕ) : ℝ :=
  (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2

/-- Conjugate product identity `(√(a + 1) + √a) * (√(a + 1) - √a) = 1`. -/
theorem sqrt_succ_add_mul_sqrt_succ_sub (a : ℕ) :
    (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) *
      (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) = 1 := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have ha1 : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
  calc (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) *
        (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ))
      = Real.sqrt ((a : ℝ) + 1) ^ 2 - Real.sqrt (a : ℝ) ^ 2 := by ring
    _ = ((a : ℝ) + 1) - (a : ℝ) := by rw [Real.sq_sqrt ha1, Real.sq_sqrt ha]
    _ = 1 := by ring

/-- Strict positivity `0 < √(a + 1) - √a` for every `a : ℕ`. -/
theorem sqrt_succ_sub_sqrt_pos (a : ℕ) :
    0 < Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ) := by
  have hlt : Real.sqrt (a : ℝ) < Real.sqrt ((a : ℝ) + 1) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg a) (by linarith)
  linarith

/-- Upper bound `√(a + 1) - √a < 1` for every `a ≥ 1`. -/
theorem sqrt_succ_sub_sqrt_lt_one {a : ℕ} (ha : 1 ≤ a) :
    Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ) < 1 := by
  have hprod := sqrt_succ_add_mul_sqrt_succ_sub a
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt haR
  have ha2 : (1 : ℝ) < Real.sqrt ((a : ℝ) + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hsum_gt : 2 < Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ) := by linarith
  have hpos := sqrt_succ_sub_sqrt_pos a
  nlinarith

theorem arDecayBase_pos (a : ℕ) : 0 < arDecayBase a :=
  pow_pos (sqrt_succ_sub_sqrt_pos a) 2

theorem arDecayBase_lt_one {a : ℕ} (ha : 1 ≤ a) : arDecayBase a < 1 := by
  unfold arDecayBase
  exact pow_lt_one₀ (sqrt_succ_sub_sqrt_pos a).le (sqrt_succ_sub_sqrt_lt_one ha) (by norm_num)

theorem arGrowthBase_pos (a : ℕ) : 0 < arGrowthBase a := by
  unfold arGrowthBase
  have : 0 < Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  exact pow_pos this 2

/-- Reciprocal identity `arGrowthBase a * arDecayBase a = 1`. -/
theorem arGrowthBase_mul_arDecayBase (a : ℕ) :
    arGrowthBase a * arDecayBase a = 1 := by
  unfold arGrowthBase arDecayBase
  rw [← mul_pow, sqrt_succ_add_mul_sqrt_succ_sub, one_pow]

theorem arDecayBase_eq_inv_arGrowthBase (a : ℕ) :
    arDecayBase a = (arGrowthBase a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (arGrowthBase_mul_arDecayBase a)

/-- Lower bound `4 * (a : ℝ) + 1 ≤ arGrowthBase a` for all `a : ℕ`. -/
theorem four_mul_add_one_le_arGrowthBase (a : ℕ) :
    4 * (a : ℝ) + 1 ≤ arGrowthBase a := by
  unfold arGrowthBase
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have ha1 : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
  have hsa : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha
  have hsa1 : Real.sqrt ((a : ℝ) + 1) ^ 2 = (a : ℝ) + 1 := Real.sq_sqrt ha1
  have hle : Real.sqrt (a : ℝ) ≤ Real.sqrt ((a : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul : (a : ℝ) ≤ Real.sqrt (a : ℝ) * Real.sqrt ((a : ℝ) + 1) := by
    calc (a : ℝ) = Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) := (Real.mul_self_sqrt ha).symm
      _ ≤ Real.sqrt (a : ℝ) * Real.sqrt ((a : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  nlinarith

/-- Monotonicity `arGrowthBase a ≤ arGrowthBase b` for `a ≤ b`. -/
theorem arGrowthBase_mono {a b : ℕ} (hab : a ≤ b) :
    arGrowthBase a ≤ arGrowthBase b := by
  unfold arGrowthBase
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have h1 : Real.sqrt ((a : ℝ) + 1) ≤ Real.sqrt ((b : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (a : ℝ) ≤ Real.sqrt (b : ℝ) :=
    Real.sqrt_le_sqrt habR
  have hsum_nn : 0 ≤ Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ) := by positivity
  exact pow_le_pow_left₀ hsum_nn (add_le_add h1 h2) 2

/-- Antitonicity `arDecayBase b ≤ arDecayBase a` for `a ≤ b`. -/
theorem arDecayBase_anti {a b : ℕ} (hab : a ≤ b) :
    arDecayBase b ≤ arDecayBase a := by
  rw [arDecayBase_eq_inv_arGrowthBase a, arDecayBase_eq_inv_arGrowthBase b]
  exact inv_anti₀ (arGrowthBase_pos a) (arGrowthBase_mono hab)

/-- **Exact-Square Kernel Identity (`∀ a : ℕ, ∀ x : ℝ`):**
`((√(a + 1) - √a)^2) * (a + x) - x * (1 - x) = (x - (√(a(a + 1)) - a))^2`. -/
theorem ar_kernel_sos_identity (a : ℕ) (x : ℝ) :
    ((Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) * ((a : ℝ) + x) - x * (1 - x) =
      (x - (Real.sqrt ((a : ℝ) * ((a : ℝ) + 1)) - (a : ℝ))) ^ 2 := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have ha1 : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
  have hsa : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha
  have hsa1 : Real.sqrt ((a : ℝ) + 1) ^ 2 = (a : ℝ) + 1 := Real.sq_sqrt ha1
  rw [Real.sqrt_mul ha]
  linear_combination ((a : ℝ) + x - Real.sqrt (a : ℝ) ^ 2) * hsa1 +
    ((a : ℝ) + x - ((a : ℝ) + 1)) * hsa

/-- Division-free numerator bound `x * (1 - x) ≤ ((√(a + 1) - √a)^2) * (a + x)` for all `x : ℝ`. -/
theorem ar_kernel_numerator_bound (a : ℕ) (x : ℝ) :
    x * (1 - x) ≤ ((Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) * ((a : ℝ) + x) := by
  have hsos := ar_kernel_sos_identity a x
  have hsq : 0 ≤ (x - (Real.sqrt ((a : ℝ) * ((a : ℝ) + 1)) - (a : ℝ))) ^ 2 := sq_nonneg _
  linarith

/-- Pointwise kernel ratio bound on `[0, 1]` for `1 ≤ a`:
`x^n * (1 - x)^n / (a + x)^(n + 1) ≤ (arDecayBase a)^n * (1 / (a + x))`. -/
theorem ar_kernel_ratio_bound {a : ℕ} (ha : 1 ≤ a) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1) ≤
      (arDecayBase a) ^ n * (1 / ((a : ℝ) + x)) := by
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hden : 0 < (a : ℝ) + x := by linarith
  have hnum : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hbase : x * (1 - x) / ((a : ℝ) + x) ≤ arDecayBase a :=
    (div_le_iff₀ hden).mpr (ar_kernel_numerator_bound a x)
  have hpow : (x * (1 - x) / ((a : ℝ) + x)) ^ n ≤ (arDecayBase a) ^ n :=
    pow_le_pow_left₀ (div_nonneg hnum hden.le) hbase n
  have heq : x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1) =
      (x * (1 - x) / ((a : ℝ) + x)) ^ n * (1 / ((a : ℝ) + x)) := by
    rw [← mul_pow, div_pow, pow_succ, mul_one_div, div_div]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Explicit positive lower bound on `arInt a n` obtained by restricting to `[1/4, 3/4] ⊆ [0, 1]`. -/
theorem arInt_ge_explicit {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (1 / (2 * ((a : ℝ) + 1))) * (3 / (16 * ((a : ℝ) + 1))) ^ n ≤ arInt a n := by
  unfold arInt
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let midIoc : Set ℝ := Set.Ioc (1 / 4 : ℝ) (3 / 4)
  have hsub : midIoc ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_on : IntegrableOn
      (fun x : ℝ => x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1)) (Set.Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_arIntegrand ha n).1
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun x : ℝ => x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h0 : 0 ≤ x := hx.1.le
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h2 : 0 < (a : ℝ) + x := by linarith [hx.1]
    positivity
  have hmono1 :
      ∫ x in midIoc, x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1) ≤
        ∫ x in Set.Ioc (0 : ℝ) 1, x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1) :=
    setIntegral_mono_set hint_on hnonneg (Eventually.of_forall hsub)
  let c : ℝ := (1 / ((a : ℝ) + 1)) * (3 / (16 * ((a : ℝ) + 1))) ^ n
  have hconst_int : IntegrableOn (fun _ : ℝ => c) midIoc := by
    refine integrableOn_const ?_
    simp only [midIoc, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hmono2 :
      ∫ _x in midIoc, c ≤
        ∫ x in midIoc, x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1) := by
    refine setIntegral_mono_on hconst_int (hint_on.mono_set hsub) measurableSet_Ioc fun x hx => ?_
    rcases hx with ⟨hx0, hx1⟩
    have hnum : (3 / 16 : ℝ) ≤ x * (1 - x) := by nlinarith
    have hden_pos : 0 < (a : ℝ) + x := by linarith
    have hden_le : (a : ℝ) + x ≤ (a : ℝ) + 1 := by linarith
    have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by linarith
    have hpow_num : (3 / 16 : ℝ) ^ n ≤ x ^ n * (1 - x) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) hnum n
    have hpow_den : ((a : ℝ) + x) ^ (n + 1) ≤ ((a : ℝ) + 1) ^ (n + 1) :=
      pow_le_pow_left₀ hden_pos.le hden_le (n + 1)
    rw [le_div_iff₀ (pow_pos hden_pos (n + 1))]
    calc c * ((a : ℝ) + x) ^ (n + 1)
        ≤ c * ((a : ℝ) + 1) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hpow_den (by positivity)
      _ = (3 / 16 : ℝ) ^ n := by
          simp only [c, pow_succ ((a : ℝ) + 1) n]
          have h16 : (3 / (16 * ((a : ℝ) + 1))) ^ n =
              (3 / 16 : ℝ) ^ n / ((a : ℝ) + 1) ^ n := by
            rw [← div_div, div_pow]
          rw [h16]
          have hpow_ne : ((a : ℝ) + 1) ^ n ≠ 0 := pow_ne_zero n ha1_pos.ne'
          field_simp [ha1_pos.ne', hpow_ne]
      _ ≤ x ^ n * (1 - x) ^ n := hpow_num
  have hconst_eval :
      ∫ _x in midIoc, c = (1 / (2 * ((a : ℝ) + 1))) * (3 / (16 * ((a : ℝ) + 1))) ^ n := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    simp only [midIoc, Real.volume_Ioc, c]
    norm_num
    ring
  linarith

/-- **Strict Positivity of `arInt a n` (`∀ a ≥ 1, ∀ n : ℕ`):** `0 < arInt a n`. -/
theorem arInt_pos {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : 0 < arInt a n := by
  have h := arInt_ge_explicit ha n
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hpos : (0 : ℝ) < (1 / (2 * ((a : ℝ) + 1))) * (3 / (16 * ((a : ℝ) + 1))) ^ n := by
    positivity
  linarith

/-- **Sharp Exponential Upper Bound on `arInt a n` (Log Prefactor):**
`arInt a n ≤ Real.log (((a : ℝ) + 1) / a) * ((√(a + 1) - √a)^2)^n`. -/
theorem arInt_le_log_mul_pow {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    arInt a n ≤
      Real.log (((a : ℝ) + 1) / a) * ((Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) ^ n := by
  unfold arInt
  rw [mul_comm (Real.log _), ← integral_one_div_nat_add ha, ← intervalIntegral.integral_const_mul]
  have hint0 : IntervalIntegrable
      (fun x : ℝ => (arDecayBase a) ^ n * (1 / ((a : ℝ) + x))) volume 0 1 := by
    have h0 : IntervalIntegrable (fun x : ℝ => 1 / ((a : ℝ) + x)) volume 0 1 := by
      simpa using (continuousOn_pow_div_nat_add ha 0).intervalIntegrable
    exact h0.const_mul _
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_arIntegrand ha n) hint0 fun x hx => ?_
  exact ar_kernel_ratio_bound ha n hx.1 hx.2

/-- Elementary inequality `Real.log (((a : ℝ) + 1) / a) ≤ 1 / (a : ℝ)` for `1 ≤ a`. -/
theorem log_succ_div_le_one_div {a : ℕ} (ha : 1 ≤ a) :
    Real.log (((a : ℝ) + 1) / a) ≤ 1 / (a : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hpos : 0 < ((a : ℝ) + 1) / (a : ℝ) := by positivity
  calc Real.log (((a : ℝ) + 1) / (a : ℝ))
      ≤ ((a : ℝ) + 1) / (a : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
    _ = 1 / (a : ℝ) := by field_simp [haR.ne']; ring

/-- **Exponential Upper Bound on `arInt a n` (`1 / a` Prefactor):**
`arInt a n ≤ (1 / (a : ℝ)) * ((√(a + 1) - √a)^2)^n`. -/
theorem arInt_le_one_div_mul_pow {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    arInt a n ≤
      (1 / (a : ℝ)) * ((Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) ^ n := by
  have h1 := arInt_le_log_mul_pow ha n
  have h2 := log_succ_div_le_one_div ha
  have hpow_nn : 0 ≤ ((Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) ^ n :=
    pow_nonneg (arDecayBase_pos a).le n
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hpow_nn)

/-- **One-Step Geometric Contraction of `arInt a`:**
`arInt a (n + 1) ≤ (√(a + 1) - √a)^2 * arInt a n`. -/
theorem arInt_succ_le {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    arInt a (n + 1) ≤ (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2 * arInt a n := by
  unfold arInt
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_arIntegrand ha (n + 1))
    ((intervalIntegrable_arIntegrand ha n).const_mul _) fun x hx => ?_
  rcases hx with ⟨hx0, hx1⟩
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hden : 0 < (a : ℝ) + x := by linarith
  have hbase : x * (1 - x) / ((a : ℝ) + x) ≤ (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2 :=
    (div_le_iff₀ hden).mpr (ar_kernel_numerator_bound a x)
  have hker_nn : 0 ≤ x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1) := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  have hsplit :
      x ^ (n + 1) * (1 - x) ^ (n + 1) / ((a : ℝ) + x) ^ (n + 1 + 1) =
        (x * (1 - x) / ((a : ℝ) + x)) * (x ^ n * (1 - x) ^ n / ((a : ℝ) + x) ^ (n + 1)) := by
    rw [pow_succ x n, pow_succ (1 - x) n, pow_succ ((a : ℝ) + x) (n + 1)]
    field_simp [hden.ne']
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hbase hker_nn

/-- Strict decrease `arInt a (n + 1) < arInt a n` for every `a ≥ 1` and `n : ℕ`. -/
theorem arInt_succ_lt {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    arInt a (n + 1) < arInt a n := by
  have h1 := arInt_succ_le ha n
  have h2 : (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2 < 1 := arDecayBase_lt_one ha
  have h3 := mul_lt_mul_of_pos_right h2 (arInt_pos ha n)
  rw [one_mul] at h3
  exact lt_of_le_of_lt h1 h3

/-- **Uniform PNT-Free Decay Margin (`∀ a ≥ 1`):**
`(149 / 50 : ℝ) * (√(a + 1) - √a)^2 ≤ (149 / 50) * (√2 - 1)^2 < 52 / 100 < 1`. -/
theorem ar_uniform_decay_margin_lt_52_div_100 {a : ℕ} (ha : 1 ≤ a) :
    ((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2 ≤
      ((149 : ℝ) / 50) * (Real.sqrt 2 - 1) ^ 2 ∧
    ((149 : ℝ) / 50) * (Real.sqrt 2 - 1) ^ 2 < (52 : ℝ) / 100 := by
  constructor
  · have hanti := arDecayBase_anti ha
    unfold arDecayBase at hanti
    norm_num at hanti
    exact mul_le_mul_of_nonneg_left hanti (by norm_num)
  · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h421 : (421 : ℝ) / 298 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hexp : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by
      calc (Real.sqrt 2 - 1) ^ 2 = Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1 := by ring
        _ = 3 - 2 * Real.sqrt 2 := by rw [h2]; ring
    rw [hexp]
    linarith

theorem ar_uniform_decay_ratio_lt_one {a : ℕ} (ha : 1 ≤ a) :
    ((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2 < 1 := by
  obtain ⟨h1, h2⟩ := ar_uniform_decay_margin_lt_52_div_100 ha
  linarith

/-- **Prefactor-`1` Upper Bound on `arQ a n` (`∀ a ≥ 1, ∀ n : ℕ`):**
`(arQ a n : ℝ) ≤ ((√(a + 1) + √a)^2)^n`, proved via the AM-GM optimal binomial weight
`u = √a / √(a + 1) > 0`. -/
theorem arQ_cast_le_growthBase_pow {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (arQ a n : ℝ) ≤ ((Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) ^ n := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha1R : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hsa_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr haR
  have hsa1_pos : 0 < Real.sqrt ((a : ℝ) + 1) := Real.sqrt_pos.mpr ha1R
  have hsa_sq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt haR.le
  have hsa1_sq : Real.sqrt ((a : ℝ) + 1) ^ 2 = (a : ℝ) + 1 := Real.sq_sqrt ha1R.le
  set u : ℝ := Real.sqrt (a : ℝ) / Real.sqrt ((a : ℝ) + 1)
  have hu_pos : 0 < u := div_pos hsa_pos hsa1_pos
  have hchoose_bound : ∀ k : ℕ,
      ((n + k).choose k : ℝ) ≤ (1 + u) ^ n * ((1 + u) / u) ^ k := by
    intro k
    have hpow := add_pow u (1 : ℝ) (n + k)
    rw [add_comm] at hpow
    have hmem : k ∈ Finset.range (n + k + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : u ^ k * (1 : ℝ) ^ (n + k - k) * ((n + k).choose k : ℝ) ≤
        ∑ m ∈ Finset.range (n + k + 1),
          u ^ m * (1 : ℝ) ^ (n + k - m) * ((n + k).choose m : ℝ) :=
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
      _ = (1 + u) ^ n * ((1 + u) / u) ^ k := by rw [pow_add, mul_div_assoc, ← div_pow]
  unfold arQ
  push_cast
  have hsum1 :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((n + k).choose k : ℝ) * (a : ℝ) ^ k ≤
      (1 + u) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (((1 + u) / u) * (a : ℝ)) ^ k * (n.choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow]
    have h1 := mul_le_mul_of_nonneg_left (hchoose_bound k) (Nat.cast_nonneg (n.choose k))
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg haR.le k)
    linarith
  have hbinom :
      ∑ k ∈ Finset.range (n + 1),
        (((1 + u) / u) * (a : ℝ)) ^ k * (n.choose k : ℝ) =
      (((1 + u) / u) * (a : ℝ) + 1) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
  have hbase :
      (1 + u) * (((1 + u) / u) * (a : ℝ) + 1) =
        (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2 := by
    have h1 : 1 + u =
        (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) / Real.sqrt ((a : ℝ) + 1) := by
      simp only [u]; field_simp [hsa1_pos.ne']
    have h2 : (1 + u) / u =
        (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) / Real.sqrt (a : ℝ) := by
      rw [h1]
      simp only [u]
      exact div_div_div_cancel_right₀ hsa1_pos.ne' _ _
    have h3 : ((1 + u) / u) * (a : ℝ) =
        (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) * Real.sqrt (a : ℝ) := by
      rw [h2, div_mul_eq_mul_div, div_eq_iff hsa_pos.ne']
      linear_combination -(Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) * hsa_sq
    have h4 : ((1 + u) / u) * (a : ℝ) + 1 =
        Real.sqrt ((a : ℝ) + 1) * (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) := by
      rw [h3]
      linear_combination hsa_sq - hsa1_sq
    rw [h4, h1]
    field_simp [hsa1_pos.ne']
  calc ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((n + k).choose k : ℝ) * (a : ℝ) ^ k
      ≤ (1 + u) ^ n *
          ∑ k ∈ Finset.range (n + 1),
            (((1 + u) / u) * (a : ℝ)) ^ k * (n.choose k : ℝ) := hsum1
    _ = (1 + u) ^ n * (((1 + u) / u) * (a : ℝ) + 1) ^ n := by rw [hbinom]
    _ = ((1 + u) * (((1 + u) / u) * (a : ℝ) + 1)) ^ n := (mul_pow _ _ n).symm
    _ = ((Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) ^ n := by rw [hbase]

/-! ## Section 4: Casoratian Non-Vanishing (`= -2 / (n + 1)`) & `2 × 2` Integer Matrix Determinant -/

/-- The `n`-th Alladi–Robinson rational Casoratian
`arQ a (n + 1) * arP a n - arQ a n * arP a (n + 1) ∈ ℚ`. -/
def arCasoratian (a n : ℕ) : ℚ :=
  (arQ a (n + 1) : ℚ) * arP a n - (arQ a n : ℚ) * arP a (n + 1)

/-- Integral Wronskian representation of `arCasoratian a n`:
`(arCasoratian a n : ℝ) = (arQ a n : ℝ) * arInt a (n + 1) - (arQ a (n + 1) : ℝ) * arInt a n`. -/
theorem arCasoratian_cast_eq (a : ℕ) (ha : 1 ≤ a) (n : ℕ) :
    (arCasoratian a n : ℝ) =
      (arQ a n : ℝ) * arInt a (n + 1) - (arQ a (n + 1) : ℝ) * arInt a n := by
  have h0 := ar_pade_identity a ha n
  have h1 := ar_pade_identity a ha (n + 1)
  unfold arCasoratian
  push_cast
  linear_combination (arQ a n : ℝ) * h1 - (arQ a (n + 1) : ℝ) * h0

/-- **Strict Negativity & Non-Vanishing of the Alladi–Robinson Casoratian (`∀ a ≥ 1, ∀ n : ℕ`):**
`arCasoratian a n < 0` (and hence `arCasoratian a n ≠ 0`), proved directly from
`0 < arQ a n < arQ a (n + 1)` and `0 < arInt a (n + 1) < arInt a n`. -/
theorem arCasoratian_lt_zero {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    arCasoratian a n < 0 := by
  have hcast : (arCasoratian a n : ℝ) < 0 := by
    rw [arCasoratian_cast_eq a ha n]
    have hQ_lt : (arQ a n : ℝ) < (arQ a (n + 1) : ℝ) := by
      exact_mod_cast arQ_strictMono_of_one_le ha n
    have hQ_pos : (0 : ℝ) < (arQ a n : ℝ) := by exact_mod_cast arQ_pos a n
    have hI_lt : arInt a (n + 1) < arInt a n := arInt_succ_lt ha n
    have hI_pos : 0 < arInt a (n + 1) := arInt_pos ha (n + 1)
    have hprod := mul_lt_mul'' hQ_lt hI_lt hQ_pos.le hI_pos.le
    linarith
  exact_mod_cast hcast

theorem arCasoratian_ne_zero {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    arCasoratian a n ≠ 0 :=
  (arCasoratian_lt_zero ha n).ne

/-- Exact polynomial verification of `arCasoratian a n = -2 / (n + 1)` (independent of `a`!)
for `n = 0, 1, 2`. -/
theorem arCasoratian_zero_one_two (a : ℕ) :
    arCasoratian a 0 = -2 ∧
    arCasoratian a 1 = -1 ∧
    arCasoratian a 2 = -2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold arCasoratian arQ arP
    simp [Finset.sum_range_succ, Nat.choose]
  · unfold arCasoratian arQ arP
    simp [Finset.sum_range_succ, Finset.sum_Icc_succ_top, Nat.choose]
    ring
  · unfold arCasoratian arQ arP
    simp [Finset.sum_range_succ, Finset.sum_Icc_succ_top, Nat.choose]
    ring

/-- Consecutive `2 × 2` integer approximant matrix for `Real.log (((a : ℝ) + 1) / a)`. -/
def arMatrix (a n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![arClearedNumer a n, arClearedDenom a n;
     arClearedNumer a (n + 1), arClearedDenom a (n + 1)]

/-- Non-vanishing determinant `(arMatrix a n).det ≠ 0` for all `a ≥ 1` and `n : ℕ`. -/
theorem arMatrix_det_ne_zero {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (arMatrix a n).det ≠ 0 := by
  intro hdet
  rw [arMatrix, Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hdetQ :
      (arClearedNumer a n : ℚ) * (arClearedDenom a (n + 1) : ℚ) -
        (arClearedDenom a n : ℚ) * (arClearedNumer a (n + 1) : ℚ) = 0 := by
    exact_mod_cast hdet
  unfold arClearedDenom at hdetQ
  push_cast at hdetQ
  rw [← lcmUpto_mul_arP_eq_intCast a n, ← lcmUpto_mul_arP_eq_intCast a (n + 1)] at hdetQ
  have hfac :
      ((lcmUpto n : ℚ) * (lcmUpto (n + 1) : ℚ)) * arCasoratian a n = 0 := by
    unfold arCasoratian
    linarith
  have hl0 : (0 : ℚ) < (lcmUpto n : ℚ) := by exact_mod_cast lcmUpto_pos n
  have hl1 : (0 : ℚ) < (lcmUpto (n + 1) : ℚ) := by exact_mod_cast lcmUpto_pos (n + 1)
  have hcas0 := (mul_eq_zero.mp hfac).resolve_left (mul_pos hl0 hl1).ne'
  exact arCasoratian_ne_zero ha n hcas0

/-! ## Section 5: Headline O2 Uniform Irrationality, Effective PNT-Free Measures & Limit `→ 2` -/

theorem ar_cleared_linear_form_pos {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    0 < (arClearedDenom a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arClearedNumer a n : ℝ) := by
  rw [ar_cleared_linear_form a ha n]
  have hl : (0 : ℝ) < (lcmUpto n : ℝ) := by exact_mod_cast lcmUpto_pos n
  exact mul_pos hl (arInt_pos ha n)

theorem ar_cleared_linear_form_ne_zero {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (arClearedDenom a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arClearedNumer a n : ℝ) ≠ 0 :=
  (ar_cleared_linear_form_pos ha n).ne'

/-- Explicit geometric upper bound on the `n`-th cleared linear form for `Real.log (((a : ℝ) + 1) / a)`. -/
theorem ar_cleared_linear_form_le_geom {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    |(arClearedDenom a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arClearedNumer a n : ℝ)| ≤
      ((chebSubThreeConst : ℝ) * (1 / (a : ℝ))) *
        (((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) ^ n := by
  rw [abs_of_pos (ar_cleared_linear_form_pos ha n), ar_cleared_linear_form a ha n]
  have hlcm := lcmUpto_cast_le_149_div_50_pow n
  have hint := arInt_le_one_div_mul_pow ha n
  have hmul := mul_le_mul hlcm hint (arInt_pos ha n).le (by positivity)
  calc (lcmUpto n : ℝ) * arInt a n
      ≤ ((chebSubThreeConst : ℝ) * ((149 : ℝ) / 50) ^ n) *
          ((1 / (a : ℝ)) * ((Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) ^ n) := hmul
    _ = ((chebSubThreeConst : ℝ) * (1 / (a : ℝ))) *
          (((149 : ℝ) / 50) ^ n * ((Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) ^ n) := by
          ring
    _ = ((chebSubThreeConst : ℝ) * (1 / (a : ℝ))) *
          (((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) ^ n := by
          rw [← mul_pow]

/-- The cleared linear forms for `Real.log (((a : ℝ) + 1) / a)` tend to `0` as `n → ∞`. -/
theorem ar_cleared_linear_form_tendsto_zero {a : ℕ} (ha : 1 ≤ a) :
    Tendsto
      (fun n : ℕ =>
        |(arClearedDenom a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arClearedNumer a n : ℝ)|)
      atTop (nhds 0) := by
  set r : ℝ := ((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := ar_uniform_decay_ratio_lt_one ha
  have hpow : Tendsto (fun n : ℕ => r ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hupper : Tendsto
      (fun n : ℕ => ((chebSubThreeConst : ℝ) * (1 / (a : ℝ))) * r ^ n)
      atTop (nhds 0) := by
    simpa using hpow.const_mul ((chebSubThreeConst : ℝ) * (1 / (a : ℝ)))
  exact squeeze_zero (fun _ => abs_nonneg _) (ar_cleared_linear_form_le_geom ha) hupper

/-- **Headline O2 Theorem (Unconditional PNT-Free & `HermiteLindemann`-Free Irrationality of
`Real.log (((a : ℝ) + 1) / a)` for All `a ≥ 1`):**
For every integer `a ≥ 1`, `Real.log (((a : ℝ) + 1) / a)` is irrational. -/
theorem alladi_robinson_irrational_log_succ_div (a : ℕ) (ha : 1 ≤ a) :
    Irrational (Real.log (((a : ℝ) + 1) / a)) :=
  irrational_of_linear_forms
    (Real.log (((a : ℝ) + 1) / a)) (arClearedNumer a) (arClearedDenom a)
    (fun N => ⟨N, le_rfl, ar_cleared_linear_form_ne_zero ha N⟩)
    (ar_cleared_linear_form_tendsto_zero ha)

/-- **O2 Strict Antitonicity & Distinctness of the Rational-Logarithm Family:**
For `1 ≤ a < b`, `Real.log (((b : ℝ) + 1) / b) < Real.log (((a : ℝ) + 1) / a)`, so the infinite
family `a ↦ Real.log (((a : ℝ) + 1) / a)` takes pairwise distinct irrational values on `a ≥ 1`. -/
theorem alladi_robinson_log_succ_div_strictAnti {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    Real.log (((b : ℝ) + 1) / b) < Real.log (((a : ℝ) + 1) / a) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_trans ha hab.le)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hdiv : ((b : ℝ) + 1) / (b : ℝ) < ((a : ℝ) + 1) / (a : ℝ) := by
    rw [add_div, add_div, div_self hbR.ne', div_self haR.ne']
    linarith [one_div_lt_one_div_of_lt haR habR]
  exact Real.log_lt_log (by positivity) hdiv

/-- **O2 Unboundedness of Reciprocal Rational Logarithms (`1 / log((a + 1) / a) ≥ a`):**
For every `M : ℝ`, there exists `a ≥ 1` such that `M < 1 / Real.log (((a : ℝ) + 1) / a)`
and `Irrational (Real.log (((a : ℝ) + 1) / a))`. -/
theorem alladi_robinson_inv_log_succ_div_unbounded (M : ℝ) :
    ∃ a : ℕ, 1 ≤ a ∧ Irrational (Real.log (((a : ℝ) + 1) / a)) ∧
      M < 1 / Real.log (((a : ℝ) + 1) / a) := by
  set a : ℕ := max 1 (⌊max M 0⌋₊ + 1)
  have ha1 : 1 ≤ a := le_max_left 1 _
  have haM : M < (a : ℝ) := by
    have h1 : max M 0 < ((⌊max M 0⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (max M 0)
    have h2 : ((⌊max M 0⌋₊ + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast le_max_right 1 (⌊max M 0⌋₊ + 1)
    linarith [le_max_left M 0]
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hlog_pos : 0 < Real.log (((a : ℝ) + 1) / a) :=
    Real.log_pos (by rw [one_lt_div haR]; linarith)
  have hlog_le := log_succ_div_le_one_div ha1
  have hinv_ge : (a : ℝ) ≤ 1 / Real.log (((a : ℝ) + 1) / a) := by
    have := one_div_le_one_div_of_le hlog_pos hlog_le
    rwa [one_div_one_div] at this
  exact ⟨a, ha1, alladi_robinson_irrational_log_succ_div a ha1, lt_of_lt_of_le haM hinv_ge⟩

/-- Alladi–Robinson PNT-free denominator growth rate
`arSigma a = log((149 / 50) * (√(a + 1) + √a)^2)`. -/
noncomputable def arSigma (a : ℕ) : ℝ :=
  Real.log (((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2)

/-- Alladi–Robinson PNT-free remainder decay rate
`arTau a = -log((149 / 50) * (√(a + 1) - √a)^2)`. -/
noncomputable def arTau (a : ℕ) : ℝ :=
  -Real.log (((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2)

/-- The Alladi–Robinson PNT-free effective irrationality-measure exponent for `log((a + 1) / a)`:
`arPntFreeExponent a = 1 + arSigma a / arTau a`. -/
noncomputable def arPntFreeExponent (a : ℕ) : ℝ :=
  1 + arSigma a / arTau a

/-- Additive decomposition `arSigma a = log((√(a + 1) + √a)^2) + log(149 / 50)`. -/
theorem arSigma_eq_add (a : ℕ) :
    arSigma a =
      Real.log ((Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) +
        Real.log ((149 : ℝ) / 50) := by
  unfold arSigma
  have hgb : 0 < (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2 := arGrowthBase_pos a
  rw [Real.log_mul (by norm_num) hgb.ne', add_comm]

/-- Subtractive decomposition `arTau a = log((√(a + 1) + √a)^2) - log(149 / 50)`. -/
theorem arTau_eq_sub (a : ℕ) :
    arTau a =
      Real.log ((Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) -
        Real.log ((149 : ℝ) / 50) := by
  unfold arTau
  have hinv : (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2 = (arGrowthBase a)⁻¹ :=
    arDecayBase_eq_inv_arGrowthBase a
  rw [hinv, Real.log_mul (by norm_num) (inv_pos.mpr (arGrowthBase_pos a)).ne', Real.log_inv]
  unfold arGrowthBase
  ring

theorem arSigma_pos (a : ℕ) : 0 < arSigma a := by
  rw [arSigma_eq_add]
  have h1 : 1 ≤ arGrowthBase a := by
    have := four_mul_add_one_le_arGrowthBase a
    have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    linarith
  have hlog1 : 0 ≤ Real.log ((Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) :=
    Real.log_nonneg h1
  have hlog2 : 0 < Real.log ((149 : ℝ) / 50) := Real.log_pos (by norm_num)
  linarith

theorem arTau_pos {a : ℕ} (ha : 1 ≤ a) : 0 < arTau a := by
  unfold arTau
  have hpos : 0 < ((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2 :=
    mul_pos (by norm_num) (arDecayBase_pos a)
  have hlt1 := ar_uniform_decay_ratio_lt_one ha
  linarith [Real.log_neg hpos hlt1]

/-- Exponential denominator bound `|arClearedDenom a n| ≤ chebSubThreeConst * exp(arSigma a * n)`. -/
theorem arClearedDenom_exp_bound {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    |(arClearedDenom a n : ℝ)| ≤ (chebSubThreeConst : ℝ) * Real.exp (arSigma a * n) := by
  have hpos : (0 : ℝ) < (arClearedDenom a n : ℝ) := by exact_mod_cast arClearedDenom_pos a n
  rw [abs_of_pos hpos]
  have hlcm := lcmUpto_cast_le_149_div_50_pow n
  have hQ := arQ_cast_le_growthBase_pow ha n
  have hbase_pos : 0 < ((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2 :=
    mul_pos (by norm_num) (arGrowthBase_pos a)
  have hexp :
      Real.exp (arSigma a * n) =
        (((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) ^ n := by
    unfold arSigma
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hbase_pos]
  rw [hexp, mul_pow]
  unfold arClearedDenom
  push_cast
  have hQ_nn : (0 : ℝ) ≤ (arQ a n : ℝ) := by exact_mod_cast (arQ_pos a n).le
  have hmul := mul_le_mul hlcm hQ hQ_nn (by positivity)
  linarith

/-- Exponential remainder bound
`|arClearedDenom a n * log((a + 1)/a) - arClearedNumer a n| ≤ (chebSubThreeConst / a) * exp(-arTau a * n)`. -/
theorem ar_rem_exp_bound {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    |(arClearedDenom a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arClearedNumer a n : ℝ)| ≤
      ((chebSubThreeConst : ℝ) * (1 / (a : ℝ))) * Real.exp (-arTau a * n) := by
  have hbase_pos : 0 < ((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2 :=
    mul_pos (by norm_num) (arDecayBase_pos a)
  have hexp :
      Real.exp (-arTau a * n) =
        (((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) ^ n := by
    unfold arTau
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hbase_pos]
  rw [hexp]
  exact ar_cleared_linear_form_le_geom ha n

/-- **Full Bridge Discharge for `IrrationalityMeasureCertificate` on `Real.log (((a : ℝ) + 1) / a)` (`∀ a ≥ 1`):**
Discharges every hypothesis of `cmf_irrationality_measure_le` and `cmf_not_liouvilleWith` with
window `1` (`P = arMatrix a`, `σ = arSigma a`, `τ = arTau a`). -/
theorem alladi_robinson_satisfies_measure_bridge (a : ℕ) (ha : 1 ≤ a) :
    0 < arSigma a ∧ 0 < arTau a ∧
    (1 : ℝ) ≤ (chebSubThreeConst : ℝ) * Real.exp (arSigma a) ∧
    0 < (chebSubThreeConst : ℝ) * (1 / (a : ℝ)) ∧
    (∀ n, (arMatrix a n).det ≠ 0) ∧
    (∀ n (i : Fin 2), |(arMatrix a n i 1 : ℝ)| ≤
      ((chebSubThreeConst : ℝ) * Real.exp (arSigma a)) * Real.exp (arSigma a * n)) ∧
    (∀ n (i : Fin 2),
      |(arMatrix a n i 1 : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arMatrix a n i 0 : ℝ)| ≤
        ((chebSubThreeConst : ℝ) * (1 / (a : ℝ))) * Real.exp (-arTau a * n)) := by
  have hC1 : (1 : ℝ) ≤ (chebSubThreeConst : ℝ) := by exact_mod_cast chebSubThreeConst_pos
  have hexp1 : (1 : ℝ) ≤ Real.exp (arSigma a) := Real.one_le_exp (arSigma_pos a).le
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hCr_pos : 0 < (chebSubThreeConst : ℝ) * (1 / (a : ℝ)) := by positivity
  refine ⟨arSigma_pos a, arTau_pos ha, by nlinarith, hCr_pos, arMatrix_det_ne_zero ha, ?_, ?_⟩
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, arMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := arClearedDenom_exp_bound ha n
      have hle : Real.exp (arSigma a * n) ≤ Real.exp (arSigma a) * Real.exp (arSigma a * n) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hexp1
      calc |(arClearedDenom a n : ℝ)|
          ≤ (chebSubThreeConst : ℝ) * Real.exp (arSigma a * n) := h0
        _ ≤ (chebSubThreeConst : ℝ) * (Real.exp (arSigma a) * Real.exp (arSigma a * n)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    · simp only [Fin.mk_one, arMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := arClearedDenom_exp_bound ha (n + 1)
      have heq : Real.exp (arSigma a * ((n + 1 : ℕ) : ℝ)) =
          Real.exp (arSigma a) * Real.exp (arSigma a * n) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [heq] at h1
      linarith
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, arMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ar_rem_exp_bound ha n
    · simp only [Fin.mk_one, arMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := ar_rem_exp_bound ha (n + 1)
      have hle : Real.exp (-arTau a * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-arTau a * n) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith [arTau_pos ha]
      exact h1.trans (mul_le_mul_of_nonneg_left hle hCr_pos.le)

/-- **Uniform PNT-Free Effective Irrationality Measure for `Real.log (((a : ℝ) + 1) / a)` (`∀ a ≥ 1`):**
For every `a ≥ 1` and `ε > 0`, the denominators `q` of rational approximations
`|Real.log (((a : ℝ) + 1) / a) - p / q| < q ^ (-(arPntFreeExponent a + ε))` are bounded. -/
theorem alladi_robinson_irrationality_measure_le (a : ℕ) (ha : 1 ≤ a) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (p : ℤ) (q : ℕ), 0 < q →
      |Real.log (((a : ℝ) + 1) / a) - (p : ℝ) / (q : ℝ)| <
        (q : ℝ) ^ (-(arPntFreeExponent a + ε)) →
        (q : ℝ) ≤ B := by
  obtain ⟨hσ, hτ, hCq, hCr, hdet, hden, hrem⟩ := alladi_robinson_satisfies_measure_bridge a ha
  unfold arPntFreeExponent
  exact cmf_irrationality_measure_le
    (Real.log (((a : ℝ) + 1) / a)) (arMatrix a) (arSigma a) (arTau a) _ _
    hσ hτ hCq hCr hdet hden hrem ε hε

/-- **Headline O2 Uniform Effective PNT-Free `¬ LiouvilleWith` Measure (`∀ a ≥ 1`):**
For every `a ≥ 1` and every `μ > arPntFreeExponent a = 1 + log((149/50) * (√(a+1) + √a)^2) / (-log((149/50) * (√(a+1) - √a)^2))`,
`¬ LiouvilleWith μ (Real.log (((a : ℝ) + 1) / a))`. -/
theorem alladi_robinson_not_liouvilleWith_log_succ_div (a : ℕ) (ha : 1 ≤ a)
    (μ : ℝ) (hμ : arPntFreeExponent a < μ) :
    ¬ LiouvilleWith μ (Real.log (((a : ℝ) + 1) / a)) :=
  not_liouvilleWith_of_forall_pos hμ (alladi_robinson_irrationality_measure_le a ha)

/-- Expanded-exponent form of `alladi_robinson_not_liouvilleWith_log_succ_div`. -/
theorem alladi_robinson_not_liouvilleWith_log_succ_div_explicit (a : ℕ) (ha : 1 ≤ a)
    (μ : ℝ)
    (hμ :
      1 + Real.log (((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) /
        (-Real.log (((149 : ℝ) / 50) * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2)) < μ) :
    ¬ LiouvilleWith μ (Real.log (((a : ℝ) + 1) / a)) :=
  alladi_robinson_not_liouvilleWith_log_succ_div a ha μ hμ

/-- **Every Rational Logarithm `Real.log (((a : ℝ) + 1) / a)` (`a ≥ 1`) Is Non-Liouville:**
`¬ Liouville (Real.log (((a : ℝ) + 1) / a))`. -/
theorem alladi_robinson_not_liouville_log_succ_div (a : ℕ) (ha : 1 ≤ a) :
    ¬ Liouville (Real.log (((a : ℝ) + 1) / a)) :=
  PiTower.RiemannZetaThreeAndDstepMeasure.not_liouville_of_not_liouvilleWith
    (alladi_robinson_not_liouvilleWith_log_succ_div a ha (arPntFreeExponent a + 1) (by linarith))

/-- Exact algebraic representation `arPntFreeExponent a = 2 + 2 * log(149 / 50) / arTau a`
for every `a ≥ 1`. -/
theorem arPntFreeExponent_eq_two_add {a : ℕ} (ha : 1 ≤ a) :
    arPntFreeExponent a = 2 + (2 * Real.log ((149 : ℝ) / 50)) / arTau a := by
  unfold arPntFreeExponent
  have hτ : arTau a ≠ 0 := (arTau_pos ha).ne'
  have hsum : arSigma a = arTau a + 2 * Real.log ((149 : ℝ) / 50) := by
    rw [arSigma_eq_add, arTau_eq_sub]
    ring
  rw [hsum]
  field_simp [hτ]
  ring

/-- Strict exceedance `2 < arPntFreeExponent a` for every `a ≥ 1`. -/
theorem two_lt_arPntFreeExponent {a : ℕ} (ha : 1 ≤ a) :
    2 < arPntFreeExponent a := by
  rw [arPntFreeExponent_eq_two_add ha]
  have hlog : 0 < Real.log ((149 : ℝ) / 50) := Real.log_pos (by norm_num)
  have hτ : 0 < arTau a := arTau_pos ha
  have hdiv : 0 < (2 * Real.log ((149 : ℝ) / 50)) / arTau a := by positivity
  linarith

/-- Strict antitonicity `arPntFreeExponent b < arPntFreeExponent a` for `1 ≤ a < b`. -/
theorem arPntFreeExponent_strictAnti {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    arPntFreeExponent b < arPntFreeExponent a := by
  have hb : 1 ≤ b := le_trans ha hab.le
  rw [arPntFreeExponent_eq_two_add ha, arPntFreeExponent_eq_two_add hb]
  have hlog : 0 < 2 * Real.log ((149 : ℝ) / 50) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 149 / 50)
    linarith
  have hτa : 0 < arTau a := arTau_pos ha
  have hτ_lt : arTau a < arTau b := by
    rw [arTau_eq_sub, arTau_eq_sub]
    have h4a : 4 * (a : ℝ) + 1 ≤ arGrowthBase a := four_mul_add_one_le_arGrowthBase a
    have hgb : arGrowthBase a < arGrowthBase b := by
      unfold arGrowthBase
      have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      have h1 : Real.sqrt ((a : ℝ) + 1) < Real.sqrt ((b : ℝ) + 1) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have h2 : Real.sqrt (a : ℝ) < Real.sqrt (b : ℝ) :=
        Real.sqrt_lt_sqrt (Nat.cast_nonneg a) habR
      have hsum_pos : 0 < Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ) := by positivity
      exact pow_lt_pow_left₀ (add_lt_add h1 h2) hsum_pos.le (by norm_num)
    have hlog_lt := Real.log_lt_log (arGrowthBase_pos a) hgb
    unfold arGrowthBase at hlog_lt
    linarith
  have hdiv := div_lt_div_of_pos_left hlog hτa hτ_lt
  linarith

/-- `arTau a → ∞` as `a → ∞`. -/
theorem tendsto_arTau_atTop : Tendsto arTau atTop atTop := by
  have hgb_ge : ∀ a : ℕ, (a : ℝ) ≤ (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2 := by
    intro a
    have h := four_mul_add_one_le_arGrowthBase a
    have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    unfold arGrowthBase at h
    linarith
  have hgb_top :
      Tendsto (fun a : ℕ => (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) atTop atTop :=
    tendsto_atTop_mono hgb_ge tendsto_natCast_atTop_atTop
  have hlog_top :
      Tendsto (fun a : ℕ => Real.log ((Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2))
        atTop atTop :=
    Real.tendsto_log_atTop.comp hgb_top
  have hsub := hlog_top.atTop_add (tendsto_const_nhds (x := -Real.log ((149 : ℝ) / 50)))
  refine hsub.congr fun a => ?_
  rw [arTau_eq_sub, sub_eq_add_neg]

/-- **Headline Asymptotic Convergence to Roth's Optimal Exponent `2` (`a → ∞`):**
Even using our PNT-free `lcmUpto n ≤ C * (149 / 50)^n` bound, the effective irrationality-measure
exponent `arPntFreeExponent a` for `Real.log (((a : ℝ) + 1) / a)` converges to `2` as `a → ∞`! -/
theorem tendsto_arPntFreeExponent_atTop :
    Tendsto arPntFreeExponent atTop (nhds 2) := by
  have hdiv :
      Tendsto (fun a : ℕ => (2 * Real.log ((149 : ℝ) / 50)) / arTau a) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_arTau_atTop
  have hadd :
      Tendsto (fun a : ℕ => 2 + (2 * Real.log ((149 : ℝ) / 50)) / arTau a) atTop (nhds (2 + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with a ha
  exact (arPntFreeExponent_eq_two_add ha).symm

/-! ## Section 6: Concrete PNT-Free Irrationality Measures (`a = 1, 2, 3, 100, 1000, 1200`) -/

/-- General single-threshold upper bound on `arPntFreeExponent a`:
if `1092 / 1000 < L_lo` and `L_lo ≤ log((√(a + 1) + √a)^2)`, then
`arPntFreeExponent a < 1 + (L_lo + 1092 / 1000) / (L_lo - 1092 / 1000)`. -/
theorem arPntFreeExponent_lt_of_log_growthBase_ge {a : ℕ} (ha : 1 ≤ a)
    {L_lo : ℝ} (hL0 : (1092 : ℝ) / 1000 < L_lo)
    (hL : L_lo ≤ Real.log ((Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2)) :
    arPntFreeExponent a < 1 + (L_lo + (1092 : ℝ) / 1000) / (L_lo - (1092 : ℝ) / 1000) := by
  rw [arPntFreeExponent_eq_two_add ha]
  set c₀ : ℝ := (1092 : ℝ) / 1000
  have hc₀_pos : 0 < 2 * c₀ := by simp only [c₀]; norm_num
  have hc_lt : Real.log ((149 : ℝ) / 50) < c₀ := log_149_div_50_lt
  have hτ_gt : L_lo - c₀ < arTau a := by
    rw [arTau_eq_sub]
    linarith
  have hden_pos : 0 < L_lo - c₀ := by linarith
  have h1 :
      (2 * Real.log ((149 : ℝ) / 50)) / arTau a < (2 * c₀) / (L_lo - c₀) := by
    calc (2 * Real.log ((149 : ℝ) / 50)) / arTau a
        < (2 * c₀) / arTau a :=
          div_lt_div_of_pos_right (by linarith) (arTau_pos ha)
      _ < (2 * c₀) / (L_lo - c₀) :=
          div_lt_div_of_pos_left hc₀_pos hden_pos hτ_gt
  have hident : 2 + (2 * c₀) / (L_lo - c₀) = 1 + (L_lo + c₀) / (L_lo - c₀) := by
    have hne : L_lo - c₀ ≠ 0 := hden_pos.ne'
    field_simp [hne]
    ring
  linarith

/-- Helper: if `Real.exp (L_lo / k) ≤ S` (`0 < k`, `0 ≤ S`) and `S ^ k ≤ arGrowthBase a`, then
`L_lo ≤ Real.log ((Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2)`. -/
theorem log_growthBase_ge_of_exp_div_pow_le (a k : ℕ) (hk : 0 < k) {L_lo S : ℝ}
    (_hS0 : 0 ≤ S) (hexp : Real.exp (L_lo / (k : ℝ)) ≤ S)
    (hpow : S ^ k ≤ (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) :
    L_lo ≤ Real.log ((Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2) := by
  have hgb : 0 < (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2 := arGrowthBase_pos a
  rw [Real.le_log_iff_exp_le hgb]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hmul : L_lo = (k : ℝ) * (L_lo / (k : ℝ)) := by field_simp [hk_ne]
  calc Real.exp L_lo
      = (Real.exp (L_lo / (k : ℝ))) ^ k := by
          conv_lhs => rw [hmul]
          exact Real.exp_nat_mul (L_lo / (k : ℝ)) k
    _ ≤ S ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hexp k
    _ ≤ (Real.sqrt ((a : ℝ) + 1) + Real.sqrt (a : ℝ)) ^ 2 := hpow

/-- **`a = 1` Exponent Bound (`arPntFreeExponent 1 < 53 / 10`):** `5.2555 < 5.3`. -/
theorem arPntFreeExponent_one_lt_53_div_10 :
    arPntFreeExponent 1 < (53 : ℝ) / 10 := by
  obtain ⟨hl1, _⟩ := log_one_add_sqrt_two_mem
  have hL : (17626 : ℝ) / 10000 ≤
      Real.log ((Real.sqrt ((1 : ℕ) + 1) + Real.sqrt (1 : ℕ)) ^ 2) := by
    have hbase : (Real.sqrt ((1 : ℕ) + 1) + Real.sqrt (1 : ℕ) : ℝ) = 1 + Real.sqrt 2 := by
      norm_num [Real.sqrt_one]
      ring
    rw [hbase, Real.log_pow]
    push_cast
    linarith
  have hlt := arPntFreeExponent_lt_of_log_growthBase_ge (a := 1) le_rfl (by norm_num) hL
  linarith [show (1 : ℝ) + (17626 / 10000 + 1092 / 1000) / (17626 / 10000 - 1092 / 1000) <
      53 / 10 by norm_num]

/-- **Concrete PNT-Free Corollary (`a = 1`): `¬ LiouvilleWith (53 / 10) (Real.log 2)`.** -/
theorem alladi_robinson_not_liouvilleWith_53_div_10_log_two :
    ¬ LiouvilleWith ((53 : ℝ) / 10) (Real.log 2) := by
  have h := alladi_robinson_not_liouvilleWith_log_succ_div 1 le_rfl ((53 : ℝ) / 10)
    arPntFreeExponent_one_lt_53_div_10
  have heq : (((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  rwa [heq] at h

/-- **`a = 2` Exponent Bound (`arPntFreeExponent 2 < 385 / 100`):** `3.8191 < 3.85`. -/
theorem arPntFreeExponent_two_lt_385_div_100 :
    arPntFreeExponent 2 < (385 : ℝ) / 100 := by
  have hexp : Real.exp ((228 / 100 : ℝ) / ((4 : ℕ) : ℝ)) ≤ 1769 / 1000 := by
    have h := (exp_mem_of_bound (57 / 100) (by rw [abs_le]; constructor <;> norm_num) 6
      (by norm_num)).2
    have hdiv : ((228 / 100 : ℝ) / ((4 : ℕ) : ℝ)) = 57 / 100 := by norm_num
    rw [hdiv]
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hs6 : (489 : ℝ) / 200 < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq :
      (Real.sqrt ((2 : ℕ) + 1) + Real.sqrt (2 : ℕ)) ^ 2 = 5 + 2 * Real.sqrt 6 := by
    norm_num
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    linear_combination h3 + h2 + 2 * h32
  have hpow : (1769 / 1000 : ℝ) ^ 4 ≤ (Real.sqrt ((2 : ℕ) + 1) + Real.sqrt (2 : ℕ)) ^ 2 := by
    rw [hsq]; linarith
  have hL := log_growthBase_ge_of_exp_div_pow_le 2 4 (by decide) (by norm_num) hexp hpow
  have hlt := arPntFreeExponent_lt_of_log_growthBase_ge (a := 2) (by decide) (by norm_num) hL
  linarith [show (1 : ℝ) + (228 / 100 + 1092 / 1000) / (228 / 100 - 1092 / 1000) <
      385 / 100 by norm_num]

/-- **Concrete PNT-Free Corollary (`a = 2`): `¬ LiouvilleWith (385 / 100) (Real.log (3 / 2))`.** -/
theorem alladi_robinson_not_liouvilleWith_385_div_100_log_three_halves :
    ¬ LiouvilleWith ((385 : ℝ) / 100) (Real.log (3 / 2)) := by
  have h := alladi_robinson_not_liouvilleWith_log_succ_div 2 (by decide) ((385 : ℝ) / 100)
    arPntFreeExponent_two_lt_385_div_100
  have heq : (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
  rwa [heq] at h

/-- **`a = 3` Exponent Bound (`arPntFreeExponent 3 < 345 / 100`):** `3.4163 < 3.45`. -/
theorem arPntFreeExponent_three_lt_345_div_100 :
    arPntFreeExponent 3 < (345 : ℝ) / 100 := by
  have hexp : Real.exp ((260 / 100 : ℝ) / ((4 : ℕ) : ℝ)) ≤ 1916 / 1000 := by
    have h := (exp_mem_of_bound (65 / 100) (by rw [abs_le]; constructor <;> norm_num) 6
      (by norm_num)).2
    have hdiv : ((260 / 100 : ℝ) / ((4 : ℕ) : ℝ)) = 65 / 100 := by norm_num
    rw [hdiv]
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hs12 : (346 : ℝ) / 100 < Real.sqrt 12 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq :
      (Real.sqrt ((3 : ℕ) + 1) + Real.sqrt (3 : ℕ)) ^ 2 = 7 + 2 * Real.sqrt 12 := by
    norm_num
    have h4 : Real.sqrt 4 ^ 2 = 4 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h43 : Real.sqrt 4 * Real.sqrt 3 = Real.sqrt 12 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    linear_combination h4 + h3 + 2 * h43
  have hpow : (1916 / 1000 : ℝ) ^ 4 ≤ (Real.sqrt ((3 : ℕ) + 1) + Real.sqrt (3 : ℕ)) ^ 2 := by
    rw [hsq]; linarith
  have hL := log_growthBase_ge_of_exp_div_pow_le 3 4 (by decide) (by norm_num) hexp hpow
  have hlt := arPntFreeExponent_lt_of_log_growthBase_ge (a := 3) (by decide) (by norm_num) hL
  linarith [show (1 : ℝ) + (260 / 100 + 1092 / 1000) / (260 / 100 - 1092 / 1000) <
      345 / 100 by norm_num]

/-- **Concrete PNT-Free Corollary (`a = 3`): `¬ LiouvilleWith (345 / 100) (Real.log (4 / 3))`.** -/
theorem alladi_robinson_not_liouvilleWith_345_div_100_log_four_thirds :
    ¬ LiouvilleWith ((345 : ℝ) / 100) (Real.log (4 / 3)) := by
  have h := alladi_robinson_not_liouvilleWith_log_succ_div 3 (by decide) ((345 : ℝ) / 100)
    arPntFreeExponent_three_lt_345_div_100
  have heq : (((3 : ℕ) : ℝ) + 1) / ((3 : ℕ) : ℝ) = 4 / 3 := by norm_num
  rwa [heq] at h

/-- Certified 6-term Taylor bound `Real.exp (14 / 15) ≤ 51 / 20 = 2.55` (and for `x ≤ 41 / 45`,
`Real.exp x ≤ 5 / 2 = 2.5`). -/
theorem exp_41_div_45_le_five_halves :
    Real.exp ((41 : ℝ) / 45) ≤ 5 / 2 ∧ Real.exp ((14 : ℝ) / 15) ≤ 51 / 20 := by
  constructor
  · have h := (exp_mem_of_bound (41 / 45) (by rw [abs_le]; constructor <;> norm_num) 6
      (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := (exp_mem_of_bound (14 / 15) (by rw [abs_le]; constructor <;> norm_num) 6
      (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

/-- **`a = 100` Exponent Bound (`arPntFreeExponent 100 < 5 / 2`):** `2.4453 < 2.5`. -/
theorem arPntFreeExponent_100_lt_five_halves :
    arPntFreeExponent 100 < (5 : ℝ) / 2 := by
  have hexp : Real.exp ((11 / 2 : ℝ) / ((6 : ℕ) : ℝ)) ≤ 51 / 20 := by
    have hle : ((11 / 2 : ℝ) / ((6 : ℕ) : ℝ)) ≤ (14 : ℝ) / 15 := by norm_num
    exact (Real.exp_le_exp.mpr hle).trans exp_41_div_45_le_five_halves.2
  have hpow : (51 / 20 : ℝ) ^ 6 ≤ (Real.sqrt ((100 : ℕ) + 1) + Real.sqrt (100 : ℕ)) ^ 2 := by
    have h4 := four_mul_add_one_le_arGrowthBase 100
    unfold arGrowthBase at h4
    norm_num at h4 ⊢
    linarith
  have hL := log_growthBase_ge_of_exp_div_pow_le 100 6 (by decide) (by norm_num) hexp hpow
  have hlt := arPntFreeExponent_lt_of_log_growthBase_ge (a := 100) (by decide) (by norm_num) hL
  linarith [show (1 : ℝ) + (11 / 2 + 1092 / 1000) / (11 / 2 - 1092 / 1000) < 5 / 2 by norm_num]

/-- **Concrete PNT-Free Corollary (`a = 100`): `¬ LiouvilleWith (5 / 2) (Real.log (101 / 100))`.** -/
theorem alladi_robinson_not_liouvilleWith_five_halves_log_101_div_100 :
    ¬ LiouvilleWith ((5 : ℝ) / 2) (Real.log (101 / 100)) := by
  have h := alladi_robinson_not_liouvilleWith_log_succ_div 100 (by decide) ((5 : ℝ) / 2)
    arPntFreeExponent_100_lt_five_halves
  have heq : (((100 : ℕ) : ℝ) + 1) / ((100 : ℕ) : ℝ) = 101 / 100 := by norm_num
  rwa [heq] at h

/-- **`a = 1000` Exponent Bound (`arPntFreeExponent 1000 < 231 / 100`):** `2.3032 < 2.31`. -/
theorem arPntFreeExponent_1000_lt_231_div_100 :
    arPntFreeExponent 1000 < (231 : ℝ) / 100 := by
  have hexp : Real.exp ((41 / 5 : ℝ) / ((9 : ℕ) : ℝ)) ≤ 5 / 2 := by
    have hdiv : ((41 / 5 : ℝ) / ((9 : ℕ) : ℝ)) = (41 : ℝ) / 45 := by norm_num
    rw [hdiv]
    exact exp_41_div_45_le_five_halves.1
  have hpow : (5 / 2 : ℝ) ^ 9 ≤ (Real.sqrt ((1000 : ℕ) + 1) + Real.sqrt (1000 : ℕ)) ^ 2 := by
    have h4 := four_mul_add_one_le_arGrowthBase 1000
    unfold arGrowthBase at h4
    norm_num at h4 ⊢
    linarith
  have hL := log_growthBase_ge_of_exp_div_pow_le 1000 9 (by decide) (by norm_num) hexp hpow
  have hlt := arPntFreeExponent_lt_of_log_growthBase_ge (a := 1000) (by decide) (by norm_num) hL
  linarith [show (1 : ℝ) + (41 / 5 + 1092 / 1000) / (41 / 5 - 1092 / 1000) <
      231 / 100 by norm_num]

/-- **Concrete PNT-Free Corollary (`a = 1000`): `¬ LiouvilleWith (231 / 100) (Real.log (1001 / 1000))`.** -/
theorem alladi_robinson_not_liouvilleWith_231_div_100_log_1001_div_1000 :
    ¬ LiouvilleWith ((231 : ℝ) / 100) (Real.log (1001 / 1000)) := by
  have h := alladi_robinson_not_liouvilleWith_log_succ_div 1000 (by decide) ((231 : ℝ) / 100)
    arPntFreeExponent_1000_lt_231_div_100
  have heq : (((1000 : ℕ) : ℝ) + 1) / ((1000 : ℕ) : ℝ) = 1001 / 1000 := by norm_num
  rwa [heq] at h

/-- **`a = 1200` Exponent Bound (`arPntFreeExponent 1200 < 23 / 10`):** `2.2957 < 2.3`. -/
theorem arPntFreeExponent_1200_lt_23_div_10 :
    arPntFreeExponent 1200 < (23 : ℝ) / 10 := by
  have hexp : Real.exp ((42 / 5 : ℝ) / ((9 : ℕ) : ℝ)) ≤ 51 / 20 := by
    have hdiv : ((42 / 5 : ℝ) / ((9 : ℕ) : ℝ)) = (14 : ℝ) / 15 := by norm_num
    rw [hdiv]
    exact exp_41_div_45_le_five_halves.2
  have hpow : (51 / 20 : ℝ) ^ 9 ≤ (Real.sqrt ((1200 : ℕ) + 1) + Real.sqrt (1200 : ℕ)) ^ 2 := by
    have h4 := four_mul_add_one_le_arGrowthBase 1200
    unfold arGrowthBase at h4
    norm_num at h4 ⊢
    linarith
  have hL := log_growthBase_ge_of_exp_div_pow_le 1200 9 (by decide) (by norm_num) hexp hpow
  have hlt := arPntFreeExponent_lt_of_log_growthBase_ge (a := 1200) (by decide) (by norm_num) hL
  linarith [show (1 : ℝ) + (42 / 5 + 1092 / 1000) / (42 / 5 - 1092 / 1000) <
      23 / 10 by norm_num]

/-- **Concrete PNT-Free Corollary (`a = 1200`): `¬ LiouvilleWith (23 / 10) (Real.log (1201 / 1200))`.** -/
theorem alladi_robinson_not_liouvilleWith_23_div_10_log_1201_div_1200 :
    ¬ LiouvilleWith ((23 : ℝ) / 10) (Real.log (1201 / 1200)) := by
  have h := alladi_robinson_not_liouvilleWith_log_succ_div 1200 (by decide) ((23 : ℝ) / 10)
    arPntFreeExponent_1200_lt_23_div_10
  have heq : (((1200 : ℕ) : ℝ) + 1) / ((1200 : ℕ) : ℝ) = 1201 / 1200 := by norm_num
  rwa [heq] at h

/-! ## Section 7: O3 Hypothesis-Necessity, `log 3` 1D Divergence & Kernel Sharpness Witnesses -/

/-- **O3 Boundary Necessity Witness (`a = 0` and `log 1 = 0 ∈ ℚ`):**
When `a = 0`, `(((a : ℝ) + 1) / a) = 0` so `Real.log (((0 : ℝ) + 1) / 0) = 0 ∈ ℚ`, and
`Real.log 1 = 0 ∈ ℚ`, proving that the hypothesis `1 ≤ a` cannot be dropped in
`alladi_robinson_irrational_log_succ_div`. -/
theorem o3_ar_zero_and_log_one_not_irrational :
    Real.log (((0 : ℕ) + 1 : ℝ) / (0 : ℕ)) = 0 ∧
    Real.log 1 = 0 ∧
    ¬ Irrational (Real.log (((0 : ℕ) + 1 : ℝ) / (0 : ℕ))) ∧
    ¬ Irrational (Real.log 1) := by
  refine ⟨by simp, Real.log_one, ?_, ?_⟩
  · simp
  · rw [Real.log_one]; exact not_irrational_zero

/-- Complete `ℕ` characterization: `Irrational (Real.log (((a : ℝ) + 1) / a)) ↔ 1 ≤ a`. -/
theorem alladi_robinson_irrational_log_succ_div_iff (a : ℕ) :
    Irrational (Real.log (((a : ℝ) + 1) / a)) ↔ 1 ≤ a := by
  constructor
  · intro hirr
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact False.elim (o3_ar_zero_and_log_one_not_irrational.2.2.1 hirr)
    · exact hpos
  · exact alladi_robinson_irrational_log_succ_div a

/-- **O3 `log 3` 1D `(1 + 2x)` Factor-of-`2` Divergence Witness:**
For `log 3 = log((1 + 2) / 1)`, the 1D shifted-Legendre integral `∫_0^1 P_n(x) / (1 + 2x) dx`
has kernel maximum `max_{x ∈ [0,1]} 2x(1 - x) / (1 + 2x) = (√3 - 1)^2 / 2 = 2 - √3`, while
clearing `(2x)^k / (1 + 2x)` introduces an extra `2^n` factor alongside `lcmUpto n`.
Even under the Prime Number Theorem (`lcmUpto n ≈ e^n`), the asymptotic decay product is
`2 * e * (2 - √3) ≈ 1.4567 > 1` (and with `149 / 50`, `2 * (149 / 50) * (2 - √3) ≈ 1.5970 > 1`),
contrasting why `log((a + 1) / a)` (step size `1`, zero extra `b^n` denominator) converges
uniformly for ALL `a ≥ 1` while 1D shifted Legendre for `log 3` diverges! -/
theorem o3_log3_1d_factor_two_diverges :
    (1 : ℝ) < (2 : ℝ) * Real.exp 1 * (2 - Real.sqrt 3) ∧
    (1 : ℝ) < (2 : ℝ) * ((149 : ℝ) / 50) * (2 - Real.sqrt 3) := by
  have hs3 : Real.sqrt 3 < (7 : ℝ) / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor <;> nlinarith

/-- **O3 Kernel Sharpness Witness (`∀ a ≥ 1`):**
For every `a ≥ 1`, the interior saddle point `x₀ = √(a(a + 1)) - a ∈ (0, 1)` attains exact
equality `x₀ * (1 - x₀) = ((√(a + 1) - √a)^2) * (a + x₀)`, so no constant
`c < (√(a + 1) - √a)^2` can upper-bound `x * (1 - x) / (a + x)` on `[0, 1]`. -/
theorem o3_ar_kernel_sharp_at_saddle (a : ℕ) (ha : 1 ≤ a) :
    let x₀ : ℝ := Real.sqrt ((a : ℝ) * ((a : ℝ) + 1)) - (a : ℝ)
    0 < x₀ ∧ x₀ < 1 ∧
      x₀ * (1 - x₀) = ((Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) * ((a : ℝ) + x₀) ∧
      ∀ c : ℝ, c < (Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2 →
        ¬ (∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * (1 - x) ≤ c * ((a : ℝ) + x)) := by
  intro x₀
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hx0 : 0 < x₀ := by
    simp only [x₀]
    have hlt : (a : ℝ) < Real.sqrt ((a : ℝ) * ((a : ℝ) + 1)) := by
      rw [Real.lt_sqrt (by linarith)]
      nlinarith
    linarith
  have hx1 : x₀ < 1 := by
    simp only [x₀]
    have hlt : Real.sqrt ((a : ℝ) * ((a : ℝ) + 1)) < (a : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith
  have heq :
      x₀ * (1 - x₀) = ((Real.sqrt ((a : ℝ) + 1) - Real.sqrt (a : ℝ)) ^ 2) * ((a : ℝ) + x₀) := by
    have hsos := ar_kernel_sos_identity a x₀
    simp only [x₀, sub_self, sq, mul_zero] at hsos
    simp only [x₀]
    linarith
  refine ⟨hx0, hx1, heq, fun c hc hall => ?_⟩
  have hle := hall x₀ hx0.le hx1.le
  rw [heq] at hle
  have hden : 0 < (a : ℝ) + x₀ := by linarith
  nlinarith

/-- **Master Summary Package for `PiTower.UniformAlladiRobinsonRatLogs` (`R5.11a`):**
Bundles the exact Padé identity, window-free `lcmUpto n` clearing, O2 uniform irrationality,
O2 uniform PNT-free `¬ LiouvilleWith` measure, convergence of the PNT-free exponent to Roth's
`2`, concrete measures at `a = 1, 2, 3, 100, 1000, 1200`, and O3 witnesses. -/
theorem uniform_alladi_robinson_master_package :
    (∀ a : ℕ, 1 ≤ a → ∀ n : ℕ,
      (arQ a n : ℝ) * Real.log (((a : ℝ) + 1) / a) - (arP a n : ℝ) = arInt a n) ∧
    (∀ a n : ℕ, ∃ m : ℤ, (lcmUpto n : ℚ) * arP a n = m) ∧
    (∀ a : ℕ, Irrational (Real.log (((a : ℝ) + 1) / a)) ↔ 1 ≤ a) ∧
    (∀ a : ℕ, 1 ≤ a → ∀ μ : ℝ, arPntFreeExponent a < μ →
      ¬ LiouvilleWith μ (Real.log (((a : ℝ) + 1) / a))) ∧
    Tendsto arPntFreeExponent atTop (nhds 2) ∧
    ¬ LiouvilleWith ((53 : ℝ) / 10) (Real.log 2) ∧
    ¬ LiouvilleWith ((385 : ℝ) / 100) (Real.log (3 / 2)) ∧
    ¬ LiouvilleWith ((345 : ℝ) / 100) (Real.log (4 / 3)) ∧
    ¬ LiouvilleWith ((5 : ℝ) / 2) (Real.log (101 / 100)) ∧
    ¬ LiouvilleWith ((231 : ℝ) / 100) (Real.log (1001 / 1000)) ∧
    ¬ LiouvilleWith ((23 : ℝ) / 10) (Real.log (1201 / 1200)) ∧
    (1 : ℝ) < (2 : ℝ) * Real.exp 1 * (2 - Real.sqrt 3) :=
  ⟨ar_pade_identity,
   exists_int_lcmUpto_mul_arP,
   alladi_robinson_irrational_log_succ_div_iff,
   alladi_robinson_not_liouvilleWith_log_succ_div,
   tendsto_arPntFreeExponent_atTop,
   alladi_robinson_not_liouvilleWith_53_div_10_log_two,
   alladi_robinson_not_liouvilleWith_385_div_100_log_three_halves,
   alladi_robinson_not_liouvilleWith_345_div_100_log_four_thirds,
   alladi_robinson_not_liouvilleWith_five_halves_log_101_div_100,
   alladi_robinson_not_liouvilleWith_231_div_100_log_1001_div_1000,
   alladi_robinson_not_liouvilleWith_23_div_10_log_1201_div_1200,
   o3_log3_1d_factor_two_diverges.1⟩

end PiTower.UniformAlladiRobinsonRatLogs
