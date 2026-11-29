import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Derivative
import PiTower.Verified.ChebyshevSubThreeLcm
import PiTower.Verified.RiemannZetaThreeAndDstepMeasure

/-!
# Window-Free `SZZB(2,1,2)` PNT-Free, `irrational_pi`-Free & `hasSum_zeta_two`-Free `¬ LiouvilleWith 11 Real.pi`
(`PiTower.Verified.SzzbPiMeasurePntFree`)

Clean-room, 100% unconditional, Prime-Number-Theorem-free, `Real.irrational_pi`-free,
`HermiteLindemann`-free, and `hasSum_zeta_two`-free Lean 4 formalization of Salikhov–Zeilberger–
Zudilin–Bai's window-free (`W = 0`) rational integral `SZZB(2, 1, 2)` (`P = 5, u₀ = 1, v₀ = 2`):

$$R_n(t) := \frac{5 \, t^{2n} (t^4 + 6 t^2 + 25)^n}{(25 - t^2)^{2n+1}}, \qquad
  I_n := \frac{1}{i} \int_{-1 - 2i}^{-1 + 2i} R_n(t) \, dt = a_n + b_n \pi.$$

1. **Exact `u = (5 + t)/10` Partial Fractions, `Complex.slitPlane` Global Antiderivative &
   1D-FTC Contour Deformation:**
   - Under `t = 10 u - 5` (`w = u(1 - u) = (25 - t^2)/100`),
     `10 * R_n(10 u - 5) = (1/2) * P_w(w)^n / w^{2n+1}` with `P_w(w) = (1 - 4 w)(2 - 14 w + 25 w^2)`.
   - On the open strip `{t : ℂ | -5 < t.re ∧ t.re < 5}`, both `u(t)` and `1 - u(t)` lie in
     `Complex.slitPlane`, yielding an explicit global `HasDerivAt` antiderivative `szzbAntideriv n`
     via `Complex.hasDerivAt_log` and rational powers.
   - By 1D `intervalIntegral.integral_eq_sub_of_hasDerivAt` (zero 2D Cauchy theorem needed!), both
     the straight segment `γ₀(y) = -1 + i y` and the rightward parabola `γ₁(y) = -y²/4 + i y`
     (`y ∈ [-2, 2]`, `Re(γ(y)) ∈ [-1, 0] ⊂ (-5, 5)`) evaluate to the exact same real linear form
     `szzbI n = a_n + b_n * Real.pi`, where the `π` term comes from the Machin/argument identity
     `(2 + i)(3 + i) = 5(1 + i) ⇒ arg((2+i)/5) + arg((3+i)/5) = π/4`.
2. **Exact Window-Free Denominator Clearing (`lcmUpto (2n) * a_n ∈ ℤ` & `4 * b_n ∈ ℤ`):**
   - Quotient part in `s = 25 - t^2` integrates to Gaussian-integer powers `(-1 + 2i)^{r+1}` over
     `r + 1 ≤ 2n`.
   - Polar part at `u₁ = (2+i)/5` has `1/u₁ = 2 - i ∈ ℤ[i]`.
   - Polar part at `1 - u₁ = (3-i)/5` has `1/(1-u₁) = (3+i)/2 = (1+i)(2-i)/2`, where
     `2^{⌊j/2⌋} ∣ (1+i)^j` in `ℤ[i]` pairs with the exact `PowerSeries ℤ` divisibility
     `2^{⌈j/2⌉} ∣ szzbPoleCoeff n (j + 1)` from `(2 - 6 u + 5 u^2)^n`, clearing `2^j` completely!
3. **Degree-9 `w`-Coordinate Creative Telescoping & Pure `PowerSeries ℤ` Recurrence:**
   - A single degree-9 integer polynomial identity in `w = u(1-u)` proves both
     `∑_{k=0}^3 c_k(n) R_{n+k}(t) = d/dt (szzbCert n t)` (whose endpoint values vanish because
     `2 - 14 w + 25 w^2 = 0` at `t = -1 ± 2i`, giving `∑ c_k I_{n+k} = 0`) AND the exact
     `PowerSeries ℤ` identity `∑_{k=0}^3 c_k(n) szzbFourB (n + k) = 0` (via
     `coeff M (X * d⁄dX F - M • F) = 0`), hence `∑_{k=0}^3 c_k(n) a_{n+k} = 0` WITHOUT using
     `Irrational Real.pi`!
   - Since `c_0(n) < 0` for all `n : ℕ` and `I_0 = π / 4 > 0`, backward induction proves
     `I_m ≠ 0` infinitely often without `Real.irrational_pi`!
4. **Elementary `|4 b_n| ≤ 226^n`, 2-Interval Bernstein Contour Decay & `¬ LiouvilleWith 11 Real.pi`:**
   - Triangle inequality on `szzbFourB n = ∑_{m=0}^{2n} d_{n,m} C(4n - 2m, 2n - m)` gives
     `|4 b_n| ≤ 226^n`.
   - Two-interval exact nonnegative Bernstein certificates prove
     `|t² P₄| / |Q₂|² ≤ 21 / 400` on `γ₁` (splitting `y² ∈ [0, 4]` at `12 / 5`) and
     `|t² P₄| / |Q₂|² ≤ 391 / 5000` on `γ₀` (splitting `y² ∈ [0, 4]` at `4 / 3`).
   - Feeding `ChebyshevSubThreeLcm` (`lcmUpto (2n) ≤ C * (149/50)^{2n}`) into
     `RiemannZetaThreeAndDstepMeasure.dstep_not_liouvilleWith` (`d = 3`) yields:
     * `szzb_not_liouvilleWith_11_pi : ¬ LiouvilleWith 11 Real.pi` (`1 + σ / τ ≈ 10.965 < 11`),
     * `szzb_straight_not_liouvilleWith_22_pi : ¬ LiouvilleWith 22 Real.pi` (`≈ 21.855 < 22`),
     * `szzb_irrational_pi : Irrational Real.pi`, and `szzb_not_liouville_pi : ¬ Liouville Real.pi`.

## O5 Novelty & Literature Check (`2026-11-29`)
- **Novelty tag:** `re-formalization` as a mathematical bound on `μ(π)` (prior records:
  Mahler 1953 `42`, Mignotte 1974 `20`, Hata 1993 `8.02`, Salikhov 2008 `7.61`,
  Zeilberger–Zudilin 2020 `7.10`), and **`first formalization`** in Lean 4 of a sub-`11`
  irrationality measure for `π` (`¬ LiouvilleWith 11 Real.pi`) — achieved completely PNT-free,
  `irrational_pi`-free, and `hasSum_zeta_two`-free.
- **Evidence class:** `Lean kernel`
- **External / Human Gate:** `no`
-/

namespace PiTower.SzzbPiMeasurePntFree

open Finset Filter MeasureTheory Complex
open scoped Polynomial PowerSeries ComplexConjugate
open PiTower.ArcsinDenominatorAndS6
open PiTower.HolonomyCauchyAndVandermonde
open PiTower.ChebyshevLcmBound
open PiTower.ChebyshevSubThreeLcm
open PiTower.RiemannZetaThreeAndDstepMeasure

/-! ## Section 1: Core Rational Integrand & `t ↔ u ↔ w` Algebraic Identities -/

/-- The quartic numerator factor `P₄(t) = t⁴ + 6 t² + 25` (vanishing at `t = ±1 ± 2i`). -/
def szzbP4 (t : ℂ) : ℂ := t ^ 4 + 6 * t ^ 2 + 25

/-- The quadratic denominator factor `Q₂(t) = 25 - t² = (5 - t)(5 + t)`. -/
def szzbQ2 (t : ℂ) : ℂ := 25 - t ^ 2

/-- The window-free `SZZB(2,1,2)` rational integrand `R_n(t) = 5 t^{2n} (t⁴ + 6 t² + 25)^n / (25 - t²)^{2n+1}`. -/
noncomputable def szzbR (n : ℕ) (t : ℂ) : ℂ :=
  5 * (t ^ 2 * szzbP4 t) ^ n / (szzbQ2 t) ^ (2 * n + 1)

/-- The `w`-polynomial `P_w(w) = (1 - 4 w)(2 - 14 w + 25 w²)` over `ℤ[X]`. -/
noncomputable def szzbPwPoly : Polynomial ℤ :=
  (1 - 4 * Polynomial.X) * (2 - 14 * Polynomial.X + 25 * Polynomial.X ^ 2)

/-- The `u`-polynomial `P_u(u) = (2u - 1)² (5u² - 4u + 1)(5u² - 6u + 2)` over `ℤ[X]`. -/
noncomputable def szzbPuPoly : Polynomial ℤ :=
  (2 * Polynomial.X - 1) ^ 2 * (5 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1) *
    (5 * Polynomial.X ^ 2 - 6 * Polynomial.X + 2)

/-- The `s`-polynomial `P_s(s) = 20000 - 2200 s + 81 s² - s³` (`s = 25 - t²`) over `ℤ[X]`. -/
noncomputable def szzbPsPoly : Polynomial ℤ :=
  Polynomial.C 20000 - Polynomial.C 2200 * Polynomial.X +
    Polynomial.C 81 * Polynomial.X ^ 2 - Polynomial.X ^ 3

/-- The 2-adic divisibility factor `2 - 6 u + 5 u²` in `ℤ[X]`. -/
noncomputable def szzbTwoAdicFactor : Polynomial ℤ :=
  2 - 6 * Polynomial.X + 5 * Polynomial.X ^ 2

/-- The complementary factor `(2u - 1)² (5u² - 4u + 1)` in `ℤ[X]`. -/
noncomputable def szzbOtherFactor : Polynomial ℤ :=
  (2 * Polynomial.X - 1) ^ 2 * (5 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1)

theorem szzbPuPoly_eq_mul_twoAdic :
    szzbPuPoly = szzbTwoAdicFactor * szzbOtherFactor := by
  unfold szzbPuPoly szzbTwoAdicFactor szzbOtherFactor
  ring

/-- `szzbPwPoly` in expanded monomial form. -/
theorem szzbPwPoly_expanded :
    szzbPwPoly = 2 - 22 * Polynomial.X + 81 * Polynomial.X ^ 2 - 100 * Polynomial.X ^ 3 := by
  unfold szzbPwPoly
  ring

theorem szzbPuPoly_eq_comp_szzbPwPoly :
    szzbPuPoly = szzbPwPoly.comp (Polynomial.X * (1 - Polynomial.X)) := by
  rw [szzbPwPoly_expanded]
  unfold szzbPuPoly
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.pow_comp]
  ring

theorem szzbPsPoly_comp_100X :
    szzbPsPoly.comp (100 * Polynomial.X) = 10000 * szzbPwPoly := by
  rw [szzbPwPoly_expanded]
  unfold szzbPsPoly
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp]
  norm_num [Polynomial.C_eq_natCast]
  ring

theorem szzbPsPoly_eval_Q2 (t : ℂ) :
    Polynomial.aeval (szzbQ2 t) szzbPsPoly = t ^ 2 * szzbP4 t := by
  unfold szzbPsPoly szzbQ2 szzbP4
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
  ring

theorem szzbPsPoly_natDegree_le : szzbPsPoly.natDegree ≤ 3 := by
  unfold szzbPsPoly
  compute_degree!

theorem szzbPwPoly_natDegree_le : szzbPwPoly.natDegree ≤ 3 := by
  rw [szzbPwPoly_expanded]
  compute_degree!

theorem coeff_comp_C_mul_X_int (p : Polynomial ℤ) (a : ℤ) (m : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff m = p.coeff m * a ^ m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← mul_assoc, ← map_pow, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : k = m
    · subst h; simp
    · simp [h]

theorem szzbPsPoly_pow_coeff_mul_100_pow (n m : ℕ) :
    (szzbPsPoly ^ n).coeff m * 100 ^ m = 100 ^ (2 * n) * (szzbPwPoly ^ n).coeff m := by
  have hcomp : (szzbPsPoly ^ n).comp (100 * Polynomial.X) = 100 ^ (2 * n) * szzbPwPoly ^ n := by
    rw [Polynomial.pow_comp, szzbPsPoly_comp_100X, mul_pow]
    have h100 : (10000 : Polynomial ℤ) ^ n = 100 ^ (2 * n) := by
      rw [pow_mul]
      norm_num
    rw [h100]
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff m) hcomp
  have hlhs : ((szzbPsPoly ^ n).comp (100 * Polynomial.X)).coeff m =
      (szzbPsPoly ^ n).coeff m * 100 ^ m := by
    have h100X : (100 * Polynomial.X : Polynomial ℤ) = Polynomial.C 100 * Polynomial.X := by
      simp
    rw [h100X, coeff_comp_C_mul_X_int]
  have hrhs : (100 ^ (2 * n) * szzbPwPoly ^ n).coeff m =
      100 ^ (2 * n) * (szzbPwPoly ^ n).coeff m := by
    have hC : (100 : Polynomial ℤ) ^ (2 * n) = Polynomial.C (100 ^ (2 * n)) := by simp
    rw [hC, Polynomial.coeff_C_mul]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

theorem szzbPsPoly_pow_coeff_eq (n m : ℕ) (hm : m ≤ 2 * n) :
    (szzbPsPoly ^ n).coeff m = 100 ^ (2 * n - m) * (szzbPwPoly ^ n).coeff m := by
  have h := szzbPsPoly_pow_coeff_mul_100_pow n m
  have hsplit : (100 : ℤ) ^ (2 * n) = 100 ^ (2 * n - m) * 100 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hsplit] at h
  have h0 : (100 : ℤ) ^ m ≠ 0 := by positivity
  exact mul_right_cancel₀ h0 (by linarith)

/-! ## Section 2: Binomial Partial Fractions & Exact `R_n(t)` Decomposition -/

/-- Two-parameter binomial partial fraction identity:
`1 / (u^a (1 - u)^b) = ∑_{k=1}^a C(a+b-1-k, b-1) / u^k + ∑_{k=1}^b C(a+b-1-k, a-1) / (1 - u)^k`. -/
theorem inv_pow_mul_one_sub_pow_pf :
    ∀ s a b : ℕ, a + b = s → 1 ≤ a → 1 ≤ b → ∀ u : ℂ, u ≠ 0 → 1 - u ≠ 0 →
      1 / (u ^ a * (1 - u) ^ b) =
        (∑ k ∈ Finset.Icc 1 a, (Nat.choose (a + b - 1 - k) (b - 1) : ℂ) / u ^ k) +
        (∑ k ∈ Finset.Icc 1 b, (Nat.choose (a + b - 1 - k) (a - 1) : ℂ) / (1 - u) ^ k) := by
  intro s
  induction s with
  | zero =>
    intro a b h ha
    omega
  | succ s ih =>
    intro a b hab ha hb u hu hu1
    rcases a with _ | a
    · omega
    rcases b with _ | b
    · omega
    -- Now a+1 ≥ 1 and b+1 ≥ 1
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0
        simp only [Nat.reduceAdd, pow_one, Finset.Icc_self, Finset.sum_singleton,
          Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
        field_simp
        ring
      · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
        have hstep : 1 / (u ^ 1 * (1 - u) ^ (b + 1)) =
            1 / (u ^ 1 * (1 - u) ^ b) + 1 / (1 - u) ^ (b + 1) := by
          field_simp
          ring
        rw [hstep, ih 1 b (by omega) le_rfl hb1 u hu hu1]
        have hIcc : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right,
          Nat.cast_one]
        have hchoose1 : Nat.choose (0 + 1 + (b + 1) - 1 - 1) ((b + 1) - 1) = 1 := by
          have : 0 + 1 + (b + 1) - 1 - 1 = b := by omega
          rw [this]
          simp
        have hchoose2 : Nat.choose (1 + b - 1 - 1) (b - 1) = 1 := by
          have : 1 + b - 1 - 1 = b - 1 := by omega
          rw [this, Nat.choose_self]
        rw [hchoose1, hchoose2]
        simp only [Nat.cast_one]
        ring
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
        have hstep : 1 / (u ^ (a + 1) * (1 - u) ^ 1) =
            1 / (u ^ a * (1 - u) ^ 1) + 1 / u ^ (a + 1) := by
          field_simp
          ring
        rw [hstep, ih a 1 (by omega) ha1 le_rfl u hu hu1]
        have hIcc : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right,
          Nat.cast_one]
        have hchoose1 : Nat.choose ((a + 1) + (0 + 1) - 1 - 1) ((a + 1) - 1) = 1 := by
          have : (a + 1) + (0 + 1) - 1 - 1 = a := by omega
          rw [this]
          simp
        have hchoose2 : Nat.choose (a + 1 - 1 - 1) (a - 1) = 1 := by
          have : a + 1 - 1 - 1 = a - 1 := by omega
          rw [this, Nat.choose_self]
        rw [hchoose1, hchoose2]
        simp only [Nat.cast_one]
        ring
      · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
        have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
        have hstep : 1 / (u ^ (a + 1) * (1 - u) ^ (b + 1)) =
            1 / (u ^ a * (1 - u) ^ (b + 1)) + 1 / (u ^ (a + 1) * (1 - u) ^ b) := by
          field_simp
          ring
        rw [hstep, ih a (b + 1) (by omega) ha1 (by omega) u hu hu1,
          ih (a + 1) b (by omega) (by omega) hb1 u hu hu1]
        have hIccA : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hIccB : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hA : (∑ k ∈ Finset.Icc 1 a, (Nat.choose (a + (b + 1) - 1 - k) ((b + 1) - 1) : ℂ) / u ^ k) +
            (∑ k ∈ Finset.Icc 1 (a + 1), (Nat.choose ((a + 1) + b - 1 - k) (b - 1) : ℂ) / u ^ k) =
            ∑ k ∈ Finset.Icc 1 (a + 1), (Nat.choose ((a + 1) + (b + 1) - 1 - k) ((b + 1) - 1) : ℂ) / u ^ k := by
          rw [hIccA, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have htop : (Nat.choose ((a + 1) + b - 1 - (a + 1)) (b - 1) : ℂ) =
              (Nat.choose ((a + 1) + (b + 1) - 1 - (a + 1)) ((b + 1) - 1) : ℂ) := by
            have h1 : (a + 1) + b - 1 - (a + 1) = b - 1 := by omega
            have h2 : (a + 1) + (b + 1) - 1 - (a + 1) = (b + 1) - 1 := by omega
            rw [h1, h2, Nat.choose_self, Nat.choose_self]
          rw [htop]
          have hrest : (∑ k ∈ Finset.Icc 1 a, (Nat.choose (a + (b + 1) - 1 - k) ((b + 1) - 1) : ℂ) / u ^ k) +
              (∑ k ∈ Finset.Icc 1 a, (Nat.choose ((a + 1) + b - 1 - k) (b - 1) : ℂ) / u ^ k) =
              ∑ k ∈ Finset.Icc 1 a, (Nat.choose ((a + 1) + (b + 1) - 1 - k) ((b + 1) - 1) : ℂ) / u ^ k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            rw [← add_div]
            congr 1
            have hN : (a + 1) + (b + 1) - 1 - k = (a + b - k) + 1 := by omega
            have h1 : a + (b + 1) - 1 - k = a + b - k := by omega
            have h2 : (a + 1) + b - 1 - k = a + b - k := by omega
            have hb_eq : (b + 1) - 1 = (b - 1) + 1 := by omega
            rw [hN, h1, h2, hb_eq, Nat.choose_succ_succ]
            push_cast
            ring
          linear_combination hrest
        have hB : (∑ k ∈ Finset.Icc 1 (b + 1), (Nat.choose (a + (b + 1) - 1 - k) (a - 1) : ℂ) / (1 - u) ^ k) +
            (∑ k ∈ Finset.Icc 1 b, (Nat.choose ((a + 1) + b - 1 - k) ((a + 1) - 1) : ℂ) / (1 - u) ^ k) =
            ∑ k ∈ Finset.Icc 1 (b + 1), (Nat.choose ((a + 1) + (b + 1) - 1 - k) ((a + 1) - 1) : ℂ) / (1 - u) ^ k := by
          rw [hIccB, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have htop : (Nat.choose (a + (b + 1) - 1 - (b + 1)) (a - 1) : ℂ) =
              (Nat.choose ((a + 1) + (b + 1) - 1 - (b + 1)) ((a + 1) - 1) : ℂ) := by
            have h1 : a + (b + 1) - 1 - (b + 1) = a - 1 := by omega
            have h2 : (a + 1) + (b + 1) - 1 - (b + 1) = (a + 1) - 1 := by omega
            rw [h1, h2, Nat.choose_self, Nat.choose_self]
          rw [htop]
          have hrest : (∑ k ∈ Finset.Icc 1 b, (Nat.choose (a + (b + 1) - 1 - k) (a - 1) : ℂ) / (1 - u) ^ k) +
              (∑ k ∈ Finset.Icc 1 b, (Nat.choose ((a + 1) + b - 1 - k) ((a + 1) - 1) : ℂ) / (1 - u) ^ k) =
              ∑ k ∈ Finset.Icc 1 b, (Nat.choose ((a + 1) + (b + 1) - 1 - k) ((a + 1) - 1) : ℂ) / (1 - u) ^ k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            rw [← add_div]
            congr 1
            have hN : (a + 1) + (b + 1) - 1 - k = (a + b - k) + 1 := by omega
            have h1 : a + (b + 1) - 1 - k = a + b - k := by omega
            have h2 : (a + 1) + b - 1 - k = a + b - k := by omega
            have ha_eq : (a + 1) - 1 = (a - 1) + 1 := by omega
            rw [hN, h1, h2, ha_eq, Nat.choose_succ_succ]
            push_cast
            ring
          linear_combination hrest
        linear_combination hA + hB

/-- Symmetric `a = b = M` specialization of `inv_pow_mul_one_sub_pow_pf`. -/
theorem inv_mul_one_sub_pow_pf (M : ℕ) (hM : 1 ≤ M) (u : ℂ)
    (hu : u ≠ 0) (hu1 : 1 - u ≠ 0) :
    1 / (u * (1 - u)) ^ M =
      ∑ k ∈ Finset.Icc 1 M,
        (Nat.choose (2 * M - 1 - k) (M - 1) : ℂ) * (1 / u ^ k + 1 / (1 - u) ^ k) := by
  have h := inv_pow_mul_one_sub_pow_pf (M + M) M M rfl hM hM u hu hu1
  rw [mul_pow]
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2M : M + M = 2 * M := by omega
  rw [h2M]
  ring

/-- The integer quotient polynomial `Q_n(t) = ∑_{j < n} 5 * [s^{2n+1+j}] P_s(s)^n * (25 - t²)^j ∈ ℤ[t]`. -/
noncomputable def szzbQuotPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range n,
    Polynomial.C (5 * (szzbPsPoly ^ n).coeff (2 * n + 1 + j)) *
      (Polynomial.C 25 - Polynomial.X ^ 2) ^ j

/-- The integer polar coefficients `c_{n, k} = ∑_{m=0}^{2n+1-k} ([w^m] P_w^n) * C(4n+1-2m-k, 2n-m)`
for `1 ≤ k ≤ 2n + 1`. -/
noncomputable def szzbPoleCoeff (n k : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (2 * n + 2 - k),
    (szzbPwPoly ^ n).coeff m * (Nat.choose (4 * n + 1 - 2 * m - k) (2 * n - m) : ℤ)

/-- `szzbFourB n = 4 * b_n = szzbPoleCoeff n 1 = ∑_{m=0}^{2n} ([w^m] P_w^n) * C(4n - 2m, 2n - m)`. -/
noncomputable def szzbFourB (n : ℕ) : ℤ := szzbPoleCoeff n 1

theorem szzbFourB_eq_sum (n : ℕ) :
    szzbFourB n = ∑ m ∈ Finset.range (2 * n + 1),
      (szzbPwPoly ^ n).coeff m * (Nat.choose (4 * n - 2 * m) (2 * n - m) : ℤ) := by
  unfold szzbFourB szzbPoleCoeff
  have h1 : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  rw [h1]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2 : 4 * n + 1 - 2 * m - 1 = 4 * n - 2 * m := by omega
  rw [h2]

theorem szzbQuotPoly_natDegree_lt (n : ℕ) (hn : 1 ≤ n) :
    (szzbQuotPoly n).natDegree < 2 * n := by
  have hle : (szzbQuotPoly n).natDegree ≤ 2 * n - 1 := by
    unfold szzbQuotPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hdeg : (Polynomial.C (5 * (szzbPsPoly ^ n).coeff (2 * n + 1 + j)) *
        (Polynomial.C 25 - Polynomial.X ^ 2) ^ j).natDegree ≤ 2 * j := by
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_pow_le) ?_
      have h2 : (Polynomial.C (25 : ℤ) - Polynomial.X ^ 2).natDegree ≤ 2 := by compute_degree!
      nlinarith
    omega
  omega

theorem szzbQuotPoly_zero : szzbQuotPoly 0 = 0 := by
  simp [szzbQuotPoly]

/-- Exact partial-fraction decomposition of `szzbR n t` for any `t : ℂ` with `t ≠ ±5` (`Q₂(t) ≠ 0`). -/
theorem szzbR_eq_quot_add_polar (n : ℕ) (t : ℂ) (hQ : szzbQ2 t ≠ 0) :
    let u : ℂ := (5 + t) / 10
    szzbR n t =
      Polynomial.aeval t (szzbQuotPoly n) +
        (1 / 20 : ℂ) * ∑ k ∈ Finset.Icc 1 (2 * n + 1),
          (szzbPoleCoeff n k : ℂ) * (1 / u ^ k + 1 / (1 - u) ^ k) := by
  intro u
  have hQ_eq : szzbQ2 t = 100 * (u * (1 - u)) := by
    simp only [szzbQ2, u]
    ring
  have hu : u ≠ 0 := by
    intro h0
    apply hQ
    rw [hQ_eq, h0, zero_mul, mul_zero]
  have hu1 : 1 - u ≠ 0 := by
    intro h0
    apply hQ
    rw [hQ_eq, h0, mul_zero, mul_zero]
  -- Expand (szzbPsPoly ^ n) at s = szzbQ2 t
  have hdeg : (szzbPsPoly ^ n).natDegree ≤ 3 * n := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    calc n * szzbPsPoly.natDegree ≤ n * 3 := Nat.mul_le_mul_left n szzbPsPoly_natDegree_le
      _ = 3 * n := Nat.mul_comm n 3
  have hexp : (t ^ 2 * szzbP4 t) ^ n =
      ∑ m ∈ Finset.range (3 * n + 1),
        ((szzbPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m := by
    rw [← szzbPsPoly_eval_Q2 t, ← map_pow]
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  -- Split range (3n + 1) into range (2n + 1) and Ico (2n + 1) (3n + 1)
  have hsplit : (∑ m ∈ Finset.range (3 * n + 1),
        ((szzbPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) =
      (∑ m ∈ Finset.range (2 * n + 1),
        ((szzbPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) +
      (∑ j ∈ Finset.range n,
        ((szzbPsPoly ^ n).coeff (2 * n + 1 + j) : ℂ) * (szzbQ2 t) ^ (2 * n + 1 + j)) := by
    have h1 : 2 * n + 1 + n = 3 * n + 1 := by omega
    rw [← h1, Finset.sum_range_add]
  unfold szzbR
  rw [hexp, hsplit, mul_add, add_div]
  -- Identify the second summand with Polynomial.aeval t (szzbQuotPoly n)
  have hquot : 5 * (∑ j ∈ Finset.range n,
        ((szzbPsPoly ^ n).coeff (2 * n + 1 + j) : ℂ) * (szzbQ2 t) ^ (2 * n + 1 + j)) /
        (szzbQ2 t) ^ (2 * n + 1) =
      Polynomial.aeval t (szzbQuotPoly n) := by
    rw [Finset.mul_sum, Finset.sum_div]
    unfold szzbQuotPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hQp : (szzbQ2 t) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hQ
    rw [pow_add]
    have hcancel : 5 * (((szzbPsPoly ^ n).coeff (2 * n + 1 + j) : ℂ) *
          ((szzbQ2 t) ^ (2 * n + 1) * (szzbQ2 t) ^ j)) / (szzbQ2 t) ^ (2 * n + 1) =
        5 * ((szzbPsPoly ^ n).coeff (2 * n + 1 + j) : ℂ) * (szzbQ2 t) ^ j := by
      field_simp [hQp]
    rw [hcancel]
    simp [szzbQ2, map_ofNat]
  -- Identify the first summand with the polar sum
  have hpol : 5 * (∑ m ∈ Finset.range (2 * n + 1),
        ((szzbPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) /
        (szzbQ2 t) ^ (2 * n + 1) =
      (1 / 20 : ℂ) * ∑ k ∈ Finset.Icc 1 (2 * n + 1),
        (szzbPoleCoeff n k : ℂ) * (1 / u ^ k + 1 / (1 - u) ^ k) := by
    rw [Finset.mul_sum, Finset.sum_div]
    have hterm : ∀ m ∈ Finset.range (2 * n + 1),
        5 * (((szzbPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) / (szzbQ2 t) ^ (2 * n + 1) =
        (1 / 20 : ℂ) * (((szzbPwPoly ^ n).coeff m : ℂ) *
          (1 / (u * (1 - u)) ^ (2 * n + 1 - m))) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hmle : m ≤ 2 * n := by omega
      have hcoeff : ((szzbPsPoly ^ n).coeff m : ℂ) =
          (100 : ℂ) ^ (2 * n - m) * ((szzbPwPoly ^ n).coeff m : ℂ) := by
        exact_mod_cast szzbPsPoly_pow_coeff_eq n m hmle
      rw [hcoeff]
      have hQm : (szzbQ2 t) ^ m ≠ 0 := pow_ne_zero _ hQ
      have hpow_split : (szzbQ2 t) ^ (2 * n + 1) =
          (szzbQ2 t) ^ m * (szzbQ2 t) ^ (2 * n + 1 - m) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow_split]
      have hcancel : 5 * ((100 : ℂ) ^ (2 * n - m) * ((szzbPwPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) /
            ((szzbQ2 t) ^ m * (szzbQ2 t) ^ (2 * n + 1 - m)) =
          5 * ((100 : ℂ) ^ (2 * n - m) * ((szzbPwPoly ^ n).coeff m : ℂ)) /
            (szzbQ2 t) ^ (2 * n + 1 - m) := by
        field_simp [hQm]
      rw [hcancel, hQ_eq, mul_pow]
      have hexp_100 : 2 * n + 1 - m = (2 * n - m) + 1 := by omega
      rw [hexp_100, pow_succ (100 : ℂ) (2 * n - m)]
      have h100ne : (100 : ℂ) ^ (2 * n - m) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hune : (u * (1 - u)) ^ (2 * n - m + 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero hu hu1)
      field_simp [h100ne, hune]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    -- Expand each 1 / (u(1-u))^(2n+1-m) using inv_mul_one_sub_pow_pf and swap sums
    have hpf : ∀ m ∈ Finset.range (2 * n + 1),
        ((szzbPwPoly ^ n).coeff m : ℂ) * (1 / (u * (1 - u)) ^ (2 * n + 1 - m)) =
        ∑ k ∈ Finset.Icc 1 (2 * n + 1),
          if k ≤ 2 * n + 1 - m then
            ((szzbPwPoly ^ n).coeff m : ℂ) *
              (Nat.choose (4 * n + 1 - 2 * m - k) (2 * n - m) : ℂ) *
              (1 / u ^ k + 1 / (1 - u) ^ k)
          else 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hM : 1 ≤ 2 * n + 1 - m := by omega
      rw [inv_mul_one_sub_pow_pf (2 * n + 1 - m) hM u hu hu1, Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 (2 * n + 1)).filter (fun k => k ≤ 2 * n + 1 - m) =
          Finset.Icc 1 (2 * n + 1 - m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : 2 * (2 * n + 1 - m) - 1 - k = 4 * n + 1 - 2 * m - k := by omega
      have h2 : 2 * n + 1 - m - 1 = 2 * n - m := by omega
      rw [h1, h2]
      ring
    rw [Finset.sum_congr rfl hpf, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (2 * n + 1)).filter (fun m => k ≤ 2 * n + 1 - m) =
        Finset.range (2 * n + 2 - k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    unfold szzbPoleCoeff
    push_cast
    rw [Finset.sum_mul]
  rw [hquot, hpol, add_comm]

/-! ## Section 3: `PowerSeries ℤ` Machinery & Exact `2`-Adic Divisibility of `szzbPoleCoeff` -/

/-- The formal geometric series `(1 - X)⁻¹ = ∑_{j ≥ 0} X^j` in `PowerSeries ℤ`. -/
noncomputable def invOneSub : PowerSeries ℤ :=
  PowerSeries.mk fun _ => (1 : ℤ)

@[simp] theorem coeff_invOneSub (j : ℕ) : PowerSeries.coeff j invOneSub = 1 :=
  PowerSeries.coeff_mk j _

theorem one_sub_X_mul_invOneSub :
    (1 - PowerSeries.X) * invOneSub = (1 : PowerSeries ℤ) := by
  ext j
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, coeff_invOneSub]
  cases j with
  | zero => simp
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_invOneSub]
    simp

theorem invOneSub_mul_one_sub_X :
    invOneSub * (1 - PowerSeries.X) = (1 : PowerSeries ℤ) := by
  rw [mul_comm, one_sub_X_mul_invOneSub]

/-- Exact binomial coefficients of `(1 - X)^{-(K + 1)}` in `PowerSeries ℤ`:
`coeff j (invOneSub ^ (K + 1)) = C(K + j, j)`. -/
theorem coeff_invOneSub_pow_succ (K j : ℕ) :
    PowerSeries.coeff j (invOneSub ^ (K + 1)) = (Nat.choose (K + j) j : ℤ) := by
  induction K generalizing j with
  | zero =>
    simp
  | succ K ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (invOneSub ^ (K + 1)) * PowerSeries.coeff b invOneSub)]
    simp only [coeff_invOneSub, mul_one, ih]
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [Finset.sum_range_succ, ihj]
      have h1 : K + 1 + (j + 1) = (K + 1 + j) + 1 := by omega
      have h2 : K + (j + 1) = K + 1 + j := by omega
      rw [h1, h2, Nat.choose_succ_succ]
      push_cast
      ring

/-- Identification of `szzbPoleCoeff n k` with the `PowerSeries ℤ` coefficient of
`P_u(X)^n * (1 - X)^{-(2n + 1)}`. -/
theorem szzbPoleCoeff_eq_powerSeries_coeff (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n + 1) :
    szzbPoleCoeff n k =
      PowerSeries.coeff (2 * n + 1 - k)
        (((szzbPuPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) * invOneSub ^ (2 * n + 1)) := by
  have hdeg : (szzbPwPoly ^ n).natDegree ≤ 3 * n := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    calc n * szzbPwPoly.natDegree ≤ n * 3 := Nat.mul_le_mul_left n szzbPwPoly_natDegree_le
      _ = 3 * n := Nat.mul_comm n 3
  have hPu_sum : ((szzbPuPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) =
      ∑ m ∈ Finset.range (3 * n + 1),
        PowerSeries.C ((szzbPwPoly ^ n).coeff m) *
          PowerSeries.X ^ m * (1 - PowerSeries.X) ^ m := by
    have hpoly : szzbPuPoly ^ n =
        ∑ m ∈ Finset.range (3 * n + 1),
          Polynomial.C ((szzbPwPoly ^ n).coeff m) *
            Polynomial.X ^ m * (1 - Polynomial.X) ^ m := by
      rw [szzbPuPoly_eq_comp_szzbPwPoly, ← Polynomial.pow_comp]
      conv_lhs => rw [Polynomial.as_sum_range' (szzbPwPoly ^ n) (3 * n + 1) (Nat.lt_succ_of_le hdeg)]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, mul_assoc]
    change (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ →+* PowerSeries ℤ) (szzbPuPoly ^ n) = _
    rw [hpoly, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [hPu_sum, Finset.sum_mul, map_sum]
  set s := 2 * n + 1 - k with hs_def
  have hs_le : s ≤ 2 * n := by omega
  have hsub : ∀ m ∈ Finset.range (3 * n + 1),
      PowerSeries.coeff s
        (PowerSeries.C ((szzbPwPoly ^ n).coeff m) * PowerSeries.X ^ m *
          (1 - PowerSeries.X) ^ m * invOneSub ^ (2 * n + 1)) =
      if m ≤ s then
        (szzbPwPoly ^ n).coeff m * (Nat.choose (4 * n + 1 - 2 * m - k) (2 * n - m) : ℤ)
      else 0 := by
    intro m _
    rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul]
    by_cases hms : m ≤ s
    · simp only [hms, ↓reduceIte]
      have hm2n : m ≤ 2 * n := le_trans hms hs_le
      have hcancel : (1 - PowerSeries.X) ^ m * invOneSub ^ (2 * n + 1) =
          invOneSub ^ ((2 * n - m) + 1) := by
        have hsplit : 2 * n + 1 = m + ((2 * n - m) + 1) := by omega
        rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, one_sub_X_mul_invOneSub, one_pow, one_mul]
      rw [hcancel]
      have hshift : PowerSeries.coeff s (PowerSeries.X ^ m * invOneSub ^ ((2 * n - m) + 1)) =
          PowerSeries.coeff (s - m) (invOneSub ^ ((2 * n - m) + 1)) := by
        have hs_eq : s = (s - m) + m := by omega
        conv_lhs => rw [hs_eq, mul_comm, PowerSeries.coeff_mul_X_pow]
      rw [hshift, coeff_invOneSub_pow_succ]
      congr 1
      have harg1 : 2 * n - m + (s - m) = 4 * n + 1 - 2 * m - k := by omega
      have harg2 : Nat.choose (4 * n + 1 - 2 * m - k) (s - m) =
          Nat.choose (4 * n + 1 - 2 * m - k) (2 * n - m) := by
        rw [← Nat.choose_symm (by omega : s - m ≤ 4 * n + 1 - 2 * m - k)]
        congr 1
        omega
      rw [harg1, harg2]
    · simp only [hms, ↓reduceIte]
      have hzero : PowerSeries.coeff s
          (PowerSeries.X ^ m * ((1 - PowerSeries.X) ^ m * invOneSub ^ (2 * n + 1))) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp only [hms, ↓reduceIte]
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
  have hfilt : (Finset.range (3 * n + 1)).filter (fun m => m ≤ s) =
      Finset.range (2 * n + 2 - k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]
  rfl

/-- Exact `2`-adic divisibility of coefficients of `(2 - 6 X + 5 X^2)^n`:
`2 ^ ((2 * n - r + 1) / 2) ∣ ((2 - 6 X + 5 X^2)^n).coeff r`. -/
theorem two_pow_dvd_coeff_twoAdicFactor_pow (n r : ℕ) :
    (2 : ℤ) ^ ((2 * n - r + 1) / 2) ∣ (szzbTwoAdicFactor ^ n).coeff r := by
  induction n generalizing r with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ]
    set P : Polynomial ℤ := szzbTwoAdicFactor ^ n with hP_def
    have hcoeff : (P * szzbTwoAdicFactor).coeff r =
        2 * P.coeff r -
        6 * (if 1 ≤ r then P.coeff (r - 1) else 0) +
        5 * (if 2 ≤ r then P.coeff (r - 2) else 0) := by
      have hdef : szzbTwoAdicFactor = 2 - 6 * Polynomial.X + 5 * Polynomial.X ^ 2 := rfl
      rw [hdef]
      simp only [mul_add, mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub]
      have hc2 : (P * (2 : Polynomial ℤ)).coeff r = 2 * P.coeff r := by
        rw [show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.coeff_mul_C, mul_comm]
      have hc6 : (P * (6 * Polynomial.X)).coeff r =
          6 * (if 1 ≤ r then P.coeff (r - 1) else 0) := by
        rw [show (6 * Polynomial.X : Polynomial ℤ) = Polynomial.C 6 * Polynomial.X by simp,
          ← mul_assoc, mul_comm _ (Polynomial.C 6), mul_assoc, Polynomial.coeff_C_mul]
        cases r with
        | zero => simp
        | succ r => simp [Polynomial.coeff_mul_X]
      have hc5 : (P * (5 * Polynomial.X ^ 2)).coeff r =
          5 * (if 2 ≤ r then P.coeff (r - 2) else 0) := by
        rw [show (5 * Polynomial.X ^ 2 : Polynomial ℤ) = Polynomial.C 5 * Polynomial.X ^ 2 by simp,
          ← mul_assoc, mul_comm _ (Polynomial.C 5), mul_assoc, Polynomial.coeff_C_mul]
        rcases r with _ | _ | r
        · simp
        · simp [Polynomial.coeff_mul_X_pow']
        · simp [Polynomial.coeff_mul_X_pow']
      rw [hc2, hc6, hc5]
    rw [hcoeff]
    set e := (2 * (n + 1) - r + 1) / 2 with he_def
    refine dvd_add (dvd_sub ?_ ?_) ?_
    · have h1 : (2 : ℤ) ^ ((2 * n - r + 1) / 2 + 1) ∣ 2 * P.coeff r := by
        rw [pow_succ']
        exact mul_dvd_mul_left 2 (ih r)
      exact dvd_trans (pow_dvd_pow 2 (by omega : e ≤ (2 * n - r + 1) / 2 + 1)) h1
    · split_ifs with hr1
      · have h1 : (2 : ℤ) ^ ((2 * n - (r - 1) + 1) / 2 + 1) ∣ 6 * P.coeff (r - 1) := by
          rw [show (6 : ℤ) = 2 * 3 by norm_num, mul_assoc, pow_succ']
          exact mul_dvd_mul_left 2 (dvd_mul_of_dvd_right (ih (r - 1)) 3)
        exact dvd_trans (pow_dvd_pow 2 (by omega : e ≤ (2 * n - (r - 1) + 1) / 2 + 1)) h1
      · simp
    · split_ifs with hr2
      · have heq : e = (2 * n - (r - 2) + 1) / 2 := by omega
        rw [heq]
        exact dvd_mul_of_dvd_right (ih (r - 2)) 5
      · simp

/-- **Key `2`-Adic Divisibility of SZZB Polar Coefficients:**
For every `n : ℕ` and `1 ≤ j ≤ 2 * n`, `2 ^ ((j + 1) / 2) ∣ szzbPoleCoeff n (j + 1)`. -/
theorem two_pow_dvd_szzbPoleCoeff (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n) :
    (2 : ℤ) ^ ((j + 1) / 2) ∣ szzbPoleCoeff n (j + 1) := by
  rw [szzbPoleCoeff_eq_powerSeries_coeff n (j + 1) (by omega) (by omega)]
  have hs : 2 * n + 1 - (j + 1) = 2 * n - j := by omega
  have hfac : ((szzbPuPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) =
      ((szzbTwoAdicFactor ^ n : Polynomial ℤ) : PowerSeries ℤ) *
        ((szzbOtherFactor ^ n : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [szzbPuPoly_eq_mul_twoAdic, mul_pow, Polynomial.coe_mul]
  rw [hs, hfac, mul_assoc, PowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hp1_le : p.1 ≤ 2 * n - j := by omega
  have he : (j + 1) / 2 ≤ (2 * n - p.1 + 1) / 2 := by omega
  have hdvd : (2 : ℤ) ^ ((2 * n - p.1 + 1) / 2) ∣
      PowerSeries.coeff p.1 ((szzbTwoAdicFactor ^ n : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [Polynomial.coeff_coe]
    exact two_pow_dvd_coeff_twoAdicFactor_pow n p.1
  exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 2 he) hdvd) _

/-! ## Section 4: Machin `Complex.log` Endpoint Identity & Global `HasDerivAt` Antiderivative -/

/-- The upper endpoint `u₁ = (2 + i)/5` corresponding to `t₁ = -1 + 2i`. -/
noncomputable def szzbU1 : ℂ := (2 + Complex.I) / 5

/-- The lower endpoint `u₀ = (2 - i)/5 = conj u₁` corresponding to `t₀ = -1 - 2i`. -/
noncomputable def szzbU0 : ℂ := (2 - Complex.I) / 5

/-- `1 - u₁ = (3 - i)/5`. -/
theorem one_sub_szzbU1 : 1 - szzbU1 = (3 - Complex.I) / 5 := by
  unfold szzbU1
  ring

/-- `1 - u₀ = (3 + i)/5`. -/
theorem one_sub_szzbU0 : 1 - szzbU0 = (3 + Complex.I) / 5 := by
  unfold szzbU0
  ring

theorem szzbU0_eq_conj_szzbU1 : szzbU0 = conj szzbU1 := by
  unfold szzbU0 szzbU1
  simp [map_div₀, map_add, map_ofNat, Complex.conj_I]
  ring

theorem one_sub_szzbU0_eq_conj : 1 - szzbU0 = conj (1 - szzbU1) := by
  rw [one_sub_szzbU0, one_sub_szzbU1]
  simp [map_div₀, map_sub, map_ofNat, Complex.conj_I]

theorem szzbU1_re : szzbU1.re = 2 / 5 := by
  unfold szzbU1
  simp

theorem szzbU1_im : szzbU1.im = 1 / 5 := by
  unfold szzbU1
  simp

theorem one_sub_szzbU0_re : (1 - szzbU0).re = 3 / 5 := by
  rw [one_sub_szzbU0]
  simp

theorem one_sub_szzbU0_im : (1 - szzbU0).im = 1 / 5 := by
  rw [one_sub_szzbU0]
  simp

theorem szzbU1_ne_zero : szzbU1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [szzbU1_re] at this
  norm_num at this

theorem one_sub_szzbU0_ne_zero : 1 - szzbU0 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [one_sub_szzbU0_re] at this
  norm_num at this

theorem one_sub_szzbU1_ne_zero : 1 - szzbU1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [one_sub_szzbU1] at this
  norm_num at this

theorem arg_one_add_I : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
  have h : (1 + Complex.I : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) + Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    apply Complex.ext <;> simp [hsq]
  rw [h]
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmem : Real.pi / 4 ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  exact Complex.arg_mul_cos_add_sin_mul_I hsqrt hmem

/-- **Machin's Identity (`arg((2 + i)/5) + arg((3 + i)/5) = π / 4`):**
Follows directly from `(2 + i)(3 + i) = 5(1 + i)` and `Complex.arg_mul_eq_add_arg_iff`. -/
theorem arg_szzbU1_add_arg_one_sub_szzbU0 :
    Complex.arg szzbU1 + Complex.arg (1 - szzbU0) = Real.pi / 4 := by
  have h1 : |Complex.arg szzbU1| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [szzbU1_re]; norm_num))
  have h2 : |Complex.arg (1 - szzbU0)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [one_sub_szzbU0_re]; norm_num))
  rw [abs_lt] at h1 h2
  have hsum_mem : Complex.arg szzbU1 + Complex.arg (1 - szzbU0) ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have hmul : Complex.arg (szzbU1 * (1 - szzbU0)) =
      Complex.arg szzbU1 + Complex.arg (1 - szzbU0) :=
    (Complex.arg_mul_eq_add_arg_iff szzbU1_ne_zero one_sub_szzbU0_ne_zero).mpr hsum_mem
  rw [← hmul]
  have hprod : szzbU1 * (1 - szzbU0) = ((1 / 5 : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [one_sub_szzbU0]
    unfold szzbU1
    apply Complex.ext <;> simp <;> ring
  rw [hprod, Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 1 / 5), arg_one_add_I]

/-- For `z` with `0 < z.re`, `log z - log (conj z) = 2 * I * arg z`. -/
theorem log_sub_log_conj_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.log z - Complex.log (conj z) = 2 * Complex.I * (Complex.arg z : ℂ) := by
  have harg_ne_pi : Complex.arg z ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi (Or.inl hz)
  rw [Complex.log, Complex.log, Complex.norm_conj, Complex.arg_conj,
    ite_eq_right (fun h => (harg_ne_pi h).elim)]
  push_cast
  ring

/-- **Exact Endpoint Logarithm Evaluation:**
`log u₁ - log u₀ - (log (1 - u₁) - log (1 - u₀)) = I * (π / 2)`. -/
theorem szzb_log_endpoint_diff :
    (Complex.log szzbU1 - Complex.log (1 - szzbU1)) -
      (Complex.log szzbU0 - Complex.log (1 - szzbU0)) =
    Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by
  have h1 : Complex.log szzbU1 - Complex.log szzbU0 =
      2 * Complex.I * (Complex.arg szzbU1 : ℂ) := by
    rw [szzbU0_eq_conj_szzbU1]
    exact log_sub_log_conj_of_re_pos (by rw [szzbU1_re]; norm_num)
  have h2 : Complex.log (1 - szzbU0) - Complex.log (1 - szzbU1) =
      2 * Complex.I * (Complex.arg (1 - szzbU0) : ℂ) := by
    have hconj : 1 - szzbU1 = conj (1 - szzbU0) := by
      rw [one_sub_szzbU0_eq_conj, Complex.conj_conj]
    rw [hconj]
    exact log_sub_log_conj_of_re_pos (by rw [one_sub_szzbU0_re]; norm_num)
  have h3 : (Complex.log szzbU1 - Complex.log (1 - szzbU1)) -
      (Complex.log szzbU0 - Complex.log (1 - szzbU0)) =
      (Complex.log szzbU1 - Complex.log szzbU0) +
        (Complex.log (1 - szzbU0) - Complex.log (1 - szzbU1)) := by ring
  rw [h3, h1, h2]
  have harg : (Complex.arg szzbU1 : ℂ) + (Complex.arg (1 - szzbU0) : ℂ) =
      ((Real.pi / 4 : ℝ) : ℂ) := by
    exact_mod_cast arg_szzbU1_add_arg_one_sub_szzbU0
  calc 2 * Complex.I * (Complex.arg szzbU1 : ℂ) +
        2 * Complex.I * (Complex.arg (1 - szzbU0) : ℂ)
      = 2 * Complex.I * ((Complex.arg szzbU1 : ℂ) + (Complex.arg (1 - szzbU0) : ℂ)) := by ring
    _ = 2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by rw [harg]
    _ = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring

/-- Helper: complex derivative of `(f z) ^ (-(j : ℤ))` for `1 ≤ j` via `(hf.pow j).inv`. -/
theorem hasDerivAt_zpow_neg_nat {f : ℂ → ℂ} {f' t : ℂ} (hf : HasDerivAt f f' t)
    (hft : f t ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    HasDerivAt (fun z => (f z) ^ (-(j : ℤ))) (-(j : ℂ) * f' / (f t) ^ (j + 1)) t := by
  have heq : (fun z => (f z) ^ (-(j : ℤ))) = (fun z => ((f z) ^ j)⁻¹) := by
    ext z; rw [zpow_neg, zpow_natCast]
  rw [heq]
  have h1 := (hf.pow j).inv (pow_ne_zero j hft)
  have hval : -((j : ℂ) * (f t) ^ (j - 1) * f') / ((f t) ^ j) ^ 2 =
      -(j : ℂ) * f' / (f t) ^ (j + 1) := by
    have hfj : (f t) ^ j ≠ 0 := pow_ne_zero j hft
    have hfj1 : (f t) ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hft
    have hexp : (f t) ^ (j - 1) * (f t) ^ (j + 1) = ((f t) ^ j) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    rw [div_eq_div_iff (pow_ne_zero 2 hfj) hfj1]
    calc -((j : ℂ) * f t ^ (j - 1) * f') * f t ^ (j + 1)
        = -(j : ℂ) * f' * (f t ^ (j - 1) * f t ^ (j + 1)) := by ring
      _ = -(j : ℂ) * f' * (f t ^ j) ^ 2 := by rw [hexp]
  exact hval ▸ h1

/-- Explicit global antiderivative `F_n(t)` of `szzbR n t` on the open strip `-5 < t.re < 5`. -/
noncomputable def szzbAntideriv (n : ℕ) (t : ℂ) : ℂ :=
  let u : ℂ := (5 + t) / 10
  (∑ r ∈ Finset.range (2 * n),
      ((szzbQuotPoly n).coeff r : ℂ) * t ^ (r + 1) / (r + 1 : ℂ)) +
    (1 / 2 : ℂ) * (szzbFourB n : ℂ) * (Complex.log u - Complex.log (1 - u)) +
    (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (2 * n),
      (szzbPoleCoeff n (j + 1) : ℂ) *
        (-(1 / (j : ℂ)) * u ^ (-(j : ℤ)) + (1 / (j : ℂ)) * (1 - u) ^ (-(j : ℤ)))

/-- On the open strip `-5 < t.re < 5`, `szzbAntideriv n` has complex derivative `szzbR n t`. -/
theorem hasDerivAt_szzbAntideriv (n : ℕ) {t : ℂ} (hlo : -5 < t.re) (hhi : t.re < 5) :
    HasDerivAt (szzbAntideriv n) (szzbR n t) t := by
  set u : ℂ := (5 + t) / 10 with hu_def
  have hu_re : 0 < u.re := by simp [hu_def]; linarith
  have hu1_re : 0 < (1 - u).re := by simp [hu_def]; linarith
  have hu_slit : u ∈ Complex.slitPlane := Or.inl hu_re
  have hu1_slit : 1 - u ∈ Complex.slitPlane := Or.inl hu1_re
  have hu_ne : u ≠ 0 := Complex.slitPlane_ne_zero hu_slit
  have hu1_ne : 1 - u ≠ 0 := Complex.slitPlane_ne_zero hu1_slit
  have hQ_ne : szzbQ2 t ≠ 0 := by
    have hQeq : szzbQ2 t = 100 * (u * (1 - u)) := by simp [szzbQ2, hu_def]; ring
    rw [hQeq]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu_ne hu1_ne)
  -- Basic HasDerivAt for u(t) and 1 - u(t)
  have hdu : HasDerivAt (fun z : ℂ => (5 + z) / 10) (1 / 10 : ℂ) t := by
    have h1 : HasDerivAt (fun z : ℂ => (5 : ℂ) + z) 1 t := (hasDerivAt_id t).const_add 5
    simpa using h1.div_const (10 : ℂ)
  have hdu1 : HasDerivAt (fun z : ℂ => 1 - (5 + z) / 10) (-(1 / 10 : ℂ)) t :=
    hdu.const_sub (1 : ℂ)
  -- 1. Quotient polynomial term
  have hd_quot : HasDerivAt
      (fun z : ℂ => ∑ r ∈ Finset.range (2 * n),
        ((szzbQuotPoly n).coeff r : ℂ) * z ^ (r + 1) / (r + 1 : ℂ))
      (Polynomial.aeval t (szzbQuotPoly n)) t := by
    have hsum : HasDerivAt
        (fun z : ℂ => ∑ r ∈ Finset.range (2 * n),
          ((szzbQuotPoly n).coeff r : ℂ) * z ^ (r + 1) / (r + 1 : ℂ))
        (∑ r ∈ Finset.range (2 * n), ((szzbQuotPoly n).coeff r : ℂ) * t ^ r) t := by
      refine HasDerivAt.fun_sum fun r _ => ?_
      have hp : HasDerivAt (fun z : ℂ => z ^ (r + 1)) (((r + 1 : ℕ) : ℂ) * t ^ r) t := by
        simpa using hasDerivAt_pow (r + 1) t
      have hm := (hp.const_mul ((szzbQuotPoly n).coeff r : ℂ)).div_const (r + 1 : ℂ)
      have hrne : (r + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hval : ((szzbQuotPoly n).coeff r : ℂ) * (((r + 1 : ℕ) : ℂ) * t ^ r) / (r + 1 : ℂ) =
          ((szzbQuotPoly n).coeff r : ℂ) * t ^ r := by
        push_cast
        field_simp [hrne]
      rwa [hval] at hm
    have haeval : (∑ r ∈ Finset.range (2 * n), ((szzbQuotPoly n).coeff r : ℂ) * t ^ r) =
        Polynomial.aeval t (szzbQuotPoly n) := by
      by_cases hn : n = 0
      · subst hn
        simp [szzbQuotPoly_zero]
      · have hlt := szzbQuotPoly_natDegree_lt n (Nat.one_le_iff_ne_zero.mpr hn)
        rw [Polynomial.aeval_eq_sum_range' hlt]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp
    rwa [haeval] at hsum
  -- 2. Log term (k = 1)
  have hd_log : HasDerivAt
      (fun z : ℂ => (1 / 2 : ℂ) * (szzbFourB n : ℂ) *
        (Complex.log ((5 + z) / 10) - Complex.log (1 - (5 + z) / 10)))
      ((1 / 20 : ℂ) * (szzbFourB n : ℂ) * (1 / u + 1 / (1 - u))) t := by
    have h1 : HasDerivAt (fun z : ℂ => Complex.log ((5 + z) / 10))
        ((1 / 10 : ℂ) / u) t :=
      hdu.clog hu_slit
    have h2 : HasDerivAt (fun z : ℂ => Complex.log (1 - (5 + z) / 10))
        ((-(1 / 10 : ℂ)) / (1 - u)) t :=
      hdu1.clog hu1_slit
    have h3 := (h1.sub h2).const_mul ((1 / 2 : ℂ) * (szzbFourB n : ℂ))
    have hval : (1 / 2 : ℂ) * (szzbFourB n : ℂ) *
          ((1 / 10 : ℂ) / u - (-(1 / 10 : ℂ)) / (1 - u)) =
        (1 / 20 : ℂ) * (szzbFourB n : ℂ) * (1 / u + 1 / (1 - u)) := by
      field_simp [hu_ne, hu1_ne]
      ring
    rwa [hval] at h3
  -- 3. Higher polar terms (k = j + 1, 1 ≤ j ≤ 2n)
  have hd_pol : HasDerivAt
      (fun z : ℂ => (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (2 * n),
        (szzbPoleCoeff n (j + 1) : ℂ) *
          (-(1 / (j : ℂ)) * ((5 + z) / 10) ^ (-(j : ℤ)) +
            (1 / (j : ℂ)) * (1 - (5 + z) / 10) ^ (-(j : ℤ))))
      ((1 / 20 : ℂ) * ∑ j ∈ Finset.Icc 1 (2 * n),
        (szzbPoleCoeff n (j + 1) : ℂ) * (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1))) t := by
    have hsum : HasDerivAt
        (fun z : ℂ => ∑ j ∈ Finset.Icc 1 (2 * n),
          (szzbPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * ((5 + z) / 10) ^ (-(j : ℤ)) +
              (1 / (j : ℂ)) * (1 - (5 + z) / 10) ^ (-(j : ℤ))))
        (∑ j ∈ Finset.Icc 1 (2 * n),
          (1 / 10 : ℂ) * (szzbPoleCoeff n (j + 1) : ℂ) *
            (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1))) t := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hz1 : HasDerivAt (fun z : ℂ => ((5 + z) / 10) ^ (-(j : ℤ)))
          (-(j : ℂ) * (1 / 10 : ℂ) / u ^ (j + 1)) t :=
        hasDerivAt_zpow_neg_nat hdu hu_ne hj.1
      have hz2 : HasDerivAt (fun z : ℂ => (1 - (5 + z) / 10) ^ (-(j : ℤ)))
          (-(j : ℂ) * (-(1 / 10 : ℂ)) / (1 - u) ^ (j + 1)) t :=
        hasDerivAt_zpow_neg_nat hdu1 hu1_ne hj.1
      have hcomb := ((hz1.const_mul (-(1 / (j : ℂ)))).add
        (hz2.const_mul (1 / (j : ℂ)))).const_mul (szzbPoleCoeff n (j + 1) : ℂ)
      have hval : (szzbPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * (-(j : ℂ) * (1 / 10 : ℂ) / u ^ (j + 1)) +
              1 / (j : ℂ) * (-(j : ℂ) * (-(1 / 10 : ℂ)) / (1 - u) ^ (j + 1))) =
          (1 / 10 : ℂ) * (szzbPoleCoeff n (j + 1) : ℂ) *
            (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1)) := by
        field_simp [hjne, pow_ne_zero (j + 1) hu_ne, pow_ne_zero (j + 1) hu1_ne]
      rwa [hval] at hcomb
    have hmul := hsum.const_mul (1 / 2 : ℂ)
    have hval : (1 / 2 : ℂ) * (∑ j ∈ Finset.Icc 1 (2 * n),
          (1 / 10 : ℂ) * (szzbPoleCoeff n (j + 1) : ℂ) *
            (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1))) =
        (1 / 20 : ℂ) * ∑ j ∈ Finset.Icc 1 (2 * n),
          (szzbPoleCoeff n (j + 1) : ℂ) * (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rwa [hval] at hmul
  -- Combine all three parts and match szzbR_eq_quot_add_polar
  have htot := (hd_quot.add hd_log).add hd_pol
  have hsum_eq : Polynomial.aeval t (szzbQuotPoly n) +
        (1 / 20 : ℂ) * (szzbFourB n : ℂ) * (1 / u + 1 / (1 - u)) +
        (1 / 20 : ℂ) * ∑ j ∈ Finset.Icc 1 (2 * n),
          (szzbPoleCoeff n (j + 1) : ℂ) * (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1)) =
      szzbR n t := by
    rw [szzbR_eq_quot_add_polar n t hQ_ne]
    have hIcc_split : Finset.Icc 1 (2 * n + 1) = insert 1 (Finset.Icc 2 (2 * n + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    have hshift_sum : ∑ k ∈ Finset.Icc 2 (2 * n + 1),
        (szzbPoleCoeff n k : ℂ) * (1 / u ^ k + 1 / (1 - u) ^ k) =
        ∑ j ∈ Finset.Icc 1 (2 * n),
          (szzbPoleCoeff n (j + 1) : ℂ) * (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1)) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1]
    rw [hshift_sum]
    simp only [szzbFourB, pow_one, hu_def]
    ring
  rw [← hsum_eq]
  exact htot

/-! ## Section 5: Real Linear Forms `I_n = a_n + b_n π`, Contour Invariance & Exact Clearing -/

/-- The straight-segment integral `I_n = ∫_{-2}^2 R_n(-1 + i y) dy` (real part). -/
noncomputable def szzbIComplex (n : ℕ) : ℂ :=
  ∫ y in (-2 : ℝ)..2, szzbR n (-1 + Complex.I * (y : ℂ))

/-- The real value of the SZZB linear form `I_n = (szzbIComplex n).re`. -/
noncomputable def szzbI (n : ℕ) : ℝ := (szzbIComplex n).re

/-- Exact rational part `a_n : ℝ` of `I_n = a_n + b_n * Real.pi`. -/
noncomputable def szzbA (n : ℕ) : ℝ :=
  (∑ r ∈ Finset.range (2 * n),
      ((szzbQuotPoly n).coeff r : ℝ) / (r + 1 : ℝ) * (2 * ((-1 + 2 * Complex.I) ^ (r + 1)).im)) +
    ∑ j ∈ Finset.Icc 1 (2 * n),
      (szzbPoleCoeff n (j + 1) : ℝ) / (j : ℝ) *
        (-(((1 / szzbU1) ^ j).im) + (((1 / (1 - szzbU1)) ^ j).im))

/-- Exact `π`-coefficient `b_n = szzbFourB n / 4 : ℝ`. -/
noncomputable def szzbB (n : ℕ) : ℝ := (szzbFourB n : ℝ) / 4

/-- Helper: `(z - conj z) / I = 2 * z.im`. -/
theorem sub_conj_div_I (z : ℂ) : (z - conj z) / Complex.I = ((2 * z.im : ℝ) : ℂ) := by
  rw [Complex.sub_conj]
  field_simp [Complex.I_ne_zero]

/-- Exact endpoint evaluation of `(szzbAntideriv n (-1 + 2I) - szzbAntideriv n (-1 - 2I)) / I`. -/
theorem szzbAntideriv_endpoint_diff_div_I (n : ℕ) :
    (szzbAntideriv n (-1 + 2 * Complex.I) - szzbAntideriv n (-1 - 2 * Complex.I)) / Complex.I =
      ((szzbA n + szzbB n * Real.pi : ℝ) : ℂ) := by
  have hu1 : (5 + (-1 + 2 * Complex.I)) / 10 = szzbU1 := by unfold szzbU1; ring
  have hu0 : (5 + (-1 - 2 * Complex.I)) / 10 = szzbU0 := by unfold szzbU0; ring
  unfold szzbAntideriv
  simp only [hu1, hu0]
  have hsplit :
      (((∑ r ∈ Finset.range (2 * n),
          ((szzbQuotPoly n).coeff r : ℂ) * (-1 + 2 * Complex.I) ^ (r + 1) / (r + 1 : ℂ)) +
        (1 / 2 : ℂ) * (szzbFourB n : ℂ) * (Complex.log szzbU1 - Complex.log (1 - szzbU1)) +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (2 * n),
          (szzbPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * szzbU1 ^ (-(j : ℤ)) +
              (1 / (j : ℂ)) * (1 - szzbU1) ^ (-(j : ℤ)))) -
      ((∑ r ∈ Finset.range (2 * n),
          ((szzbQuotPoly n).coeff r : ℂ) * (-1 - 2 * Complex.I) ^ (r + 1) / (r + 1 : ℂ)) +
        (1 / 2 : ℂ) * (szzbFourB n : ℂ) * (Complex.log szzbU0 - Complex.log (1 - szzbU0)) +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (2 * n),
          (szzbPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * szzbU0 ^ (-(j : ℤ)) +
              (1 / (j : ℂ)) * (1 - szzbU0) ^ (-(j : ℤ))))) / Complex.I =
      (∑ r ∈ Finset.range (2 * n),
          ((szzbQuotPoly n).coeff r : ℂ) / (r + 1 : ℂ) *
            (((-1 + 2 * Complex.I) ^ (r + 1) - (-1 - 2 * Complex.I) ^ (r + 1)) / Complex.I)) +
      (1 / 2 : ℂ) * (szzbFourB n : ℂ) *
        (((Complex.log szzbU1 - Complex.log (1 - szzbU1)) -
          (Complex.log szzbU0 - Complex.log (1 - szzbU0))) / Complex.I) +
      (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (2 * n),
        (szzbPoleCoeff n (j + 1) : ℂ) / (j : ℂ) *
          (-((szzbU1 ^ (-(j : ℤ)) - szzbU0 ^ (-(j : ℤ))) / Complex.I) +
            (((1 - szzbU1) ^ (-(j : ℤ)) - (1 - szzbU0) ^ (-(j : ℤ))) / Complex.I)) := by
    have h1 : ∀ a b c d e f : ℂ, ((a + b + c) - (d + e + f)) / Complex.I =
        (a - d) / Complex.I + (b - e) / Complex.I + (c - f) / Complex.I := fun _ _ _ _ _ _ => by ring
    rw [h1]
    congr 1
    · congr 1
      · rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => by ring
      · ring
    · rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  -- 1. Quotient terms
  have hQterm : ∀ r ∈ Finset.range (2 * n),
      ((szzbQuotPoly n).coeff r : ℂ) / (r + 1 : ℂ) *
        (((-1 + 2 * Complex.I) ^ (r + 1) - (-1 - 2 * Complex.I) ^ (r + 1)) / Complex.I) =
      ((((szzbQuotPoly n).coeff r : ℝ) / (r + 1 : ℝ) *
        (2 * ((-1 + 2 * Complex.I) ^ (r + 1)).im) : ℝ) : ℂ) := by
    intro r _
    have hconj : (-1 - 2 * Complex.I) ^ (r + 1) = conj ((-1 + 2 * Complex.I) ^ (r + 1)) := by
      rw [map_pow, map_add, map_neg, map_one, map_mul, map_ofNat, Complex.conj_I]
      ring
    rw [hconj, sub_conj_div_I]
    push_cast
    ring
  -- 2. Log term
  have hLterm : (1 / 2 : ℂ) * (szzbFourB n : ℂ) *
      (((Complex.log szzbU1 - Complex.log (1 - szzbU1)) -
        (Complex.log szzbU0 - Complex.log (1 - szzbU0))) / Complex.I) =
      ((szzbB n * Real.pi : ℝ) : ℂ) := by
    rw [szzb_log_endpoint_diff, mul_div_cancel_left₀ _ Complex.I_ne_zero]
    unfold szzbB
    push_cast
    ring
  -- 3. Polar terms
  have hPterm : (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (2 * n),
      (szzbPoleCoeff n (j + 1) : ℂ) / (j : ℂ) *
        (-((szzbU1 ^ (-(j : ℤ)) - szzbU0 ^ (-(j : ℤ))) / Complex.I) +
          (((1 - szzbU1) ^ (-(j : ℤ)) - (1 - szzbU0) ^ (-(j : ℤ))) / Complex.I)) =
      ((∑ j ∈ Finset.Icc 1 (2 * n),
        (szzbPoleCoeff n (j + 1) : ℝ) / (j : ℝ) *
          (-(((1 / szzbU1) ^ j).im) + (((1 / (1 - szzbU1)) ^ j).im)) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz1 : szzbU1 ^ (-(j : ℤ)) = (1 / szzbU1) ^ j := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hz0 : szzbU0 ^ (-(j : ℤ)) = conj ((1 / szzbU1) ^ j) := by
      rw [zpow_neg, zpow_natCast, szzbU0_eq_conj_szzbU1, map_pow, map_div₀, map_one, one_div, inv_pow]
    have hw1 : (1 - szzbU1) ^ (-(j : ℤ)) = (1 / (1 - szzbU1)) ^ j := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hw0 : (1 - szzbU0) ^ (-(j : ℤ)) = conj ((1 / (1 - szzbU1)) ^ j) := by
      rw [zpow_neg, zpow_natCast, one_sub_szzbU0_eq_conj, map_pow, map_div₀, map_one, one_div, inv_pow]
    rw [hz1, hz0, hw1, hw0, sub_conj_div_I, sub_conj_div_I]
    push_cast
    ring
  rw [Finset.sum_congr rfl hQterm, hLterm, hPterm]
  unfold szzbA
  push_cast
  ring

/-- **General 1D-FTC Contour Evaluation Theorem on the Strip `-5 < Re(t) < 5`:**
For ANY smooth curve `γ : ℝ → ℂ` on `[-2, 2]` staying inside `-5 < (γ y).re < 5` with endpoints
`γ (-2) = -1 - 2I` and `γ 2 = -1 + 2I`, `(1 / I) * ∫_{-2}^2 R_n(γ y) * γ'(y) dy = a_n + b_n π`. -/
theorem szzb_contour_integral_eq (n : ℕ) (γ γ' : ℝ → ℂ)
    (hstrip : ∀ y ∈ Set.Icc (-2 : ℝ) 2, -5 < (γ y).re ∧ (γ y).re < 5)
    (hderiv : ∀ y ∈ Set.Icc (-2 : ℝ) 2, HasDerivAt γ (γ' y) y)
    (hcont : ContinuousOn γ' (Set.Icc (-2 : ℝ) 2))
    (hlo : γ (-2) = -1 - 2 * Complex.I)
    (hhi : γ 2 = -1 + 2 * Complex.I) :
    (∫ y in (-2 : ℝ)..2, szzbR n (γ y) * γ' y) / Complex.I =
      ((szzbA n + szzbB n * Real.pi : ℝ) : ℂ) := by
  have hIcc : Set.uIcc (-2 : ℝ) 2 = Set.Icc (-2 : ℝ) 2 := Set.uIcc_of_le (by norm_num)
  have hcont_γ : ContinuousOn γ (Set.Icc (-2 : ℝ) 2) := fun y hy =>
    (hderiv y hy).continuousAt.continuousWithinAt
  have hcomp : ∀ y ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt (fun x => szzbAntideriv n (γ x)) (szzbR n (γ y) * γ' y) y := by
    intro y hy
    rw [hIcc] at hy
    have hs := hstrip y hy
    have hF := hasDerivAt_szzbAntideriv n hs.1 hs.2
    exact hF.comp y (hderiv y hy)
  have hcont_R : ContinuousOn (fun y => szzbR n (γ y)) (Set.Icc (-2 : ℝ) 2) := by
    have hc2 : ContinuousOn (fun y => (γ y) ^ 2) (Set.Icc (-2 : ℝ) 2) := hcont_γ.pow 2
    have hc4 : ContinuousOn (fun y => (γ y) ^ 4) (Set.Icc (-2 : ℝ) 2) := hcont_γ.pow 4
    have hcP4 : ContinuousOn (fun y => szzbP4 (γ y)) (Set.Icc (-2 : ℝ) 2) :=
      (hc4.add (continuousOn_const.mul hc2)).add continuousOn_const
    have hcNum : ContinuousOn (fun y => 5 * ((γ y) ^ 2 * szzbP4 (γ y)) ^ n) (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.mul ((hc2.mul hcP4).pow n)
    have hcQ2 : ContinuousOn (fun y => szzbQ2 (γ y)) (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.sub hc2
    have hcDen : ContinuousOn (fun y => (szzbQ2 (γ y)) ^ (2 * n + 1)) (Set.Icc (-2 : ℝ) 2) :=
      hcQ2.pow (2 * n + 1)
    refine hcNum.div hcDen fun y hy => ?_
    have hs := hstrip y hy
    have hQne : szzbQ2 (γ y) ≠ 0 := by
      have hfac : szzbQ2 (γ y) = (5 - γ y) * (5 + γ y) := by unfold szzbQ2; ring
      rw [hfac]
      refine mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    exact pow_ne_zero _ hQne
  have hint : IntervalIntegrable (fun y => szzbR n (γ y) * γ' y) volume (-2) 2 :=
    (hcont_R.mul hcont).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint, hhi, hlo]
  exact szzbAntideriv_endpoint_diff_div_I n

/-- The straight-segment contour `γ₀(y) = -1 + i y` evaluates to `a_n + b_n π`. -/
theorem szzbIComplex_eq (n : ℕ) :
    szzbIComplex n = ((szzbA n + szzbB n * Real.pi : ℝ) : ℂ) := by
  have h := szzb_contour_integral_eq n
    (fun y : ℝ => -1 + Complex.I * (y : ℂ))
    (fun _ : ℝ => Complex.I)
    (fun y _ => by simp; norm_num)
    (fun y _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.const_mul Complex.I).const_add (-1 : ℂ))
    continuousOn_const
    (by push_cast; ring)
    (by push_cast; ring)
  unfold szzbIComplex
  have hmul : (∫ y in (-2 : ℝ)..2, szzbR n (-1 + Complex.I * (y : ℂ)) * Complex.I) / Complex.I =
      ∫ y in (-2 : ℝ)..2, szzbR n (-1 + Complex.I * (y : ℂ)) := by
    rw [intervalIntegral.integral_mul_const, mul_div_cancel_right₀ _ Complex.I_ne_zero]
  rwa [hmul] at h

/-- Real-part linear form identity: `szzbI n = szzbA n + szzbB n * Real.pi`. -/
theorem szzbI_eq (n : ℕ) : szzbI n = szzbA n + szzbB n * Real.pi := by
  unfold szzbI
  rw [szzbIComplex_eq, Complex.ofReal_re]

/-- The rightward parabola contour `γ₁(y) = -(y^2 / 4) + i y` evaluates to the EXACT SAME `szzbI n`! -/
theorem szzb_parabola_integral_eq (n : ℕ) :
    (∫ y in (-2 : ℝ)..2,
        szzbR n (-((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)) *
          (-((y / 2 : ℝ) : ℂ) + Complex.I)) / Complex.I =
      ((szzbI n : ℝ) : ℂ) := by
  rw [szzbI_eq]
  refine szzb_contour_integral_eq n
    (fun y : ℝ => -((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ))
    (fun y : ℝ => -((y / 2 : ℝ) : ℂ) + Complex.I)
    (fun y hy => ?_)
    (fun y _ => ?_)
    ?_
    (by push_cast; ring)
    (by push_cast; ring)
  · simp only [Set.mem_Icc] at hy
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    constructor <;> nlinarith
  · have hr : HasDerivAt (fun x : ℝ => -(x ^ 2 / 4)) (-(y / 2)) y := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      convert (h1.div_const 4).neg using 1
      ring
    have hrC : HasDerivAt (fun x : ℝ => -((x ^ 2 / 4 : ℝ) : ℂ)) (-((y / 2 : ℝ) : ℂ)) y := by
      have hclm := Complex.ofRealCLM.hasDerivAt (x := -(y ^ 2 / 4))
      have hc := hclm.scomp y hr
      simpa [Function.comp_def, Complex.ofReal_neg, Complex.real_smul] using hc
    have hiC : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I
    exact hrC.add hiC
  · exact ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).neg.add
      continuous_const).continuousOn

/-! ### Exact Window-Free Denominator Clearing (`lcmUpto (2n) * a_n ∈ ℤ` & `4 * b_n ∈ ℤ`) -/

/-- A complex number is a Gaussian integer if both its real and imaginary parts are integers. -/
def IsGaussInt (z : ℂ) : Prop :=
  (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b)

theorem isGaussInt_intCast (m : ℤ) : IsGaussInt (m : ℂ) :=
  ⟨⟨m, by simp⟩, ⟨0, by simp⟩⟩

theorem isGaussInt_I : IsGaussInt Complex.I :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

theorem isGaussInt_add {z w : ℂ} (hz : IsGaussInt z) (hw : IsGaussInt w) :
    IsGaussInt (z + w) := by
  rcases hz with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases hw with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  exact ⟨⟨a + c, by simp [ha, hc]⟩, ⟨b + d, by simp [hb, hd]⟩⟩

theorem isGaussInt_sub {z w : ℂ} (hz : IsGaussInt z) (hw : IsGaussInt w) :
    IsGaussInt (z - w) := by
  rcases hz with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases hw with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  exact ⟨⟨a - c, by simp [ha, hc]⟩, ⟨b - d, by simp [hb, hd]⟩⟩

theorem isGaussInt_mul {z w : ℂ} (hz : IsGaussInt z) (hw : IsGaussInt w) :
    IsGaussInt (z * w) := by
  rcases hz with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases hw with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  exact ⟨⟨a * c - b * d, by simp [ha, hb, hc, hd]⟩, ⟨a * d + b * c, by simp [ha, hb, hc, hd]⟩⟩

theorem isGaussInt_pow {z : ℂ} (hz : IsGaussInt z) (k : ℕ) : IsGaussInt (z ^ k) := by
  induction k with
  | zero => simpa using isGaussInt_intCast 1
  | succ k ih => rw [pow_succ]; exact isGaussInt_mul ih hz

theorem one_div_szzbU1_eq : 1 / szzbU1 = 2 - Complex.I := by
  unfold szzbU1
  have hne : (2 + Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  field_simp [hne]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem one_div_one_sub_szzbU1_eq :
    1 / (1 - szzbU1) = (1 + Complex.I) * (2 - Complex.I) / 2 := by
  rw [one_sub_szzbU1]
  have hne : (3 - Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  field_simp [hne]
  apply Complex.ext <;> simp <;> ring

/-- For every `n : ℕ` and `1 ≤ j ≤ 2 * n`, `szzbPoleCoeff n (j + 1) * (1 / (1 - szzbU1)) ^ j`
is a Gaussian integer (the `2 ^ ((j + 1) / 2)` from `szzbPoleCoeff` and `2 ^ (j / 2)` from
`(1 + I) ^ j` cancel `2 ^ j` completely!). -/
theorem isGaussInt_szzbPoleCoeff_mul_inv_one_sub_U1_pow (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n) :
    IsGaussInt ((szzbPoleCoeff n (j + 1) : ℂ) * (1 / (1 - szzbU1)) ^ j) := by
  obtain ⟨c', hc'⟩ := two_pow_dvd_szzbPoleCoeff n j hj1 hj2
  have h1I : (1 + Complex.I) ^ j =
      (2 : ℂ) ^ (j / 2) * (Complex.I ^ (j / 2) * (1 + Complex.I) ^ (j % 2)) := by
    conv_lhs => rw [← Nat.div_add_mod j 2, pow_add, pow_mul]
    have hsq : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hsq, mul_pow, mul_assoc]
  have hpow : (szzbPoleCoeff n (j + 1) : ℂ) * (1 / (1 - szzbU1)) ^ j =
      (c' : ℂ) * (Complex.I ^ (j / 2) * (1 + Complex.I) ^ (j % 2) * (2 - Complex.I) ^ j) := by
    rw [one_div_one_sub_szzbU1_eq, div_pow, mul_pow, h1I, hc']
    push_cast
    have hexp : (2 : ℂ) ^ ((j + 1) / 2) * (2 : ℂ) ^ (j / 2) = (2 : ℂ) ^ j := by
      rw [← pow_add]
      congr 1
      omega
    have h2ne : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    calc (2 : ℂ) ^ ((j + 1) / 2) * (c' : ℂ) *
          ((2 : ℂ) ^ (j / 2) * (Complex.I ^ (j / 2) * (1 + Complex.I) ^ (j % 2)) *
            (2 - Complex.I) ^ j / (2 : ℂ) ^ j)
        = ((2 : ℂ) ^ ((j + 1) / 2) * (2 : ℂ) ^ (j / 2)) / (2 : ℂ) ^ j *
            ((c' : ℂ) * (Complex.I ^ (j / 2) * (1 + Complex.I) ^ (j % 2) * (2 - Complex.I) ^ j)) := by
            ring
      _ = (c' : ℂ) * (Complex.I ^ (j / 2) * (1 + Complex.I) ^ (j % 2) * (2 - Complex.I) ^ j) := by
            rw [hexp, div_self h2ne, one_mul]
  rw [hpow]
  refine isGaussInt_mul (isGaussInt_intCast c') ?_
  refine isGaussInt_mul (isGaussInt_mul (isGaussInt_pow isGaussInt_I _) ?_) ?_
  · exact isGaussInt_pow (isGaussInt_add (isGaussInt_intCast 1) isGaussInt_I) _
  · exact isGaussInt_pow (isGaussInt_sub (isGaussInt_intCast 2) isGaussInt_I) _

/-- **Window-Free Integrality of `lcmUpto (2n) * a_n`:**
For EVERY `n : ℕ`, `(lcmUpto (2 * n) : ℝ) * szzbA n` is an exact integer! -/
theorem exists_int_lcmUpto_mul_szzbA (n : ℕ) :
    ∃ A : ℤ, (A : ℝ) = (lcmUpto (2 * n) : ℝ) * szzbA n := by
  unfold szzbA
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hQ : ∃ A₁ : ℤ, (A₁ : ℝ) = ∑ r ∈ Finset.range (2 * n),
      (lcmUpto (2 * n) : ℝ) *
        (((szzbQuotPoly n).coeff r : ℝ) / (r + 1 : ℝ) *
          (2 * ((-1 + 2 * Complex.I) ^ (r + 1)).im)) := by
    have hterm : ∀ r ∈ Finset.range (2 * n),
        ∃ a : ℤ, (a : ℝ) = (lcmUpto (2 * n) : ℝ) *
          (((szzbQuotPoly n).coeff r : ℝ) / (r + 1 : ℝ) *
            (2 * ((-1 + 2 * Complex.I) ^ (r + 1)).im)) := by
      intro r hr
      rw [Finset.mem_range] at hr
      obtain ⟨q, hq⟩ := dvd_lcmUpto_of_le (Nat.succ_pos r) (by omega : r + 1 ≤ 2 * n)
      have hgi : IsGaussInt ((-1 + 2 * Complex.I) ^ (r + 1)) :=
        isGaussInt_pow (isGaussInt_add (isGaussInt_intCast (-1))
          (isGaussInt_mul (isGaussInt_intCast 2) isGaussInt_I)) (r + 1)
      obtain ⟨imZ, himZ⟩ := hgi.2
      refine ⟨(q : ℤ) * (szzbQuotPoly n).coeff r * (2 * imZ), ?_⟩
      have hqR : (lcmUpto (2 * n) : ℝ) = ((r + 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hrne : (r + 1 : ℝ) ≠ 0 := by positivity
      rw [hqR, himZ]
      push_cast
      field_simp [hrne]
    choose f hf using hterm
    refine ⟨∑ r ∈ (Finset.range (2 * n)).attach, f r.1 r.2, ?_⟩
    push_cast
    rw [Finset.sum_congr rfl fun r _ => hf r.1 r.2]
    exact Finset.sum_attach (Finset.range (2 * n)) fun r =>
      (lcmUpto (2 * n) : ℝ) *
        (((szzbQuotPoly n).coeff r : ℝ) / (r + 1 : ℝ) *
          (2 * ((-1 + 2 * Complex.I) ^ (r + 1)).im))
  have hP : ∃ A₂ : ℤ, (A₂ : ℝ) = ∑ j ∈ Finset.Icc 1 (2 * n),
      (lcmUpto (2 * n) : ℝ) *
        ((szzbPoleCoeff n (j + 1) : ℝ) / (j : ℝ) *
          (-(((1 / szzbU1) ^ j).im) + (((1 / (1 - szzbU1)) ^ j).im))) := by
    have hterm : ∀ j ∈ Finset.Icc 1 (2 * n),
        ∃ a : ℤ, (a : ℝ) = (lcmUpto (2 * n) : ℝ) *
          ((szzbPoleCoeff n (j + 1) : ℝ) / (j : ℝ) *
            (-(((1 / szzbU1) ^ j).im) + (((1 / (1 - szzbU1)) ^ j).im))) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨q, hq⟩ := dvd_lcmUpto_of_le hj.1 hj.2
      have hgi1 : IsGaussInt ((1 / szzbU1) ^ j) := by
        rw [one_div_szzbU1_eq]
        exact isGaussInt_pow (isGaussInt_sub (isGaussInt_intCast 2) isGaussInt_I) j
      obtain ⟨im1, him1⟩ := hgi1.2
      have hgi2 := isGaussInt_szzbPoleCoeff_mul_inv_one_sub_U1_pow n j hj.1 hj.2
      obtain ⟨im2, him2⟩ := hgi2.2
      have him2' : (szzbPoleCoeff n (j + 1) : ℝ) * ((1 / (1 - szzbU1)) ^ j).im = (im2 : ℝ) := by
        have := him2
        rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at this
        exact this
      refine ⟨(q : ℤ) * (-(szzbPoleCoeff n (j + 1) * im1) + im2), ?_⟩
      have hqR : (lcmUpto (2 * n) : ℝ) = (j : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hjne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      rw [hqR]
      push_cast
      rw [← him1, ← him2']
      field_simp [hjne]
    choose f hf using hterm
    refine ⟨∑ j ∈ (Finset.Icc 1 (2 * n)).attach, f j.1 j.2, ?_⟩
    push_cast
    rw [Finset.sum_congr rfl fun j _ => hf j.1 j.2]
    exact Finset.sum_attach (Finset.Icc 1 (2 * n)) fun j =>
      (lcmUpto (2 * n) : ℝ) *
        ((szzbPoleCoeff n (j + 1) : ℝ) / (j : ℝ) *
          (-(((1 / szzbU1) ^ j).im) + (((1 / (1 - szzbU1)) ^ j).im)))
  obtain ⟨A₁, hA₁⟩ := hQ
  obtain ⟨A₂, hA₂⟩ := hP
  exact ⟨A₁ + A₂, by push_cast; linarith⟩

/-- Cleared integer numerator `p_n = - 4 * lcmUpto (2n) * a_n : ℤ`. -/
noncomputable def szzbP (n : ℕ) : ℤ :=
  -(4 * Classical.choose (exists_int_lcmUpto_mul_szzbA n))

/-- Cleared integer denominator `q_n = lcmUpto (2n) * (4 * b_n) : ℤ`. -/
noncomputable def szzbQ (n : ℕ) : ℤ :=
  (lcmUpto (2 * n) : ℤ) * szzbFourB n

theorem szzbP_cast (n : ℕ) :
    (szzbP n : ℝ) = -(4 * (lcmUpto (2 * n) : ℝ) * szzbA n) := by
  unfold szzbP
  have h := Classical.choose_spec (exists_int_lcmUpto_mul_szzbA n)
  push_cast
  rw [h]
  ring

theorem szzbQ_cast (n : ℕ) :
    (szzbQ n : ℝ) = 4 * (lcmUpto (2 * n) : ℝ) * szzbB n := by
  unfold szzbQ szzbB
  push_cast
  ring

/-- **Cleared Integer Linear Form Identity:**
`(szzbQ n : ℝ) * Real.pi - (szzbP n : ℝ) = 4 * (lcmUpto (2 * n) : ℝ) * szzbI n`. -/
theorem szzb_cleared_linear_form (n : ℕ) :
    (szzbQ n : ℝ) * Real.pi - (szzbP n : ℝ) = 4 * (lcmUpto (2 * n) : ℝ) * szzbI n := by
  rw [szzbQ_cast, szzbP_cast, szzbI_eq]
  ring

/-! ## Section 6: Degree-9 `w`-Coordinate Creative Telescoping & Pure `PowerSeries ℤ` Recurrence -/

/-- Exact primitive `ℤ[n]` coefficients of the 4-term (`d = 3`) creative-telescoping recurrence
for `SZZB(2,1,2)`. -/
def szzbRecC (n : ℕ) : Fin 4 → ℤ
  | ⟨0, _⟩ => -((n : ℤ) + 1) * ((n : ℤ) + 2) * (2 * (n : ℤ) + 1) *
      (152 * (n : ℤ) ^ 2 + 728 * (n : ℤ) + 843)
  | ⟨1, _⟩ => -((n : ℤ) + 2) *
      (10944 * (n : ℤ) ^ 4 + 74304 * (n : ℤ) ^ 3 + 176816 * (n : ℤ) ^ 2 +
        174796 * (n : ℤ) + 60753)
  | ⟨2, _⟩ => -(2 * (n : ℤ) + 3) *
      (55480 * (n : ℤ) ^ 4 + 432160 * (n : ℤ) ^ 3 + 1212111 * (n : ℤ) ^ 2 +
        1438183 * (n : ℤ) + 598845)
  | ⟨3, _⟩ => ((n : ℤ) + 3) * (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 5) *
      (152 * (n : ℤ) ^ 2 + 424 * (n : ℤ) + 267)

/-- The trailing coefficient `c₀(n)` is strictly negative (hence nonzero) for every `n : ℕ`. -/
theorem szzbRecC_zero_neg (n : ℕ) : szzbRecC n 0 < 0 := by
  change -((n : ℤ) + 1) * ((n : ℤ) + 2) * (2 * (n : ℤ) + 1) *
      (152 * (n : ℤ) ^ 2 + 728 * (n : ℤ) + 843) < 0
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h1 : (0 : ℤ) < (n : ℤ) + 1 := by linarith
  have h2 : (0 : ℤ) < (n : ℤ) + 2 := by linarith
  have h3 : (0 : ℤ) < 2 * (n : ℤ) + 1 := by linarith
  have h4 : (0 : ℤ) < 152 * (n : ℤ) ^ 2 + 728 * (n : ℤ) + 843 := by nlinarith
  have hprod : (0 : ℤ) < ((n : ℤ) + 1) * ((n : ℤ) + 2) * (2 * (n : ℤ) + 1) *
      (152 * (n : ℤ) ^ 2 + 728 * (n : ℤ) + 843) := by positivity
  linarith

theorem szzbRecC_zero_ne_zero (n : ℕ) : szzbRecC n 0 ≠ 0 :=
  (szzbRecC_zero_neg n).ne

/-- The leading coefficient `c₃(n)` is strictly positive (hence nonzero) for every `n : ℕ`. -/
theorem szzbRecC_last_pos (n : ℕ) : 0 < szzbRecC n (Fin.last 3) := by
  change 0 < ((n : ℤ) + 3) * (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 5) *
      (152 * (n : ℤ) ^ 2 + 424 * (n : ℤ) + 267)
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h1 : (0 : ℤ) < (n : ℤ) + 3 := by linarith
  have h2 : (0 : ℤ) < 2 * (n : ℤ) + 3 := by linarith
  have h3 : (0 : ℤ) < 2 * (n : ℤ) + 5 := by linarith
  have h4 : (0 : ℤ) < 152 * (n : ℤ) ^ 2 + 424 * (n : ℤ) + 267 := by nlinarith
  positivity

theorem szzbRecC_last_ne_zero (n : ℕ) : szzbRecC n (Fin.last 3) ≠ 0 :=
  (szzbRecC_last_pos n).ne'

/-- The 7 integer `w`-coefficients of the creative-telescoping certificate `B_w(n, w)`. -/
def szzbCertW (n : ℕ) : Fin 7 → ℤ
  | ⟨0, _⟩ => 2 * (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 5) *
      (152 * (n : ℤ) ^ 2 + 424 * (n : ℤ) + 267)
  | ⟨1, _⟩ => -2 * (2 * (n : ℤ) + 3) * (55 * (n : ℤ) + 141) *
      (152 * (n : ℤ) ^ 2 + 424 * (n : ℤ) + 267)
  | ⟨2, _⟩ => (2 * (n : ℤ) + 3) *
      (147136 * (n : ℤ) ^ 3 + 785112 * (n : ℤ) ^ 2 + 1303088 * (n : ℤ) + 657639)
  | ⟨3, _⟩ => -4 *
      (255512 * (n : ℤ) ^ 4 + 1715032 * (n : ℤ) ^ 3 + 4170871 * (n : ℤ) ^ 2 +
        4345073 * (n : ℤ) + 1627737)
  | ⟨4, _⟩ => 2 *
      (334400 * (n : ℤ) ^ 4 + 1801024 * (n : ℤ) ^ 3 + 3545840 * (n : ℤ) ^ 2 +
        3028810 * (n : ℤ) + 949143)
  | ⟨5, _⟩ => 200 *
      (18392 * (n : ℤ) ^ 4 + 139464 * (n : ℤ) ^ 3 + 369203 * (n : ℤ) ^ 2 +
        408536 * (n : ℤ) + 159702)
  | ⟨6, _⟩ => -20000 * ((n : ℤ) + 3) * (2 * (n : ℤ) + 3) *
      (152 * (n : ℤ) ^ 2 + 424 * (n : ℤ) + 267)

/-- Polymorphic evaluation of `Q(w) = 2 - 14 w + 25 w²`, `P_w(w) = (1 - 4w) Q(w)`, `B_w(n, w)`,
and their formal `w`-derivatives in any commutative ring `R`. -/
def szzbQVal {R : Type*} [CommRing R] (w : R) : R :=
  2 - 14 * w + 25 * w ^ 2

def szzbQDerivVal {R : Type*} [CommRing R] (w : R) : R :=
  -14 + 50 * w

def szzbPwVal {R : Type*} [CommRing R] (w : R) : R :=
  (1 - 4 * w) * (2 - 14 * w + 25 * w ^ 2)

def szzbPwDerivVal {R : Type*} [CommRing R] (w : R) : R :=
  -22 + 162 * w - 300 * w ^ 2

def szzbBwVal {R : Type*} [CommRing R] (n : ℕ) (w : R) : R :=
  (szzbCertW n 0 : R) + (szzbCertW n 1 : R) * w + (szzbCertW n 2 : R) * w ^ 2 +
    (szzbCertW n 3 : R) * w ^ 3 + (szzbCertW n 4 : R) * w ^ 4 +
    (szzbCertW n 5 : R) * w ^ 5 + (szzbCertW n 6 : R) * w ^ 6

def szzbBwDerivVal {R : Type*} [CommRing R] (n : ℕ) (w : R) : R :=
  (szzbCertW n 1 : R) + 2 * (szzbCertW n 2 : R) * w + 3 * (szzbCertW n 3 : R) * w ^ 2 +
    4 * (szzbCertW n 4 : R) * w ^ 3 + 5 * (szzbCertW n 5 : R) * w ^ 4 +
    6 * (szzbCertW n 6 : R) * w ^ 5

/-- **Master Degree-9 `w`-Coordinate Creative-Telescoping Polynomial Identity:**
Holds identically in EVERY commutative ring `R` for all `n : ℕ` and `w : R`, simultaneously powering
the complex contour derivative (`R = ℂ`) and the `PowerSeries ℤ` recurrence (`R = ℤ[X]`). -/
theorem szzb_ct_w_identity {R : Type*} [CommRing R] (n : ℕ) (w : R) :
    (szzbRecC n 0 : R) * w ^ 6 +
      (szzbRecC n 1 : R) * w ^ 4 * szzbPwVal w +
      (szzbRecC n 2 : R) * w ^ 2 * (szzbPwVal w) ^ 2 +
      (szzbRecC n 3 : R) * (szzbPwVal w) ^ 3 =
    2 * w * (szzbQVal w * szzbBwVal n w) -
      w * ((1 - 4 * w) * (szzbQDerivVal w * szzbBwVal n w + szzbQVal w * szzbBwDerivVal n w) +
        (n : R) * szzbBwVal n w * szzbPwDerivVal w) +
      ((2 * n + 6 : ℕ) : R) * (1 - 4 * w) * (szzbQVal w * szzbBwVal n w) := by
  unfold szzbPwVal szzbPwDerivVal szzbQVal szzbQDerivVal szzbBwVal szzbBwDerivVal
  simp only [szzbRecC, szzbCertW]
  push_cast
  ring

/-- The complex creative-telescoping certificate `S_n(t)` in `u = (5 + t)/10`, `w = u(1 - u)`. -/
noncomputable def szzbCert (n : ℕ) (t : ℂ) : ℂ :=
  let u : ℂ := (5 + t) / 10
  let w : ℂ := u * (1 - u)
  (1 / 2 : ℂ) * (2 * u - 1) * szzbQVal w * szzbBwVal n w * (szzbPwVal w) ^ n / w ^ (2 * n + 6)

/-- `szzbCert n` vanishes identically at both endpoints `t = -1 ± 2i` (since `Q(w) = 0` there). -/
theorem szzbCert_endpoints_zero (n : ℕ) :
    szzbCert n (-1 + 2 * Complex.I) = 0 ∧ szzbCert n (-1 - 2 * Complex.I) = 0 := by
  constructor
  · unfold szzbCert szzbQVal
    have hw1 : (5 + (-1 + 2 * Complex.I)) / 10 * (1 - (5 + (-1 + 2 * Complex.I)) / 10) =
        (7 + Complex.I) / 25 := by
      apply Complex.ext <;> simp <;> ring
    have hq : (2 : ℂ) - 14 * ((7 + Complex.I) / 25) + 25 * ((7 + Complex.I) / 25) ^ 2 = 0 := by
      apply Complex.ext <;> simp [sq] <;> ring
    simp only [hw1, hq, mul_zero, zero_mul, zero_div]
  · unfold szzbCert szzbQVal
    have hw0 : (5 + (-1 - 2 * Complex.I)) / 10 * (1 - (5 + (-1 - 2 * Complex.I)) / 10) =
        (7 - Complex.I) / 25 := by
      apply Complex.ext <;> simp <;> ring
    have hq : (2 : ℂ) - 14 * ((7 - Complex.I) / 25) + 25 * ((7 - Complex.I) / 25) ^ 2 = 0 := by
      apply Complex.ext <;> simp [sq] <;> ring
    simp only [hw0, hq, mul_zero, zero_mul, zero_div]

/-- `szzbR m t` written in `w = u(1-u)` coordinates (`u = (5+t)/10`). -/
theorem szzbR_eq_w_form (m : ℕ) (t : ℂ) :
    let u : ℂ := (5 + t) / 10
    let w : ℂ := u * (1 - u)
    szzbR m t = (1 / 20 : ℂ) * (szzbPwVal w) ^ m / w ^ (2 * m + 1) := by
  intro u w
  have hnum : t ^ 2 * szzbP4 t = 10000 * szzbPwVal w := by
    simp only [szzbP4, szzbPwVal, w, u]
    ring
  have hden : szzbQ2 t = 100 * w := by
    simp only [szzbQ2, w, u]
    ring
  unfold szzbR
  rw [hnum, hden, mul_pow, mul_pow]
  have h100 : (100 : ℂ) ^ (2 * m + 1) = 100 * (10000 : ℂ) ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [h100]
  have h10000 : (10000 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  by_cases hw : w = 0
  · simp [hw]
  · have hwm : w ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hw
    field_simp [h10000, hwm]
    ring

/-- On the open strip `-5 < t.re < 5`, `szzbCert n` has exact derivative
`∑ k : Fin 4, (szzbRecC n k : ℂ) * szzbR (n + k) t`. -/
theorem hasDerivAt_szzbCert (n : ℕ) {t : ℂ} (hlo : -5 < t.re) (hhi : t.re < 5) :
    HasDerivAt (szzbCert n) (∑ k : Fin 4, (szzbRecC n k : ℂ) * szzbR (n + k) t) t := by
  set u : ℂ := (5 + t) / 10 with hu_def
  set w : ℂ := u * (1 - u) with hw_def
  have hu_ne : u ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hu_def] at this; linarith
  have hu1_ne : 1 - u ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hu_def] at this; linarith
  have hw_ne : w ≠ 0 := mul_ne_zero hu_ne hu1_ne
  -- Basic derivatives of u(z), 2u(z)-1, w(z)
  have hdu : HasDerivAt (fun z : ℂ => (5 + z) / 10) (1 / 10 : ℂ) t := by
    have h1 : HasDerivAt (fun z : ℂ => (5 : ℂ) + z) 1 t := (hasDerivAt_id t).const_add 5
    simpa using h1.div_const (10 : ℂ)
  have hd2u : HasDerivAt (fun z : ℂ => 2 * ((5 + z) / 10) - 1) (1 / 5 : ℂ) t := by
    have h1 := (hdu.const_mul 2).sub_const 1
    have hval : (2 : ℂ) * (1 / 10) = 1 / 5 := by ring
    rwa [hval] at h1
  have hdw : HasDerivAt (fun z : ℂ => ((5 + z) / 10) * (1 - (5 + z) / 10))
      ((1 - 2 * u) / 10) t := by
    have h1 := hdu.mul (hdu.const_sub (1 : ℂ))
    have hval : (1 / 10 : ℂ) * (1 - (5 + t) / 10) + (5 + t) / 10 * (-(1 / 10)) =
        (1 - 2 * u) / 10 := by simp [hu_def]; ring
    rwa [hval] at h1
  -- Derivative of szzbQVal (w z), szzbBwVal n (w z), szzbPwVal (w z)
  have hdQ : HasDerivAt (fun z : ℂ => szzbQVal (((5 + z) / 10) * (1 - (5 + z) / 10)))
      (szzbQDerivVal w * ((1 - 2 * u) / 10)) t := by
    have h1 := ((hasDerivAt_const t (2 : ℂ)).sub (hdw.const_mul 14)).add
      ((hdw.pow 2).const_mul 25)
    have hval : (0 : ℂ) - 14 * ((1 - 2 * u) / 10) +
          25 * ((2 : ℂ) * w ^ (2 - 1) * ((1 - 2 * u) / 10)) =
        szzbQDerivVal w * ((1 - 2 * u) / 10) := by
      unfold szzbQDerivVal; simp [hw_def, hu_def]; ring
    have hfn : (fun z : ℂ => szzbQVal (((5 + z) / 10) * (1 - (5 + z) / 10))) =
        (fun z => (2 : ℂ) - 14 * (((5 + z) / 10) * (1 - (5 + z) / 10)) +
          25 * (((5 + z) / 10) * (1 - (5 + z) / 10)) ^ 2) := rfl
    rw [hfn]
    simpa [hw_def, hu_def] using hval ▸ h1
  have hdBw : HasDerivAt (fun z : ℂ => szzbBwVal n (((5 + z) / 10) * (1 - (5 + z) / 10)))
      (szzbBwDerivVal n w * ((1 - 2 * u) / 10)) t := by
    have hp1 := hdw.const_mul (szzbCertW n 1 : ℂ)
    have hp2 := (hdw.pow 2).const_mul (szzbCertW n 2 : ℂ)
    have hp3 := (hdw.pow 3).const_mul (szzbCertW n 3 : ℂ)
    have hp4 := (hdw.pow 4).const_mul (szzbCertW n 4 : ℂ)
    have hp5 := (hdw.pow 5).const_mul (szzbCertW n 5 : ℂ)
    have hp6 := (hdw.pow 6).const_mul (szzbCertW n 6 : ℂ)
    have htot := ((((((hasDerivAt_const t (szzbCertW n 0 : ℂ)).add hp1).add hp2).add hp3).add
      hp4).add hp5).add hp6
    have hval : 0 + (szzbCertW n 1 : ℂ) * ((1 - 2 * u) / 10) +
          (szzbCertW n 2 : ℂ) * ((2 : ℂ) * w ^ (2 - 1) * ((1 - 2 * u) / 10)) +
          (szzbCertW n 3 : ℂ) * ((3 : ℂ) * w ^ (3 - 1) * ((1 - 2 * u) / 10)) +
          (szzbCertW n 4 : ℂ) * ((4 : ℂ) * w ^ (4 - 1) * ((1 - 2 * u) / 10)) +
          (szzbCertW n 5 : ℂ) * ((5 : ℂ) * w ^ (5 - 1) * ((1 - 2 * u) / 10)) +
          (szzbCertW n 6 : ℂ) * ((6 : ℂ) * w ^ (6 - 1) * ((1 - 2 * u) / 10)) =
        szzbBwDerivVal n w * ((1 - 2 * u) / 10) := by
      unfold szzbBwDerivVal; simp; ring
    have hfn : (fun z : ℂ => szzbBwVal n (((5 + z) / 10) * (1 - (5 + z) / 10))) = _ := rfl
    rw [hfn]
    simpa [hw_def, hu_def] using hval ▸ htot
  have hdPw : HasDerivAt (fun z : ℂ => szzbPwVal (((5 + z) / 10) * (1 - (5 + z) / 10)))
      (szzbPwDerivVal w * ((1 - 2 * u) / 10)) t := by
    have h1 := ((hasDerivAt_const t (1 : ℂ)).sub (hdw.const_mul 4)).mul hdQ
    have hval : (0 - 4 * ((1 - 2 * u) / 10)) * szzbQVal w +
          (1 - 4 * w) * (szzbQDerivVal w * ((1 - 2 * u) / 10)) =
        szzbPwDerivVal w * ((1 - 2 * u) / 10) := by
      unfold szzbQVal szzbQDerivVal szzbPwDerivVal; ring
    have hfn : (fun z : ℂ => szzbPwVal (((5 + z) / 10) * (1 - (5 + z) / 10))) = _ := rfl
    rw [hfn]
    simpa [hw_def, hu_def] using hval ▸ h1
  -- Assemble numerator N(z) = (1/2)*(2u-1)*Q(w)*Bw(w)*Pw(w)^n and denominator D(z) = w^(2n+6)
  have hdPwPow : HasDerivAt
      (fun z : ℂ => (szzbPwVal (((5 + z) / 10) * (1 - (5 + z) / 10))) ^ n)
      ((n : ℂ) * (szzbPwVal w) ^ (n - 1) * (szzbPwDerivVal w * ((1 - 2 * u) / 10))) t := by
    simpa [hw_def, hu_def] using HasDerivAt.fun_pow hdPw n
  have hdN := (((hd2u.const_mul (1 / 2 : ℂ)).fun_mul hdQ).fun_mul hdBw).fun_mul hdPwPow
  have hdD : HasDerivAt
      (fun z : ℂ => (((5 + z) / 10) * (1 - (5 + z) / 10)) ^ (2 * n + 6))
      (((2 * n + 6 : ℕ) : ℂ) * w ^ (2 * n + 5) * ((1 - 2 * u) / 10)) t := by
    simpa [hw_def, hu_def] using HasDerivAt.fun_pow hdw (2 * n + 6)
  have hdQuot := hdN.fun_div hdD (pow_ne_zero (2 * n + 6) hw_ne)
  -- Match the quotient derivative with ∑ k : Fin 4, c_k(n) * R_{n+k}(t) using szzb_ct_w_identity
  have hmatch :
      (((((1 / 2 : ℂ) * (1 / 5) * szzbQVal w +
              1 / 2 * (2 * u - 1) * (szzbQDerivVal w * ((1 - 2 * u) / 10))) * szzbBwVal n w +
            1 / 2 * (2 * u - 1) * szzbQVal w * (szzbBwDerivVal n w * ((1 - 2 * u) / 10))) *
          szzbPwVal w ^ n +
        1 / 2 * (2 * u - 1) * szzbQVal w * szzbBwVal n w *
          ((n : ℂ) * szzbPwVal w ^ (n - 1) * (szzbPwDerivVal w * ((1 - 2 * u) / 10)))) *
        w ^ (2 * n + 6) -
      1 / 2 * (2 * u - 1) * szzbQVal w * szzbBwVal n w * szzbPwVal w ^ n *
        (((2 * n + 6 : ℕ) : ℂ) * w ^ (2 * n + 5) * ((1 - 2 * u) / 10))) /
      (w ^ (2 * n + 6)) ^ 2 =
      ∑ k : Fin 4, (szzbRecC n k : ℂ) * szzbR (n + k) t := by
    rw [Fin.sum_univ_four]
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, add_zero, szzbR_eq_w_form]
    change _ = (szzbRecC n 0 : ℂ) * ((1 / 20 : ℂ) * szzbPwVal w ^ n / w ^ (2 * n + 1)) +
      (szzbRecC n 1 : ℂ) * ((1 / 20 : ℂ) * szzbPwVal w ^ (n + 1) / w ^ (2 * (n + 1) + 1)) +
      (szzbRecC n 2 : ℂ) * ((1 / 20 : ℂ) * szzbPwVal w ^ (n + 2) / w ^ (2 * (n + 2) + 1)) +
      (szzbRecC n 3 : ℂ) * ((1 / 20 : ℂ) * szzbPwVal w ^ (n + 3) / w ^ (2 * (n + 3) + 1))
    have h2u_sq : (2 * u - 1) * (1 - 2 * u) = -(1 - 4 * w) := by simp [hw_def]; ring
    have hPw_eq : (1 - 4 * w) * szzbQVal w = szzbPwVal w := rfl
    have hn_term : (n : ℂ) * (1 - 4 * w) * szzbQVal w * szzbPwVal w ^ (n - 1) =
        (n : ℂ) * szzbPwVal w ^ n := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ]
        calc ((m + 1 : ℕ) : ℂ) * (1 - 4 * w) * szzbQVal w * szzbPwVal w ^ m
            = ((m + 1 : ℕ) : ℂ) * szzbPwVal w ^ m * ((1 - 4 * w) * szzbQVal w) := by ring
          _ = ((m + 1 : ℕ) : ℂ) * (szzbPwVal w ^ m * szzbPwVal w) := by rw [hPw_eq]; ring
    have hct := szzb_ct_w_identity (R := ℂ) n w
    have hwp2n7 : w ^ (2 * n + 7) ≠ 0 := pow_ne_zero _ hw_ne
    have hwp2n6 : w ^ (2 * n + 6) ≠ 0 := pow_ne_zero _ hw_ne
    have hrhs_comb :
        (szzbRecC n 0 : ℂ) * ((1 / 20 : ℂ) * szzbPwVal w ^ n / w ^ (2 * n + 1)) +
        (szzbRecC n 1 : ℂ) * ((1 / 20 : ℂ) * szzbPwVal w ^ (n + 1) / w ^ (2 * (n + 1) + 1)) +
        (szzbRecC n 2 : ℂ) * ((1 / 20 : ℂ) * szzbPwVal w ^ (n + 2) / w ^ (2 * (n + 2) + 1)) +
        (szzbRecC n 3 : ℂ) * ((1 / 20 : ℂ) * szzbPwVal w ^ (n + 3) / w ^ (2 * (n + 3) + 1)) =
        (1 / 20 : ℂ) * szzbPwVal w ^ n / w ^ (2 * n + 7) *
          ((szzbRecC n 0 : ℂ) * w ^ 6 +
            (szzbRecC n 1 : ℂ) * w ^ 4 * szzbPwVal w +
            (szzbRecC n 2 : ℂ) * w ^ 2 * (szzbPwVal w) ^ 2 +
            (szzbRecC n 3 : ℂ) * (szzbPwVal w) ^ 3) := by
      have hw1 : w ^ (2 * n + 7) = w ^ (2 * n + 1) * w ^ 6 := by ring
      have hw2 : w ^ (2 * n + 7) = w ^ (2 * (n + 1) + 1) * w ^ 4 := by ring
      have hw3 : w ^ (2 * n + 7) = w ^ (2 * (n + 2) + 1) * w ^ 2 := by ring
      have hw4 : 2 * (n + 3) + 1 = 2 * n + 7 := by omega
      have ht0 : (1 / 20 : ℂ) * szzbPwVal w ^ n / w ^ (2 * n + 1) =
          (1 / 20 : ℂ) * szzbPwVal w ^ n * w ^ 6 / w ^ (2 * n + 7) := by
        rw [hw1, mul_div_mul_right _ _ (pow_ne_zero 6 hw_ne)]
      have ht1 : (1 / 20 : ℂ) * szzbPwVal w ^ (n + 1) / w ^ (2 * (n + 1) + 1) =
          (1 / 20 : ℂ) * szzbPwVal w ^ n * (w ^ 4 * szzbPwVal w) / w ^ (2 * n + 7) := by
        rw [pow_succ, hw2]
        field_simp [pow_ne_zero _ hw_ne]
      have ht2 : (1 / 20 : ℂ) * szzbPwVal w ^ (n + 2) / w ^ (2 * (n + 2) + 1) =
          (1 / 20 : ℂ) * szzbPwVal w ^ n * (w ^ 2 * szzbPwVal w ^ 2) / w ^ (2 * n + 7) := by
        rw [pow_add, hw3]
        field_simp [pow_ne_zero _ hw_ne]
      have ht3 : (1 / 20 : ℂ) * szzbPwVal w ^ (n + 3) / w ^ (2 * (n + 3) + 1) =
          (1 / 20 : ℂ) * szzbPwVal w ^ n * szzbPwVal w ^ 3 / w ^ (2 * n + 7) := by
        rw [pow_add, hw4]
        ring
      rw [ht0, ht1, ht2, ht3]
      ring
    rw [hrhs_comb, hct]
    rw [div_eq_iff (pow_ne_zero 2 hwp2n6)]
    have hpow_rel1 : (w ^ (2 * n + 6)) ^ 2 = w ^ (2 * n + 7) * w ^ (2 * n + 5) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hpow_rel2 : w ^ (2 * n + 6) = w ^ (2 * n + 5) * w := by
      rw [← pow_succ]
    rw [hpow_rel1]
    have hdiv_w : (1 / 20 : ℂ) * szzbPwVal w ^ n / w ^ (2 * n + 7) *
        (2 * w * (szzbQVal w * szzbBwVal n w) -
          w * ((1 - 4 * w) * (szzbQDerivVal w * szzbBwVal n w + szzbQVal w * szzbBwDerivVal n w) +
            (n : ℂ) * szzbBwVal n w * szzbPwDerivVal w) +
          ((2 * n + 6 : ℕ) : ℂ) * (1 - 4 * w) * (szzbQVal w * szzbBwVal n w)) *
        (w ^ (2 * n + 7) * w ^ (2 * n + 5)) =
        (1 / 20 : ℂ) * szzbPwVal w ^ n * w ^ (2 * n + 5) *
        (2 * w * (szzbQVal w * szzbBwVal n w) -
          w * ((1 - 4 * w) * (szzbQDerivVal w * szzbBwVal n w + szzbQVal w * szzbBwDerivVal n w) +
            (n : ℂ) * szzbBwVal n w * szzbPwDerivVal w) +
          ((2 * n + 6 : ℕ) : ℂ) * (1 - 4 * w) * (szzbQVal w * szzbBwVal n w)) := by
      field_simp [hwp2n7]
    rw [hdiv_w, hpow_rel2]
    linear_combination
      (1 / 20 : ℂ) * w ^ (2 * n + 5) * w * szzbBwVal n w * szzbPwDerivVal w *
          (szzbQVal w * szzbPwVal w ^ (n - 1) * (n : ℂ) * h2u_sq - hn_term) +
      (1 / 20 : ℂ) * w ^ (2 * n + 5) * szzbPwVal w ^ n * w *
          (szzbQDerivVal w * szzbBwVal n w + szzbQVal w * szzbBwDerivVal n w) * h2u_sq -
      (1 / 20 : ℂ) * w ^ (2 * n + 5) * szzbPwVal w ^ n * szzbQVal w * szzbBwVal n w *
          ((2 * n + 6 : ℕ) : ℂ) * h2u_sq
  have hfn : szzbCert n = fun z : ℂ =>
      (1 / 2 : ℂ) * (2 * ((5 + z) / 10) - 1) *
        szzbQVal (((5 + z) / 10) * (1 - (5 + z) / 10)) *
        szzbBwVal n (((5 + z) / 10) * (1 - (5 + z) / 10)) *
        (szzbPwVal (((5 + z) / 10) * (1 - (5 + z) / 10))) ^ n /
      (((5 + z) / 10) * (1 - (5 + z) / 10)) ^ (2 * n + 6) := rfl
  rw [hfn, ← hmatch]
  simpa [hw_def, hu_def] using hdQuot

/-- **Exact 4-Term Recurrence for `szzbI`:**
For every `n : ℕ`, `∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbI (n + k) = 0`. -/
theorem szzbI_recurrence (n : ℕ) :
    ∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbI (n + k) = 0 := by
  have hIcc : Set.uIcc (-2 : ℝ) 2 = Set.Icc (-2 : ℝ) 2 := Set.uIcc_of_le (by norm_num)
  let γ : ℝ → ℂ := fun y => -1 + Complex.I * (y : ℂ)
  have hγ_deriv : ∀ y : ℝ, HasDerivAt γ Complex.I y := fun y => by
    simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).const_add (-1 : ℂ)
  have hcomp : ∀ y ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt (fun x => szzbCert n (γ x))
        ((∑ k : Fin 4, (szzbRecC n k : ℂ) * szzbR (n + k) (γ y)) * Complex.I) y := by
    intro y _
    have hre : -5 < (γ y).re ∧ (γ y).re < 5 := by simp [γ]; norm_num
    exact (hasDerivAt_szzbCert n hre.1 hre.2).comp y (hγ_deriv y)
  have hcont_R : ∀ m : ℕ, ContinuousOn (fun y : ℝ => szzbR m (γ y)) (Set.Icc (-2 : ℝ) 2) := by
    intro m
    have hγc : ContinuousOn γ (Set.Icc (-2 : ℝ) 2) :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    have hc2 : ContinuousOn (fun y => (γ y) ^ 2) (Set.Icc (-2 : ℝ) 2) := hγc.pow 2
    have hc4 : ContinuousOn (fun y => (γ y) ^ 4) (Set.Icc (-2 : ℝ) 2) := hγc.pow 4
    have hcP4 : ContinuousOn (fun y => szzbP4 (γ y)) (Set.Icc (-2 : ℝ) 2) :=
      (hc4.add (continuousOn_const.mul hc2)).add continuousOn_const
    have hcNum : ContinuousOn (fun y => 5 * ((γ y) ^ 2 * szzbP4 (γ y)) ^ m) (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.mul ((hc2.mul hcP4).pow m)
    have hcDen : ContinuousOn (fun y => (szzbQ2 (γ y)) ^ (2 * m + 1)) (Set.Icc (-2 : ℝ) 2) :=
      (continuousOn_const.sub hc2).pow (2 * m + 1)
    refine hcNum.div hcDen fun y _ => ?_
    have hQne : szzbQ2 (γ y) ≠ 0 := by
      have hfac : szzbQ2 (γ y) = (5 - γ y) * (5 + γ y) := by unfold szzbQ2; ring
      rw [hfac]
      refine mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp [γ] at this; norm_num at this
      · intro h0; have := congrArg Complex.re h0; simp [γ] at this; norm_num at this
    exact pow_ne_zero _ hQne
  have hint_k : ∀ k : Fin 4,
      IntervalIntegrable (fun y : ℝ => (szzbRecC n k : ℂ) * szzbR (n + k) (γ y)) volume (-2) 2 :=
    fun k => (continuousOn_const.mul (hcont_R (n + k))).intervalIntegrable_of_Icc (by norm_num)
  have hint_sum : IntervalIntegrable
      (fun y : ℝ => (∑ k : Fin 4, (szzbRecC n k : ℂ) * szzbR (n + k) (γ y)) * Complex.I)
      volume (-2) 2 := by
    have h4 : IntervalIntegrable
        (fun y : ℝ => ∑ k : Fin 4, (szzbRecC n k : ℂ) * szzbR (n + k) (γ y)) volume (-2) 2 := by
      simp only [Fin.sum_univ_four]
      exact (((hint_k 0).add (hint_k 1)).add (hint_k 2)).add (hint_k 3)
    exact h4.mul_const Complex.I
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint_sum
  have hend := szzbCert_endpoints_zero n
  have hγ2 : γ 2 = -1 + 2 * Complex.I := by simp [γ]; ring
  have hγm2 : γ (-2) = -1 - 2 * Complex.I := by simp [γ]; ring
  rw [hγ2, hγm2, hend.1, hend.2, sub_self, intervalIntegral.integral_mul_const] at hftc
  have hint0 : (∫ y in (-2 : ℝ)..2, ∑ k : Fin 4, (szzbRecC n k : ℂ) * szzbR (n + k) (γ y)) = 0 :=
    (mul_eq_zero.mp hftc).resolve_right Complex.I_ne_zero
  have hint_split : (∫ y in (-2 : ℝ)..2, ∑ k : Fin 4, (szzbRecC n k : ℂ) * szzbR (n + k) (γ y)) =
      ∑ k : Fin 4, ∫ y in (-2 : ℝ)..2, (szzbRecC n k : ℂ) * szzbR (n + k) (γ y) := by
    simp only [Fin.sum_univ_four]
    rw [intervalIntegral.integral_add ((hint_k 0).add (hint_k 1) |>.add (hint_k 2)) (hint_k 3),
      intervalIntegral.integral_add ((hint_k 0).add (hint_k 1)) (hint_k 2),
      intervalIntegral.integral_add (hint_k 0) (hint_k 1)]
  rw [hint_split] at hint0
  have hre0 := congrArg Complex.re hint0
  rw [Complex.re_sum, Complex.zero_re] at hre0
  rw [← hre0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero]
  rfl

/-! ### Pure `PowerSeries ℤ` Proof of the `szzbFourB` Recurrence (Zero `Irrational π` Needed!) -/

/-- Formal derivative of `invOneSub = (1 - X)⁻¹` in `PowerSeries ℤ`:
`d⁄dX invOneSub = invOneSub ^ 2`. -/
theorem derivative_invOneSub :
    PowerSeries.derivative invOneSub = invOneSub ^ 2 := by
  have h0 : PowerSeries.derivative ((1 - PowerSeries.X) * invOneSub) = 0 := by
    rw [one_sub_X_mul_invOneSub]
    exact PowerSeries.derivative_one
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
    zero_sub, smul_eq_mul, smul_eq_mul] at h0
  have h1 : (1 - PowerSeries.X) * PowerSeries.derivative invOneSub = invOneSub := by
    linear_combination h0
  calc PowerSeries.derivative invOneSub
      = invOneSub * ((1 - PowerSeries.X) * PowerSeries.derivative invOneSub) := by
          rw [← mul_assoc, invOneSub_mul_one_sub_X, one_mul]
    _ = invOneSub * invOneSub := by rw [h1]
    _ = invOneSub ^ 2 := (sq _).symm

/-- Formal derivative of `invOneSub ^ K` in `PowerSeries ℤ`:
`d⁄dX (invOneSub ^ K) = C (K : ℤ) * invOneSub ^ (K + 1)`. -/
theorem derivative_invOneSub_pow (K : ℕ) :
    PowerSeries.derivative (invOneSub ^ K) = PowerSeries.C (K : ℤ) * invOneSub ^ (K + 1) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [pow_succ, Derivation.leibniz, ih, derivative_invOneSub, smul_eq_mul, smul_eq_mul]
    push_cast
    rw [map_add, map_one]
    ring

/-- **Key Residue-Zero Lemma in `PowerSeries ℤ`:**
For ANY `F : PowerSeries ℤ` and ANY `M : ℕ`, the `X^M` coefficient of `X * d⁄dX F - C M * F` is `0`. -/
theorem coeff_X_mul_derivative_sub_C_mul (F : PowerSeries ℤ) (M : ℕ) :
    PowerSeries.coeff M (PowerSeries.X * PowerSeries.derivative F - PowerSeries.C (M : ℤ) * F) = 0 := by
  rw [map_sub, PowerSeries.coeff_C_mul]
  cases M with
  | zero =>
    simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- **Exact `ℤ[X]` Creative-Telescoping Derivative Identity for `U_n(X)`:**
With `w = X(1 - X)` and `U_n = (2X - 1) Q(w) B_w(n, w) P_w(w)^n ∈ ℤ[X]`,
`w * U_n' - (2n + 6)(1 - 2X) U_n = ∑_{k=0}^3 c_k(n) w^{6 - 2k} P_u^{n+k}`. -/
theorem szzb_poly_ct_identity (n : ℕ) :
    let w : Polynomial ℤ := Polynomial.X * (1 - Polynomial.X)
    let U : Polynomial ℤ :=
      (2 * Polynomial.X - 1) * szzbQVal w * szzbBwVal n w * (szzbPwVal w) ^ n
    w * Polynomial.derivative U -
        Polynomial.C ((2 * n + 6 : ℕ) : ℤ) * (1 - 2 * Polynomial.X) * U =
      ∑ k : Fin 4, Polynomial.C (szzbRecC n k) * w ^ (6 - 2 * k.val) * szzbPuPoly ^ (n + k.val) := by
  intro w U
  have hdw : Polynomial.derivative w = 1 - 2 * Polynomial.X := by
    simp only [w, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
      Polynomial.derivative_one]
    ring
  have hd2X : Polynomial.derivative (2 * Polynomial.X - 1 : Polynomial ℤ) = 2 := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X]
  have hdw_pow : ∀ k : ℕ, Polynomial.derivative (w ^ k) =
      (k : Polynomial ℤ) * w ^ (k - 1) * (1 - 2 * Polynomial.X) := fun k => by
    rw [Polynomial.derivative_pow, Polynomial.C_eq_natCast, hdw]
  have hdQ : Polynomial.derivative (szzbQVal w) = szzbQDerivVal w * (1 - 2 * Polynomial.X) := by
    unfold szzbQVal szzbQDerivVal
    simp [hdw, hdw_pow]
    ring
  have hdBw : Polynomial.derivative (szzbBwVal n w) =
      szzbBwDerivVal n w * (1 - 2 * Polynomial.X) := by
    unfold szzbBwVal szzbBwDerivVal
    simp [hdw, hdw_pow]
    ring
  have hdPw : Polynomial.derivative (szzbPwVal w) =
      szzbPwDerivVal w * (1 - 2 * Polynomial.X) := by
    unfold szzbPwVal szzbPwDerivVal
    simp [hdw, hdw_pow]
    ring
  have hdU : Polynomial.derivative U =
      ((2 * szzbQVal w + (2 * Polynomial.X - 1) * szzbQDerivVal w * (1 - 2 * Polynomial.X)) *
          szzbBwVal n w +
        (2 * Polynomial.X - 1) * szzbQVal w * (szzbBwDerivVal n w * (1 - 2 * Polynomial.X))) *
        (szzbPwVal w) ^ n +
      (2 * Polynomial.X - 1) * szzbQVal w * szzbBwVal n w *
        ((n : Polynomial ℤ) * (szzbPwVal w) ^ (n - 1) * (szzbPwDerivVal w * (1 - 2 * Polynomial.X))) := by
    simp only [U, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_eq_natCast,
      hd2X, hdQ, hdBw, hdPw]
    ring
  have hPw_eq_Pu : szzbPwVal w = szzbPuPoly := by
    unfold szzbPwVal szzbPuPoly
    simp only [w]
    ring
  have h2X_sq : (2 * Polynomial.X - 1) * (1 - 2 * Polynomial.X) = -(1 - 4 * w) := by
    simp only [w]; ring
  have hPw_fac : (1 - 4 * w) * szzbQVal w = szzbPwVal w := rfl
  have hn_term : (n : Polynomial ℤ) * (1 - 4 * w) * szzbQVal w * (szzbPwVal w) ^ (n - 1) =
      (n : Polynomial ℤ) * (szzbPwVal w) ^ n := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]
      calc ((m + 1 : ℕ) : Polynomial ℤ) * (1 - 4 * w) * szzbQVal w * szzbPwVal w ^ m
          = ((m + 1 : ℕ) : Polynomial ℤ) * szzbPwVal w ^ m * ((1 - 4 * w) * szzbQVal w) := by ring
        _ = ((m + 1 : ℕ) : Polynomial ℤ) * (szzbPwVal w ^ m * szzbPwVal w) := by rw [hPw_fac]; ring
  rw [Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, add_zero, ← hPw_eq_Pu]
  have hct := szzb_ct_w_identity (R := Polynomial ℤ) n w
  have hC_int : ∀ z : ℤ, Polynomial.C z = (z : Polynomial ℤ) := fun z => by simp
  have hC_nat : Polynomial.C ((2 * n + 6 : ℕ) : ℤ) = ((2 * n + 6 : ℕ) : Polynomial ℤ) := by simp
  rw [hdU, hC_nat, hC_int, hC_int, hC_int, hC_int]
  have hRHS_eq :
      (szzbRecC n 0 : Polynomial ℤ) * w ^ (6 - 2 * 0) * szzbPwVal w ^ n +
      (szzbRecC n 1 : Polynomial ℤ) * w ^ (6 - 2 * 1) * szzbPwVal w ^ (n + 1) +
      (szzbRecC n 2 : Polynomial ℤ) * w ^ (6 - 2 * 2) * szzbPwVal w ^ (n + 2) +
      (szzbRecC n 3 : Polynomial ℤ) * w ^ (6 - 2 * 3) * szzbPwVal w ^ (n + 3) =
      szzbPwVal w ^ n *
        ((szzbRecC n 0 : Polynomial ℤ) * w ^ 6 +
         (szzbRecC n 1 : Polynomial ℤ) * w ^ 4 * szzbPwVal w +
         (szzbRecC n 2 : Polynomial ℤ) * w ^ 2 * szzbPwVal w ^ 2 +
         (szzbRecC n 3 : Polynomial ℤ) * szzbPwVal w ^ 3) := by
    have hp1 : szzbPwVal w ^ (n + 1) = szzbPwVal w ^ n * szzbPwVal w := pow_succ _ _
    have hp2 : szzbPwVal w ^ (n + 2) = szzbPwVal w ^ n * szzbPwVal w ^ 2 := by rw [← pow_add]
    have hp3 : szzbPwVal w ^ (n + 3) = szzbPwVal w ^ n * szzbPwVal w ^ 3 := by rw [← pow_add]
    rw [hp1, hp2, hp3]
    ring
  rw [hRHS_eq, hct]
  simp only [U]
  linear_combination
    w * szzbBwVal n w * szzbPwDerivVal w *
        (szzbQVal w * szzbPwVal w ^ (n - 1) * (n : Polynomial ℤ) * h2X_sq - hn_term) +
    w * szzbPwVal w ^ n *
        (szzbQDerivVal w * szzbBwVal n w + szzbQVal w * szzbBwDerivVal n w) * h2X_sq -
    ((2 * n + 6 : ℕ) : Polynomial ℤ) * szzbPwVal w ^ n * szzbQVal w * szzbBwVal n w * h2X_sq

/-- **Exact 4-Term Integer Recurrence for `szzbFourB` (`4 * b_n`):**
Proved purely algebraically in `PowerSeries ℤ` with ZERO use of `Irrational Real.pi`! -/
theorem szzbFourB_recurrence (n : ℕ) :
    ∑ k : Fin 4, szzbRecC n k * szzbFourB (n + k) = 0 := by
  let w : Polynomial ℤ := Polynomial.X * (1 - Polynomial.X)
  let U : Polynomial ℤ :=
    (2 * Polynomial.X - 1) * szzbQVal w * szzbBwVal n w * (szzbPwVal w) ^ n
  let M : ℕ := 2 * n + 6
  let F : PowerSeries ℤ := (U : PowerSeries ℤ) * invOneSub ^ M
  have hpoly : w * Polynomial.derivative U -
      Polynomial.C (M : ℤ) * (1 - 2 * Polynomial.X) * U =
      ∑ k : Fin 4, Polynomial.C (szzbRecC n k) * w ^ (6 - 2 * k.val) * szzbPuPoly ^ (n + k.val) :=
    szzb_poly_ct_identity n
  -- Coerce the polynomial identity into PowerSeries ℤ and multiply by invOneSub ^ (M + 1)
  have hps :
      (PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative (U : PowerSeries ℤ) -
        PowerSeries.C (M : ℤ) * (1 - 2 * PowerSeries.X) * (U : PowerSeries ℤ)) *
        invOneSub ^ (M + 1) =
      ∑ k : Fin 4, PowerSeries.C (szzbRecC n k) * PowerSeries.X ^ (6 - 2 * k.val) *
        (((szzbPuPoly ^ (n + k.val) : Polynomial ℤ) : PowerSeries ℤ) *
          invOneSub ^ (2 * (n + k.val) + 1)) := by
    let φ : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
    have hcoe : φ (w * Polynomial.derivative U - Polynomial.C (M : ℤ) * (1 - 2 * Polynomial.X) * U) =
        φ (∑ k : Fin 4, Polynomial.C (szzbRecC n k) * w ^ (6 - 2 * k.val) * szzbPuPoly ^ (n + k.val)) :=
      congrArg φ hpoly
    have hLHS_coe : φ (w * Polynomial.derivative U - Polynomial.C (M : ℤ) * (1 - 2 * Polynomial.X) * U) =
        PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative (U : PowerSeries ℤ) -
        PowerSeries.C (M : ℤ) * (1 - 2 * PowerSeries.X) * (U : PowerSeries ℤ) := by
      rw [map_sub φ, map_mul φ w (Polynomial.derivative U),
        map_mul φ (Polynomial.C (M : ℤ) * (1 - 2 * Polynomial.X)) U,
        map_mul φ (Polynomial.C (M : ℤ)) (1 - 2 * Polynomial.X)]
      have hw_coe : φ w = PowerSeries.X * (1 - PowerSeries.X) := by simp [φ, w]
      have h12X_coe : φ (1 - 2 * Polynomial.X) = 1 - 2 * PowerSeries.X := by
        rw [map_sub φ, map_one φ, map_mul φ, map_ofNat φ]
        simp [φ]
      have hdU_coe : φ (Polynomial.derivative U) = PowerSeries.derivative (U : PowerSeries ℤ) :=
        (PowerSeries.derivative_coe U).symm
      have hCM_coe : φ (Polynomial.C (M : ℤ)) = PowerSeries.C (M : ℤ) := Polynomial.coe_C _
      rw [hw_coe, h12X_coe, hdU_coe, hCM_coe]
      rfl
    rw [hLHS_coe, map_sum] at hcoe
    have hcoe_mul := congrArg (· * invOneSub ^ (M + 1)) hcoe
    rw [hcoe_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : 6 - 2 * k.val + (2 * (n + k.val) + 1) = M + 1 := by
      have := k.isLt; simp only [M]; omega
    have hw_coe : φ w = PowerSeries.X * (1 - PowerSeries.X) := by simp [φ, w]
    have hterm_coe : φ (Polynomial.C (szzbRecC n k) * w ^ (6 - 2 * k.val) * szzbPuPoly ^ (n + k.val)) =
        PowerSeries.C (szzbRecC n k) * (PowerSeries.X * (1 - PowerSeries.X)) ^ (6 - 2 * k.val) *
          ((szzbPuPoly ^ (n + k.val) : Polynomial ℤ) : PowerSeries ℤ) := by
      rw [map_mul φ, map_mul φ, map_pow φ, hw_coe]
      simp only [φ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    rw [hterm_coe]
    calc PowerSeries.C (szzbRecC n k) * (PowerSeries.X * (1 - PowerSeries.X)) ^ (6 - 2 * k.val) *
          ((szzbPuPoly ^ (n + k.val) : Polynomial ℤ) : PowerSeries ℤ) * invOneSub ^ (M + 1)
        = PowerSeries.C (szzbRecC n k) * PowerSeries.X ^ (6 - 2 * k.val) *
            ((1 - PowerSeries.X) * invOneSub) ^ (6 - 2 * k.val) *
            (((szzbPuPoly ^ (n + k.val) : Polynomial ℤ) : PowerSeries ℤ) *
              invOneSub ^ (2 * (n + k.val) + 1)) := by
            rw [← hk, pow_add, mul_pow, mul_pow]; ring
      _ = PowerSeries.C (szzbRecC n k) * PowerSeries.X ^ (6 - 2 * k.val) *
            (((szzbPuPoly ^ (n + k.val) : Polynomial ℤ) : PowerSeries ℤ) *
              invOneSub ^ (2 * (n + k.val) + 1)) := by
            rw [one_sub_X_mul_invOneSub, one_pow, mul_one]
  -- Identify the LHS with X * d⁄dX F - C M * F
  have hLHS :
      (PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative (U : PowerSeries ℤ) -
        PowerSeries.C (M : ℤ) * (1 - 2 * PowerSeries.X) * (U : PowerSeries ℤ)) *
        invOneSub ^ (M + 1) =
      PowerSeries.X * PowerSeries.derivative F - PowerSeries.C (M : ℤ) * F := by
    have hdF : PowerSeries.derivative F =
        PowerSeries.derivative (U : PowerSeries ℤ) * invOneSub ^ M +
        (U : PowerSeries ℤ) * (PowerSeries.C (M : ℤ) * invOneSub ^ (M + 1)) := by
      simp only [F, Derivation.leibniz, derivative_invOneSub_pow, smul_eq_mul]
      ring
    rw [hdF]
    have h1 : (1 - PowerSeries.X) * invOneSub ^ (M + 1) = invOneSub ^ M := by
      rw [pow_succ', ← mul_assoc, one_sub_X_mul_invOneSub, one_mul]
    have h2 : (1 - 2 * PowerSeries.X) * invOneSub ^ (M + 1) =
        invOneSub ^ M - PowerSeries.X * invOneSub ^ (M + 1) := by
      have : (1 - 2 * PowerSeries.X : PowerSeries ℤ) = (1 - PowerSeries.X) - PowerSeries.X := by ring
      rw [this, sub_mul, h1]
    simp only [F]
    calc (PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative (U : PowerSeries ℤ) -
            PowerSeries.C (M : ℤ) * (1 - 2 * PowerSeries.X) * (U : PowerSeries ℤ)) *
            invOneSub ^ (M + 1)
        = PowerSeries.X * PowerSeries.derivative (U : PowerSeries ℤ) *
            ((1 - PowerSeries.X) * invOneSub ^ (M + 1)) -
          PowerSeries.C (M : ℤ) * (U : PowerSeries ℤ) *
            ((1 - 2 * PowerSeries.X) * invOneSub ^ (M + 1)) := by ring
      _ = PowerSeries.X * PowerSeries.derivative (U : PowerSeries ℤ) * invOneSub ^ M -
          PowerSeries.C (M : ℤ) * (U : PowerSeries ℤ) *
            (invOneSub ^ M - PowerSeries.X * invOneSub ^ (M + 1)) := by rw [h1, h2]
      _ = PowerSeries.X *
            (PowerSeries.derivative (U : PowerSeries ℤ) * invOneSub ^ M +
              (U : PowerSeries ℤ) * (PowerSeries.C (M : ℤ) * invOneSub ^ (M + 1))) -
          PowerSeries.C (M : ℤ) * ((U : PowerSeries ℤ) * invOneSub ^ M) := by ring
  -- Extract PowerSeries.coeff M on both sides!
  have hzero := coeff_X_mul_derivative_sub_C_mul F M
  rw [← hLHS, hps, map_sum] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  congr 1
  have hM_eq : M = 2 * (n + k.val) + (6 - 2 * k.val) := by
    have := k.isLt; simp only [M]; omega
  have hshift : PowerSeries.coeff M
      (PowerSeries.X ^ (6 - 2 * k.val) *
        (((szzbPuPoly ^ (n + k.val) : Polynomial ℤ) : PowerSeries ℤ) *
          invOneSub ^ (2 * (n + k.val) + 1))) =
      PowerSeries.coeff (2 * (n + k.val))
        (((szzbPuPoly ^ (n + k.val) : Polynomial ℤ) : PowerSeries ℤ) *
          invOneSub ^ (2 * (n + k.val) + 1)) := by
    rw [hM_eq, mul_comm (PowerSeries.X ^ (6 - 2 * k.val)), PowerSeries.coeff_mul_X_pow]
  rw [hshift]
  have h2n : 2 * (n + k.val) = 2 * (n + k.val) + 1 - 1 := by omega
  rw [h2n]
  exact szzbPoleCoeff_eq_powerSeries_coeff (n + k.val) 1 le_rfl (by omega)

/-- **Exact 4-Term Recurrence for `szzbB`:**
`∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbB (n + k) = 0`. -/
theorem szzbB_recurrence (n : ℕ) :
    ∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbB (n + k) = 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ) / 4) (szzbFourB_recurrence n)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_div, Finset.sum_div] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold szzbB
  ring

/-- **Exact 4-Term Recurrence for `szzbA` (Zero `Irrational π` Needed!):**
Follows directly from `szzbI_recurrence`, `szzbI_eq`, and `szzbB_recurrence`. -/
theorem szzbA_recurrence (n : ℕ) :
    ∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbA (n + k) = 0 := by
  have hI := szzbI_recurrence n
  have hB := szzbB_recurrence n
  have hsplit : ∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbI (n + k) =
      (∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbA (n + k)) +
      (∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbB (n + k)) * Real.pi := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [szzbI_eq]
    ring
  rw [hsplit, hB, zero_mul, add_zero] at hI
  exact hI

/-- Rescaled real recurrence coefficients `c̃_n(k) = c_k(n) / (4 * lcmUpto (2*(n + k)))` for the
cleared integer sequences `szzbP` and `szzbQ`. -/
noncomputable def szzbScaledRecC (n : ℕ) (k : Fin 4) : ℝ :=
  (szzbRecC n k : ℝ) / (4 * (lcmUpto (2 * (n + k.val)) : ℝ))

theorem szzbScaledRecC_last_ne_zero (n : ℕ) :
    szzbScaledRecC n (Fin.last 3) ≠ 0 := by
  unfold szzbScaledRecC
  refine div_ne_zero ?_ ?_
  · exact_mod_cast szzbRecC_last_ne_zero n
  · have hpos : (0 : ℝ) < (lcmUpto (2 * (n + (Fin.last 3).val)) : ℝ) := by
      exact_mod_cast lcmUpto_pos _
    positivity

theorem szzbP_recurrence (n : ℕ) :
    ∑ k : Fin 4, szzbScaledRecC n k * (szzbP (n + k) : ℝ) = 0 := by
  have hA := szzbA_recurrence n
  have heq : ∑ k : Fin 4, szzbScaledRecC n k * (szzbP (n + k) : ℝ) =
      -(∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbA (n + k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold szzbScaledRecC
    rw [szzbP_cast]
    have hpos : (0 : ℝ) < (lcmUpto (2 * (n + k.val)) : ℝ) := by exact_mod_cast lcmUpto_pos _
    have hne : (lcmUpto (2 * (n + k.val)) : ℝ) ≠ 0 := hpos.ne'
    field_simp [hne]
  rw [heq, hA, neg_zero]

theorem szzbQ_recurrence (n : ℕ) :
    ∑ k : Fin 4, szzbScaledRecC n k * (szzbQ (n + k) : ℝ) = 0 := by
  have hB := szzbB_recurrence n
  have heq : ∑ k : Fin 4, szzbScaledRecC n k * (szzbQ (n + k) : ℝ) =
      ∑ k : Fin 4, (szzbRecC n k : ℝ) * szzbB (n + k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold szzbScaledRecC
    rw [szzbQ_cast]
    have hpos : (0 : ℝ) < (lcmUpto (2 * (n + k.val)) : ℝ) := by exact_mod_cast lcmUpto_pos _
    have hne : (lcmUpto (2 * (n + k.val)) : ℝ) ≠ 0 := hpos.ne'
    field_simp [hne]
  rw [heq, hB]

/-- Exact evaluation at `n = 0`: `szzbFourB 0 = 1`, `szzbA 0 = 0`, `szzbB 0 = 1 / 4`,
and `szzbI 0 = Real.pi / 4 > 0`. -/
theorem szzbFourB_zero : szzbFourB 0 = 1 := by
  simp [szzbFourB, szzbPoleCoeff]

theorem szzbA_zero : szzbA 0 = 0 := by
  simp [szzbA]

theorem szzbB_zero : szzbB 0 = 1 / 4 := by
  simp [szzbB, szzbFourB_zero]

theorem szzbI_zero : szzbI 0 = Real.pi / 4 := by
  rw [szzbI_eq, szzbA_zero, szzbB_zero]
  ring

theorem szzbI_zero_pos : 0 < szzbI 0 := by
  rw [szzbI_zero]
  linarith [Real.pi_pos]

/-- **Backward-Induction Non-Vanishing (`szzbI m ≠ 0` Infinitely Often, Without `irrational_pi`!):**
Since `c₀(n) < 0` for all `n : ℕ`, if `szzbI m = 0` for all `m ≥ N`, downward induction forces
`szzbI 0 = 0`, contradicting `szzbI 0 = Real.pi / 4 > 0`. -/
theorem szzbI_ne_zero_frequently (N : ℕ) : ∃ m ≥ N, szzbI m ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : ∀ k : ℕ, (∀ m ≥ k, szzbI m = 0) → szzbI 0 = 0 := by
    intro k
    induction k with
    | zero => intro hk; exact hk 0 le_rfl
    | succ k ih =>
      intro hk
      apply ih
      intro m hm
      by_cases hmk : m = k
      · subst hmk
        have hrec := szzbI_recurrence m
        rw [Fin.sum_univ_four] at hrec
        have h1 : szzbI (m + 1) = 0 := hk (m + 1) (by omega)
        have h2 : szzbI (m + 2) = 0 := hk (m + 2) (by omega)
        have h3 : szzbI (m + 3) = 0 := hk (m + 3) (by omega)
        have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, add_zero,
          h1, h2, h3, mul_zero] at hrec
        have hc0 : (szzbRecC m 0 : ℝ) ≠ 0 := by exact_mod_cast szzbRecC_zero_ne_zero m
        exact (mul_eq_zero.mp hrec).resolve_left hc0
      · exact hk m (by omega)
  have h0 : szzbI 0 = 0 := hzero N h
  linarith [szzbI_zero_pos]

theorem szzb_cleared_form_ne_zero_frequently (N : ℕ) :
    ∃ m ≥ N, (szzbQ m : ℝ) * Real.pi - (szzbP m : ℝ) ≠ 0 := by
  obtain ⟨m, hm, hne⟩ := szzbI_ne_zero_frequently N
  refine ⟨m, hm, ?_⟩
  rw [szzb_cleared_linear_form]
  have hlcm : (0 : ℝ) < (lcmUpto (2 * m) : ℝ) := by exact_mod_cast lcmUpto_pos (2 * m)
  exact mul_ne_zero (by positivity) hne

/-! ## Section 7: Elementary Growth Bound `|szzbFourB n| ≤ 226 ^ n` & Denominator Bound -/

/-- Nonnegative-coefficient majorant polynomial `2 + 22 X + 81 X² + 100 X³` for `szzbPwPoly`. -/
noncomputable def szzbPwMaj : Polynomial ℝ :=
  2 + 22 * Polynomial.X + 81 * Polynomial.X ^ 2 + 100 * Polynomial.X ^ 3

theorem szzbPwMaj_natDegree_le : szzbPwMaj.natDegree ≤ 3 := by
  unfold szzbPwMaj
  compute_degree!

theorem szzbPwMaj_coeff_nonneg (k : ℕ) : 0 ≤ szzbPwMaj.coeff k := by
  unfold szzbPwMaj
  rcases k with _ | _ | _ | _ | k
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

theorem abs_szzbPwPoly_coeff_le_maj (k : ℕ) :
    |(szzbPwPoly.coeff k : ℝ)| ≤ szzbPwMaj.coeff k := by
  rw [szzbPwPoly_expanded]
  unfold szzbPwMaj
  rcases k with _ | _ | _ | _ | k
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- Coefficientwise majorization is preserved under arbitrary polynomial powers. -/
theorem abs_pow_coeff_le_maj_pow {p q : Polynomial ℝ}
    (hmaj : ∀ k, |p.coeff k| ≤ q.coeff k) (n k : ℕ) :
    |(p ^ n).coeff k| ≤ (q ^ n).coeff k := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun ab _ => ?_
    rw [abs_mul]
    exact mul_le_mul (ih ab.1) (hmaj ab.2) (abs_nonneg _)
      (le_trans (abs_nonneg _) (ih ab.1))

theorem szzbPwMaj_pow_coeff_nonneg (n k : ℕ) : 0 ≤ (szzbPwMaj ^ n).coeff k :=
  le_trans (abs_nonneg _) (abs_pow_coeff_le_maj_pow
    (p := szzbPwPoly.map (Int.castRingHom ℝ)) (q := szzbPwMaj)
    (fun j => by simpa [Polynomial.coeff_map] using abs_szzbPwPoly_coeff_le_maj j) n k)

theorem abs_szzbPwPoly_pow_coeff_le (n k : ℕ) :
    |((szzbPwPoly ^ n).coeff k : ℝ)| ≤ (szzbPwMaj ^ n).coeff k := by
  have h := abs_pow_coeff_le_maj_pow
    (p := szzbPwPoly.map (Int.castRingHom ℝ)) (q := szzbPwMaj)
    (fun j => by simpa [Polynomial.coeff_map] using abs_szzbPwPoly_coeff_le_maj j) n k
  rw [← Polynomial.map_pow, Polynomial.coeff_map] at h
  simpa using h

/-- **Elementary Exponential Growth Bound on `4 * b_n`:**
For every `n : ℕ`, `|(szzbFourB n : ℝ)| ≤ (226 : ℝ) ^ n`. -/
theorem abs_szzbFourB_le (n : ℕ) : |(szzbFourB n : ℝ)| ≤ (226 : ℝ) ^ n := by
  rw [szzbFourB_eq_sum]
  push_cast
  have htri : |∑ m ∈ Finset.range (2 * n + 1),
        ((szzbPwPoly ^ n).coeff m : ℝ) * (Nat.choose (4 * n - 2 * m) (2 * n - m) : ℝ)| ≤
      ∑ m ∈ Finset.range (2 * n + 1),
        (szzbPwMaj ^ n).coeff m * ((16 : ℝ) ^ n * ((1 / 4 : ℝ) ^ m)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [abs_mul, abs_of_nonneg (a := (Nat.choose (4 * n - 2 * m) (2 * n - m) : ℝ))
      (Nat.cast_nonneg _)]
    have hch : (Nat.choose (4 * n - 2 * m) (2 * n - m) : ℝ) ≤ (16 : ℝ) ^ n * (1 / 4 : ℝ) ^ m := by
      have hnat : Nat.choose (4 * n - 2 * m) (2 * n - m) ≤ 4 ^ (2 * n - m) := by
        have heq : 4 * n - 2 * m = 2 * (2 * n - m) := by omega
        rw [heq]
        calc (2 * (2 * n - m)).choose (2 * n - m)
            ≤ 2 ^ (2 * (2 * n - m)) := Nat.choose_le_two_pow _ _
          _ = 4 ^ (2 * n - m) := by rw [pow_mul]; norm_num
      have hR : (Nat.choose (4 * n - 2 * m) (2 * n - m) : ℝ) ≤ (4 : ℝ) ^ (2 * n - m) := by
        exact_mod_cast hnat
      have hpow : (4 : ℝ) ^ (2 * n - m) = (16 : ℝ) ^ n * (1 / 4 : ℝ) ^ m := by
        have hmle : m ≤ 2 * n := by omega
        have h16 : (16 : ℝ) ^ n = (4 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
        rw [h16, one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero m (by norm_num)),
          ← pow_add, Nat.sub_add_cancel hmle]
      rwa [hpow] at hR
    exact mul_le_mul (abs_szzbPwPoly_pow_coeff_le n m) hch (Nat.cast_nonneg _)
      (szzbPwMaj_pow_coeff_nonneg n m)
  have hsub : Finset.range (2 * n + 1) ⊆ Finset.range (3 * n + 1) :=
    Finset.range_mono (by omega)
  have hext : ∑ m ∈ Finset.range (2 * n + 1),
        (szzbPwMaj ^ n).coeff m * ((16 : ℝ) ^ n * ((1 / 4 : ℝ) ^ m)) ≤
      ∑ m ∈ Finset.range (3 * n + 1),
        (szzbPwMaj ^ n).coeff m * ((16 : ℝ) ^ n * ((1 / 4 : ℝ) ^ m)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
      mul_nonneg (szzbPwMaj_pow_coeff_nonneg n m) (by positivity)
  have heval : ∑ m ∈ Finset.range (3 * n + 1),
        (szzbPwMaj ^ n).coeff m * ((16 : ℝ) ^ n * ((1 / 4 : ℝ) ^ m)) =
      (226 : ℝ) ^ n := by
    have hpull : ∑ m ∈ Finset.range (3 * n + 1),
          (szzbPwMaj ^ n).coeff m * ((16 : ℝ) ^ n * ((1 / 4 : ℝ) ^ m)) =
        (16 : ℝ) ^ n * ∑ m ∈ Finset.range (3 * n + 1),
          (szzbPwMaj ^ n).coeff m * (1 / 4 : ℝ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hpull]
    have hdeg : (szzbPwMaj ^ n).natDegree < 3 * n + 1 := by
      refine Nat.lt_succ_of_le (le_trans Polynomial.natDegree_pow_le ?_)
      calc n * szzbPwMaj.natDegree ≤ n * 3 := Nat.mul_le_mul_left n szzbPwMaj_natDegree_le
        _ = 3 * n := Nat.mul_comm n 3
    rw [← Polynomial.eval_eq_sum_range' hdeg, Polynomial.eval_pow]
    have hmaj_eval : szzbPwMaj.eval (1 / 4 : ℝ) = 113 / 8 := by
      unfold szzbPwMaj
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      norm_num
    rw [hmaj_eval, ← mul_pow]
    norm_num
  exact (htri.trans hext).trans_eq heval

/-- Growth rate exponent `σ = log (226 * (149 / 50) ^ 2)` for `szzbQ n`. -/
noncomputable def szzbSigma : ℝ :=
  Real.log (226 * ((149 : ℝ) / 50) ^ 2)

theorem szzbSigma_pos : 0 < szzbSigma := by
  unfold szzbSigma
  exact Real.log_pos (by norm_num)

/-- **Exponential Denominator Growth Bound for `szzbQ n` (PNT-Free):**
For every `n : ℕ`, `|(szzbQ n : ℝ)| ≤ chebSubThreeConst * exp (szzbSigma * n)`. -/
theorem abs_szzbQ_le (n : ℕ) :
    |(szzbQ n : ℝ)| ≤ (chebSubThreeConst : ℝ) * Real.exp (szzbSigma * n) := by
  unfold szzbQ
  push_cast
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hlcm := lcmUpto_cast_le_149_div_50_pow (2 * n)
  have hB := abs_szzbFourB_le n
  have hbase_pos : (0 : ℝ) < 226 * ((149 : ℝ) / 50) ^ 2 := by positivity
  have hexp : Real.exp (szzbSigma * n) = (226 * ((149 : ℝ) / 50) ^ 2) ^ n := by
    unfold szzbSigma
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hbase_pos]
  rw [hexp, mul_pow, ← pow_mul]
  calc (lcmUpto (2 * n) : ℝ) * |(szzbFourB n : ℝ)|
      ≤ ((chebSubThreeConst : ℝ) * ((149 : ℝ) / 50) ^ (2 * n)) * (226 : ℝ) ^ n :=
        mul_le_mul hlcm hB (abs_nonneg _) (by positivity)
    _ = (chebSubThreeConst : ℝ) * ((226 : ℝ) ^ n * ((149 : ℝ) / 50) ^ (2 * n)) := by ring

/-! ## Section 8: Two-Interval Nonnegative Bernstein Contour Decay Bounds -/

/-- Complex `normSq` factorization along the rightward parabola `γ₁(y) = -(y²/4) + i y`. -/
theorem parabola_num_normSq (y : ℝ) :
    let t : ℂ := -((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)
    let u : ℝ := y ^ 2
    Complex.normSq (t ^ 2 * szzbP4 t) =
      u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
        (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400) / 16777216 := by
  intro t u
  simp [t, u, szzbP4, Complex.normSq_apply, pow_succ, pow_zero]
  ring

theorem parabola_den_normSq (y : ℝ) :
    let t : ℂ := -((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)
    let u : ℝ := y ^ 2
    Complex.normSq (szzbQ2 t) = (u ^ 2 - 24 * u + 400) * (u ^ 2 + 56 * u + 400) / 256 := by
  intro t u
  simp [t, u, szzbQ2, Complex.normSq_apply, pow_succ, pow_zero]
  ring

/-- **Two-Interval Exact Nonnegative Bernstein Positivity Certificate (Parabola `21 / 400`):**
On `u ∈ [0, 4]` (splitting at `12 / 5`),
`441 * 256 * (u² - 24 u + 400)² (u² + 56 u + 400)² ≥ 160000 * u² (4 - u)² (u + 16)² (u² + 24 u + 400) (u⁴ + 48 u³ + 736 u² - 256 u + 6400)`. -/
theorem parabola_bernstein_gap_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    (160000 : ℝ) * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
        (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400)) ≤
      441 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) := by
  suffices hgap : 0 ≤ 441 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
      160000 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
        (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400)) by linarith
  by_cases hmid : u ≤ 12 / 5
  · set s : ℝ := 5 * u
    set t : ℝ := 12 - 5 * u
    have hs : 0 ≤ s := by linarith
    have ht : 0 ≤ t := by linarith
    have hid : (23066015625 : ℝ) *
        (441 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
          160000 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
            (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) =
        (7476806640625 : ℝ) * t ^ 12 + (92592773437500 : ℝ) * s * t ^ 11 +
          (500034042968750 : ℝ) * s ^ 2 * t ^ 10 + (1573920467812500 : ℝ) * s ^ 3 * t ^ 9 +
          (3224497613180625 : ℝ) * s ^ 4 * t ^ 8 + (4512867511119000 : ℝ) * s ^ 5 * t ^ 7 +
          (4378635606203400 : ℝ) * s ^ 6 * t ^ 6 + (2910979415809440 : ℝ) * s ^ 7 * t ^ 5 +
          (1271816102642064 : ℝ) * s ^ 8 * t ^ 4 + (333441872025856 : ℝ) * s ^ 9 * t ^ 3 +
          (42701256566784 : ℝ) * s ^ 10 * t ^ 2 + (1422979997696 : ℝ) * s ^ 11 * t +
          (63576883200 : ℝ) * s ^ 12 := by
      simp only [s, t]; ring
    have hnn : 0 ≤ (23066015625 : ℝ) *
        (441 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
          160000 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
            (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) := by
      rw [hid]; positivity
    linarith
  · set s : ℝ := 5 * u - 12
    set t : ℝ := 20 - 5 * u
    have hs : 0 ≤ s := by linarith
    have ht : 0 ≤ t := by linarith
    have hid : (6250000 : ℝ) *
        (441 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
          160000 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
            (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) =
        (2235124800 : ℝ) * t ^ 12 + (11351402304 : ℝ) * s * t ^ 11 +
          (465543296096 : ℝ) * s ^ 2 * t ^ 10 + (4827976082664 : ℝ) * s ^ 3 * t ^ 9 +
          (23193060589641 : ℝ) * s ^ 4 * t ^ 8 + (65462733894140 : ℝ) * s ^ 5 * t ^ 7 +
          (119712337862850 : ℝ) * s ^ 6 * t ^ 6 + (147865344861500 : ℝ) * s ^ 7 * t ^ 5 +
          (124520851363125 : ℝ) * s ^ 8 * t ^ 4 + (70226150125000 : ℝ) * s ^ 9 * t ^ 3 +
          (25167926562500 : ℝ) * s ^ 10 * t ^ 2 + (5099062500000 : ℝ) * s ^ 11 * t +
          (430664062500 : ℝ) * s ^ 12 := by
      simp only [s, t]; ring
    have hnn : 0 ≤ (6250000 : ℝ) *
        (441 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) -
          160000 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
            (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) := by
      rw [hid]; positivity
    linarith

/-- Pointwise kernel norm bound on the rightward parabola `γ₁(y) = -(y²/4) + i y`, `y ∈ [-2, 2]`:
`‖t² P₄(t) / Q₂(t)²‖ ≤ 21 / 400`. -/
theorem parabola_kernel_norm_le {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    let t : ℂ := -((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)
    ‖t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2‖ ≤ 21 / 400 := by
  intro t
  set u : ℝ := y ^ 2 with hu_def
  have hu0 : 0 ≤ u := sq_nonneg y
  have hu4 : u ≤ 4 := by
    rw [Set.mem_Icc] at hy
    nlinarith
  have hQ_sq : (400 : ℝ) ≤ Complex.normSq (szzbQ2 t) := by
    rw [parabola_den_normSq y]
    have h1 : (320 : ℝ) ≤ u ^ 2 - 24 * u + 400 := by nlinarith
    have h2 : (400 : ℝ) ≤ u ^ 2 + 56 * u + 400 := by nlinarith
    nlinarith
  have hQ_pos : 0 < Complex.normSq (szzbQ2 t) := by linarith
  have hsq : ‖t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2‖ ^ 2 ≤ ((21 : ℝ) / 400) ^ 2 := by
    rw [norm_div, norm_pow, div_pow, Complex.sq_norm, Complex.sq_norm]
    rw [div_le_iff₀ (by positivity)]
    have hnum := parabola_num_normSq y
    have hden := parabola_den_normSq y
    rw [hnum, hden]
    have hbern := parabola_bernstein_gap_nonneg hu0 hu4
    have hcalc : (21 / 400 : ℝ) ^ 2 *
        (((u ^ 2 - 24 * u + 400) * (u ^ 2 + 56 * u + 400) / 256) ^ 2) =
        441 * (256 * (u ^ 2 - 24 * u + 400) ^ 2 * (u ^ 2 + 56 * u + 400) ^ 2) /
          (160000 * 16777216) := by ring
    have hcalc2 : u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
          (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400) / 16777216 =
        (160000 * (u ^ 2 * (4 - u) ^ 2 * (u + 16) ^ 2 * (u ^ 2 + 24 * u + 400) *
          (u ^ 4 + 48 * u ^ 3 + 736 * u ^ 2 - 256 * u + 6400))) /
          (160000 * 16777216) := by ring
    rw [hcalc, hcalc2]
    exact div_le_div_of_nonneg_right hbern (by positivity)
  nlinarith [norm_nonneg (t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2)]

/-- **Parabola Exponential Decay Bound (`|szzbI n| ≤ 2 * (21 / 400) ^ n`):**
Achieved purely via 1D-FTC contour deformation to `γ₁(y) = -(y²/4) + i y` and the 2-interval
Bernstein kernel certificate! -/
theorem abs_szzbI_le_parabola (n : ℕ) :
    |szzbI n| ≤ 2 * ((21 : ℝ) / 400) ^ n := by
  have hnorm : |szzbI n| = ‖((szzbI n : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← szzb_parabola_integral_eq n, norm_div, Complex.norm_I, div_one]
  have hbound : ∀ y ∈ Set.uIoc (-2 : ℝ) 2,
      ‖szzbR n (-((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)) *
        (-((y / 2 : ℝ) : ℂ) + Complex.I)‖ ≤ (1 / 2 : ℝ) * ((21 : ℝ) / 400) ^ n := by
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
    have hQ_ne : szzbQ2 t ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hQ_norm; linarith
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
    have hk := parabola_kernel_norm_le hyIcc
    rw [hR_eq, norm_mul, norm_mul, norm_pow]
    calc ‖(5 : ℂ) / szzbQ2 t‖ * ‖t ^ 2 * szzbP4 t / szzbQ2 t ^ 2‖ ^ n *
          ‖-((y / 2 : ℝ) : ℂ) + Complex.I‖
        = (‖(5 : ℂ) / szzbQ2 t‖ * ‖-((y / 2 : ℝ) : ℂ) + Complex.I‖) *
            ‖t ^ 2 * szzbP4 t / szzbQ2 t ^ 2‖ ^ n := by ring
      _ ≤ ((1 / 4 : ℝ) * 2) * ((21 : ℝ) / 400) ^ n :=
          mul_le_mul (mul_le_mul h5Q hγ'_norm (norm_nonneg _) (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) hk n) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * ((21 : ℝ) / 400) ^ n := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc ‖∫ y in (-2 : ℝ)..2, szzbR n (-((y ^ 2 / 4 : ℝ) : ℂ) + Complex.I * (y : ℂ)) *
          (-((y / 2 : ℝ) : ℂ) + Complex.I)‖
      ≤ (1 / 2 : ℝ) * ((21 : ℝ) / 400) ^ n * |(2 : ℝ) - (-2 : ℝ)| := hint
    _ = 2 * ((21 : ℝ) / 400) ^ n := by norm_num; ring

/-- Complex `normSq` factorizations along the straight vertical segment `γ₀(y) = -1 + i y`. -/
theorem straight_num_normSq (y : ℝ) :
    let t : ℂ := -1 + Complex.I * (y : ℂ)
    let v : ℝ := y ^ 2
    Complex.normSq (t ^ 2 * szzbP4 t) = (v - 4) ^ 2 * (v + 1) ^ 2 * (v ^ 2 + 64) := by
  intro t v
  simp [t, v, szzbP4, Complex.normSq_apply, pow_succ, pow_zero]
  ring

theorem straight_den_normSq (y : ℝ) :
    let t : ℂ := -1 + Complex.I * (y : ℂ)
    let v : ℝ := y ^ 2
    Complex.normSq (szzbQ2 t) = (v + 16) * (v + 36) := by
  intro t v
  simp [t, v, szzbQ2, Complex.normSq_apply, pow_succ, pow_zero]
  ring

/-- **Two-Interval Exact Nonnegative Bernstein Positivity Certificate (Straight Segment `391 / 5000`):**
On `v ∈ [0, 4]` (splitting at `4 / 3`),
`391² * (v + 16)² (v + 36)² ≥ 5000² * (v - 4)² (v + 1)² (v² + 64)`. -/
theorem straight_bernstein_gap_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv4 : v ≤ 4) :
    (5000 : ℝ) ^ 2 * ((v - 4) ^ 2 * (v + 1) ^ 2 * (v ^ 2 + 64)) ≤
      391 ^ 2 * ((v + 16) ^ 2 * (v + 36) ^ 2) := by
  suffices hgap : 0 ≤ (391 : ℝ) ^ 2 * ((v + 16) ^ 2 * (v + 36) ^ 2) -
      5000 ^ 2 * ((v - 4) ^ 2 * (v + 1) ^ 2 * (v ^ 2 + 64)) by linarith
  by_cases hmid : v ≤ 4 / 3
  · set s : ℝ := 3 * v
    set t : ℝ := 4 - 3 * v
    have hs : 0 ≤ s := by linarith
    have ht : 0 ≤ t := by linarith
    have hid : (11664 : ℝ) *
        ((391 : ℝ) ^ 2 * ((v + 16) ^ 2 * (v + 36) ^ 2) -
          5000 ^ 2 * ((v - 4) ^ 2 * (v + 1) ^ 2 * (v ^ 2 + 64))) =
        (71539522704 : ℝ) * t ^ 6 + (318209613912 : ℝ) * s * t ^ 5 +
          (510814619001 : ℝ) * s ^ 2 * t ^ 4 + (352810113426 : ℝ) * s ^ 3 * t ^ 3 +
          (87922300761 : ℝ) * s ^ 4 * t ^ 2 + (661803912 : ℝ) * s ^ 5 * t +
          (1005088784 : ℝ) * s ^ 6 := by
      simp only [s, t]; ring
    have hnn : 0 ≤ (11664 : ℝ) *
        ((391 : ℝ) ^ 2 * ((v + 16) ^ 2 * (v + 36) ^ 2) -
          5000 ^ 2 * ((v - 4) ^ 2 * (v + 1) ^ 2 * (v ^ 2 + 64))) := by
      rw [hid]; positivity
    linarith
  · set s : ℝ := 3 * v - 4
    set t : ℝ := 12 - 3 * v
    have hs : 0 ≤ s := by linarith
    have ht : 0 ≤ t := by linarith
    have hid : (186624 : ℝ) *
        ((391 : ℝ) ^ 2 * ((v + 16) ^ 2 * (v + 36) ^ 2) -
          5000 ^ 2 * ((v - 4) ^ 2 * (v + 1) ^ 2 * (v ^ 2 + 64))) =
        (251272196 : ℝ) * t ^ 6 + (4191997572 : ℝ) * s * t ^ 5 +
          (116880517881 : ℝ) * s ^ 2 * t ^ 4 + (455353192080 : ℝ) * s ^ 3 * t ^ 3 +
          (656432865450 : ℝ) * s ^ 4 * t ^ 2 + (390075871500 : ℝ) * s ^ 5 * t +
          (69656405625 : ℝ) * s ^ 6 := by
      simp only [s, t]; ring
    have hnn : 0 ≤ (186624 : ℝ) *
        ((391 : ℝ) ^ 2 * ((v + 16) ^ 2 * (v + 36) ^ 2) -
          5000 ^ 2 * ((v - 4) ^ 2 * (v + 1) ^ 2 * (v ^ 2 + 64))) := by
      rw [hid]; positivity
    linarith

/-- **Straight-Segment Exponential Decay Bound (`|szzbI n| ≤ (391 / 5000) ^ n`):**
Using `γ₀(y) = -1 + i y` directly (yielding `¬ LiouvilleWith 22 Real.pi`). -/
theorem abs_szzbI_le_straight (n : ℕ) :
    |szzbI n| ≤ ((391 : ℝ) / 5000) ^ n := by
  have hnorm : |szzbI n| = ‖szzbIComplex n‖ := by
    rw [szzbIComplex_eq, ← szzbI_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  unfold szzbIComplex
  have hbound : ∀ y ∈ Set.uIoc (-2 : ℝ) 2,
      ‖szzbR n (-1 + Complex.I * (y : ℂ))‖ ≤ (1 / 4 : ℝ) * ((391 : ℝ) / 5000) ^ n := by
    intro y hy
    rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2), Set.mem_Ioc] at hy
    set t : ℂ := -1 + Complex.I * (y : ℂ)
    set v : ℝ := y ^ 2
    have hv0 : 0 ≤ v := sq_nonneg y
    have hv4 : v ≤ 4 := by nlinarith
    have hQ_sq : (576 : ℝ) ≤ Complex.normSq (szzbQ2 t) := by
      rw [straight_den_normSq y]; nlinarith
    have hQ_norm : (24 : ℝ) ≤ ‖szzbQ2 t‖ := by
      have : (24 : ℝ) ^ 2 ≤ ‖szzbQ2 t‖ ^ 2 := by rw [Complex.sq_norm]; linarith
      nlinarith [norm_nonneg (szzbQ2 t)]
    have hR_eq : szzbR n t = (5 / szzbQ2 t) * (t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2) ^ n := by
      unfold szzbR
      rw [div_pow, ← pow_mul, pow_succ' (szzbQ2 t) (2 * n), mul_div_mul_comm]
    have h5Q : ‖(5 : ℂ) / szzbQ2 t‖ ≤ 1 / 4 := by
      rw [norm_div, Complex.norm_ofNat, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hk_sq : ‖t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2‖ ^ 2 ≤ ((391 : ℝ) / 5000) ^ 2 := by
      rw [norm_div, norm_pow, div_pow, Complex.sq_norm, Complex.sq_norm,
        straight_num_normSq y, straight_den_normSq y, div_le_iff₀ (by positivity)]
      have hbern := straight_bernstein_gap_nonneg hv0 hv4
      have hcalc : ((391 : ℝ) / 5000) ^ 2 * ((v + 16) * (v + 36)) ^ 2 =
          391 ^ 2 * ((v + 16) ^ 2 * (v + 36) ^ 2) / 5000 ^ 2 := by ring
      rw [hcalc, le_div_iff₀ (by positivity)]
      linarith
    have hk : ‖t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2‖ ≤ 391 / 5000 := by
      nlinarith [norm_nonneg (t ^ 2 * szzbP4 t / (szzbQ2 t) ^ 2)]
    rw [hR_eq, norm_mul, norm_pow]
    exact mul_le_mul h5Q (pow_le_pow_left₀ (norm_nonneg _) hk n) (by positivity) (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc ‖∫ y in (-2 : ℝ)..2, szzbR n (-1 + Complex.I * (y : ℂ))‖
      ≤ (1 / 4 : ℝ) * ((391 : ℝ) / 5000) ^ n * |(2 : ℝ) - (-2 : ℝ)| := hint
    _ = ((391 : ℝ) / 5000) ^ n := by norm_num; ring

/-! ## Section 9: Main Theorems — PNT-Free, `irrational_pi`-Free & `hasSum_zeta_two`-Free `¬ LiouvilleWith 11 Real.pi` -/

/-- Parabola decay rate `τ = -log ((21 / 400) * (149 / 50) ^ 2) ≈ 0.763096 > 0`. -/
noncomputable def szzbParabolaTau : ℝ :=
  -Real.log (((21 : ℝ) / 400) * ((149 : ℝ) / 50) ^ 2)

/-- Straight-segment decay rate `τ₀ = -log ((391 / 5000) * (149 / 50) ^ 2) ≈ 0.364640 > 0`. -/
noncomputable def szzbStraightTau : ℝ :=
  -Real.log (((391 : ℝ) / 5000) * ((149 : ℝ) / 50) ^ 2)

theorem szzbParabolaTau_pos : 0 < szzbParabolaTau := by
  unfold szzbParabolaTau
  have hlt : ((21 : ℝ) / 400) * ((149 : ℝ) / 50) ^ 2 < 1 := by norm_num
  have hneg := Real.log_neg (by positivity) hlt
  linarith

theorem szzbStraightTau_pos : 0 < szzbStraightTau := by
  unfold szzbStraightTau
  have hlt : ((391 : ℝ) / 5000) * ((149 : ℝ) / 50) ^ 2 < 1 := by norm_num
  have hneg := Real.log_neg (by positivity) hlt
  linarith

theorem abs_szzb_cleared_form_le_parabola (n : ℕ) :
    |(szzbQ n : ℝ) * Real.pi - (szzbP n : ℝ)| ≤
      (8 * (chebSubThreeConst : ℝ)) * Real.exp (-szzbParabolaTau * n) := by
  rw [szzb_cleared_linear_form, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (Nat.cast_nonneg _)]
  have hlcm := lcmUpto_cast_le_149_div_50_pow (2 * n)
  have hI := abs_szzbI_le_parabola n
  have hbase_pos : (0 : ℝ) < ((21 : ℝ) / 400) * ((149 : ℝ) / 50) ^ 2 := by positivity
  have hexp : Real.exp (-szzbParabolaTau * n) = (((21 : ℝ) / 400) * ((149 : ℝ) / 50) ^ 2) ^ n := by
    unfold szzbParabolaTau
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hbase_pos]
  rw [hexp, mul_pow, ← pow_mul]
  calc 4 * (lcmUpto (2 * n) : ℝ) * |szzbI n|
      ≤ 4 * ((chebSubThreeConst : ℝ) * ((149 : ℝ) / 50) ^ (2 * n)) * (2 * ((21 : ℝ) / 400) ^ n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlcm (by norm_num)) hI (abs_nonneg _) (by positivity)
    _ = (8 * (chebSubThreeConst : ℝ)) * (((21 : ℝ) / 400) ^ n * ((149 : ℝ) / 50) ^ (2 * n)) := by
        ring

theorem abs_szzb_cleared_form_le_straight (n : ℕ) :
    |(szzbQ n : ℝ) * Real.pi - (szzbP n : ℝ)| ≤
      (4 * (chebSubThreeConst : ℝ)) * Real.exp (-szzbStraightTau * n) := by
  rw [szzb_cleared_linear_form, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (Nat.cast_nonneg _)]
  have hlcm := lcmUpto_cast_le_149_div_50_pow (2 * n)
  have hI := abs_szzbI_le_straight n
  have hbase_pos : (0 : ℝ) < ((391 : ℝ) / 5000) * ((149 : ℝ) / 50) ^ 2 := by positivity
  have hexp : Real.exp (-szzbStraightTau * n) = (((391 : ℝ) / 5000) * ((149 : ℝ) / 50) ^ 2) ^ n := by
    unfold szzbStraightTau
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hbase_pos]
  rw [hexp, mul_pow, ← pow_mul]
  calc 4 * (lcmUpto (2 * n) : ℝ) * |szzbI n|
      ≤ 4 * ((chebSubThreeConst : ℝ) * ((149 : ℝ) / 50) ^ (2 * n)) * ((391 : ℝ) / 5000) ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlcm (by norm_num)) hI (abs_nonneg _) (by positivity)
    _ = (4 * (chebSubThreeConst : ℝ)) * (((391 : ℝ) / 5000) ^ n * ((149 : ℝ) / 50) ^ (2 * n)) := by
        ring

/-- Certified exact integer inequality certifying `1 + szzbSigma / szzbParabolaTau < 11` (`10.965 < 11`). -/
theorem szzb_parabola_exponent_lt_11 :
    1 + szzbSigma / szzbParabolaTau < 11 := by
  have hτ := szzbParabolaTau_pos
  rw [show (11 : ℝ) = 1 + 10 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
  unfold szzbSigma szzbParabolaTau
  have hprod : (226 * ((149 : ℝ) / 50) ^ 2) * (((21 : ℝ) / 400) * ((149 : ℝ) / 50) ^ 2) ^ (10 : ℕ) < 1 := by
    norm_num
  have hlog := Real.log_neg (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Certified exact integer inequality certifying `1 + szzbSigma / szzbStraightTau < 22` (`21.855 < 22`). -/
theorem szzb_straight_exponent_lt_22 :
    1 + szzbSigma / szzbStraightTau < 22 := by
  have hτ := szzbStraightTau_pos
  rw [show (22 : ℝ) = 1 + 21 by norm_num, add_lt_add_iff_left, div_lt_iff₀ hτ]
  unfold szzbSigma szzbStraightTau
  have hprod : (226 * ((149 : ℝ) / 50) ^ 2) * (((391 : ℝ) / 5000) * ((149 : ℝ) / 50) ^ 2) ^ (21 : ℕ) < 1 := by
    norm_num
  have hlog := Real.log_neg (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **Unconditional PNT-Free, `irrational_pi`-Free & `hasSum_zeta_two`-Free `Irrational Real.pi`
via Window-Free `SZZB(2,1,2)`:**
Third independent clean-room proof of `Irrational Real.pi` in `PiTower/Verified/`! -/
theorem szzb_irrational_pi : Irrational Real.pi :=
  PiTower.IrrationalityMeasureCertificate.irrational_of_linear_forms Real.pi szzbP szzbQ
    szzb_cleared_form_ne_zero_frequently
    (tendsto_linear_form_zero_of_exp_decay (n₀ := 0) szzbParabolaTau_pos
      (fun m _ => abs_szzb_cleared_form_le_parabola m))

/-- **Effective SZZB Irrationality Measure for `Real.pi` (`μ(π) ≤ 1 + σ / τ ≈ 10.965 < 11`):**
For every `ε > 0`, denominators of `|π - a / b| < b ^ (-(1 + szzbSigma / szzbParabolaTau + ε))`
are uniformly bounded. -/
theorem szzb_pi_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(1 + szzbSigma / szzbParabolaTau + ε)) → (b : ℝ) ≤ B := by
  have hCq : (1 : ℝ) ≤ (chebSubThreeConst : ℝ) := by
    have : 1 ≤ chebSubThreeConst := chebSubThreeConst_pos
    exact_mod_cast this
  have hCr : (0 : ℝ) < 8 * (chebSubThreeConst : ℝ) := by
    have : (0 : ℝ) < (chebSubThreeConst : ℝ) := by exact_mod_cast chebSubThreeConst_pos
    positivity
  exact dstep_irrationality_measure_le (d := 3) Real.pi szzbP szzbQ szzbScaledRecC
    szzbSigma szzbParabolaTau (chebSubThreeConst : ℝ) (8 * (chebSubThreeConst : ℝ))
    szzbSigma_pos szzbParabolaTau_pos hCq hCr
    szzbScaledRecC_last_ne_zero szzbP_recurrence szzbQ_recurrence
    szzb_cleared_form_ne_zero_frequently abs_szzbQ_le abs_szzb_cleared_form_le_parabola ε hε

/-- **HEADLINE THEOREM — PNT-Free, `irrational_pi`-Free & `hasSum_zeta_two`-Free
`¬ LiouvilleWith 11 Real.pi`:**
First formalization in Lean 4 of a sub-`11` irrationality measure for `π`, slashing PNT-free
`μ(π)` from `43.4` (`EffectivePiAndLogTwoMeasures`) to `10.965 < 11` via window-free `SZZB(2,1,2)`
on the rightward parabola contour `γ₁(y) = -(y²/4) + i y`. -/
theorem szzb_not_liouvilleWith_11_pi : ¬ LiouvilleWith 11 Real.pi := by
  have hCq : (1 : ℝ) ≤ (chebSubThreeConst : ℝ) := by
    have : 1 ≤ chebSubThreeConst := chebSubThreeConst_pos
    exact_mod_cast this
  have hCr : (0 : ℝ) < 8 * (chebSubThreeConst : ℝ) := by
    have : (0 : ℝ) < (chebSubThreeConst : ℝ) := by exact_mod_cast chebSubThreeConst_pos
    positivity
  exact dstep_not_liouvilleWith (d := 3) Real.pi szzbP szzbQ szzbScaledRecC
    szzbSigma szzbParabolaTau (chebSubThreeConst : ℝ) (8 * (chebSubThreeConst : ℝ)) 11
    szzbSigma_pos szzbParabolaTau_pos hCq hCr
    szzbScaledRecC_last_ne_zero szzbP_recurrence szzbQ_recurrence
    szzb_cleared_form_ne_zero_frequently abs_szzbQ_le abs_szzb_cleared_form_le_parabola
    szzb_parabola_exponent_lt_11

/-- Straight-segment benchmark corollary: `¬ LiouvilleWith 22 Real.pi` (`21.855 < 22`) using
only the vertical line segment `γ₀(y) = -1 + i y` (zero contour deformation needed). -/
theorem szzb_straight_not_liouvilleWith_22_pi : ¬ LiouvilleWith 22 Real.pi := by
  have hCq : (1 : ℝ) ≤ (chebSubThreeConst : ℝ) := by
    have : 1 ≤ chebSubThreeConst := chebSubThreeConst_pos
    exact_mod_cast this
  have hCr : (0 : ℝ) < 4 * (chebSubThreeConst : ℝ) := by
    have : (0 : ℝ) < (chebSubThreeConst : ℝ) := by exact_mod_cast chebSubThreeConst_pos
    positivity
  exact dstep_not_liouvilleWith (d := 3) Real.pi szzbP szzbQ szzbScaledRecC
    szzbSigma szzbStraightTau (chebSubThreeConst : ℝ) (4 * (chebSubThreeConst : ℝ)) 22
    szzbSigma_pos szzbStraightTau_pos hCq hCr
    szzbScaledRecC_last_ne_zero szzbP_recurrence szzbQ_recurrence
    szzb_cleared_form_ne_zero_frequently abs_szzbQ_le abs_szzb_cleared_form_le_straight
    szzb_straight_exponent_lt_22

/-- Corollary: `Real.pi` is not a Liouville number (PNT-free, `irrational_pi`-free,
`hasSum_zeta_two`-free). -/
theorem szzb_not_liouville_pi : ¬ Liouville Real.pi :=
  not_liouville_of_not_liouvilleWith szzb_not_liouvilleWith_11_pi

/-! ## Section 10: Concrete Values (`n = 0, 1, 2`), Self-Contained `π` Enclosure & O3 Witnesses -/

/-- Exact coefficients of `szzbPwPoly ^ 1` and `szzbPwPoly ^ 2`. -/
theorem szzbPwPoly_coeff_1_0 : (szzbPwPoly ^ 1).coeff 0 = 2 := by
  rw [pow_one, szzbPwPoly_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

theorem szzbPwPoly_coeff_1_1 : (szzbPwPoly ^ 1).coeff 1 = -22 := by
  rw [pow_one, szzbPwPoly_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

theorem szzbPwPoly_coeff_1_2 : (szzbPwPoly ^ 1).coeff 2 = 81 := by
  rw [pow_one, szzbPwPoly_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

theorem szzbPwPoly_sq_expanded :
    szzbPwPoly ^ 2 = 4 - 88 * Polynomial.X + 808 * Polynomial.X ^ 2 - 3964 * Polynomial.X ^ 3 +
      10961 * Polynomial.X ^ 4 - 16200 * Polynomial.X ^ 5 + 10000 * Polynomial.X ^ 6 := by
  rw [szzbPwPoly_expanded]; ring

theorem szzbPsPoly_coeff_3 : szzbPsPoly.coeff 3 = -1 := by
  unfold szzbPsPoly; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

theorem szzbPsPoly_sq_expanded :
    szzbPsPoly ^ 2 =
      400000000 - 88000000 * Polynomial.X + 8080000 * Polynomial.X ^ 2 -
      396400 * Polynomial.X ^ 3 + 10961 * Polynomial.X ^ 4 -
      162 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  have hps : szzbPsPoly = 20000 - 2200 * Polynomial.X + 81 * Polynomial.X ^ 2 - Polynomial.X ^ 3 := by
    unfold szzbPsPoly; simp
  rw [hps]; ring

/-- Exact polar coefficients at `n = 1`: `c_{1,1} = 49`, `c_{1,2} = -16`, `c_{1,3} = 2`. -/
theorem szzbPoleCoeff_one :
    szzbPoleCoeff 1 1 = 49 ∧ szzbPoleCoeff 1 2 = -16 ∧ szzbPoleCoeff 1 3 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold szzbPoleCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      szzbPwPoly_coeff_1_0, szzbPwPoly_coeff_1_1, szzbPwPoly_coeff_1_2]
    decide
  · unfold szzbPoleCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      szzbPwPoly_coeff_1_0, szzbPwPoly_coeff_1_1]
    decide
  · unfold szzbPoleCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      szzbPwPoly_coeff_1_0]
    decide

theorem szzbFourB_one : szzbFourB 1 = 49 := szzbPoleCoeff_one.1

/-- Exact polar coefficients at `n = 2`: `c_{2,1} = 6401`, `c_{2,2} = -2280`, `c_{2,3} = 516`,
`c_{2,4} = -68`, `c_{2,5} = 4`. -/
theorem szzbPoleCoeff_two :
    szzbPoleCoeff 2 1 = 6401 ∧ szzbPoleCoeff 2 2 = -2280 ∧ szzbPoleCoeff 2 3 = 516 ∧
      szzbPoleCoeff 2 4 = -68 ∧ szzbPoleCoeff 2 5 = 4 := by
  have hc0 : (szzbPwPoly ^ 2).coeff 0 = 4 := by
    rw [szzbPwPoly_sq_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc1 : (szzbPwPoly ^ 2).coeff 1 = -88 := by
    rw [szzbPwPoly_sq_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc2 : (szzbPwPoly ^ 2).coeff 2 = 808 := by
    rw [szzbPwPoly_sq_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc3 : (szzbPwPoly ^ 2).coeff 3 = -3964 := by
    rw [szzbPwPoly_sq_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc4 : (szzbPwPoly ^ 2).coeff 4 = 10961 := by
    rw [szzbPwPoly_sq_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold szzbPoleCoeff
     simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
       hc0, hc1, hc2, hc3, hc4]
     decide)

theorem szzbFourB_two : szzbFourB 2 = 6401 := szzbPoleCoeff_two.1

/-- Exact values `szzbA 1 = -77 / 2` and `szzbI 1 = -77 / 2 + 49 / 4 * Real.pi`. -/
theorem szzbA_one : szzbA 1 = -77 / 2 := by
  have hQ1 : szzbQuotPoly 1 = Polynomial.C (-5) := by
    unfold szzbQuotPoly
    simp [szzbPsPoly_coeff_3]
  have hu1_1 : ((1 / szzbU1) ^ 1).im = -1 := by
    rw [pow_one, one_div_szzbU1_eq]; simp
  have hu1_2 : ((1 / szzbU1) ^ 2).im = -4 := by
    rw [one_div_szzbU1_eq]; simp [sq]; ring
  have hw1_1 : ((1 / (1 - szzbU1)) ^ 1).im = 1 / 2 := by
    rw [pow_one, one_div_one_sub_szzbU1_eq]; simp; norm_num
  have hw1_2 : ((1 / (1 - szzbU1)) ^ 2).im = 3 / 2 := by
    rw [one_div_one_sub_szzbU1_eq]; simp [sq]; norm_num
  have ht1_1 : ((-1 + 2 * Complex.I) ^ 1).im = 2 := by simp
  have ht1_2 : ((-1 + 2 * Complex.I) ^ 2).im = -4 := by simp [sq]; ring
  unfold szzbA
  rw [hQ1]
  have hIcc2 : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
  rw [hIcc2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Polynomial.coeff_C,
    szzbPoleCoeff_one.2.1, szzbPoleCoeff_one.2.2, hu1_1, hu1_2, hw1_1, hw1_2, ht1_1, ht1_2]
  norm_num

theorem szzbI_one : szzbI 1 = -77 / 2 + 49 / 4 * Real.pi := by
  rw [szzbI_eq, szzbA_one, szzbB, szzbFourB_one]
  norm_num

/-- Exact values `szzbA 2 = -15082 / 3` and `szzbI 2 = -15082 / 3 + 6401 / 4 * Real.pi`. -/
theorem szzbA_two : szzbA 2 = -15082 / 3 := by
  have hs5 : (szzbPsPoly ^ 2).coeff 5 = -162 := by
    rw [szzbPsPoly_sq_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hs6 : (szzbPsPoly ^ 2).coeff 6 = 1 := by
    rw [szzbPsPoly_sq_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hQ2 : szzbQuotPoly 2 = -685 - 5 * Polynomial.X ^ 2 := by
    unfold szzbQuotPoly
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, hs5, hs6]
    simp
    ring
  have hQ2_0 : (szzbQuotPoly 2).coeff 0 = -685 := by
    rw [hQ2]; simp [Polynomial.coeff_X_pow]
  have hQ2_1 : (szzbQuotPoly 2).coeff 1 = 0 := by
    rw [hQ2]; simp [Polynomial.coeff_X_pow]
  have hQ2_2 : (szzbQuotPoly 2).coeff 2 = -5 := by
    rw [hQ2]; simp [Polynomial.coeff_X_pow]
  have hQ2_3 : (szzbQuotPoly 2).coeff 3 = 0 := by
    rw [hQ2]; simp [Polynomial.coeff_X_pow]
  have hu1_1 : ((1 / szzbU1) ^ 1).im = -1 := by rw [pow_one, one_div_szzbU1_eq]; simp
  have hu1_2 : ((1 / szzbU1) ^ 2).im = -4 := by rw [one_div_szzbU1_eq]; simp [sq]; ring
  have hu1_3 : ((1 / szzbU1) ^ 3).im = -11 := by
    rw [one_div_szzbU1_eq]; simp [pow_succ, pow_zero]; ring
  have hu1_4 : ((1 / szzbU1) ^ 4).im = -24 := by
    rw [one_div_szzbU1_eq]; simp [pow_succ, pow_zero]; ring
  have hw1_1 : ((1 / (1 - szzbU1)) ^ 1).im = 1 / 2 := by
    rw [pow_one, one_div_one_sub_szzbU1_eq]; simp; norm_num
  have hw1_2 : ((1 / (1 - szzbU1)) ^ 2).im = 3 / 2 := by
    rw [one_div_one_sub_szzbU1_eq]; simp [sq]; norm_num
  have hw1_3 : ((1 / (1 - szzbU1)) ^ 3).im = 13 / 4 := by
    rw [one_div_one_sub_szzbU1_eq]; simp [pow_succ, pow_zero]; norm_num
  have hw1_4 : ((1 / (1 - szzbU1)) ^ 4).im = 6 := by
    rw [one_div_one_sub_szzbU1_eq]; simp [pow_succ, pow_zero]; norm_num
  have ht1_1 : ((-1 + 2 * Complex.I) ^ 1).im = 2 := by simp
  have ht1_3 : ((-1 + 2 * Complex.I) ^ 3).im = -2 := by simp [pow_succ, pow_zero]; ring
  unfold szzbA
  have hIcc4 : Finset.Icc 1 (2 * 2) = {1, 2, 3, 4} := by decide
  rw [hIcc4]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    hQ2_0, hQ2_1, hQ2_2, hQ2_3,
    szzbPoleCoeff_two.2.1, szzbPoleCoeff_two.2.2.1, szzbPoleCoeff_two.2.2.2.1,
    szzbPoleCoeff_two.2.2.2.2,
    hu1_1, hu1_2, hu1_3, hu1_4, hw1_1, hw1_2, hw1_3, hw1_4, ht1_1, ht1_3]
  norm_num

theorem szzbI_two : szzbI 2 = -15082 / 3 + 6401 / 4 * Real.pi := by
  rw [szzbI_eq, szzbA_two, szzbB, szzbFourB_two]
  norm_num

/-- **Self-Contained 5-Digit Rational Enclosure of `Real.pi` From `szzbI 2`:**
Using zero external `pi` bounds, `|szzbI 2| ≤ 2 * (21 / 400)² = 441 / 80000` immediately yields
`6283 / 2000 < Real.pi < 31417 / 10000` (`3.1415 < π < 3.1417`). -/
theorem szzb_pi_enclosure_from_n2 :
    (6283 : ℝ) / 2000 < Real.pi ∧ Real.pi < 31417 / 10000 := by
  have h2 := abs_szzbI_le_parabola 2
  rw [szzbI_two, abs_le] at h2
  constructor <;> linarith

/-- **O3 Sign-Change Witness (Necessity of Backward `c₀(n) ≠ 0` Non-Vanishing):**
`szzbI 0 > 0` while `szzbI 1 < 0`, proving that the SZZB linear forms genuinely change sign and
cannot be proved nonzero by integrand positivity (unlike Beukers's `ζ(2)`/`ζ(3)` integrals). -/
theorem o3_szzb_sign_change : 0 < szzbI 0 ∧ szzbI 1 < 0 := by
  refine ⟨szzbI_zero_pos, ?_⟩
  rw [szzbI_one]
  linarith [szzb_pi_enclosure_from_n2.2]

/-- **O3 Contour-Deformation Necessity Witness:**
The parabola decay base `21 / 400` strictly improves on the straight-segment base `391 / 5000`,
and the straight-segment exponent strictly exceeds `21` (so contour deformation to the parabola
is genuinely necessary to achieve `¬ LiouvilleWith 11 Real.pi`). -/
theorem o3_szzb_parabola_beats_straight :
    (21 : ℝ) / 400 < 391 / 5000 ∧ 21 < 1 + szzbSigma / szzbStraightTau := by
  refine ⟨by norm_num, ?_⟩
  have hτ := szzbStraightTau_pos
  rw [show (21 : ℝ) = 1 + 20 by norm_num, add_lt_add_iff_left, lt_div_iff₀ hτ]
  unfold szzbSigma szzbStraightTau
  have hprod : (1 : ℝ) < (226 * ((149 : ℝ) / 50) ^ 2) *
      (((391 : ℝ) / 5000) * ((149 : ℝ) / 50) ^ 2) ^ (20 : ℕ) := by
    norm_num
  have hlog := Real.log_pos hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **O3 Sub-`3` LCM Necessity Witness:**
At the unrefined Erdős–Chebyshev base `4` (`lcmUpto (2n) ≤ 4^{2n}`), the straight-segment product
`4² * (391 / 5000) > 1` diverges, whereas the Sylvester–Chebyshev sub-`3` base `149 / 50` makes
both the straight-segment and parabola products strictly `< 1`. -/
theorem o3_szzb_four_base_diverges_on_straight :
    (1 : ℝ) < (4 : ℝ) ^ 2 * (391 / 5000) ∧
      ((149 : ℝ) / 50) ^ 2 * (391 / 5000) < 1 ∧
      ((149 : ℝ) / 50) ^ 2 * (21 / 400) < 1 / 2 := by
  norm_num

/-- **O3 Sharp `2`-Adic Cancellation Witness:**
At `n = 1, j = 2`, `(1 / (1 - u₁))²` has non-integer imaginary part `3 / 2`, while
`szzbPoleCoeff 1 3 = 2` supplies the exact factor of `2` that clears it to an integer (`3`). -/
theorem o3_szzb_two_adic_clearing_sharp :
    szzbPoleCoeff 1 3 = 2 ∧ ((1 / (1 - szzbU1)) ^ 2).im = 3 / 2 := by
  refine ⟨szzbPoleCoeff_one.2.2, ?_⟩
  rw [one_div_one_sub_szzbU1_eq]
  simp [sq]
  norm_num

/-- **Master `SZZB(2,1,2)` PNT-Free, `irrational_pi`-Free & `hasSum_zeta_two`-Free Package:**
Bundles `¬ LiouvilleWith 11 Real.pi`, `¬ LiouvilleWith 22 Real.pi`, `Irrational Real.pi`,
`¬ Liouville Real.pi`, the self-contained 5-digit enclosure `6283 / 2000 < Real.pi < 31417 / 10000`,
and the sign-change O3 witness. -/
theorem szzb_master_package :
    ¬ LiouvilleWith 11 Real.pi ∧
    ¬ LiouvilleWith 22 Real.pi ∧
    Irrational Real.pi ∧
    ¬ Liouville Real.pi ∧
    ((6283 : ℝ) / 2000 < Real.pi ∧ Real.pi < 31417 / 10000) ∧
    (0 < szzbI 0 ∧ szzbI 1 < 0) :=
  ⟨szzb_not_liouvilleWith_11_pi,
    szzb_straight_not_liouvilleWith_22_pi,
    szzb_irrational_pi,
    szzb_not_liouville_pi,
    szzb_pi_enclosure_from_n2,
    o3_szzb_sign_change⟩

end PiTower.SzzbPiMeasurePntFree
