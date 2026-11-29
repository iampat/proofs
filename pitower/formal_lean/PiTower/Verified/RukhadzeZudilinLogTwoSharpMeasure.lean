import Mathlib.Data.Nat.Choose.Lucas
import PiTower.Verified.EffectivePiAndLogTwoMeasures
import PiTower.Verified.IrrationalityMeasureCertificate
import PiTower.Verified.RiemannZetaThreeAndDstepMeasure
import PiTower.Verified.RukhadzeHataLogTwoMeasure
import PiTower.Verified.SzzbAndHansonPntFreeSharp
import PiTower.Verified.WeakPntSzzbAndPrimeWindow

/-!
# Rukhadze `(7, 7, 6)` Uniform Lucas Prime-Window Sieve & `μ(log 2) < 39 / 10`
(`PiTower.Verified.RukhadzeZudilinLogTwoSharpMeasure`)

Round 5 task `R5.18b`. Upgrades the `(5, 5, 4)` derivative-Legendre construction of
`RukhadzeHataLogTwoMeasure` (`μ(log 2) < 81 / 20 = 4.05`) to Rukhadze's (1987) optimal symmetric
`(7, 7, 6)` derivative-Legendre family with a uniform `K`-parametric Lucas prime-window sieve,
proving:

* **Headline (`WeakPNT`):** `not_liouvilleWith_39_div_10_log_two : ¬ LiouvilleWith (39 / 10) (Real.log 2)`
  (`μ(log 2) < 3.9`),
* **Sharper sub-`3.895` corollaries (`WeakPNT`):**
  `not_liouvilleWith_74_div_19_log_two : ¬ LiouvilleWith (74 / 19) (Real.log 2)` (`3.894736…`) and
  `not_liouvilleWith_779_div_200_log_two : ¬ LiouvilleWith (779 / 200) (Real.log 2)` (`3.895`),
  approaching Rukhadze's 1987 asymptotic limit `3.89139977…`,
* **PNT-free effective companion (`C3`-clean):**
  `rz_pntFree_not_liouvilleWith_15_div_2_log_two : ¬ LiouvilleWith (15 / 2) (Real.log 2)` and
  `rz_pntFree_not_liouvilleWith_52_div_7_log_two : ¬ LiouvilleWith (52 / 7) (Real.log 2)`
  (`7.42857…`), using `SzzbAndHansonPntFreeSharp.lcmUpto_cast_le_74_div_25_pow` (`(74/25)^n`, `C = 1`),
* **Three O3 sharpness & necessity witnesses:**
  1. `o3_554_asymptotic_exceeds_39_div_10`: for EVERY admissible growth/kernel pair `(ρ', M')` of
     the `(5, 5, 4)` scheme and EVERY window count `K : ℕ` (including the infinite-window limit
     `wt₅,∞ ≈ 1.9561 < 1.96`), the `(5, 5, 4)` exponent stays strictly above `39 / 10 = 3.9`.
  2. `o3_rz_small_window_cutoff_insufficient`: restricting `(7, 7, 6)` to its top `10` Lucas
     windows (exact weight `22381 / 10296 ≈ 2.1738`) forces the exponent strictly above
     `135 / 34 > 397 / 100 > 39 / 10` for EVERY admissible `(ρ', M')`.
  3. `o3_three_not_dvd_rzCoeff_one_zero`: `¬ 3 ∣ rzCoeff 1 0` (`c_{1,0} = 7`, sieve selectivity).

## Mathematical architecture

1. **`(7, 7, 6)` derivative-Legendre linear forms (`Sections 1–2`, 100% PNT-free):**
   * `rzPoly n x = (1 / (6n)!) (d/dx)^(6n) (x^(7n) (1 - x)^(7n)) = ∑_{k=0}^{7n} (-1)^k c_k x^(n+k)`
     with `rzCoeff n k = C(7n, k) C(7n + k, 6n)` (`factorial_mul_rzPoly`).
   * `6n`-fold integration by parts (`integral_rzPoly_div_one_add`, reusing
     `RukhadzeHataLogTwoMeasure.ibp_beukersPoly_one_add_step`):
     `∫_0^1 rzPoly n x / (1 + x) dx = rzInt n := ∫_0^1 x^(7n) (1 - x)^(7n) / (1 + x)^(6n + 1) dx > 0`.
   * Clearing with `lcmUpto (8 * n)` yields `L S_n log 2 - ∑_k c_k Z_{n+k} = (-1)^n L I_n`
     (`rz_lcm_linear_form`).
   * **Analytic bounds:**
     - `x^7 (1 - x)^7 ≤ M (1 + x)^6` on `[0, 1]` with `M = 12433 / 2000000000` (`6.2165e-6`, vs.
       exact maximum `6.2163656…e-6` at `x₀ = (-13 + √393)/16`), certified by an exact pure-integer
       `(347 x - 148)^2 * Bernstein(12) + linear` decomposition (`rzKer_num_le`).
     - `rzInt n ≥ (1 / 20000) * m^n` on `[4265/10000, 4266/10000]` (`rzInt_ge`).
     - `rzSum n ≤ 278767^n` via `((1 + w)^7 (2 + w)^7 / w^6)^n` at `w = 21 / 20` (`rzSum_le`).

2. **Uniform `(k, r)` Lucas prime-window family (`Section 4`):**
   * By Lucas's theorem (`prime_dvd_rzCoeff`), if `2 * (7n % p) < 6n % p` then `p ∣ rzCoeff n k`
     for every `k`.
   * In `u = n / p` coordinates, `2 {7 u} < {6 u}` is `1`-periodic with `6` strictly interleaved
     base intervals per integer block `[k, k + 1)`:
     `uA r = (r + 1) / 7`, `uB r = uB24 r / 24` with `uB24 = ![4, 8, 12, 15, 18, 21]`
     (giving `(1/7, 1/6), (2/7, 1/3), (3/7, 1/2), (4/7, 5/8), (5/7, 3/4), (6/7, 7/8)`).
   * In `p`-space (`rzWinα (k, r) = 1 / (k + uB r)`, `rzWinβ (k, r) = 1 / (k + uA r)`), every
     window lies in `(0, 7] ⊆ (0, 8]`, pairwise disjointness across ALL `(k₁, r₁) ≠ (k₂, r₂)`
     is proved uniformly in one short lemma (`rzWin_disjoint`), and every window prime satisfies
     `2 * (7n % p) < 6n % p` uniformly for ALL `k : ℕ` (`rzWin_prime_cond`).
   * **Telescoping weight bound (`rzWinWeight_ge_tail`):** splitting at `K₀ = 8` (`48` explicit
     fractions) and bounding each tail block `k ≥ 8` by
     `∑_{r : Fin 6} (1/(k + uA r) - 1/(k + uB r)) ≥ (1 / 4) * (1/(k + 1) - 1/(k + 2))` proves
     `rzWinWeight 10000 > 2.31093`, i.e., `8 - rzWinWeight 10000 < 421 / 74 < 222 / 39`, with
     zero large `Finset` expansion.

## Effectivity, clean-room status & novelty (O5)

* **Effectivity:** `not_liouvilleWith_39_div_10_log_two`, `not_liouvilleWith_74_div_19_log_two`,
  and `not_liouvilleWith_779_div_200_log_two` are **ineffective** (they use Mathlib's `WeakPNT`
  via `WeakPntSzzbAndPrimeWindow.exists_lcmUpto_div_primeWindows_le_exp`). Sections 1–3
  (including `rz_pntFree_not_liouvilleWith_15_div_2_log_two` and
  `rz_pntFree_not_liouvilleWith_52_div_7_log_two`) and Section 6 (`O3` witnesses) are completely
  **PNT-free** and **effective**.
* **Clean-room (`C1 / C2 / C3b / C4`):** zero uses of `Real.irrational_pi`, Lindemann–Weierstrass,
  `PiTranscendental`, `hasSum_zeta_two`, `HermiteLindemann`, `LogTranscendence`, or any open
  conjecture `Prop`.
* **Novelty (O5):** `re-formalization (prior: E. A. Rukhadze 1987, μ(log 2) ≤ 3.89139978…;
  record Marcovecchio 2009, μ(log 2) ≤ 3.57455391…)`; first Lean 4 formalization of a sub-`3.9`
  (and sub-`3.895`) irrationality measure for `log 2` (`¬ LiouvilleWith (39/10) (Real.log 2)`,
  `¬ LiouvilleWith (74/19) (Real.log 2)`). Evidence class: `Lean kernel`. External/Human Gate: `no`.
-/

namespace PiTower.RukhadzeZudilinLogTwoSharpMeasure

open Finset Filter MeasureTheory
open PiTower.ArcsinDenominatorAndS6
open PiTower.BeukersZetaTwoIrrationality PiTower.BeukersZetaThreeIrrationality
open PiTower.EffectivePiAndLogTwoMeasures
open PiTower.RukhadzeHataLogTwoMeasure
open PiTower.SzzbAndHansonPntFreeSharp
open PiTower.WeakPntSzzbAndPrimeWindow

/-! ## Section 1: `(7, 7, 6)` coefficients, Lucas criterion, Rodrigues identity & linear form -/

/-- The `(7, 7, 6)` derivative-Legendre coefficient `C(7n, k) * C(7n + k, 6n)`. -/
def rzCoeff (n k : ℕ) : ℕ :=
  (7 * n).choose k * (7 * n + k).choose (6 * n)

/-- **Uniform Lucas divisibility criterion for `(7, 7, 6)`.**
If `p` is prime and `2 * (7n % p) < 6n % p`, then `p` divides `rzCoeff n k` for every `k : ℕ`. -/
theorem prime_dvd_rzCoeff {p n : ℕ} (hp : p.Prime) (h : 2 * (7 * n % p) < 6 * n % p) (k : ℕ) :
    p ∣ rzCoeff n k := by
  unfold rzCoeff
  rcases lt_or_ge (7 * n % p) (k % p) with hk | hk
  · exact Dvd.dvd.mul_right (prime_dvd_choose_of_mod_lt hp hk) _
  · refine Dvd.dvd.mul_left (prime_dvd_choose_of_mod_lt hp ?_) _
    have hlt : 6 * n % p < p := Nat.mod_lt _ hp.pos
    have hsum : (7 * n + k) % p = 7 * n % p + k % p := by
      rw [Nat.add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- The Rukhadze `(7, 7, 6)` polynomial
`P_n(x) = (1 / (6n)!) (d/dx)^(6n) (x^(7n) (1 - x)^(7n)) = ∑_k (-1)^k C(7n,k) C(7n+k,6n) x^(n+k)`. -/
noncomputable def rzPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (7 * n + 1), (-1 : ℝ) ^ k * (rzCoeff n k : ℝ) * x ^ (n + k)

/-- **Rodrigues identity.** `(6n)! * rzPoly n x = (d/dx)^(6n) (x^(7n) (1 - x)^(7n))`. -/
theorem factorial_mul_rzPoly (n : ℕ) (x : ℝ) :
    ((6 * n).factorial : ℝ) * rzPoly n x = iteratedDeriv (6 * n) (beukersPoly (7 * n)) x := by
  have hfun : beukersPoly (7 * n) = fun t : ℝ => ∑ k ∈ Finset.range (7 * n + 1),
      (-1 : ℝ) ^ k * ((7 * n).choose k : ℝ) * t ^ (7 * n + k) := by
    funext t
    exact beukersPoly_expand (7 * n) t
  rw [hfun, rzPoly, Finset.mul_sum, iteratedDeriv_fun_sum (fun k _ => by fun_prop)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  have hsub : 7 * n + k - 6 * n = n + k := by omega
  rw [hsub]
  have hdesc : (7 * n + k).descFactorial (6 * n) =
      (6 * n).factorial * (7 * n + k).choose (6 * n) :=
    Nat.descFactorial_eq_factorial_mul_choose _ _
  have hdescR : ((7 * n + k).descFactorial (6 * n) : ℝ) =
      ((6 * n).factorial : ℝ) * ((7 * n + k).choose (6 * n) : ℝ) := by
    exact_mod_cast hdesc
  rw [hdescR]
  unfold rzCoeff
  push_cast
  ring

/-- The Rukhadze `(7, 7, 6)` integral `I_n = ∫_0^1 x^(7n) (1 - x)^(7n) / (1 + x)^(6n + 1) dx`. -/
noncomputable def rzInt (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (7 * n) * (1 - x) ^ (7 * n) / (1 + x) ^ (6 * n + 1)

/-- **`6n`-fold integration by parts.** `∫_0^1 rzPoly n x / (1 + x) dx = rzInt n`. -/
theorem integral_rzPoly_div_one_add (n : ℕ) :
    ∫ x in (0 : ℝ)..1, rzPoly n x / (1 + x) = rzInt n := by
  have hibp := ibp_beukersPoly_one_add_step (7 * n) (6 * n) (by omega) (6 * n) le_rfl
  simp only [Nat.sub_self, iteratedDeriv_zero] at hibp
  have hfac_ne : ((6 * n).factorial : ℝ) ≠ 0 := by positivity
  have hlhs : ∫ t in (0 : ℝ)..1,
        iteratedDeriv (6 * n) (beukersPoly (7 * n)) t * affineInvKernelDeriv 1 1 0 t =
      ((6 * n).factorial : ℝ) * ∫ t in (0 : ℝ)..1, rzPoly n t / (1 + t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [affineInvKernelDeriv]
    rw [← factorial_mul_rzPoly]
    simp only [Nat.factorial_zero, pow_zero, zero_add, pow_one, Nat.cast_one, mul_one, one_mul]
    ring
  have hrhs : (-1 : ℝ) ^ (6 * n) *
        ∫ t in (0 : ℝ)..1, beukersPoly (7 * n) t * affineInvKernelDeriv 1 1 (6 * n) t =
      ((6 * n).factorial : ℝ) * rzInt n := by
    unfold rzInt
    rw [← intervalIntegral.integral_const_mul ((-1 : ℝ) ^ (6 * n)),
      ← intervalIntegral.integral_const_mul ((6 * n).factorial : ℝ)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [beukersPoly, affineInvKernelDeriv, one_pow, mul_one, one_mul]
    have hsign : (-1 : ℝ) ^ (6 * n) * (-1 : ℝ) ^ (6 * n) = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ (6 * n) * (t ^ (7 * n) * (1 - t) ^ (7 * n) *
            ((-1 : ℝ) ^ (6 * n) * ((6 * n).factorial : ℝ) / (1 + t) ^ (6 * n + 1)))
        = ((-1 : ℝ) ^ (6 * n) * (-1 : ℝ) ^ (6 * n)) * (((6 * n).factorial : ℝ) *
            (t ^ (7 * n) * (1 - t) ^ (7 * n) / (1 + t) ^ (6 * n + 1))) := by ring
      _ = ((6 * n).factorial : ℝ) *
            (t ^ (7 * n) * (1 - t) ^ (7 * n) / (1 + t) ^ (6 * n + 1)) := by
            rw [hsign, one_mul]
  rw [hlhs, hrhs] at hibp
  exact mul_left_cancel₀ hfac_ne hibp

/-- Expansion of `∫_0^1 rzPoly n x / (1 + x) dx` into monomial integrals. -/
theorem integral_rzPoly_div_eq_sum (n : ℕ) :
    ∫ x in (0 : ℝ)..1, rzPoly n x / (1 + x) =
      ∑ k ∈ Finset.range (7 * n + 1),
        (-1 : ℝ) ^ k * (rzCoeff n k : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (n + k) / (1 + x) := by
  have hexpand : (fun x : ℝ => rzPoly n x / (1 + x)) = (fun x : ℝ =>
      ∑ k ∈ Finset.range (7 * n + 1),
        (-1 : ℝ) ^ k * (rzCoeff n k : ℝ) * (x ^ (n + k) / (1 + x))) := by
    funext x
    rw [rzPoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexpand, intervalIntegral_finset_sum _ fun k _ =>
    ((continuousOn_pow_div_one_add (n + k)).const_mul _).intervalIntegrable]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact intervalIntegral.integral_const_mul _ _

/-- Coefficient sum `S_n = ∑_{k=0}^{7n} C(7n, k) C(7n + k, 6n) = (-1)^n rzPoly n (-1)`. -/
def rzSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (7 * n + 1), rzCoeff n k

/-- **Cleared linear form (un-sieved).** With `L = lcm(1, …, 8n)`:
`L * rzSum n * log 2 - ∑_k c_k Z_{n+k} = (-1)^n * L * rzInt n`. -/
theorem rz_lcm_linear_form (n : ℕ) :
    (lcmUpto (8 * n) : ℝ) * (rzSum n : ℝ) * Real.log 2 -
        ∑ k ∈ Finset.range (7 * n + 1),
          (rzCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (8 * n) (n + k) : ℝ) =
      (-1 : ℝ) ^ n * ((lcmUpto (8 * n) : ℝ) * rzInt n) := by
  have hL : (lcmUpto (8 * n) : ℝ) * (rzSum n : ℝ) * Real.log 2 -
        ∑ k ∈ Finset.range (7 * n + 1),
          (rzCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (8 * n) (n + k) : ℝ) =
      ∑ k ∈ Finset.range (7 * n + 1),
        ((lcmUpto (8 * n) : ℝ) * (rzCoeff n k : ℝ) * Real.log 2 -
          (rzCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (8 * n) (n + k) : ℝ)) := by
    unfold rzSum
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [hL, ← integral_rzPoly_div_one_add, integral_rzPoly_div_eq_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : n + k ≤ 8 * n := by
    have := Finset.mem_range.mp hk
    omega
  have hclear := lcmUpto_mul_monomial_log2_integral hkn
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + k)) = 1 := by
    rw [← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨n + k, by ring⟩
  calc (lcmUpto (8 * n) : ℝ) * (rzCoeff n k : ℝ) * Real.log 2 -
        (rzCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (8 * n) (n + k) : ℝ)
      = ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + k))) *
          ((rzCoeff n k : ℝ) * ((lcmUpto (8 * n) : ℝ) * Real.log 2 -
            (clearedLogTwoMonomialRatPart (8 * n) (n + k) : ℝ))) := by
        rw [hsign]; ring
    _ = (-1 : ℝ) ^ n * ((lcmUpto (8 * n) : ℝ) *
          ((-1 : ℝ) ^ k * (rzCoeff n k : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (n + k) / (1 + x))) := by
        rw [show (lcmUpto (8 * n) : ℝ) *
            ((-1 : ℝ) ^ k * (rzCoeff n k : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (n + k) / (1 + x)) =
            (-1 : ℝ) ^ k * (rzCoeff n k : ℝ) *
              ((lcmUpto (8 * n) : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (n + k) / (1 + x)) by ring, hclear]
        ring

/-! ## Section 2: Analytic and combinatorial bounds for `(7, 7, 6)` -/

/-- The `(7, 7, 6)` kernel `x^7 (1 - x)^7 / (1 + x)^6`, maximal at
`x₀ = (-13 + √393) / 16 ≈ 0.426514225`. -/
noncomputable def rzKer (x : ℝ) : ℝ := x ^ 7 * (1 - x) ^ 7 / (1 + x) ^ 6

/-- Sharp rational upper bound `M = 12433 / 2000000000 = 6.2165e-6 > max_{[0,1]} rzKer ≈ 6.2163656e-6`. -/
noncomputable def rzKerUpper : ℝ := 12433 / 2000000000

/-- **Pure-integer Bernstein certificate.** `x^7 (1 - x)^7 ≤ M (1 + x)^6` on `[0, 1]`, via
`D * (M (1 + x)^6 - x^7 (1 - x)^7) = (347 x - 148)^2 * G(x, 1 - x) + R₀ (1 - x) + R₁ x`
with `D = 2^10 * 5^9 * 347^14` and all coefficients strictly positive integers. -/
theorem rzKer_num_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 7 * (1 - x) ^ 7 ≤ rzKerUpper * (1 + x) ^ 6 := by
  set y : ℝ := 1 - x with hy
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  set G : ℝ :=
    (208265098738085506484561371783581663 : ℝ) * x ^ 0 * y ^ 12 +
    (4725471982284826852646146300404432048 : ℝ) * x ^ 1 * y ^ 11 +
    (50653661469138972187152255065847142593 : ℝ) * x ^ 2 * y ^ 10 +
    (342616431819924623851773524725495702172 : ℝ) * x ^ 3 * y ^ 9 +
    (1650821744244822926277333249783928034351 : ℝ) * x ^ 4 * y ^ 8 +
    (6079385589287484822346539914492370209032 : ℝ) * x ^ 5 * y ^ 7 +
    (17983763490603162788858224287675163688878 : ℝ) * x ^ 6 * y ^ 6 +
    (10994861583018964306605906190175948197936 : ℝ) * x ^ 7 * y ^ 5 +
    (5402074026246651029840021657177428749857 : ℝ) * x ^ 8 * y ^ 4 +
    (2030026213302062882896582647212194211816 : ℝ) * x ^ 9 * y ^ 3 +
    (543934185319861895560587738799077444729 : ℝ) * x ^ 10 * y ^ 2 +
    (92073251772296355060084295155325542420 : ℝ) * x ^ 11 * y ^ 1 +
    (7373276597811828758456826270509653353 : ℝ) * x ^ 12 * y ^ 0 with hGdef
  have hG : 0 ≤ G := by rw [hGdef]; positivity
  set R : ℝ :=
    (511084642990787010343350277912215625 : ℝ) * y +
    (1261123782775483434463682378255134375 : ℝ) * x with hRdef
  have hR : 0 ≤ R := by rw [hRdef]; positivity
  have hsq : 0 ≤ (347 * x - 148) ^ 2 := sq_nonneg _
  have key : (733909725311994807536101606663795538000000000 : ℝ) *
      (rzKerUpper * (1 + x) ^ 6 - x ^ 7 * y ^ 7) =
      (347 * x - 148) ^ 2 * G + R := by
    rw [hGdef, hRdef, hy, rzKerUpper]
    ring
  have hnn : 0 ≤ (733909725311994807536101606663795538000000000 : ℝ) *
      (rzKerUpper * (1 + x) ^ 6 - x ^ 7 * y ^ 7) := by
    rw [key]
    exact add_nonneg (mul_nonneg hsq hG) hR
  have hsub : 0 ≤ rzKerUpper * (1 + x) ^ 6 - x ^ 7 * y ^ 7 :=
    nonneg_of_mul_nonneg_right hnn (by norm_num)
  linarith

theorem rzKerUpper_pos : 0 < rzKerUpper := by
  unfold rzKerUpper; norm_num

/-- Continuity of the `(7, 7, 6)` integrand on `[0, 1]`. -/
theorem continuousOn_rzIntegrand (n : ℕ) :
    ContinuousOn (fun x : ℝ => x ^ (7 * n) * (1 - x) ^ (7 * n) / (1 + x) ^ (6 * n + 1))
      (Set.uIcc 0 1) := by
  have hnum : Continuous (fun x : ℝ => x ^ (7 * n) * (1 - x) ^ (7 * n)) := by fun_prop
  have hden : Continuous (fun x : ℝ => (1 + x) ^ (6 * n + 1)) := by fun_prop
  refine hnum.continuousOn.div hden.continuousOn fun x hx => ?_
  have h0 : (0 : ℝ) ≤ x := by
    rcases Set.mem_uIcc.mp hx with h | h
    · exact h.1
    · linarith [h.1, h.2]
  exact pow_ne_zero _ (by linarith)

theorem intervalIntegrable_rzIntegrand (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ (7 * n) * (1 - x) ^ (7 * n) / (1 + x) ^ (6 * n + 1))
      volume 0 1 :=
  (continuousOn_rzIntegrand n).intervalIntegrable

/-- Factorization `x^(7n) (1 - x)^(7n) / (1 + x)^(6n + 1) = rzKer x ^ n / (1 + x)`. -/
theorem rzIntegrand_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ (7 * n) * (1 - x) ^ (7 * n) / (1 + x) ^ (6 * n + 1) = rzKer x ^ n / (1 + x) := by
  have h1 : (1 + x) ≠ 0 := by linarith
  unfold rzKer
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ]
  rw [mul_comm 7 n, mul_comm 6 n]
  field_simp

/-- **Upper integral bound.** `rzInt n ≤ log 2 * rzKerUpper ^ n`. -/
theorem rzInt_le (n : ℕ) : rzInt n ≤ Real.log 2 * rzKerUpper ^ n := by
  unfold rzInt
  rw [mul_comm (Real.log 2), ← integral_one_div_one_add, ← intervalIntegral.integral_const_mul]
  have hint0 : IntervalIntegrable (fun x : ℝ => rzKerUpper ^ n * (1 / (1 + x))) volume 0 1 := by
    have h0 : IntervalIntegrable (fun x : ℝ => 1 / (1 + x)) volume 0 1 := by
      simpa using intervalIntegrable_logTwoIntegrand 0
    exact h0.const_mul _
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_rzIntegrand n) hint0 fun x hx => ?_
  have hx0 := hx.1
  have hx1 := hx.2
  have hpos : 0 < 1 + x := by linarith
  rw [rzIntegrand_eq hx0]
  have hk0 : 0 ≤ rzKer x := by
    unfold rzKer
    have : 0 ≤ 1 - x := by linarith
    positivity
  have hk : rzKer x ≤ rzKerUpper := by
    unfold rzKer
    rw [div_le_iff₀ (by positivity)]
    exact rzKer_num_le hx0 hx1
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 hk n) (by positivity)

/-- Lower kernel constant `m = 0.4265^7 * 0.5734^7 / 1.4266^6` on `[0.4265, 0.4266]`. -/
noncomputable def rzKerLower : ℝ :=
  (4265 / 10000 : ℝ) ^ 7 * (5734 / 10000 : ℝ) ^ 7 / (14266 / 10000 : ℝ) ^ 6

theorem rzKerLower_pos : 0 < rzKerLower := by
  unfold rzKerLower; positivity

theorem rzKerLower_le_upper : rzKerLower ≤ rzKerUpper := by
  unfold rzKerLower rzKerUpper; norm_num

/-- **Lower integral bound.** `rzInt n ≥ (1 / 20000) * rzKerLower ^ n` (from `[0.4265, 0.4266]`). -/
theorem rzInt_ge (n : ℕ) : (1 / 20000 : ℝ) * rzKerLower ^ n ≤ rzInt n := by
  unfold rzInt
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let midIoc : Set ℝ := Set.Ioc (4265 / 10000 : ℝ) (4266 / 10000)
  have hsub : midIoc ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_on : IntegrableOn
      (fun x : ℝ => x ^ (7 * n) * (1 - x) ^ (7 * n) / (1 + x) ^ (6 * n + 1))
      (Set.Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_rzIntegrand n).1
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun x : ℝ => x ^ (7 * n) * (1 - x) ^ (7 * n) / (1 + x) ^ (6 * n + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h0 : 0 ≤ x := hx.1.le
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h2 : 0 < 1 + x := by linarith [hx.1]
    positivity
  have hmono1 : ∫ x in midIoc, x ^ (7 * n) * (1 - x) ^ (7 * n) / (1 + x) ^ (6 * n + 1) ≤
      ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (7 * n) * (1 - x) ^ (7 * n) / (1 + x) ^ (6 * n + 1) :=
    setIntegral_mono_set hint_on hnonneg (Eventually.of_forall hsub)
  have hconst_int : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ) * rzKerLower ^ n) midIoc := by
    refine integrableOn_const ?_
    simp only [midIoc, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hmono2 : ∫ _x in midIoc, (1 / 2 : ℝ) * rzKerLower ^ n ≤
      ∫ x in midIoc, x ^ (7 * n) * (1 - x) ^ (7 * n) / (1 + x) ^ (6 * n + 1) := by
    refine setIntegral_mono_on hconst_int (hint_on.mono_set hsub) measurableSet_Ioc
      fun x hx => ?_
    rcases hx with ⟨hx0, hx1⟩
    have hxpos : 0 ≤ x := by linarith
    rw [rzIntegrand_eq hxpos]
    have hpos : 0 < 1 + x := by linarith
    have hk : rzKerLower ≤ rzKer x := by
      unfold rzKerLower rzKer
      have ha : (4265 / 10000 : ℝ) ^ 7 ≤ x ^ 7 := pow_le_pow_left₀ (by norm_num) hx0.le 7
      have hb : (5734 / 10000 : ℝ) ^ 7 ≤ (1 - x) ^ 7 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 7
      have hc : (1 + x) ^ 6 ≤ (14266 / 10000 : ℝ) ^ 6 := pow_le_pow_left₀ hpos.le (by linarith) 6
      have hnum : (4265 / 10000 : ℝ) ^ 7 * (5734 / 10000 : ℝ) ^ 7 ≤ x ^ 7 * (1 - x) ^ 7 :=
        mul_le_mul ha hb (by positivity) (by positivity)
      calc (4265 / 10000 : ℝ) ^ 7 * (5734 / 10000 : ℝ) ^ 7 / (14266 / 10000 : ℝ) ^ 6
          ≤ x ^ 7 * (1 - x) ^ 7 / (14266 / 10000 : ℝ) ^ 6 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ x ^ 7 * (1 - x) ^ 7 / (1 + x) ^ 6 := by
            have h1x : 0 ≤ 1 - x := by linarith
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    have hpow : rzKerLower ^ n ≤ rzKer x ^ n := pow_le_pow_left₀ rzKerLower_pos.le hk n
    have hinv : (1 / 2 : ℝ) ≤ 1 / (1 + x) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]; linarith
    calc (1 / 2 : ℝ) * rzKerLower ^ n = rzKerLower ^ n * (1 / 2) := by ring
      _ ≤ rzKer x ^ n * (1 / (1 + x)) :=
          mul_le_mul hpow hinv (by norm_num) (pow_nonneg (le_trans rzKerLower_pos.le hk) n)
      _ = rzKer x ^ n / (1 + x) := by ring
  have hconst_eval : ∫ _x in midIoc, (1 / 2 : ℝ) * rzKerLower ^ n =
      (1 / 20000 : ℝ) * rzKerLower ^ n := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    simp only [midIoc, Real.volume_Ioc]
    norm_num
    ring
  linarith

theorem rzInt_pos (n : ℕ) : 0 < rzInt n :=
  lt_of_lt_of_le (by have := rzKerLower_pos; positivity) (rzInt_ge n)

/-- **Saddle-point sum bound, any weight.** `rzSum n ≤ ((1 + w)^7 (2 + w)^7 / w^6)^n` for `w > 0`. -/
theorem rzSum_le_base (n : ℕ) {w : ℝ} (hw0 : 0 < w) :
    (rzSum n : ℝ) ≤ ((1 + w) ^ 7 * (2 + w) ^ 7 / w ^ 6) ^ n := by
  have hterm : ∀ k : ℕ, (rzCoeff n k : ℝ) ≤
      ((1 + w) ^ (7 * n) / w ^ (6 * n)) * ((7 * n).choose k : ℝ) * (1 + w) ^ k := by
    intro k
    have h := choose_mul_pow_le (7 * n + k) (6 * n) hw0.le
    have h' : ((7 * n + k).choose (6 * n) : ℝ) ≤ (1 + w) ^ (7 * n + k) / w ^ (6 * n) := by
      rw [le_div_iff₀ (pow_pos hw0 _)]; exact h
    unfold rzCoeff
    rw [Nat.cast_mul]
    calc ((7 * n).choose k : ℝ) * ((7 * n + k).choose (6 * n) : ℝ)
        ≤ ((7 * n).choose k : ℝ) * ((1 + w) ^ (7 * n + k) / w ^ (6 * n)) :=
          mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
      _ = ((1 + w) ^ (7 * n) / w ^ (6 * n)) * ((7 * n).choose k : ℝ) * (1 + w) ^ k := by
          rw [pow_add]; ring
  have hbinom : ∑ k ∈ Finset.range (7 * n + 1), ((7 * n).choose k : ℝ) * (1 + w) ^ k =
      (2 + w) ^ (7 * n) := by
    have := add_pow (1 + w) (1 : ℝ) (7 * n)
    rw [show (1 + w) + 1 = 2 + w by ring] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm]
  unfold rzSum
  rw [Nat.cast_sum]
  calc ∑ k ∈ Finset.range (7 * n + 1), (rzCoeff n k : ℝ)
      ≤ ∑ k ∈ Finset.range (7 * n + 1),
          ((1 + w) ^ (7 * n) / w ^ (6 * n)) * ((7 * n).choose k : ℝ) * (1 + w) ^ k :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ((1 + w) ^ (7 * n) / w ^ (6 * n)) * (2 + w) ^ (7 * n) := by
        rw [← hbinom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ((1 + w) ^ 7 * (2 + w) ^ 7 / w ^ 6) ^ n := by
        rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring

/-- **Sharp integer sum bound.** `rzSum n ≤ 278767 ^ n` (weight `w = 21 / 20`, giving
`(41/20)^7 (61/20)^7 / (21/20)^6 ≈ 278766.20 < 278767`). -/
theorem rzSum_le (n : ℕ) : (rzSum n : ℝ) ≤ (278767 : ℝ) ^ n := by
  refine (rzSum_le_base n (w := 21 / 20) (by norm_num)).trans ?_
  exact pow_le_pow_left₀ (by positivity) (by norm_num) n

theorem one_le_rzSum (n : ℕ) : 1 ≤ rzSum n := by
  unfold rzSum
  have h0 : 0 ∈ Finset.range (7 * n + 1) := Finset.mem_range.mpr (by omega)
  have hle : rzCoeff n 0 ≤ ∑ k ∈ Finset.range (7 * n + 1), rzCoeff n k :=
    Finset.single_le_sum (fun k _ => Nat.zero_le _) h0
  have hpos : 1 ≤ rzCoeff n 0 := by
    unfold rzCoeff
    simp only [Nat.choose_zero_right, one_mul, add_zero]
    exact Nat.choose_pos (by omega)
  omega

/-! ## Section 3: PNT-free effective companion for `(7, 7, 6)` via Hanson `74 / 25` -/

/-- Un-sieved integer denominator `lcm(1, …, 8n) * rzSum n`. -/
def rzRawDenom (n : ℕ) : ℕ :=
  lcmUpto (8 * n) * rzSum n

/-- Un-sieved integer numerator `∑_k rzCoeff n k * Z_{n+k}`. -/
def rzRawNumer (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (7 * n + 1),
    (rzCoeff n k : ℤ) * clearedLogTwoMonomialRatPart (8 * n) (n + k)

/-- **Un-sieved linear form identity.** -/
theorem rz_raw_linear_form_eq (n : ℕ) :
    (rzRawDenom n : ℝ) * Real.log 2 - (rzRawNumer n : ℝ) =
      (-1 : ℝ) ^ n * ((lcmUpto (8 * n) : ℝ) * rzInt n) := by
  unfold rzRawDenom rzRawNumer
  rw [Nat.cast_mul, Int.cast_sum]
  have hcast : ∑ k ∈ Finset.range (7 * n + 1),
      (((rzCoeff n k : ℤ) * clearedLogTwoMonomialRatPart (8 * n) (n + k) : ℤ) : ℝ) =
      ∑ k ∈ Finset.range (7 * n + 1),
        (rzCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (8 * n) (n + k) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [hcast]
  exact rz_lcm_linear_form n

/-- **PNT-free effective `(7, 7, 6)` measure bridge** using `lcmUpto (8n) ≤ (74 / 25)^(8n)` (`C = 1`).
Contains zero weak-PNT / Wiener–Ikehara constants (`C3`-clean). -/
theorem rz_pntFree_not_liouvilleWith_of_log_ineq (a b : ℕ) (hb : 0 < b)
    (hcert : (b : ℝ) * Real.log 278767 + (a : ℝ) * Real.log rzKerUpper +
      (8 * (a : ℝ)) * Real.log ((74 : ℝ) / 25) < (b : ℝ) * Real.log rzKerLower) :
    ¬ LiouvilleWith ((a : ℝ) / b) (Real.log 2) := by
  have hlog74 : 0 < Real.log ((74 : ℝ) / 25) := Real.log_pos (by norm_num)
  have hlogS : 0 < Real.log 278767 := Real.log_pos (by norm_num)
  have hlogm : Real.log rzKerLower < 0 :=
    Real.log_neg rzKerLower_pos (by unfold rzKerLower; norm_num)
  have hlogmM : Real.log rzKerLower ≤ Real.log rzKerUpper :=
    Real.log_le_log rzKerLower_pos rzKerLower_le_upper
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have ha_pos : (0 : ℝ) < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · exfalso
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at hcert
      nlinarith
    · exact_mod_cast h
  set E : ℝ := 8 * Real.log ((74 : ℝ) / 25) with hEdef
  set τ : ℝ := -Real.log rzKerUpper - E with hτdef
  set σ : ℝ := Real.log 278767 + E with hσdef
  set κ : ℝ := Real.log 278767 - Real.log rzKerLower with hκdef
  have hτ : 0 < τ := by
    have hmul : (a : ℝ) * τ = -(a * Real.log rzKerUpper) - (8 * (a : ℝ)) * Real.log ((74 : ℝ) / 25) := by
      rw [hτdef, hEdef]; ring
    have hpos : 0 < (a : ℝ) * τ := by rw [hmul]; nlinarith
    exact pos_of_mul_pos_right hpos ha_pos.le
  have hσ0 : 0 ≤ σ := by rw [hσdef, hEdef]; positivity
  have hκ0 : 0 ≤ κ := by linarith
  have hL_pos : ∀ n : ℕ, (0 : ℝ) < lcmUpto (8 * n) := fun n => by
    exact_mod_cast PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (8 * n)
  have hS_pos : ∀ n : ℕ, (0 : ℝ) < rzSum n := fun n => by
    have := one_le_rzSum n; exact_mod_cast (show 0 < rzSum n by omega)
  have hQ1 : ∀ n : ℕ, 1 ≤ rzRawDenom n := fun n => by
    unfold rzRawDenom
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (8 * n)).ne'
      (by have := one_le_rzSum n; omega))
  have hL_le : ∀ n : ℕ, (lcmUpto (8 * n) : ℝ) ≤ Real.exp (E * n) := fun n => by
    calc (lcmUpto (8 * n) : ℝ) ≤ ((74 : ℝ) / 25) ^ (8 * n) := lcmUpto_cast_le_74_div_25_pow (8 * n)
      _ = Real.exp (Real.log ((74 : ℝ) / 25) * ((8 * n : ℕ) : ℝ)) :=
          (PiTower.IrrationalityMeasureCertificate.exp_log_mul _ (by norm_num) (8 * n)).symm
      _ = Real.exp (E * n) := by rw [hEdef]; push_cast; ring_nf
  have hSn : ∀ n : ℕ, (278767 : ℝ) ^ n = Real.exp (Real.log 278767 * n) := fun n =>
    (PiTower.IrrationalityMeasureCertificate.exp_log_mul 278767 (by norm_num) n).symm
  have hMn : ∀ n : ℕ, rzKerUpper ^ n = Real.exp (Real.log rzKerUpper * n) := fun n =>
    (PiTower.IrrationalityMeasureCertificate.exp_log_mul _ rzKerUpper_pos n).symm
  have hmn : ∀ n : ℕ, rzKerLower ^ n = Real.exp (Real.log rzKerLower * n) := fun n =>
    (PiTower.IrrationalityMeasureCertificate.exp_log_mul _ rzKerLower_pos n).symm
  have habs : ∀ n : ℕ, |(rzRawDenom n : ℝ) * Real.log 2 - (rzRawNumer n : ℝ)| =
      (lcmUpto (8 * n) : ℝ) * rzInt n := fun n => by
    rw [rz_raw_linear_form_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (mul_pos (hL_pos n) (rzInt_pos n))]
  have hQ : ∀ n : ℕ, (rzRawDenom n : ℝ) ≤ 1 * Real.exp (σ * n) := fun n => by
    unfold rzRawDenom
    rw [Nat.cast_mul, one_mul]
    calc (lcmUpto (8 * n) : ℝ) * (rzSum n : ℝ) ≤ Real.exp (E * n) * (278767 : ℝ) ^ n :=
          mul_le_mul (hL_le n) (rzSum_le n) (hS_pos n).le (Real.exp_pos _).le
      _ = Real.exp (σ * n) := by rw [hSn, ← Real.exp_add, hσdef]; ring_nf
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hL : ∀ n : ℕ, |(rzRawDenom n : ℝ) * Real.log 2 - (rzRawNumer n : ℝ)| ≤ 1 * Real.exp (-τ * n) :=
    fun n => by
      rw [habs, one_mul]
      calc (lcmUpto (8 * n) : ℝ) * rzInt n
          ≤ Real.exp (E * n) * (Real.log 2 * rzKerUpper ^ n) :=
            mul_le_mul (hL_le n) (rzInt_le n) (rzInt_pos n).le (Real.exp_pos _).le
        _ ≤ Real.exp (E * n) * (1 * rzKerUpper ^ n) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlog2'.le (pow_nonneg rzKerUpper_pos.le n))
              (Real.exp_pos _).le
        _ = Real.exp (-τ * n) := by rw [one_mul, hMn, ← Real.exp_add, hτdef]; ring_nf
  have hLow : ∀ n : ℕ, (1 / 20000 : ℝ) * Real.exp (-κ * n) ≤
      |(rzRawDenom n : ℝ) * Real.log 2 - (rzRawNumer n : ℝ)| / (rzRawDenom n : ℝ) := fun n => by
    rw [habs]
    unfold rzRawDenom
    rw [Nat.cast_mul, mul_div_mul_left _ _ (hL_pos n).ne', le_div_iff₀ (hS_pos n)]
    calc (1 / 20000 : ℝ) * Real.exp (-κ * n) * (rzSum n : ℝ)
        ≤ (1 / 20000 : ℝ) * Real.exp (-κ * n) * (278767 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (rzSum_le n) (by positivity)
      _ = (1 / 20000 : ℝ) * rzKerLower ^ n := by
          rw [hSn, hmn, mul_assoc, ← Real.exp_add, hκdef]; ring_nf
      _ ≤ rzInt n := rzInt_ge n
  obtain ⟨c, hc, hlow⟩ := lower_bound_engine (Real.log 2) rzRawDenom rzRawNumer σ τ κ 1 1 (1 / 20000)
    hτ hσ0 hκ0 (by norm_num) le_rfl (by norm_num) hQ1 hQ hL hLow
  have hκlt : κ / τ < (a : ℝ) / b := by
    rw [div_lt_div_iff₀ hτ hbR]
    have hmul : (a : ℝ) * τ = -(a * Real.log rzKerUpper) - (8 * (a : ℝ)) * Real.log ((74 : ℝ) / 25) := by
      rw [hτdef, hEdef]; ring
    rw [hmul, hκdef]
    nlinarith
  have hmax : max (1 + σ / τ) (κ / τ) < (a : ℝ) / b := by
    refine max_lt ?_ hκlt
    have h1 : 1 + σ / τ = (Real.log 278767 - Real.log rzKerUpper) / τ := by
      field_simp; rw [hσdef, hτdef]; ring
    rw [h1]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith [hκdef]) hτ.le) hκlt
  exact PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_of_lower_bound (B₀ := 1) hmax hc
    (fun p q hq _ _ => hlow p q hq)

private theorem rz_pntFree_chunk1_log :
    Real.log 278767 - Real.log rzKerLower + 7 * Real.log rzKerUpper +
      56 * Real.log ((74 : ℝ) / 25) ≤ Real.log ((1989 : ℝ) / 500) := by
  have hnum : (278767 : ℝ) / rzKerLower * rzKerUpper ^ 7 * ((74 : ℝ) / 25) ^ 56 ≤ 1989 / 500 := by
    unfold rzKerLower rzKerUpper; norm_num
  have hlog := Real.log_le_log (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) hnum
  rw [Real.log_mul (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) (by positivity),
    Real.log_mul (by have := rzKerLower_pos; positivity) (by have := rzKerUpper_pos; positivity),
    Real.log_div (by norm_num) rzKerLower_pos.ne', Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem rz_pntFree_chunk2_log :
    Real.log 278767 - Real.log rzKerLower + 8 * Real.log rzKerUpper +
      64 * Real.log ((74 : ℝ) / 25) ≤ Real.log ((73 : ℝ) / 500) := by
  have hnum : (278767 : ℝ) / rzKerLower * rzKerUpper ^ 8 * ((74 : ℝ) / 25) ^ 64 ≤ 73 / 500 := by
    unfold rzKerLower rzKerUpper; norm_num
  have hlog := Real.log_le_log (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) hnum
  rw [Real.log_mul (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) (by positivity),
    Real.log_mul (by have := rzKerLower_pos; positivity) (by have := rzKerUpper_pos; positivity),
    Real.log_div (by norm_num) rzKerLower_pos.ne', Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **PNT-free effective `(7, 7, 6)` companion (`7.5`):** `¬ LiouvilleWith (15 / 2) (Real.log 2)`
via `lcmUpto (8n) ≤ (74 / 25)^(8n)` (`0` weak-PNT constants, `C3`-clean). -/
theorem rz_pntFree_not_liouvilleWith_15_div_2_log_two :
    ¬ LiouvilleWith ((15 : ℝ) / 2) (Real.log 2) := by
  have hneg : Real.log ((1989 : ℝ) / 500) + Real.log ((73 : ℝ) / 500) < 0 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_neg (by norm_num) (by norm_num)
  have hcert : ((2 : ℕ) : ℝ) * Real.log 278767 + ((15 : ℕ) : ℝ) * Real.log rzKerUpper +
      (8 * ((15 : ℕ) : ℝ)) * Real.log ((74 : ℝ) / 25) < ((2 : ℕ) : ℝ) * Real.log rzKerLower := by
    push_cast
    linarith [rz_pntFree_chunk1_log, rz_pntFree_chunk2_log, hneg]
  have h := rz_pntFree_not_liouvilleWith_of_log_ineq 15 2 (by norm_num) hcert
  norm_num at h ⊢
  exact h

/-- **Sharper PNT-free effective `(7, 7, 6)` companion (`7.42857…`):**
`¬ LiouvilleWith (52 / 7) (Real.log 2)` (`0` weak-PNT constants, `C3`-clean). -/
theorem rz_pntFree_not_liouvilleWith_52_div_7_log_two :
    ¬ LiouvilleWith ((52 : ℝ) / 7) (Real.log 2) := by
  have hneg : 4 * Real.log ((1989 : ℝ) / 500) + 3 * Real.log ((73 : ℝ) / 500) < 0 := by
    have h : Real.log (((1989 : ℝ) / 500) ^ 4 * ((73 : ℝ) / 500) ^ 3) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have hcert : ((7 : ℕ) : ℝ) * Real.log 278767 + ((52 : ℕ) : ℝ) * Real.log rzKerUpper +
      (8 * ((52 : ℕ) : ℝ)) * Real.log ((74 : ℝ) / 25) < ((7 : ℕ) : ℝ) * Real.log rzKerLower := by
    push_cast
    linarith [rz_pntFree_chunk1_log, rz_pntFree_chunk2_log, hneg]
  have h := rz_pntFree_not_liouvilleWith_of_log_ineq 52 7 (by norm_num) hcert
  norm_num at h ⊢
  exact h

/-! ## Section 4: Uniform `(k, r)` Lucas prime-window family & telescoping weight bound -/

/-- Numerators over `24` of the six right endpoints `uB r` of the unit-period `(7, 7, 6)` Lucas
intervals `(1/7, 1/6), (2/7, 1/3), (3/7, 1/2), (4/7, 5/8), (5/7, 3/4), (6/7, 7/8)`. -/
def uB24 : Fin 6 → ℕ := ![4, 8, 12, 15, 18, 21]

/-- Left `u`-endpoint `(r + 1) / 7` of the `r`-th base Lucas interval in `[0, 1)`. -/
noncomputable def uA (r : Fin 6) : ℝ := ((r.1 + 1 : ℕ) : ℝ) / 7

/-- Right `u`-endpoint `uB24 r / 24` of the `r`-th base Lucas interval in `[0, 1)`. -/
noncomputable def uB (r : Fin 6) : ℝ := (uB24 r : ℝ) / 24

/-- Left `p`-endpoint `α(k, r) = 1 / (k + uB r)` of window `(k, r)`. -/
noncomputable def rzWinα (idx : ℕ × Fin 6) : ℝ := 1 / ((idx.1 : ℝ) + uB idx.2)

/-- Right `p`-endpoint `β(k, r) = 1 / (k + uA r)` of window `(k, r)`. -/
noncomputable def rzWinβ (idx : ℕ × Fin 6) : ℝ := 1 / ((idx.1 : ℝ) + uA idx.2)

/-- Finite index set `Finset.range K ×ˢ Finset.univ` of `6 * K` pairwise-disjoint windows. -/
def rzWinIdx (K : ℕ) : Finset (ℕ × Fin 6) :=
  Finset.range K ×ˢ (Finset.univ : Finset (Fin 6))

theorem uA_pos (r : Fin 6) : 0 < uA r := by
  unfold uA; positivity

theorem uA_lt_uB (r : Fin 6) : uA r < uB r := by
  fin_cases r <;> simp [uA, uB, uB24] <;> norm_num

theorem uB_lt_one (r : Fin 6) : uB r < 1 := by
  fin_cases r <;> simp [uB, uB24] <;> norm_num

theorem uB_lt_uA_of_lt {r₁ r₂ : Fin 6} (h : r₁ < r₂) : uB r₁ < uA r₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;> simp [uA, uB, uB24] at h ⊢ <;> norm_num

/-- Every window `(k, r)` satisfies `0 ≤ α ≤ β ≤ 8` (in fact `β ≤ 7`). -/
theorem rzWin_bounds (idx : ℕ × Fin 6) :
    0 ≤ rzWinα idx ∧ rzWinα idx ≤ rzWinβ idx ∧ rzWinβ idx ≤ ((8 : ℕ) : ℝ) := by
  rcases idx with ⟨k, r⟩
  have hA : (1 : ℝ) / 7 ≤ uA r := by
    fin_cases r <;> simp [uA] <;> norm_num
  have hAB : uA r < uB r := uA_lt_uB r
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hApos : 0 < (k : ℝ) + uA r := by linarith
  have hBpos : 0 < (k : ℝ) + uB r := by linarith
  refine ⟨by unfold rzWinα; positivity, ?_, ?_⟩
  · unfold rzWinα rzWinβ
    exact one_div_le_one_div_of_le hApos (by linarith)
  · unfold rzWinβ
    rw [div_le_iff₀ hApos]
    push_cast
    linarith

/-- **Zero-casework uniform disjointness:** for ALL `(k₁, r₁) ≠ (k₂, r₂)`, the `p`-windows
`(α(k₁,r₁), β(k₁,r₁)]` and `(α(k₂,r₂), β(k₂,r₂)]` are disjoint. -/
theorem rzWin_disjoint (idx₁ idx₂ : ℕ × Fin 6) (hne : idx₁ ≠ idx₂) :
    rzWinβ idx₁ ≤ rzWinα idx₂ ∨ rzWinβ idx₂ ≤ rzWinα idx₁ := by
  rcases idx₁ with ⟨k₁, r₁⟩
  rcases idx₂ with ⟨k₂, r₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · right
    have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    have hB1 : uB r₁ < 1 := uB_lt_one r₁
    have hA2 : 0 < uA r₂ := uA_pos r₂
    have hpos : 0 < (k₁ : ℝ) + uB r₁ := by
      have := lt_trans (uA_pos r₁) (uA_lt_uB r₁); linarith [Nat.cast_nonneg (α := ℝ) k₁]
    unfold rzWinα rzWinβ
    exact one_div_le_one_div_of_le hpos (by linarith)
  · have hr : r₁ ≠ r₂ := fun h => hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · right
      have hpos : 0 < (k₁ : ℝ) + uB r₁ := by
        have := lt_trans (uA_pos r₁) (uA_lt_uB r₁); linarith [Nat.cast_nonneg (α := ℝ) k₁]
      unfold rzWinα rzWinβ
      exact one_div_le_one_div_of_le hpos (by linarith [uB_lt_uA_of_lt hlt])
    · left
      have hpos : 0 < (k₁ : ℝ) + uB r₂ := by
        have := lt_trans (uA_pos r₂) (uA_lt_uB r₂); linarith [Nat.cast_nonneg (α := ℝ) k₁]
      unfold rzWinα rzWinβ
      exact one_div_le_one_div_of_le hpos (by linarith [uB_lt_uA_of_lt hgt])
  · left
    have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    have hB2 : uB r₂ < 1 := uB_lt_one r₂
    have hA1 : 0 < uA r₁ := uA_pos r₁
    have hpos : 0 < (k₂ : ℝ) + uB r₂ := by
      have := lt_trans (uA_pos r₂) (uA_lt_uB r₂); linarith [Nat.cast_nonneg (α := ℝ) k₂]
    unfold rzWinα rzWinβ
    exact one_div_le_one_div_of_le hpos (by linarith)

/-- **Uniform Lucas criterion across EVERY window `(k, r)`:** every prime
`p ∈ primeWindowSet (rzWinα (k, r)) (rzWinβ (k, r)) n` satisfies `2 * (7n % p) < 6n % p`. -/
theorem rzWin_prime_cond (idx : ℕ × Fin 6) {n p : ℕ}
    (hp : p ∈ primeWindowSet (rzWinα idx) (rzWinβ idx) n) :
    p.Prime ∧ 2 * (7 * n % p) < 6 * n % p := by
  rcases idx with ⟨k, r⟩
  simp only [primeWindowSet, Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
  have hApos : 0 < (k : ℝ) + uA r := by linarith [uA_pos r, Nat.cast_nonneg (α := ℝ) k]
  have hBpos : 0 < (k : ℝ) + uB r := by
    linarith [lt_trans (uA_pos r) (uA_lt_uB r), Nat.cast_nonneg (α := ℝ) k]
  have hloR : rzWinα (k, r) * (n : ℝ) < (p : ℝ) :=
    (Nat.floor_lt (mul_nonneg (rzWin_bounds (k, r)).1 (Nat.cast_nonneg n))).mp h1
  have hhiR : (p : ℝ) ≤ rzWinβ (k, r) * (n : ℝ) :=
    (Nat.le_floor_iff (mul_nonneg (le_trans (rzWin_bounds (k, r)).1 (rzWin_bounds (k, r)).2.1)
      (Nat.cast_nonneg n))).mp h2
  unfold rzWinα at hloR
  unfold rzWinβ at hhiR
  rw [one_div_mul_eq_div, div_lt_iff₀ hBpos] at hloR
  rw [one_div_mul_eq_div, le_div_iff₀ hApos] at hhiR
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
  have h7A : 7 * uA r = (r.1 : ℝ) + 1 := by
    unfold uA; push_cast; ring
  have h7B : 7 * uB r < (r.1 : ℝ) + 2 := by
    fin_cases r <;> simp [uB, uB24] <;> norm_num
  have h6A : (r.1 : ℝ) ≤ 6 * uA r := by
    fin_cases r <;> simp [uA] <;> norm_num
  have h6B : 6 * uB r ≤ (r.1 : ℝ) + 1 := by
    fin_cases r <;> simp [uB, uB24] <;> norm_num
  have h8B : 8 * uB r ≤ (r.1 : ℝ) + 2 := by
    fin_cases r <;> simp [uB, uB24] <;> norm_num
  have hj1 : (7 * k + r.1 + 1) * p ≤ 7 * n := by
    have h : ((7 * k + r.1 + 1 : ℕ) : ℝ) * (p : ℝ) ≤ ((7 * n : ℕ) : ℝ) := by
      push_cast; nlinarith [h7A]
    exact_mod_cast h
  have hj2 : 7 * n < (7 * k + r.1 + 1 + 1) * p := by
    have h : ((7 * n : ℕ) : ℝ) < ((7 * k + r.1 + 1 + 1 : ℕ) : ℝ) * (p : ℝ) := by
      push_cast; nlinarith [h7B]
    exact_mod_cast h
  have hm1 : (6 * k + r.1) * p ≤ 6 * n := by
    have h : ((6 * k + r.1 : ℕ) : ℝ) * (p : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by
      push_cast; nlinarith [h6A]
    exact_mod_cast h
  have hm2 : 6 * n < (6 * k + r.1 + 1) * p := by
    have h : ((6 * n : ℕ) : ℝ) < ((6 * k + r.1 + 1 : ℕ) : ℝ) * (p : ℝ) := by
      push_cast; nlinarith [h6B]
    exact_mod_cast h
  have h8 : 8 * n < (8 * k + r.1 + 2) * p := by
    have h : ((8 * n : ℕ) : ℝ) < ((8 * k + r.1 + 2 : ℕ) : ℝ) * (p : ℝ) := by
      push_cast; nlinarith [h8B]
    exact_mod_cast h
  have hlin : (8 * k + r.1 + 2) * p + (6 * k + r.1) * p = 2 * ((7 * k + r.1 + 1) * p) := by
    ring
  refine ⟨hpr, ?_⟩
  rw [mod_eq_sub_of_bounds hj1 hj2, mod_eq_sub_of_bounds hm1 hm2]
  omega

/-- Product of all window primes over the `6 * K` windows `(k, r) ∈ Finset.range K ×ˢ Fin 6`. -/
noncomputable def rzWinProd (K n : ℕ) : ℕ :=
  ∏ idx ∈ rzWinIdx K, primeWindowProd (rzWinα idx) (rzWinβ idx) n

theorem rzWinProd_pos (K n : ℕ) : 0 < rzWinProd K n :=
  Finset.prod_pos fun idx _ => primeWindowProd_pos (rzWinα idx) (rzWinβ idx) n

theorem rzWinProd_dvd_lcmUpto (K n : ℕ) : rzWinProd K n ∣ lcmUpto (8 * n) :=
  prod_primeWindowProd_dvd_lcmUpto (rzWinIdx K) rzWinα rzWinβ 8
    (fun idx _ => rzWin_bounds idx)
    (fun i _ j _ hij => rzWin_disjoint i j hij) n

/-- **Uniform window sieve:** `rzWinProd K n` divides EVERY coefficient `rzCoeff n k` for every `K`. -/
theorem rzWinProd_dvd_rzCoeff (K n k : ℕ) : rzWinProd K n ∣ rzCoeff n k := by
  have hpw : Set.PairwiseDisjoint ((rzWinIdx K) : Set (ℕ × Fin 6))
      (fun idx => primeWindowSet (rzWinα idx) (rzWinβ idx) n) := fun i _ j _ hij =>
    disjoint_primeWindowSet (rzWin_disjoint i j hij) n
  have hprod_eq : rzWinProd K n =
      ∏ p ∈ (rzWinIdx K).biUnion (fun idx => primeWindowSet (rzWinα idx) (rzWinβ idx) n), p := by
    unfold rzWinProd primeWindowProd
    exact (Finset.prod_biUnion hpw).symm
  rw [hprod_eq]
  refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
  · obtain ⟨idx, _, hpi⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_iff.mp (rzWin_prime_cond idx hpi).1
  · obtain ⟨idx, _, hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpr, hc⟩ := rzWin_prime_cond idx hpi
    exact prime_dvd_rzCoeff hpr hc k

/-- Window-sieved scale `A_{K,n} = lcm(1, …, 8n) / rzWinProd K n`. -/
noncomputable def rzScale (K n : ℕ) : ℕ :=
  lcmUpto (8 * n) / rzWinProd K n

/-- Window-sieved integer denominator `Q_{K,n} = A_{K,n} * rzSum n`. -/
noncomputable def rzDenom (K n : ℕ) : ℕ :=
  rzScale K n * rzSum n

/-- Window-sieved integer numerator `P_{K,n} = ∑_k (c_k / W_{K,n}) * Z_{n+k}`. -/
noncomputable def rzNumer (K n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (7 * n + 1),
    ((rzCoeff n k / rzWinProd K n : ℕ) : ℤ) * clearedLogTwoMonomialRatPart (8 * n) (n + k)

theorem rzScale_pos (K n : ℕ) : 0 < rzScale K n := by
  have hL : 0 < lcmUpto (8 * n) := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos _
  exact Nat.div_pos (Nat.le_of_dvd hL (rzWinProd_dvd_lcmUpto K n)) (rzWinProd_pos K n)

/-- **Exact window-sieved `(7, 7, 6)` linear form:**
`Q_{K,n} log 2 - P_{K,n} = (-1)^n * A_{K,n} * rzInt n`. -/
theorem rz_linear_form_eq (K n : ℕ) :
    (rzDenom K n : ℝ) * Real.log 2 - (rzNumer K n : ℝ) =
      (-1 : ℝ) ^ n * ((rzScale K n : ℝ) * rzInt n) := by
  have hW : (rzWinProd K n : ℝ) ≠ 0 := by exact_mod_cast (rzWinProd_pos K n).ne'
  have hA : (rzScale K n : ℝ) * (rzWinProd K n : ℝ) = (lcmUpto (8 * n) : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (rzWinProd_dvd_lcmUpto K n)
  have hC : ∀ k, ((rzCoeff n k / rzWinProd K n : ℕ) : ℝ) * (rzWinProd K n : ℝ) =
      (rzCoeff n k : ℝ) :=
    fun k => by exact_mod_cast Nat.div_mul_cancel (rzWinProd_dvd_rzCoeff K n k)
  refine mul_left_cancel₀ hW ?_
  have h1 : (rzWinProd K n : ℝ) * ((rzDenom K n : ℝ) * Real.log 2 - (rzNumer K n : ℝ)) =
      (lcmUpto (8 * n) : ℝ) * (rzSum n : ℝ) * Real.log 2 -
        ∑ k ∈ Finset.range (7 * n + 1),
          (rzCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (8 * n) (n + k) : ℝ) := by
    unfold rzDenom rzNumer
    rw [Nat.cast_mul, Int.cast_sum, mul_sub, Finset.mul_sum]
    have e1 : (rzWinProd K n : ℝ) * ((rzScale K n : ℝ) * (rzSum n : ℝ) * Real.log 2) =
        (lcmUpto (8 * n) : ℝ) * (rzSum n : ℝ) * Real.log 2 := by
      rw [← hA]; ring
    have e2 : ∀ k ∈ Finset.range (7 * n + 1), (rzWinProd K n : ℝ) *
        ((((rzCoeff n k / rzWinProd K n : ℕ) : ℤ) * clearedLogTwoMonomialRatPart (8 * n) (n + k) :
          ℤ) : ℝ) = (rzCoeff n k : ℝ) * (clearedLogTwoMonomialRatPart (8 * n) (n + k) : ℝ) := by
      intro k _
      rw [Int.cast_mul, Int.cast_natCast, ← hC k]
      ring
    rw [e1, Finset.sum_congr rfl e2]
  rw [h1, rz_lcm_linear_form, ← hA]
  ring

/-- Weight of block `k`: `∑_{r : Fin 6} (1/(k + uA r) - 1/(k + uB r))`. -/
noncomputable def rzBlockWeight (k : ℕ) : ℝ :=
  ∑ r : Fin 6, (rzWinβ (k, r) - rzWinα (k, r))

/-- Total weight of the `6 * K` windows `rzWinIdx K`. -/
noncomputable def rzWinWeight (K : ℕ) : ℝ :=
  ∑ idx ∈ rzWinIdx K, (rzWinβ idx - rzWinα idx)

theorem rzWinWeight_eq_sum_blocks (K : ℕ) :
    rzWinWeight K = ∑ k ∈ Finset.range K, rzBlockWeight k := by
  unfold rzWinWeight rzWinIdx rzBlockWeight
  rw [Finset.sum_product]

/-- Sum of the six unit-period interval lengths `∑_r (uB r - uA r) = 1 / 4`. -/
theorem sum_uB_sub_uA : ∑ r : Fin 6, (uB r - uA r) = (1 : ℝ) / 4 := by
  simp [Fin.sum_univ_succ, uA, uB, uB24]
  norm_num

/-- Telescoping lower bound on block `k`:
`rzBlockWeight k ≥ (1 / 4) * (1 / (k + 1) - 1 / (k + 2))`. -/
theorem rzBlockWeight_ge_telescope (k : ℕ) :
    (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) ≤ rzBlockWeight k := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hterm : ∀ r : Fin 6,
      (uB r - uA r) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) ≤
        rzWinβ (k, r) - rzWinα (k, r) := by
    intro r
    have hApos : 0 < (k : ℝ) + uA r := by linarith [uA_pos r]
    have hBpos : 0 < (k : ℝ) + uB r := by linarith [lt_trans (uA_pos r) (uA_lt_uB r)]
    have hAB : 0 < uB r - uA r := sub_pos.mpr (uA_lt_uB r)
    have hA1 : uA r < 1 := lt_trans (uA_lt_uB r) (uB_lt_one r)
    have hB1 : uB r < 1 := uB_lt_one r
    have hden : ((k : ℝ) + uA r) * ((k : ℝ) + uB r) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      nlinarith
    have h1 : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp; ring
    have h2 : rzWinβ (k, r) - rzWinα (k, r) =
        (uB r - uA r) / (((k : ℝ) + uA r) * ((k : ℝ) + uB r)) := by
      unfold rzWinβ rzWinα
      field_simp; ring
    rw [h1, h2, mul_one_div]
    exact div_le_div_of_nonneg_left hAB.le (mul_pos hApos hBpos) hden
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin 6))) => hterm r
  rw [← Finset.sum_mul, sum_uB_sub_uA] at hsum
  exact hsum

/-- Telescoping identity `∑_{k ∈ Ico K₀ K} (1/(k+1) - 1/(k+2)) = 1/(K₀+1) - 1/(K+1)` for `K₀ ≤ K`. -/
theorem sum_Ico_inv_succ_sub (K₀ K : ℕ) (h : K₀ ≤ K) :
    ∑ k ∈ Finset.Ico K₀ K, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 / ((K₀ : ℝ) + 1) - 1 / ((K : ℝ) + 1) := by
  induction K with
  | zero =>
    have h0 : K₀ = 0 := by omega
    subst h0; simp
  | succ K ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hle : K₀ ≤ K := by omega
      rw [Finset.sum_Ico_succ_top hle, ih hle]
      push_cast
      ring

/-- **Uniform tail lower bound:** for all `K₀ ≤ K`,
`rzWinWeight K₀ + (1 / 4) * (1 / (K₀ + 1) - 1 / (K + 1)) ≤ rzWinWeight K`. -/
theorem rzWinWeight_ge_tail (K₀ K : ℕ) (h : K₀ ≤ K) :
    rzWinWeight K₀ + (1 / 4 : ℝ) * (1 / ((K₀ : ℝ) + 1) - 1 / ((K : ℝ) + 1)) ≤ rzWinWeight K := by
  rw [rzWinWeight_eq_sum_blocks, rzWinWeight_eq_sum_blocks]
  have hsplit : ∑ k ∈ Finset.range K, rzBlockWeight k =
      ∑ k ∈ Finset.range K₀, rzBlockWeight k + ∑ k ∈ Finset.Ico K₀ K, rzBlockWeight k := by
    rw [← Finset.sum_range_add_sum_Ico rzBlockWeight h]
  rw [hsplit]
  have htail : (1 / 4 : ℝ) * (1 / ((K₀ : ℝ) + 1) - 1 / ((K : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Ico K₀ K, rzBlockWeight k := by
    rw [← sum_Ico_inv_succ_sub K₀ K h, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => rzBlockWeight_ge_telescope k
  linarith

private theorem rzBlockWeight_0_ge : (2073809 : ℝ) / 1000000 ≤ rzBlockWeight 0 := by
  simp [rzBlockWeight, Fin.sum_univ_succ, rzWinα, rzWinβ, uA, uB, uB24]; norm_num

private theorem rzBlockWeight_1_ge : (5849 : ℝ) / 50000 ≤ rzBlockWeight 1 := by
  simp [rzBlockWeight, Fin.sum_univ_succ, rzWinα, rzWinβ, uA, uB, uB24]; norm_num

private theorem rzBlockWeight_2_ge : (10179 : ℝ) / 250000 ≤ rzBlockWeight 2 := by
  simp [rzBlockWeight, Fin.sum_univ_succ, rzWinα, rzWinβ, uA, uB, uB24]; norm_num

private theorem rzBlockWeight_3_ge : (20589 : ℝ) / 1000000 ≤ rzBlockWeight 3 := by
  simp [rzBlockWeight, Fin.sum_univ_succ, rzWinα, rzWinβ, uA, uB, uB24]; norm_num

private theorem rzBlockWeight_4_ge : (1241 : ℝ) / 100000 ≤ rzBlockWeight 4 := by
  simp [rzBlockWeight, Fin.sum_univ_succ, rzWinα, rzWinβ, uA, uB, uB24]; norm_num

private theorem rzBlockWeight_5_ge : (2073 : ℝ) / 250000 ≤ rzBlockWeight 5 := by
  simp [rzBlockWeight, Fin.sum_univ_succ, rzWinα, rzWinβ, uA, uB, uB24]; norm_num

private theorem rzBlockWeight_6_ge : (5931 : ℝ) / 1000000 ≤ rzBlockWeight 6 := by
  simp [rzBlockWeight, Fin.sum_univ_succ, rzWinα, rzWinβ, uA, uB, uB24]; norm_num

private theorem rzBlockWeight_7_ge : (1113 : ℝ) / 250000 ≤ rzBlockWeight 7 := by
  simp [rzBlockWeight, Fin.sum_univ_succ, rzWinα, rzWinβ, uA, uB, uB24]; norm_num

/-- Explicit lower bound on the first `8` blocks (`48` windows): `rzWinWeight 8 ≥ 2283179 / 1000000`. -/
theorem rzWinWeight_8_ge : (2283179 : ℝ) / 1000000 ≤ rzWinWeight 8 := by
  rw [rzWinWeight_eq_sum_blocks]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  linarith [rzBlockWeight_0_ge, rzBlockWeight_1_ge, rzBlockWeight_2_ge, rzBlockWeight_3_ge,
    rzBlockWeight_4_ge, rzBlockWeight_5_ge, rzBlockWeight_6_ge, rzBlockWeight_7_ge]

/-- **Uniform window weight threshold for all `K ≥ 5000`:** `8 - rzWinWeight K < 421 / 74`
(proved from `K₀ = 8` plus the telescoping tail bound, without ever expanding `Finset.range K`). -/
theorem eight_sub_rzWinWeight_lt_of_ge (K : ℕ) (hK : 5000 ≤ K) :
    8 - rzWinWeight K < (421 : ℝ) / 74 := by
  have h1 := rzWinWeight_ge_tail 8 K (by omega)
  have h2 := rzWinWeight_8_ge
  have hKR : (5000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hinv : 1 / ((K : ℝ) + 1) ≤ 1 / (5001 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h8 : ((8 : ℕ) : ℝ) + 1 = 9 := by norm_num
  rw [h8] at h1
  have hnum : (8 : ℝ) - 421 / 74 < (2283179 : ℝ) / 1000000 +
      (1 / 4 : ℝ) * (1 / (9 : ℝ) - 1 / (5001 : ℝ)) := by norm_num
  linarith

/-- **Certified existence of a window cutoff `K` with `8 - rzWinWeight K < 421 / 74`.** -/
theorem exists_eight_sub_rzWinWeight_lt : ∃ K : ℕ, 8 - rzWinWeight K < (421 : ℝ) / 74 := by
  have h : ∃ K : ℕ, 5000 ≤ K := ⟨5000, le_rfl⟩
  obtain ⟨K, hK⟩ := h
  exact ⟨K, eight_sub_rzWinWeight_lt_of_ge K hK⟩

/-! ## Section 5: Headline `μ(log 2) < 39 / 10` & sharper `74 / 19`, `779 / 200` measures -/

/-- **General `(7, 7, 6)` window-sieved irrationality measure (`WeakPNT`).**
For any `K : ℕ`, `E > 8 - rzWinWeight K` with `τ = -log rzKerUpper - E > 0`, and any
`p > (log 278767 - log rzKerLower) / τ`, `¬ LiouvilleWith p (Real.log 2)`. -/
theorem rz_not_liouvilleWith_of_lt (K : ℕ) (E p : ℝ) (hE : 8 - rzWinWeight K < E)
    (hτ : 0 < -Real.log rzKerUpper - E)
    (hp : (Real.log 278767 - Real.log rzKerLower) / (-Real.log rzKerUpper - E) < p) :
    ¬ LiouvilleWith p (Real.log 2) := by
  obtain ⟨C, hC, hA⟩ := exists_lcmUpto_div_primeWindows_le_exp (rzWinIdx K) rzWinα rzWinβ 8
    (fun idx _ => rzWin_bounds idx)
    (fun i _ j _ hij => rzWin_disjoint i j hij)
    (E - (8 - rzWinWeight K)) (by linarith)
  have hexp : ((8 : ℕ) : ℝ) - ∑ idx ∈ rzWinIdx K, (rzWinβ idx - rzWinα idx) +
      (E - (8 - rzWinWeight K)) = E := by
    unfold rzWinWeight; push_cast; ring
  have hA' : ∀ n : ℕ, (rzScale K n : ℝ) ≤ C * Real.exp (E * n) := by
    intro n
    have h := hA n
    rw [hexp] at h
    exact h
  set τ : ℝ := -Real.log rzKerUpper - E with hτdef
  set σ : ℝ := Real.log 278767 + E with hσdef
  set κ : ℝ := Real.log 278767 - Real.log rzKerLower with hκdef
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hW_le : rzWinWeight K ≤ 8 := by
    unfold rzWinWeight
    exact sum_disjoint_windows_le (rzWinIdx K).card (rzWinIdx K) rfl rzWinα rzWinβ 8
      (by norm_num) (fun idx _ => by simpa using rzWin_bounds idx)
      (fun i _ j _ hij => rzWin_disjoint i j hij)
  have hE0 : 0 ≤ E := by linarith
  have hlogS : 0 < Real.log 278767 := Real.log_pos (by norm_num)
  have hlogm : Real.log rzKerLower < 0 :=
    Real.log_neg rzKerLower_pos (by unfold rzKerLower; norm_num)
  have hlogmM : Real.log rzKerLower ≤ Real.log rzKerUpper :=
    Real.log_le_log rzKerLower_pos rzKerLower_le_upper
  have hσ0 : 0 ≤ σ := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hscale_pos : ∀ n : ℕ, (0 : ℝ) < rzScale K n := fun n => by exact_mod_cast rzScale_pos K n
  have hsum_pos : ∀ n : ℕ, (0 : ℝ) < rzSum n := fun n => by
    have := one_le_rzSum n; exact_mod_cast (show 0 < rzSum n by omega)
  have hQ1 : ∀ n : ℕ, 1 ≤ rzDenom K n := fun n => by
    unfold rzDenom
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (rzScale_pos K n).ne'
      (by have := one_le_rzSum n; omega))
  have habs : ∀ n : ℕ, |(rzDenom K n : ℝ) * Real.log 2 - (rzNumer K n : ℝ)| =
      (rzScale K n : ℝ) * rzInt n := fun n => by
    rw [rz_linear_form_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (mul_pos (hscale_pos n) (rzInt_pos n))]
  have hSn : ∀ n : ℕ, (278767 : ℝ) ^ n = Real.exp (Real.log 278767 * n) := fun n =>
    (PiTower.IrrationalityMeasureCertificate.exp_log_mul 278767 (by norm_num) n).symm
  have hMn : ∀ n : ℕ, rzKerUpper ^ n = Real.exp (Real.log rzKerUpper * n) := fun n =>
    (PiTower.IrrationalityMeasureCertificate.exp_log_mul _ rzKerUpper_pos n).symm
  have hmn : ∀ n : ℕ, rzKerLower ^ n = Real.exp (Real.log rzKerLower * n) := fun n =>
    (PiTower.IrrationalityMeasureCertificate.exp_log_mul _ rzKerLower_pos n).symm
  have hQ : ∀ n : ℕ, (rzDenom K n : ℝ) ≤ C * Real.exp (σ * n) := fun n => by
    unfold rzDenom
    rw [Nat.cast_mul]
    calc (rzScale K n : ℝ) * (rzSum n : ℝ) ≤ (C * Real.exp (E * n)) * (278767 : ℝ) ^ n :=
          mul_le_mul (hA' n) (rzSum_le n) (hsum_pos n).le (by positivity)
      _ = C * Real.exp (σ * n) := by
          rw [hSn, mul_assoc, ← Real.exp_add, hσdef]; ring_nf
  have hL : ∀ n : ℕ, |(rzDenom K n : ℝ) * Real.log 2 - (rzNumer K n : ℝ)| ≤
      C * Real.exp (-τ * n) := fun n => by
    rw [habs]
    calc (rzScale K n : ℝ) * rzInt n ≤ (C * Real.exp (E * n)) * (Real.log 2 * rzKerUpper ^ n) :=
          mul_le_mul (hA' n) (rzInt_le n) (rzInt_pos n).le (by positivity)
      _ ≤ (C * Real.exp (E * n)) * (1 * rzKerUpper ^ n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlog2'.le (pow_nonneg rzKerUpper_pos.le n))
            (by positivity)
      _ = C * Real.exp (-τ * n) := by
          rw [one_mul, hMn, mul_assoc, ← Real.exp_add, hτdef]; ring_nf
  have hLow : ∀ n : ℕ, (1 / 20000 : ℝ) * Real.exp (-κ * n) ≤
      |(rzDenom K n : ℝ) * Real.log 2 - (rzNumer K n : ℝ)| / (rzDenom K n : ℝ) := fun n => by
    rw [habs]
    unfold rzDenom
    rw [Nat.cast_mul, mul_div_mul_left _ _ (hscale_pos n).ne', le_div_iff₀ (hsum_pos n)]
    calc (1 / 20000 : ℝ) * Real.exp (-κ * n) * (rzSum n : ℝ)
        ≤ (1 / 20000 : ℝ) * Real.exp (-κ * n) * (278767 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (rzSum_le n) (by positivity)
      _ = (1 / 20000 : ℝ) * rzKerLower ^ n := by
          rw [hSn, hmn, mul_assoc, ← Real.exp_add, hκdef]; ring_nf
      _ ≤ rzInt n := rzInt_ge n
  obtain ⟨c, hc, hlow⟩ := lower_bound_engine (Real.log 2) (rzDenom K) (rzNumer K) σ τ κ C C
    (1 / 20000) hτ hσ0 hκ0 (by linarith) hC (by norm_num) hQ1 hQ hL hLow
  have hmax : max (1 + σ / τ) (κ / τ) < p := by
    refine max_lt ?_ hp
    have h1 : 1 + σ / τ = (Real.log 278767 - Real.log rzKerUpper) / τ := by
      field_simp; rw [hσdef, hτdef]; ring
    rw [h1]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hτ.le) hp
  exact PiTower.RiemannZetaThreeAndDstepMeasure.not_liouvilleWith_of_lower_bound (B₀ := 1) hmax hc
    (fun a b hb _ _ => hlow a b hb)

/-- Turning a log-space certificate `b log 278767 + a log M + C < b log m` into
`¬ LiouvilleWith (a / b) (Real.log 2)`. -/
theorem rz_not_liouvilleWith_of_log_ineq (K a b : ℕ) (C : ℝ) (hb : 0 < b)
    (hC : 8 - rzWinWeight K < C / a)
    (hcert : (b : ℝ) * Real.log 278767 + (a : ℝ) * Real.log rzKerUpper + C <
      (b : ℝ) * Real.log rzKerLower) :
    ¬ LiouvilleWith ((a : ℝ) / b) (Real.log 2) := by
  have hW_le : rzWinWeight K ≤ 8 := by
    unfold rzWinWeight
    exact sum_disjoint_windows_le (rzWinIdx K).card (rzWinIdx K) rfl rzWinα rzWinβ 8
      (by norm_num) (fun idx _ => by simpa using rzWin_bounds idx)
      (fun i _ j _ hij => rzWin_disjoint i j hij)
  have ha : (0 : ℝ) < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hC; linarith
    · exact_mod_cast h
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hlogS : 0 < Real.log 278767 := Real.log_pos (by norm_num)
  have hlogm : Real.log rzKerLower < 0 :=
    Real.log_neg rzKerLower_pos (by unfold rzKerLower; norm_num)
  have hτ : 0 < -Real.log rzKerUpper - C / a := by
    have h1 : (a : ℝ) * (-Real.log rzKerUpper - C / a) =
        -(a * Real.log rzKerUpper) - C := by field_simp
    have h2 : 0 < (a : ℝ) * (-Real.log rzKerUpper - C / a) := by
      rw [h1]; nlinarith
    exact pos_of_mul_pos_right h2 ha.le
  refine rz_not_liouvilleWith_of_lt K (C / a) ((a : ℝ) / b) hC hτ ?_
  rw [div_lt_div_iff₀ hτ hbR]
  have h1 : (a : ℝ) * (-Real.log rzKerUpper - C / a) =
      -(a * Real.log rzKerUpper) - C := by field_simp
  nlinarith

private theorem one_lt_log_27183_div_10000 : (1 : ℝ) < Real.log (27183 / 10000 : ℝ) := by
  have h := Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 27183 / 10000))
  rwa [Real.log_exp] at h

private theorem rz_cert_chunk1_log :
    Real.log 278767 - Real.log rzKerLower + 4 * Real.log rzKerUpper + 22 <
      Real.log ((6013 : ℝ) / 25000) := by
  have hnum : (278767 : ℝ) / rzKerLower * rzKerUpper ^ 4 * (27183 / 10000 : ℝ) ^ 22 ≤ 6013 / 25000 := by
    unfold rzKerLower rzKerUpper; norm_num
  have hlog := Real.log_le_log (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) hnum
  rw [Real.log_mul (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) (by positivity),
    Real.log_mul (by have := rzKerLower_pos; positivity) (by have := rzKerUpper_pos; positivity),
    Real.log_div (by norm_num) rzKerLower_pos.ne', Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [one_lt_log_27183_div_10000]

private theorem rz_cert_chunkA2_log :
    Real.log 278767 - Real.log rzKerLower + 3 * Real.log rzKerUpper + 24 <
      Real.log (285886 : ℝ) := by
  have hnum : (278767 : ℝ) / rzKerLower * rzKerUpper ^ 3 * (27183 / 10000 : ℝ) ^ 24 ≤ 285886 := by
    unfold rzKerLower rzKerUpper; norm_num
  have hlog := Real.log_le_log (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) hnum
  rw [Real.log_mul (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) (by positivity),
    Real.log_mul (by have := rzKerLower_pos; positivity) (by have := rzKerUpper_pos; positivity),
    Real.log_div (by norm_num) rzKerLower_pos.ne', Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [one_lt_log_27183_div_10000]

private theorem rz_cert_chunkB2_log :
    Real.log 278767 - Real.log rzKerLower + 2 * Real.log rzKerUpper + 25 <
      Real.log (125009815660 : ℝ) := by
  have hnum : (278767 : ℝ) / rzKerLower * rzKerUpper ^ 2 * (27183 / 10000 : ℝ) ^ 25 ≤ 125009815660 := by
    unfold rzKerLower rzKerUpper; norm_num
  have hlog := Real.log_le_log (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) hnum
  rw [Real.log_mul (by have := rzKerLower_pos; have := rzKerUpper_pos; positivity) (by positivity),
    Real.log_mul (by have := rzKerLower_pos; positivity) (by have := rzKerUpper_pos; positivity),
    Real.log_div (by norm_num) rzKerLower_pos.ne', Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [one_lt_log_27183_div_10000]

/-- Certified log-space inequality for `39 / 10 = 3.9`:
`10 * log 278767 + 39 * log M + 222 < 10 * log m`. -/
theorem rz_certificate_39_div_10 :
    10 * Real.log 278767 + 39 * Real.log rzKerUpper + 222 < 10 * Real.log rzKerLower := by
  have hneg : 9 * Real.log ((6013 : ℝ) / 25000) + Real.log (285886 : ℝ) < 0 := by
    have h : Real.log (((6013 : ℝ) / 25000) ^ 9 * 285886) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    push_cast at h
    exact h
  linarith [rz_cert_chunk1_log, rz_cert_chunkA2_log, hneg]

/-- Certified log-space inequality for `74 / 19 ≈ 3.8947`:
`19 * log 278767 + 74 * log M + 421 < 19 * log m`. -/
theorem rz_certificate_74_div_19 :
    19 * Real.log 278767 + 74 * Real.log rzKerUpper + 421 < 19 * Real.log rzKerLower := by
  have hneg : 18 * Real.log ((6013 : ℝ) / 25000) + Real.log (125009815660 : ℝ) < 0 := by
    have h : Real.log (((6013 : ℝ) / 25000) ^ 18 * 125009815660) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    push_cast at h
    exact h
  linarith [rz_cert_chunk1_log, rz_cert_chunkB2_log, hneg]

/-- **Headline (`R5.18b`):** `μ(log 2) < 39 / 10 = 3.9`:
`¬ LiouvilleWith (39 / 10) (Real.log 2)` via Rukhadze's `(7, 7, 6)` derivative-Legendre forms,
uniform `(k, r)` Lucas prime-window sieve, and Mathlib's weak PNT (`0` `HermiteLindemann`). -/
theorem not_liouvilleWith_39_div_10_log_two :
    ¬ LiouvilleWith ((39 : ℝ) / 10) (Real.log 2) := by
  obtain ⟨K, hK⟩ := exists_eight_sub_rzWinWeight_lt
  have hC : 8 - rzWinWeight K < (222 : ℝ) / (39 : ℕ) := by
    push_cast; linarith
  have hcert : ((10 : ℕ) : ℝ) * Real.log 278767 + ((39 : ℕ) : ℝ) * Real.log rzKerUpper + 222 <
      ((10 : ℕ) : ℝ) * Real.log rzKerLower := by
    push_cast; exact rz_certificate_39_div_10
  have h := rz_not_liouvilleWith_of_log_ineq K 39 10 222 (by norm_num) hC hcert
  norm_num at h ⊢
  exact h

/-- **Sharper sub-`3.895` theorem (`74 / 19 = 3.8947368…`):**
`¬ LiouvilleWith (74 / 19) (Real.log 2)`. -/
theorem not_liouvilleWith_74_div_19_log_two :
    ¬ LiouvilleWith ((74 : ℝ) / 19) (Real.log 2) := by
  obtain ⟨K, hK⟩ := exists_eight_sub_rzWinWeight_lt
  have hC : 8 - rzWinWeight K < (421 : ℝ) / (74 : ℕ) := by
    push_cast; exact hK
  have hcert : ((19 : ℕ) : ℝ) * Real.log 278767 + ((74 : ℕ) : ℝ) * Real.log rzKerUpper + 421 <
      ((19 : ℕ) : ℝ) * Real.log rzKerLower := by
    push_cast; exact rz_certificate_74_div_19
  have h := rz_not_liouvilleWith_of_log_ineq K 74 19 421 (by norm_num) hC hcert
  norm_num at h ⊢
  exact h

/-- **Sub-`3.895` decimal corollary (`779 / 200 = 3.895`):**
`¬ LiouvilleWith (779 / 200) (Real.log 2)`. -/
theorem not_liouvilleWith_779_div_200_log_two :
    ¬ LiouvilleWith ((779 : ℝ) / 200) (Real.log 2) :=
  fun h => not_liouvilleWith_74_div_19_log_two (h.mono (by norm_num))

/-! ## Section 6: O3 sharpness & necessity witnesses (100% PNT-free & universal) -/

/-- Elementary step identity `(j + 1) * C(N, j + 1) = (N - j) * C(N, j)` for `j < N`. -/
private theorem succ_mul_choose_succ_eq (N j : ℕ) :
    (j + 1) * N.choose (j + 1) = (N - j) * N.choose j := by
  induction N generalizing j with
  | zero => simp
  | succ N ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      have h1 := ih (j + 1)
      have h2 := ih j
      rcases le_or_gt (j + 1) N with hle | hgt
      · have hsub1 : N + 1 - (j + 1) = N - j := by omega
        have hsub2 : N - j = (N - (j + 1)) + 1 := by omega
        rw [hsub1]
        have h3 : (j + 1 + 1) * N.choose (j + 1 + 1) = (N - (j + 1)) * N.choose (j + 1) := h1
        have h4 : (N - j) * N.choose j = (j + 1) * N.choose (j + 1) := h2.symm
        have h5 : (N - j) * N.choose (j + 1) = (N - (j + 1)) * N.choose (j + 1) + N.choose (j + 1) := by
          rw [hsub2]; ring
        linarith
      · have hz1 : N.choose (j + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hz2 : N.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rcases eq_or_lt_of_le (show N + 1 ≤ j + 1 by omega) with heq | hgt2
        · have : j = N := by omega
          subst this
          simp [hz1]
        · have hz3 : N.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hz1, hz2, hz3]

/-- **Elementary binomial peak lower bound (zero Stirling / zero factorials):**
For `0 < b < a` and every `m : ℕ`, the peak binomial probability at `j = b * m` is at least
`1 / (a * m + 1)`. -/
theorem choose_peak_lower_bound (a b m : ℕ) (hb : 0 < b) (hba : b < a) :
    (1 : ℝ) ≤ ((a * m + 1 : ℕ) : ℝ) * ((a * m).choose (b * m) : ℝ) *
      ((b : ℝ) / a) ^ (b * m) * (((a - b : ℕ) : ℝ) / a) ^ ((a - b) * m) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (lt_trans hb hba)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hab0 : (0 : ℝ) < ((a - b : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - b by omega)
  set p : ℝ := (b : ℝ) / a with hpdef
  set q : ℝ := ((a - b : ℕ) : ℝ) / a with hqdef
  have hp0 : 0 < p := div_pos hb0 ha0
  have hq0 : 0 < q := div_pos hab0 ha0
  have hpq : p + q = 1 := by
    rw [hpdef, hqdef, ← add_div]
    have hnat : b + (a - b) = a := by omega
    have hR : (b : ℝ) + ((a - b : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast hnat
    rw [hR, div_self ha0.ne']
  set N : ℕ := a * m with hNdef
  set K : ℕ := b * m with hKdef
  have hKN : K ≤ N := Nat.mul_le_mul_right m hba.le
  let T : ℕ → ℝ := fun j => (N.choose j : ℝ) * p ^ j * q ^ (N - j)
  have hstep_up : ∀ j : ℕ, j < K → T j ≤ T (j + 1) := by
    intro j hj
    have hjN : j < N := lt_of_lt_of_le hj hKN
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    have hnat : (a - b) * (j + 1) ≤ b * (N - j) := by
      have h1 : j + 1 ≤ b * m := hj
      have h2 : (a - b) * m ≤ N - j := by
        rw [hNdef, Nat.sub_mul]; omega
      calc (a - b) * (j + 1) ≤ (a - b) * (b * m) := Nat.mul_le_mul_left _ h1
        _ = b * ((a - b) * m) := by ring
        _ ≤ b * (N - j) := Nat.mul_le_mul_left _ h2
    have hchoose : (a - b) * (j + 1) * N.choose j ≤ b * (j + 1) * N.choose (j + 1) := by
      calc (a - b) * (j + 1) * N.choose j ≤ b * (N - j) * N.choose j :=
            Nat.mul_le_mul_right _ hnat
        _ = b * ((N - j) * N.choose j) := by ring
        _ = b * ((j + 1) * N.choose (j + 1)) := by rw [← succ_mul_choose_succ_eq]
        _ = b * (j + 1) * N.choose (j + 1) := by ring
    have hchoose' : (a - b) * N.choose j ≤ b * N.choose (j + 1) := by
      have hmul : ((a - b) * N.choose j) * (j + 1) ≤ (b * N.choose (j + 1)) * (j + 1) := by
        linarith
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
    have hchooseR : ((a - b : ℕ) : ℝ) * (N.choose j : ℝ) ≤ (b : ℝ) * (N.choose (j + 1) : ℝ) := by
      exact_mod_cast hchoose'
    have hmulq : q * (N.choose j : ℝ) ≤ p * (N.choose (j + 1) : ℝ) := by
      rw [hpdef, hqdef, div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hchooseR ha0.le
    change (N.choose j : ℝ) * p ^ j * q ^ (N - j) ≤
      (N.choose (j + 1) : ℝ) * p ^ (j + 1) * q ^ (N - (j + 1))
    rw [hsub, pow_succ, pow_succ]
    have hfac : 0 ≤ p ^ j * q ^ (N - (j + 1)) := by positivity
    calc (N.choose j : ℝ) * p ^ j * (q ^ (N - (j + 1)) * q)
        = (q * (N.choose j : ℝ)) * (p ^ j * q ^ (N - (j + 1))) := by ring
      _ ≤ (p * (N.choose (j + 1) : ℝ)) * (p ^ j * q ^ (N - (j + 1))) :=
          mul_le_mul_of_nonneg_right hmulq hfac
      _ = (N.choose (j + 1) : ℝ) * (p ^ j * p) * q ^ (N - (j + 1)) := by ring
  have hstep_dn : ∀ j : ℕ, K ≤ j → j < N → T (j + 1) ≤ T j := by
    intro j hj hjN
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    have hnat : b * (N - j) ≤ (a - b) * (j + 1) := by
      have h1 : N - j ≤ (a - b) * m := by
        rw [hNdef, Nat.sub_mul]; omega
      have h2 : b * m ≤ j + 1 := by omega
      calc b * (N - j) ≤ b * ((a - b) * m) := Nat.mul_le_mul_left _ h1
        _ = (a - b) * (b * m) := by ring
        _ ≤ (a - b) * (j + 1) := Nat.mul_le_mul_left _ h2
    have hchoose : b * (j + 1) * N.choose (j + 1) ≤ (a - b) * (j + 1) * N.choose j := by
      calc b * (j + 1) * N.choose (j + 1) = b * ((j + 1) * N.choose (j + 1)) := by ring
        _ = b * ((N - j) * N.choose j) := by rw [succ_mul_choose_succ_eq]
        _ = b * (N - j) * N.choose j := by ring
        _ ≤ (a - b) * (j + 1) * N.choose j := Nat.mul_le_mul_right _ hnat
    have hchoose' : b * N.choose (j + 1) ≤ (a - b) * N.choose j := by
      have hmul : (b * N.choose (j + 1)) * (j + 1) ≤ ((a - b) * N.choose j) * (j + 1) := by
        linarith
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
    have hchooseR : (b : ℝ) * (N.choose (j + 1) : ℝ) ≤ ((a - b : ℕ) : ℝ) * (N.choose j : ℝ) := by
      exact_mod_cast hchoose'
    have hmulq : p * (N.choose (j + 1) : ℝ) ≤ q * (N.choose j : ℝ) := by
      rw [hpdef, hqdef, div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hchooseR ha0.le
    change (N.choose (j + 1) : ℝ) * p ^ (j + 1) * q ^ (N - (j + 1)) ≤
      (N.choose j : ℝ) * p ^ j * q ^ (N - j)
    rw [hsub, pow_succ, pow_succ]
    have hfac : 0 ≤ p ^ j * q ^ (N - (j + 1)) := by positivity
    calc (N.choose (j + 1) : ℝ) * (p ^ j * p) * q ^ (N - (j + 1))
        = (p * (N.choose (j + 1) : ℝ)) * (p ^ j * q ^ (N - (j + 1))) := by ring
      _ ≤ (q * (N.choose j : ℝ)) * (p ^ j * q ^ (N - (j + 1))) :=
          mul_le_mul_of_nonneg_right hmulq hfac
      _ = (N.choose j : ℝ) * p ^ j * (q ^ (N - (j + 1)) * q) := by ring
  have hle_peak : ∀ j ≤ N, T j ≤ T K := by
    intro j hjN
    rcases le_or_gt j K with hle | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hup : ∀ t : ℕ, j + t ≤ K → T j ≤ T (j + t) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t iht =>
          intro hlt
          exact le_trans (iht (by omega)) (hstep_up (j + t) (by omega))
      rw [hd]; exact hup d (by omega)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
      have hdn : ∀ t : ℕ, K + t ≤ N → T (K + t) ≤ T K := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t iht =>
          intro hlt
          exact le_trans (hstep_dn (K + t) (by omega) (by omega)) (iht (by omega))
      rw [hd]; exact hdn d (by omega)
  have hbinom : (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), T j := by
    have h := add_pow p q N
    rw [hpq, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    change p ^ j * q ^ (N - j) * (N.choose j : ℝ) = (N.choose j : ℝ) * p ^ j * q ^ (N - j)
    ring
  have hsum_le : ∑ j ∈ Finset.range (N + 1), T j ≤ ((N + 1 : ℕ) : ℝ) * T K := by
    calc ∑ j ∈ Finset.range (N + 1), T j
        ≤ ∑ _j ∈ Finset.range (N + 1), T K :=
          Finset.sum_le_sum fun j hj => hle_peak j (by have := Finset.mem_range.mp hj; omega)
      _ = ((N + 1 : ℕ) : ℝ) * T K := by simp
  have hNK : N - K = (a - b) * m := by rw [hNdef, hKdef, Nat.sub_mul]
  have hTK : T K = ((a * m).choose (b * m) : ℝ) * p ^ (b * m) * q ^ ((a - b) * m) := by
    show (N.choose K : ℝ) * p ^ K * q ^ (N - K) = _
    rw [hNK, hNdef, hKdef]
  calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), T j := hbinom
    _ ≤ ((N + 1 : ℕ) : ℝ) * T K := hsum_le
    _ = ((a * m + 1 : ℕ) : ℝ) * ((a * m).choose (b * m) : ℝ) *
        ((b : ℝ) / a) ^ (b * m) * (((a - b : ℕ) : ℝ) / a) ^ ((a - b) * m) := by
        rw [hTK, hNdef, hpdef, hqdef]; ring

/-- Exponential growth beats any quadratic `(a * m + 1) * (c * m + 1)` via the `k = 3` binomial
term of `(1 + ε)^m`. -/
private theorem exists_pow_gt_quad (a c : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ m : ℕ, ((a * m + 1 : ℕ) : ℝ) * ((c * m + 1 : ℕ) : ℝ) < r ^ m := by
  set ε : ℝ := r - 1 with hεdef
  have hε : 0 < ε := by linarith
  have hbin : ∀ m : ℕ, 3 ≤ m → (m.choose 3 : ℝ) * ε ^ 3 ≤ r ^ m := by
    intro m hm
    have h := choose_mul_pow_le m 3 hε.le
    rw [show (1 : ℝ) + ε = r by linarith] at h
    exact h
  have hch3 : ∀ m : ℕ, 3 ≤ m →
      (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
    intro m hm
    have hnat : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
      have h1 := succ_mul_choose_succ_eq m 2
      have h2 := succ_mul_choose_succ_eq m 1
      have h3 := succ_mul_choose_succ_eq m 0
      simp only [Nat.choose_zero_right, Nat.sub_zero, mul_one, zero_add, one_mul] at h3
      have h4 : 2 * m.choose 2 = (m - 1) * m := by
        rw [h3] at h2
        exact h2
      have h5 : 6 * m.choose 3 = (m - 2) * (2 * m.choose 2) := by linarith
      rw [h5, h4]; ring
    have hR : (6 : ℝ) * (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have h2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have h := congrArg (fun k : ℕ => (k : ℝ)) hnat
      push_cast at h
      rw [h1, h2] at h
      exact h
    linarith
  -- Pick `m ≥ max 6 (ceil (24 * ((a+1)*(c+1) + 1) / ε^3) + 1)`
  set M : ℕ := max 6 (Nat.ceil (24 * (((a + 1) * (c + 1) + 1 : ℕ) : ℝ) / ε ^ 3) + 1)
  refine ⟨M, ?_⟩
  have hM6 : 6 ≤ M := le_max_left _ _
  have hMR : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM6
  have hMbig : 24 * (((a + 1) * (c + 1) + 1 : ℕ) : ℝ) / ε ^ 3 < (M : ℝ) := by
    have h1 : Nat.ceil (24 * (((a + 1) * (c + 1) + 1 : ℕ) : ℝ) / ε ^ 3) < M :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  have hquad : ((a * M + 1 : ℕ) : ℝ) * ((c * M + 1 : ℕ) : ℝ) ≤
      (((a + 1) * (c + 1) : ℕ) : ℝ) * (M : ℝ) ^ 2 := by
    have h1 : (a * M + 1 : ℕ) ≤ (a + 1) * M := by nlinarith
    have h2 : (c * M + 1 : ℕ) ≤ (c + 1) * M := by nlinarith
    have h3 : (a * M + 1) * (c * M + 1) ≤ (a + 1) * (c + 1) * M ^ 2 :=
      calc (a * M + 1) * (c * M + 1) ≤ ((a + 1) * M) * ((c + 1) * M) := Nat.mul_le_mul h1 h2
        _ = (a + 1) * (c + 1) * M ^ 2 := by ring
    exact_mod_cast h3
  have hcub : (M : ℝ) ^ 3 / 24 ≤ (M.choose 3 : ℝ) := by
    rw [hch3 M (by omega)]
    have h1 : (M : ℝ) / 2 ≤ (M : ℝ) - 1 := by linarith
    have h2 : (M : ℝ) / 2 ≤ (M : ℝ) - 2 := by linarith
    nlinarith
  have hM3 : 24 * (((a + 1) * (c + 1) + 1 : ℕ) : ℝ) < (M : ℝ) * ε ^ 3 := by
    rwa [div_lt_iff₀ (pow_pos hε 3)] at hMbig
  have hM2pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hstrict : (((a + 1) * (c + 1) : ℕ) : ℝ) * (M : ℝ) ^ 2 < ((M : ℝ) ^ 3 / 24) * ε ^ 3 := by
    have hcast : (((a + 1) * (c + 1) : ℕ) : ℝ) < (((a + 1) * (c + 1) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hmul := mul_lt_mul_of_pos_right hM3 hM2pos
    nlinarith
  calc ((a * M + 1 : ℕ) : ℝ) * ((c * M + 1 : ℕ) : ℝ)
      ≤ (((a + 1) * (c + 1) : ℕ) : ℝ) * (M : ℝ) ^ 2 := hquad
    _ < ((M : ℝ) ^ 3 / 24) * ε ^ 3 := hstrict
    _ ≤ (M.choose 3 : ℝ) * ε ^ 3 := mul_le_mul_of_nonneg_right hcub (pow_nonneg hε.le 3)
    _ ≤ r ^ M := hbin M (by omega)

/-- **Universal asymptotic growth lower bound from a single binomial product:**
If `∀ m, C(a m, b m) * C(c m, d m) ≤ ρ ^ m`, then the exact Stirling base
`(a^a / (b^b (a-b)^(a-b))) * (c^c / (d^d (c-d)^(c-d))) ≤ ρ`. -/
theorem binomial_base_le_of_forall_le (a b c d : ℕ) (hb : 0 < b) (hba : b < a)
    (hd : 0 < d) (hdc : d < c) {ρ : ℝ}
    (hρ : ∀ m : ℕ, ((a * m).choose (b * m) : ℝ) * ((c * m).choose (d * m) : ℝ) ≤ ρ ^ m) :
    ((a : ℝ) ^ a / ((b : ℝ) ^ b * ((a - b : ℕ) : ℝ) ^ (a - b))) *
      ((c : ℝ) ^ c / ((d : ℝ) ^ d * ((c - d : ℕ) : ℝ) ^ (c - d))) ≤ ρ := by
  have hρpos : 0 < ρ := by
    have h1 := hρ 1
    simp only [mul_one, pow_one] at h1
    have hc1 : 0 < a.choose b := Nat.choose_pos hba.le
    have hc2 : 0 < c.choose d := Nat.choose_pos hdc.le
    have hprod : (0 : ℝ) < (a.choose b : ℝ) * (c.choose d : ℝ) := by positivity
    linarith
  set B₁ : ℝ := (a : ℝ) ^ a / ((b : ℝ) ^ b * ((a - b : ℕ) : ℝ) ^ (a - b)) with hB1def
  set B₂ : ℝ := (c : ℝ) ^ c / ((d : ℝ) ^ d * ((c - d : ℕ) : ℝ) ^ (c - d)) with hB2def
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (lt_trans hb hba)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hab0 : (0 : ℝ) < ((a - b : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - b by omega)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (lt_trans hd hdc)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcd0 : (0 : ℝ) < ((c - d : ℕ) : ℝ) := by exact_mod_cast (show 0 < c - d by omega)
  have hB1_inv : ∀ m : ℕ,
      ((b : ℝ) / a) ^ (b * m) * (((a - b : ℕ) : ℝ) / a) ^ ((a - b) * m) = (B₁ ^ m)⁻¹ := by
    intro m
    rw [hB1def, ← inv_pow, inv_div, div_pow, div_pow, div_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul]
    have hadd : b * m + (a - b) * m = a * m := by rw [← Nat.add_mul, Nat.add_sub_of_le hba.le]
    rw [div_mul_div_comm, ← pow_add, hadd]
  have hB2_inv : ∀ m : ℕ,
      ((d : ℝ) / c) ^ (d * m) * (((c - d : ℕ) : ℝ) / c) ^ ((c - d) * m) = (B₂ ^ m)⁻¹ := by
    intro m
    rw [hB2def, ← inv_pow, inv_div, div_pow, div_pow, div_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul]
    have hadd : d * m + (c - d) * m = c * m := by rw [← Nat.add_mul, Nat.add_sub_of_le hdc.le]
    rw [div_mul_div_comm, ← pow_add, hadd]
  by_contra hlt
  push Not at hlt
  have hgt1 : 1 < B₁ * B₂ / ρ := (one_lt_div hρpos).mpr hlt
  obtain ⟨m, hm⟩ := exists_pow_gt_quad a c hgt1
  have hlb1 := choose_peak_lower_bound a b m hb hba
  have hlb2 := choose_peak_lower_bound c d m hd hdc
  rw [mul_assoc (((a * m + 1 : ℕ) : ℝ) * _), hB1_inv m] at hlb1
  rw [mul_assoc (((c * m + 1 : ℕ) : ℝ) * _), hB2_inv m] at hlb2
  have hB1pos : 0 < B₁ := by rw [hB1def]; positivity
  have hB2pos : 0 < B₂ := by rw [hB2def]; positivity
  have hprod_lb : (1 : ℝ) ≤ (((a * m + 1 : ℕ) : ℝ) * ((c * m + 1 : ℕ) : ℝ)) *
      (((a * m).choose (b * m) : ℝ) * ((c * m).choose (d * m) : ℝ)) * (B₁ ^ m)⁻¹ * (B₂ ^ m)⁻¹ := by
    have h := mul_le_mul hlb1 hlb2 (by norm_num) (by positivity)
    linarith
  have hle_ρ : (1 : ℝ) ≤ (((a * m + 1 : ℕ) : ℝ) * ((c * m + 1 : ℕ) : ℝ)) *
      ρ ^ m * (B₁ ^ m)⁻¹ * (B₂ ^ m)⁻¹ := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hρ m) (by positivity : (0 : ℝ) ≤ ((a * m + 1 : ℕ) : ℝ) * ((c * m + 1 : ℕ) : ℝ)))
      (by positivity : 0 ≤ (B₁ ^ m)⁻¹ * (B₂ ^ m)⁻¹)
    linarith
  have hfinal : (B₁ * B₂ / ρ) ^ m ≤ ((a * m + 1 : ℕ) : ℝ) * ((c * m + 1 : ℕ) : ℝ) := by
    rw [div_pow, mul_pow, div_le_iff₀ (pow_pos hρpos m)]
    have hmul := mul_le_mul_of_nonneg_right hle_ρ (pow_pos (mul_pos hB1pos hB2pos) m).le
    have hlhs : 1 * (B₁ * B₂) ^ m = B₁ ^ m * B₂ ^ m := by rw [one_mul, mul_pow]
    have hrhs : (((a * m + 1 : ℕ) : ℝ) * ((c * m + 1 : ℕ) : ℝ)) * ρ ^ m *
        (B₁ ^ m)⁻¹ * (B₂ ^ m)⁻¹ * (B₁ * B₂) ^ m =
        ((a * m + 1 : ℕ) : ℝ) * ((c * m + 1 : ℕ) : ℝ) * ρ ^ m := by
      rw [mul_pow]; field_simp [(pow_pos hB1pos m).ne', (pow_pos hB2pos m).ne']
    linarith
  linarith

/-! ### O3 Witness 1: The `(5, 5, 4)` scheme cannot reach `39 / 10` even with infinitely many windows -/

/-- Left `u`-endpoints `(r + 1) / 5` of the four unit-period `(5, 5, 4)` Lucas intervals
`(1/5, 1/4), (2/5, 1/2), (3/5, 2/3), (4/5, 5/6)`. -/
noncomputable def uA5 (r : Fin 4) : ℝ := ((r.1 + 1 : ℕ) : ℝ) / 5

/-- Numerators over `12` of the four right `u`-endpoints of the `(5, 5, 4)` Lucas intervals. -/
def uB5_12 : Fin 4 → ℕ := ![3, 6, 8, 10]

/-- Right `u`-endpoints `uB5_12 r / 12` of the four `(5, 5, 4)` Lucas intervals. -/
noncomputable def uB5 (r : Fin 4) : ℝ := (uB5_12 r : ℝ) / 12

/-- Weight of the `k`-th `(5, 5, 4)` Lucas window block (`4` windows per block). -/
noncomputable def rhFullBlockWeight (k : ℕ) : ℝ :=
  ∑ r : Fin 4, (1 / ((k : ℝ) + uA5 r) - 1 / ((k : ℝ) + uB5 r))

/-- Total weight of the first `4 * K` Lucas windows of the `(5, 5, 4)` scheme. -/
noncomputable def rhFullWinWeight (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, rhFullBlockWeight k

/-- Exact second-order telescoping upper bound on `(k + a)(k + b)`:
`1 / (k + a) - 1 / (k + b) ≤ (b - a) * (1 / (k + c - 1) - 1 / (k + c))` where `c = (a + b + 1) / 2`. -/
private theorem inv_sub_inv_le_telescope {k a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hk : 1 ≤ k) :
    1 / (k + a) - 1 / (k + b) ≤
      (b - a) * (1 / (k + (a + b - 1) / 2) - 1 / (k + (a + b + 1) / 2)) := by
  have hc1 : 0 < k + (a + b - 1) / 2 := by linarith
  have hc2 : 0 < k + (a + b + 1) / 2 := by linarith
  have hka : 0 < k + a := by linarith
  have hkb : 0 < k + b := by linarith
  have h1 : 1 / (k + a) - 1 / (k + b) = (b - a) / ((k + a) * (k + b)) := by
    field_simp; ring
  have h2 : 1 / (k + (a + b - 1) / 2) - 1 / (k + (a + b + 1) / 2) =
      1 / ((k + (a + b - 1) / 2) * (k + (a + b + 1) / 2)) := by
    rw [div_sub_div _ _ hc1.ne' hc2.ne']
    congr 1
    ring
  have hden : (k + (a + b - 1) / 2) * (k + (a + b + 1) / 2) ≤ (k + a) * (k + b) := by
    have hdiff : (k + a) * (k + b) - (k + (a + b - 1) / 2) * (k + (a + b + 1) / 2) =
        (1 - (b - a) ^ 2) / 4 := by ring
    have hba1 : (b - a) ^ 2 ≤ 1 := by nlinarith
    linarith
  rw [h1, h2, mul_one_div]
  exact div_le_div_of_nonneg_left (by linarith) (mul_pos hc1 hc2) hden

private theorem sum_Ico_inv_shift_sub (c : ℝ) (K : ℕ) (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Ico 2 K, (1 / ((k : ℝ) + c) - 1 / ((k : ℝ) + c + 1)) =
      1 / ((2 : ℝ) + c) - 1 / ((K : ℝ) + c) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases eq_or_lt_of_le hK with heq | hlt
    · rw [← heq]; simp
    · have hle : 2 ≤ K := by omega
      rw [Finset.sum_Ico_succ_top hle, ih hle]
      push_cast
      ring

/-- **Uniform upper bound on ALL `(5, 5, 4)` Lucas windows:**
for EVERY `K : ℕ`, `rhFullWinWeight K < 196 / 100` (exact infinite-window limit `≈ 1.956125`). -/
theorem rhFullWinWeight_lt_196_div_100 (K : ℕ) : rhFullWinWeight K < (196 : ℝ) / 100 := by
  have h2_val : rhFullWinWeight 2 = 50803 / 27720 := by
    unfold rhFullWinWeight rhFullBlockWeight
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Fin.sum_univ_succ, Fin.sum_univ_zero, uA5, uB5, uB5_12]
    norm_num
  rcases le_or_gt K 2 with hK2 | hK2
  · have hmono : rhFullWinWeight K ≤ rhFullWinWeight 2 := by
      unfold rhFullWinWeight
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK2) fun k _ _ => ?_
      unfold rhFullBlockWeight
      refine Finset.sum_nonneg fun r _ => ?_
      have hAB : uA5 r < uB5 r := by fin_cases r <;> simp [uA5, uB5, uB5_12] <;> norm_num
      have hA : 0 < (k : ℝ) + uA5 r := by
        have : 0 < uA5 r := by unfold uA5; positivity
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hA (by linarith))
    rw [h2_val] at hmono
    linarith
  · have hle : 2 ≤ K := hK2.le
    unfold rhFullWinWeight
    rw [← Finset.sum_range_add_sum_Ico rhFullBlockWeight hle]
    have hhead : ∑ k ∈ Finset.range 2, rhFullBlockWeight k = 50803 / 27720 := h2_val
    rw [hhead]
    have htail : ∑ k ∈ Finset.Ico 2 K, rhFullBlockWeight k ≤
        ∑ r : Fin 4, (uB5 r - uA5 r) / (2 + (uA5 r + uB5 r - 1) / 2) := by
      unfold rhFullBlockWeight
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r _ => ?_
      have hA0 : 0 < uA5 r := by unfold uA5; positivity
      have hAB : uA5 r < uB5 r := by fin_cases r <;> simp [uA5, uB5, uB5_12] <;> norm_num
      have hB1 : uB5 r < 1 := by fin_cases r <;> simp [uB5, uB5_12] <;> norm_num
      have hstep : ∀ k ∈ Finset.Ico 2 K,
          1 / ((k : ℝ) + uA5 r) - 1 / ((k : ℝ) + uB5 r) ≤
            (uB5 r - uA5 r) *
              (1 / ((k : ℝ) + (uA5 r + uB5 r - 1) / 2) -
                1 / ((k : ℝ) + (uA5 r + uB5 r - 1) / 2 + 1)) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have h := inv_sub_inv_le_telescope hA0 hAB hB1 hk1
        have hrew : (k : ℝ) + (uA5 r + uB5 r + 1) / 2 =
            (k : ℝ) + (uA5 r + uB5 r - 1) / 2 + 1 := by ring
        rwa [hrew] at h
      have hsum_le := Finset.sum_le_sum hstep
      rw [← Finset.mul_sum] at hsum_le
      have htel := sum_Ico_inv_shift_sub ((uA5 r + uB5 r - 1) / 2) K hle
      rw [htel] at hsum_le
      have hKpos : 0 < (K : ℝ) + (uA5 r + uB5 r - 1) / 2 := by
        have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hle
        linarith
      have hsub : 1 / ((2 : ℝ) + (uA5 r + uB5 r - 1) / 2) -
          1 / ((K : ℝ) + (uA5 r + uB5 r - 1) / 2) ≤
          1 / ((2 : ℝ) + (uA5 r + uB5 r - 1) / 2) := by
        linarith [one_div_pos.mpr hKpos]
      calc ∑ k ∈ Finset.Ico 2 K, (1 / ((k : ℝ) + uA5 r) - 1 / ((k : ℝ) + uB5 r))
          ≤ (uB5 r - uA5 r) * (1 / ((2 : ℝ) + (uA5 r + uB5 r - 1) / 2) -
              1 / ((K : ℝ) + (uA5 r + uB5 r - 1) / 2)) := hsum_le
        _ ≤ (uB5 r - uA5 r) * (1 / ((2 : ℝ) + (uA5 r + uB5 r - 1) / 2)) :=
            mul_le_mul_of_nonneg_left hsub (by linarith)
        _ = (uB5 r - uA5 r) / (2 + (uA5 r + uB5 r - 1) / 2) := by ring
    have htail_val : ∑ r : Fin 4, (uB5 r - uA5 r) / (2 + (uA5 r + uB5 r - 1) / 2) <
        (196 : ℝ) / 100 - 50803 / 27720 := by
      simp [Fin.sum_univ_succ, uA5, uB5, uB5_12]
      norm_num
    linarith

private theorem log_27182_div_10000_lt_one : Real.log (27182 / 10000 : ℝ) < 1 := by
  have h := Real.log_lt_log (by norm_num) (lt_trans (by norm_num : (27182 / 10000 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
  rwa [Real.log_exp] at h

/-- **O3 Witness 1 (`(5, 5, 4)` cannot reach `39 / 10` even with infinitely many Lucas windows):**
For EVERY admissible growth base `ρ'` (`∀ n, rhSum n ≤ ρ'^n`), EVERY admissible kernel bound `M'`
(`∀ x ∈ [0, 1], rhKer x ≤ M'`), and EVERY finite window cutoff `K : ℕ`, the `(5, 5, 4)` exponent
strictly exceeds `39 / 10 = 3.9`. -/
theorem o3_554_asymptotic_exceeds_39_div_10 (ρ' M' : ℝ) (K : ℕ)
    (hρ : ∀ n : ℕ, (rhSum n : ℝ) ≤ ρ' ^ n)
    (hM : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → rhKer x ≤ M')
    (hτ : 0 < -Real.log M' - (6 - rhFullWinWeight K)) :
    (39 : ℝ) / 10 < (Real.log ρ' - Real.log M') / (-Real.log M' - (6 - rhFullWinWeight K)) := by
  have hsingle : ∀ m : ℕ, ((5 * m).choose (3 * m) : ℝ) * ((8 * m).choose (4 * m) : ℝ) ≤ ρ' ^ m := by
    intro m
    have hmem : 3 * m ∈ Finset.range (5 * m + 1) := Finset.mem_range.mpr (by omega)
    have hle : rhCoeff m (3 * m) ≤ rhSum m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have hleR : (rhCoeff m (3 * m) : ℝ) ≤ ρ' ^ m :=
      le_trans (by exact_mod_cast hle) (hρ m)
    have heq : 5 * m + 3 * m = 8 * m := by omega
    unfold rhCoeff at hleR
    rw [heq, Nat.cast_mul] at hleR
    exact hleR
  have hρ_lb : (200000 : ℝ) / 27 ≤ ρ' := by
    have h := binomial_base_le_of_forall_le 5 3 8 4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hsingle
    norm_num at h
    exact h
  have hM_lb : rhKer (8629 / 20000) ≤ M' := hM _ (by norm_num) (by norm_num)
  have hM_pos : 0 < rhKer (8629 / 20000) := by unfold rhKer; positivity
  have hlog_ρ : Real.log ((200000 : ℝ) / 27) ≤ Real.log ρ' :=
    Real.log_le_log (by norm_num) hρ_lb
  have hlog_M : Real.log (rhKer (8629 / 20000)) ≤ Real.log M' :=
    Real.log_le_log hM_pos hM_lb
  have hE_lb : (404 : ℝ) / 100 < 6 - rhFullWinWeight K := by
    linarith [rhFullWinWeight_lt_196_div_100 K]
  have hchk1 : Real.log ((6227 : ℝ) / 10000) <
      Real.log ((200000 : ℝ) / 27) + 3 * Real.log (rhKer (8629 / 20000)) + 16 := by
    have hnum : (6227 / 10000 : ℝ) ≤
        ((200000 : ℝ) / 27) * rhKer (8629 / 20000) ^ 3 * (27182 / 10000 : ℝ) ^ 16 := by
      unfold rhKer; norm_num
    have hlog := Real.log_le_log (by norm_num) hnum
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [log_27182_div_10000_lt_one]
  have hchk2 : Real.log ((14659 : ℝ) / 100) <
      Real.log ((200000 : ℝ) / 27) + 2 * Real.log (rhKer (8629 / 20000)) + 13 := by
    have hnum : (14659 / 100 : ℝ) ≤
        ((200000 : ℝ) / 27) * rhKer (8629 / 20000) ^ 2 * (27182 / 10000 : ℝ) ^ 13 := by
      unfold rhKer; norm_num
    have hlog := Real.log_le_log (by norm_num) hnum
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [log_27182_div_10000_lt_one]
  have hpos : 0 < 9 * Real.log ((6227 : ℝ) / 10000) + Real.log ((14659 : ℝ) / 100) := by
    have h : 0 < Real.log (((6227 : ℝ) / 10000) ^ 9 * ((14659 : ℝ) / 100)) :=
      Real.log_pos (by norm_num)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    push_cast at h
    exact h
  rw [lt_div_iff₀ hτ]
  linarith

/-! ### O3 Witness 2: Restricting `(7, 7, 6)` to `≤ 10` Lucas windows is insufficient (`> 3.97 > 3.9`) -/

/-- The ten largest `(7, 7, 6)` Lucas windows (`k = 0` all `6` windows + `k = 1`, `r ∈ {0,1,2,3}`). -/
def rzTop10Idx : Finset (ℕ × Fin 6) :=
  ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 0), (1, 1), (1, 2), (1, 3)} : Finset (ℕ × Fin 6))

/-- Total weight of the ten largest `(7, 7, 6)` Lucas windows. -/
noncomputable def rzTop10Weight : ℝ :=
  ∑ idx ∈ rzTop10Idx, (rzWinβ idx - rzWinα idx)

/-- Exact evaluation: `rzTop10Weight = 22381 / 10296 ≈ 2.1737568`. -/
theorem rzTop10Weight_eq : rzTop10Weight = (22381 : ℝ) / 10296 := by
  unfold rzTop10Weight rzTop10Idx
  simp [rzWinα, rzWinβ, uA, uB, uB24]
  norm_num

/-- **O3 Witness 2 (deep uniform window family is necessary):**
Restricting `(7, 7, 6)` to its `10` largest windows (`wt = 22381 / 10296`) forces the irrationality
exponent strictly above `135 / 34 > 397 / 100 > 39 / 10` for EVERY admissible growth/kernel pair
`(ρ', M')`. -/
theorem o3_rz_small_window_cutoff_insufficient (ρ' M' : ℝ)
    (hρ : ∀ n : ℕ, (rzSum n : ℝ) ≤ ρ' ^ n)
    (hM : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → rzKer x ≤ M')
    (hτ : 0 < -Real.log M' - (8 - rzTop10Weight)) :
    (397 : ℝ) / 100 < (Real.log ρ' - Real.log M') / (-Real.log M' - (8 - rzTop10Weight)) ∧
    (39 : ℝ) / 10 < (Real.log ρ' - Real.log M') / (-Real.log M' - (8 - rzTop10Weight)) := by
  have hsingle : ∀ m : ℕ, ((7 * m).choose (5 * m) : ℝ) * ((12 * m).choose (6 * m) : ℝ) ≤ ρ' ^ m := by
    intro m
    have hmem : 5 * m ∈ Finset.range (7 * m + 1) := Finset.mem_range.mpr (by omega)
    have hle : rzCoeff m (5 * m) ≤ rzSum m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have hleR : (rzCoeff m (5 * m) : ℝ) ≤ ρ' ^ m :=
      le_trans (by exact_mod_cast hle) (hρ m)
    have heq : 7 * m + 5 * m = 12 * m := by omega
    unfold rzCoeff at hleR
    rw [heq, Nat.cast_mul] at hleR
    exact hleR
  have hρ_lb : (843308032 : ℝ) / 3125 ≤ ρ' := by
    have h := binomial_base_le_of_forall_le 7 5 12 6 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hsingle
    norm_num at h
    exact h
  have hM_lb : rzKer (148 / 347) ≤ M' := hM _ (by norm_num) (by norm_num)
  have hM_pos : 0 < rzKer (148 / 347) := by unfold rzKer; positivity
  have hlog_ρ : Real.log ((843308032 : ℝ) / 3125) ≤ Real.log ρ' :=
    Real.log_le_log (by norm_num) hρ_lb
  have hlog_M : Real.log (rzKer (148 / 347)) ≤ Real.log M' :=
    Real.log_le_log hM_pos hM_lb
  have h786 : (786 : ℝ) < 135 * (8 - rzTop10Weight) := by
    rw [rzTop10Weight_eq]; norm_num
  have hchk1 : Real.log ((63127 : ℝ) / 100000) <
      Real.log ((843308032 : ℝ) / 3125) + 3 * Real.log (rzKer (148 / 347)) + 23 := by
    have hnum : (63127 / 100000 : ℝ) ≤
        ((843308032 : ℝ) / 3125) * rzKer (148 / 347) ^ 3 * (27182 / 10000 : ℝ) ^ 23 := by
      unfold rzKer; norm_num
    have hlog := Real.log_le_log (by norm_num) hnum
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [log_27182_div_10000_lt_one]
  have hchk2 : Real.log (5543797 : ℝ) <
      Real.log ((843308032 : ℝ) / 3125) + 2 * Real.log (rzKer (148 / 347)) + 27 := by
    have hnum : (5543797 : ℝ) ≤
        ((843308032 : ℝ) / 3125) * rzKer (148 / 347) ^ 2 * (27182 / 10000 : ℝ) ^ 27 := by
      unfold rzKer; norm_num
    have hlog := Real.log_le_log (by norm_num) hnum
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [log_27182_div_10000_lt_one]
  have hpos : 0 < 33 * Real.log ((63127 : ℝ) / 100000) + Real.log (5543797 : ℝ) := by
    have h : 0 < Real.log (((63127 : ℝ) / 100000) ^ 33 * 5543797) :=
      Real.log_pos (by norm_num)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    push_cast at h
    exact h
  have h135 : (135 : ℝ) / 34 <
      (Real.log ρ' - Real.log M') / (-Real.log M' - (8 - rzTop10Weight)) := by
    rw [lt_div_iff₀ hτ]
    linarith
  exact ⟨lt_trans (by norm_num) h135, lt_trans (by norm_num) h135⟩

/-! ### O3 Witness 3: Sieve selectivity -/

/-- **O3 Witness 3 (sieve is selective):** `3 ∤ rzCoeff 1 0 = 7` (`p = 3` lies in no Lucas window
for `n = 1`), so the window condition in `prime_dvd_rzCoeff` is genuinely selective. -/
theorem o3_three_not_dvd_rzCoeff_one_zero : ¬ 3 ∣ rzCoeff 1 0 := by
  decide

end PiTower.RukhadzeZudilinLogTwoSharpMeasure
