import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import PiTower.Verified.ChebyshevLcmBound

/-!
# Sub-`3` Sylvester–Chebyshev Elementary LCM Bound & Positive-Margin Corollaries for `π`, `ζ(2)`, `ζ(3)`
(`PiTower.Verified.ChebyshevSubThreeLcm`)

Clean-room Lean 4 formalization tightening the elementary Prime-Number-Theorem-free upper bound
on `lcmUpto n = lcm(1, ..., n)` from `4 ^ n` (`PiTower.ChebyshevLcmBound`) to an explicit
sub-`3` exponential rate `(149 / 50 : ℝ) ^ n = (2.98 : ℝ) ^ n < 3 ^ n < (303 / 100 : ℝ) ^ n` via
the 4-stage Sylvester–Chebyshev binomial factorization `(2, 3, 7, 43, 1806)`
(`1/2 + 1/3 + 1/7 + 1/43 = 1805/1806 = 1 - 1/1806`):

1. **Sylvester–Chebyshev `(2, 3, 7, 43, 1806)` Binomial Product (`chebMultinom`):**
   - `chebRem n := n - n / 2 - n / 3 - n / 7 - n / 43` (around `n / 1806`).
   - `chebMultinom n := n.choose (n / 2) * (n - n / 2).choose (n / 3) *
       (n - n / 2 - n / 3).choose (n / 7) * (n - n / 2 - n / 3 - n / 7).choose (n / 43)`.
   - `chebMultinom_mul_factorials`: exact natural-number multinomial identity
     `chebMultinom n * ((n / 2)! * (n / 3)! * (n / 7)! * (n / 43)! * (chebRem n)!) = n!`.
2. **Legendre Prime-Power Stepping (`lcmUpto_dvd_chebRem_mul_chebMultinom`):**
   - For every scale `P` with `chebRem n < P ≤ n`, `(chebRem n) / P = 0` and `q := n / P ≥ 1`
     satisfies `(n / 2) / P + (n / 3) / P + (n / 7) / P + (n / 43) / P + 1 =
     q / 2 + q / 3 + q / 7 + q / 43 + 1 ≤ q = n / P`.
   - Summing Legendre's formula (`Nat.factorization_factorial`) over prime powers `p ^ i` in
     `(chebRem n, p ^ k]` yields `lcmUpto n ∣ lcmUpto (chebRem n) * chebMultinom n` and
     `lcmUpto n ≤ lcmUpto (chebRem n) * chebMultinom n`.
3. **Pure-`(2, 3)` Weighted Binomial Bound & Zero-Induction Sub-`3` Exponential Bounds:**
   - Applying the single-term binomial inequality `m.choose k * u ^ k ≤ (u + 1) ^ m` at the
     `3`-smooth weight pairs `(u, u + 1) ∈ {(1, 2), (2, 3), (8, 9), (8, 9)}` and canceling
     `2 ^ (n / 3 + 3 * (n / 7) + 3 * (n / 43))` gives the pure-`(2, 3)` upper bound
     `chebMultinom n ≤ 2 ^ (n - n / 3 - 3 * (n / 7) - 3 * (n / 43)) *
       3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7))`.
   - Composing once with `lcmUpto (chebRem n) ≤ 4 ^ (chebRem n)` (zero induction!) gives
     `(lcmUpto n) ^ 84 ≤ (2 ^ 12 * 3 ^ 7) ^ 84 * (2 ^ 15 * 3 ^ 74) ^ n`.
   - Since `2 ^ 15 = 32768 < 59049 = 3 ^ 10` and `2 ^ 15 * 3 ^ 74 * 50 ^ 84 < 149 ^ 84`, taking
     `84`-th roots in `ℕ` (`Nat.pow_le_pow_iff_left`) yields the pure-`ℕ` bounds:
     * `lcmUpto n * 50 ^ n ≤ 2 ^ 12 * 3 ^ 7 * 149 ^ n` (base `149 / 50 = 2.98 < 3`),
     * `lcmUpto n ≤ 2 ^ 12 * 3 ^ 7 * 3 ^ n` (base `3`),
     * `lcmUpto n * 100 ^ n ≤ 2 ^ 12 * 3 ^ 7 * 303 ^ n` (base `303 / 100 = 3.03`),
     and slashes the CDT §3.3 rank-7 denominator bound from `32 ^ n` to
     `cdtRank7Denom n ≤ (2 ^ 12 * 3 ^ 7) ^ 6 * 15 ^ n` (`3 ^ 49 < 15 ^ 20`).
4. **Positive-Margin Corollaries for `π` (`a = i, m = 2`), `ζ(2)`, and `ζ(3)` & O3 Witnesses:**
   - Explicitly certifies `(c : ℝ) ^ 3 < (4 + 2 * Real.sqrt 2) ^ 2` (`π` rank-2 Hankel/Koebe),
     `(c : ℝ) ^ 2 < ((1 + Real.sqrt 5) / 2) ^ 5` (`ζ(2)` Beukers), and
     `(c : ℝ) ^ 3 < (1 + Real.sqrt 2) ^ 4` (`ζ(3)` Apéry/Beukers) for all three bases
     `c ∈ {149/50, 3, 303/100}`, alongside O3 witnesses showing that the unrefined base `c = 4`
     violates all three thresholds.
-/

namespace PiTower.ChebyshevSubThreeLcm

open Finset
open PiTower.ArcsinDenominatorAndS6
open PiTower.HolonomyCauchyAndVandermonde
open PiTower.ChebyshevLcmBound

/-! ## Section 1: Sylvester–Chebyshev `(2, 3, 7, 43, 1806)` Binomial Product -/

/-- The Sylvester–Chebyshev remainder `n - ⌊n/2⌋ - ⌊n/3⌋ - ⌊n/7⌋ - ⌊n/43⌋ ≈ n / 1806`. -/
def chebRem (n : ℕ) : ℕ :=
  n - n / 2 - n / 3 - n / 7 - n / 43

/-- Since `1/2 + 1/3 + 1/7 + 1/43 = 1805/1806 ≤ 1`, the sum of the four floor quotients
never exceeds `n`. -/
theorem sum_div_two_three_seven_fortyThree_le (n : ℕ) :
    n / 2 + n / 3 + n / 7 + n / 43 ≤ n := by
  omega

/-- Strict floor gap for every positive quotient `q ≥ 1`:
`⌊q/2⌋ + ⌊q/3⌋ + ⌊q/7⌋ + ⌊q/43⌋ + 1 ≤ q` (since `1805/1806 < 1`). -/
theorem sum_div_two_three_seven_fortyThree_lt {q : ℕ} (hq : 1 ≤ q) :
    q / 2 + q / 3 + q / 7 + q / 43 + 1 ≤ q := by
  omega

/-- Exact partition of `n` into its four Sylvester quotients and `chebRem n`. -/
theorem chebRem_add_parts (n : ℕ) :
    n / 2 + n / 3 + n / 7 + n / 43 + chebRem n = n := by
  unfold chebRem
  omega

/-- `chebRem n ≤ n` for all `n : ℕ`. -/
theorem chebRem_le (n : ℕ) : chebRem n ≤ n := by
  unfold chebRem
  omega

/-- The 4-stage Sylvester–Chebyshev binomial product
`binom(n, ⌊n/2⌋) * binom(n - ⌊n/2⌋, ⌊n/3⌋) * binom(n - ⌊n/2⌋ - ⌊n/3⌋, ⌊n/7⌋) *
 binom(n - ⌊n/2⌋ - ⌊n/3⌋ - ⌊n/7⌋, ⌊n/43⌋)`.
Defined purely as a product of natural-number binomial coefficients without division. -/
def chebMultinom (n : ℕ) : ℕ :=
  n.choose (n / 2) *
    (n - n / 2).choose (n / 3) *
    (n - n / 2 - n / 3).choose (n / 7) *
    (n - n / 2 - n / 3 - n / 7).choose (n / 43)

/-- `chebMultinom n` is strictly positive for every `n : ℕ`. -/
theorem chebMultinom_pos (n : ℕ) : 0 < chebMultinom n := by
  unfold chebMultinom
  have h1 : 0 < n.choose (n / 2) := Nat.choose_pos (by omega)
  have h2 : 0 < (n - n / 2).choose (n / 3) := Nat.choose_pos (by omega)
  have h3 : 0 < (n - n / 2 - n / 3).choose (n / 7) := Nat.choose_pos (by omega)
  have h4 : 0 < (n - n / 2 - n / 3 - n / 7).choose (n / 43) := Nat.choose_pos (by omega)
  positivity

/-- Exact multinomial factorial identity:
`chebMultinom n * ((n / 2)! * (n / 3)! * (n / 7)! * (n / 43)! * (chebRem n)!) = n!`. -/
theorem chebMultinom_mul_factorials (n : ℕ) :
    chebMultinom n *
      ((n / 2).factorial * (n / 3).factorial * (n / 7).factorial *
        (n / 43).factorial * (chebRem n).factorial) = n.factorial := by
  have h1 : n.choose (n / 2) * (n / 2).factorial * (n - n / 2).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (n - n / 2).choose (n / 3) * (n / 3).factorial *
      (n - n / 2 - n / 3).factorial = (n - n / 2).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h3 : (n - n / 2 - n / 3).choose (n / 7) * (n / 7).factorial *
      (n - n / 2 - n / 3 - n / 7).factorial = (n - n / 2 - n / 3).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h4 : (n - n / 2 - n / 3 - n / 7).choose (n / 43) * (n / 43).factorial *
      (chebRem n).factorial = (n - n / 2 - n / 3 - n / 7).factorial := by
    unfold chebRem
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  unfold chebMultinom
  calc n.choose (n / 2) * (n - n / 2).choose (n / 3) *
        (n - n / 2 - n / 3).choose (n / 7) *
        (n - n / 2 - n / 3 - n / 7).choose (n / 43) *
        ((n / 2).factorial * (n / 3).factorial * (n / 7).factorial *
          (n / 43).factorial * (chebRem n).factorial)
      = n.choose (n / 2) * (n / 2).factorial *
        ((n - n / 2).choose (n / 3) * (n / 3).factorial *
          ((n - n / 2 - n / 3).choose (n / 7) * (n / 7).factorial *
            ((n - n / 2 - n / 3 - n / 7).choose (n / 43) * (n / 43).factorial *
              (chebRem n).factorial))) := by ring
    _ = n.factorial := by rw [h4, h3, h2, h1]

/-! ## Section 2: Legendre Prime-Power Stepping & Divisibility `lcmUpto n ∣ lcmUpto (chebRem n) * chebMultinom n` -/

/-- Superadditivity of integer division across 5 summands. -/
theorem add_five_div_le_div (a b c d e P : ℕ) :
    a / P + b / P + c / P + d / P + e / P ≤ (a + b + c + d + e) / P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hP)]
    have ha := Nat.div_mul_le_self a P
    have hb := Nat.div_mul_le_self b P
    have hc := Nat.div_mul_le_self c P
    have hd := Nat.div_mul_le_self d P
    have he := Nat.div_mul_le_self e P
    linarith

/-- At every scale `P`, the sum of the 5 part quotients is at most `n / P`. -/
theorem cheb_parts_div_le (n P : ℕ) :
    (n / 2) / P + (n / 3) / P + (n / 7) / P + (n / 43) / P + (chebRem n) / P ≤ n / P := by
  have h := add_five_div_le_div (n / 2) (n / 3) (n / 7) (n / 43) (chebRem n) P
  rwa [chebRem_add_parts] at h

/-- At every intermediate scale `P` with `chebRem n < P ≤ n`, the Legendre floor step is at least `1`. -/
theorem cheb_parts_div_lt_of_chebRem_lt {n P : ℕ} (hgt : chebRem n < P) (hle : P ≤ n) :
    (n / 2) / P + (n / 3) / P + (n / 7) / P + (n / 43) / P + (chebRem n) / P + 1 ≤ n / P := by
  have hP : 0 < P := lt_of_le_of_lt (Nat.zero_le _) hgt
  have hrem0 : (chebRem n) / P = 0 := Nat.div_eq_of_lt hgt
  have hq : 1 ≤ n / P := Nat.div_pos hle hP
  have h2 : (n / 2) / P = (n / P) / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  have h3 : (n / 3) / P = (n / P) / 3 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  have h7 : (n / 7) / P = (n / P) / 7 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  have h43 : (n / 43) / P = (n / P) / 43 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  rw [hrem0, add_zero, h2, h3, h7, h43]
  exact sum_div_two_three_seven_fortyThree_lt hq

/-- Finset sum lower bound when `f i ≤ g i` on `s` and `f i + 1 ≤ g i` on a subset `t ⊆ s`. -/
theorem sum_add_card_le_sum_of_subset {α : Type*} [DecidableEq α]
    {t s : Finset α} {f g : α → ℕ} (hts : t ⊆ s)
    (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∀ i ∈ t, f i + 1 ≤ g i) :
    (∑ i ∈ s, f i) + t.card ≤ ∑ i ∈ s, g i := by
  rw [← Finset.sum_sdiff hts, ← Finset.sum_sdiff hts, add_assoc]
  refine add_le_add (Finset.sum_le_sum fun i hi => hle i (Finset.sdiff_subset hi)) ?_
  have hcard : (∑ i ∈ t, f i) + t.card = ∑ i ∈ t, (f i + 1) := by
    simp [Finset.sum_add_distrib]
  rw [hcard]
  exact Finset.sum_le_sum hlt

/-- Exact Legendre expansion of `(chebMultinom n).factorization p`. -/
theorem factorization_chebMultinom_add_sum {n p : ℕ} (hp : p.Prime) :
    (chebMultinom n).factorization p +
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
        ((n / 2) / p ^ i + (n / 3) / p ^ i + (n / 7) / p ^ i +
          (n / 43) / p ^ i + (chebRem n) / p ^ i) =
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i := by
  have hB : ∀ m ≤ n, Nat.log p m < Nat.log p n + 1 := fun m hm =>
    Nat.lt_succ_of_le (Nat.log_mono_right hm)
  have hfac := congrArg (fun x : ℕ => x.factorization p) (chebMultinom_mul_factorials n)
  have hne_cm : chebMultinom n ≠ 0 := (chebMultinom_pos n).ne'
  have hne_2 : (n / 2).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hne_3 : (n / 3).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hne_7 : (n / 7).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hne_43 : (n / 43).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hne_rem : (chebRem n).factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [Nat.factorization_mul hne_cm (by positivity),
    Nat.factorization_mul (by positivity) hne_rem,
    Nat.factorization_mul (by positivity) hne_43,
    Nat.factorization_mul (by positivity) hne_7,
    Nat.factorization_mul hne_2 hne_3] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply] at hfac
  rw [Nat.factorization_factorial hp (hB n le_rfl),
    Nat.factorization_factorial hp (hB (n / 2) (Nat.div_le_self n 2)),
    Nat.factorization_factorial hp (hB (n / 3) (Nat.div_le_self n 3)),
    Nat.factorization_factorial hp (hB (n / 7) (Nat.div_le_self n 7)),
    Nat.factorization_factorial hp (hB (n / 43) (Nat.div_le_self n 43)),
    Nat.factorization_factorial hp (hB (chebRem n) (chebRem_le n))] at hfac
  simpa only [Finset.sum_add_distrib] using hfac

/-- For any prime `p` and any `m : ℕ`, `p ^ (Nat.log p m) ∣ lcmUpto m`. -/
theorem pow_log_dvd_lcmUpto {p : ℕ} (hp : p.Prime) (m : ℕ) :
    p ^ Nat.log p m ∣ lcmUpto m := by
  rcases eq_or_ne (Nat.log p m) 0 with h0 | hpos
  · rw [h0, pow_zero]
    exact one_dvd _
  · have hm : m ≠ 0 := by
      intro rfl
      exact hpos (Nat.log_zero_right p)
    exact dvd_lcmUpto_of_le (Nat.one_le_pow _ p hp.pos) (Nat.pow_log_le_self p hm)

/-- **Fundamental Sylvester–Chebyshev LCM Stepping Divisibility:**
For every `n : ℕ`, `lcmUpto n ∣ lcmUpto (chebRem n) * chebMultinom n`. -/
theorem lcmUpto_dvd_chebRem_mul_chebMultinom (n : ℕ) :
    lcmUpto n ∣ lcmUpto (chebRem n) * chebMultinom n := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hdvd
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hpk_le : p ^ k ≤ n := prime_pow_le_of_dvd_lcmUpto hp hk hdvd
  set l := Nat.log p (chebRem n)
  by_cases hkl : k ≤ l
  · have hl_pos : 1 ≤ l := hk.trans hkl
    have hrem_ne : chebRem n ≠ 0 := by
      intro h0
      have : l = 0 := by simp [l, h0]
      omega
    have hpk_rem : p ^ k ≤ chebRem n :=
      (Nat.pow_le_pow_right hp.pos hkl).trans (Nat.pow_log_le_self p hrem_ne)
    exact dvd_mul_of_dvd_left (dvd_lcmUpto_of_le (Nat.one_le_pow k p hp.pos) hpk_rem) _
  · replace hkl : l < k := Nat.lt_of_not_le hkl
    have hk_log : k ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpk_le
    have hsub : Finset.Ico (l + 1) (k + 1) ⊆ Finset.Ico 1 (Nat.log p n + 1) := by
      intro i hi
      rw [Finset.mem_Ico] at hi ⊢
      omega
    have hsum := sum_add_card_le_sum_of_subset hsub
      (fun i _ => cheb_parts_div_le n (p ^ i))
      (fun i hi => by
        rw [Finset.mem_Ico] at hi
        have hgt : chebRem n < p ^ i :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt (chebRem n))
            (Nat.pow_le_pow_right hp.pos hi.1)
        have hle : p ^ i ≤ n :=
          (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ hi.2)).trans hpk_le
        exact cheb_parts_div_lt_of_chebRem_lt hgt hle)
    rw [ ← factorization_chebMultinom_add_sum hp, Nat.card_Ico] at hsum
    have hkl_fac : k - l ≤ (chebMultinom n).factorization p := by
      have : (k + 1) - (l + 1) = k - l := Nat.succ_sub_succ k l
      omega
    have hdvd_cm : p ^ (k - l) ∣ chebMultinom n :=
      (hp.pow_dvd_iff_le_factorization (chebMultinom_pos n).ne').mpr hkl_fac
    have hdvd_rem : p ^ l ∣ lcmUpto (chebRem n) := pow_log_dvd_lcmUpto hp (chebRem n)
    have hmul : p ^ l * p ^ (k - l) ∣ lcmUpto (chebRem n) * chebMultinom n :=
      mul_dvd_mul hdvd_rem hdvd_cm
    rwa [← pow_add, Nat.add_sub_of_le hkl.le] at hmul

/-- Inequality form of `lcmUpto_dvd_chebRem_mul_chebMultinom`:
`lcmUpto n ≤ lcmUpto (chebRem n) * chebMultinom n`. -/
theorem lcmUpto_le_chebRem_mul_chebMultinom (n : ℕ) :
    lcmUpto n ≤ lcmUpto (chebRem n) * chebMultinom n :=
  Nat.le_of_dvd
    (Nat.mul_pos (lcmUpto_pos (chebRem n)) (chebMultinom_pos n))
    (lcmUpto_dvd_chebRem_mul_chebMultinom n)

/-! ## Section 3: Pure-`(2, 3)` Weighted Binomial Bound on `chebMultinom n` -/

/-- Single-term weighted binomial inequality in `ℕ`:
for `k ≤ m` and any weight `u : ℕ`, `m.choose k * u ^ k ≤ (u + 1) ^ m`. -/
theorem choose_mul_pow_le_add_one_pow (m k u : ℕ) (hkm : k ≤ m) :
    m.choose k * u ^ k ≤ (u + 1) ^ m := by
  rw [add_pow]
  have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
  have hsingle :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (u ^ i * 1 ^ (m - i) * m.choose i)) hmem
  simpa [mul_comm] using hsingle

/-- `(u = 8)` specialization of `choose_mul_pow_le_add_one_pow` written in pure powers of `2` and `3`:
`m.choose k * 2 ^ (3 * k) ≤ 3 ^ (2 * m)` (since `8 = 2^3` and `8 + 1 = 9 = 3^2`). -/
theorem choose_mul_two_pow_three_le_three_pow_two (m k : ℕ) (hkm : k ≤ m) :
    m.choose k * 2 ^ (3 * k) ≤ 3 ^ (2 * m) := by
  have h := choose_mul_pow_le_add_one_pow m k 8 hkm
  have h8 : 8 ^ k = 2 ^ (3 * k) := by
    rw [pow_mul]
    norm_num
  have h9 : (8 + 1) ^ m = 3 ^ (2 * m) := by
    rw [pow_mul]
    norm_num
  rwa [h8, h9] at h

/-- **Pure-`(2, 3)` Upper Bound on `chebMultinom n`:**
For every `n : ℕ`,
`chebMultinom n ≤ 2 ^ (n - n / 3 - 3 * (n / 7) - 3 * (n / 43)) *
  3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7))`. -/
theorem chebMultinom_le_two_pow_mul_three_pow (n : ℕ) :
    chebMultinom n ≤
      2 ^ (n - n / 3 - 3 * (n / 7) - 3 * (n / 43)) *
        3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) := by
  have h1 : n.choose (n / 2) ≤ 2 ^ n := Nat.choose_le_two_pow n (n / 2)
  have h2 : (n - n / 2).choose (n / 3) * 2 ^ (n / 3) ≤ 3 ^ (n - n / 2) := by
    simpa using choose_mul_pow_le_add_one_pow (n - n / 2) (n / 3) 2 (by omega)
  have h3 : (n - n / 2 - n / 3).choose (n / 7) * 2 ^ (3 * (n / 7)) ≤
      3 ^ (2 * (n - n / 2 - n / 3)) :=
    choose_mul_two_pow_three_le_three_pow_two (n - n / 2 - n / 3) (n / 7) (by omega)
  have h4 : (n - n / 2 - n / 3 - n / 7).choose (n / 43) * 2 ^ (3 * (n / 43)) ≤
      3 ^ (2 * (n - n / 2 - n / 3 - n / 7)) :=
    choose_mul_two_pow_three_le_three_pow_two (n - n / 2 - n / 3 - n / 7) (n / 43) (by omega)
  have hmul : chebMultinom n * 2 ^ (n / 3 + 3 * (n / 7) + 3 * (n / 43)) ≤
      2 ^ n * 3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) := by
    calc chebMultinom n * 2 ^ (n / 3 + 3 * (n / 7) + 3 * (n / 43))
        = n.choose (n / 2) *
          ((n - n / 2).choose (n / 3) * 2 ^ (n / 3)) *
          ((n - n / 2 - n / 3).choose (n / 7) * 2 ^ (3 * (n / 7))) *
          ((n - n / 2 - n / 3 - n / 7).choose (n / 43) * 2 ^ (3 * (n / 43))) := by
            unfold chebMultinom
            simp only [pow_add]
            ring
      _ ≤ 2 ^ n * 3 ^ (n - n / 2) *
          3 ^ (2 * (n - n / 2 - n / 3)) *
          3 ^ (2 * (n - n / 2 - n / 3 - n / 7)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = 2 ^ n * 3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) := by
            simp only [mul_assoc, ← pow_add]
            congr 2
            omega
  have h2n : 2 ^ n =
      2 ^ (n - n / 3 - 3 * (n / 7) - 3 * (n / 43)) *
        2 ^ (n / 3 + 3 * (n / 7) + 3 * (n / 43)) := by
    rw [← pow_add]
    congr 1
    omega
  have hrhs : 2 ^ n * 3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) =
      2 ^ (n - n / 3 - 3 * (n / 7) - 3 * (n / 43)) *
        3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) *
        2 ^ (n / 3 + 3 * (n / 7) + 3 * (n / 43)) := by
    rw [h2n]
    ring
  rw [hrhs] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-! ## Section 4: Zero-Induction Pure-`ℕ` Sub-`3` Bounds on `lcmUpto n` & Tightened `cdtRank7Denom` -/

/-- **One-Step Zero-Induction Pure-`(2, 3)` Bound on `lcmUpto n`:**
Combining `lcmUpto n ≤ lcmUpto (chebRem n) * chebMultinom n` with
`lcmUpto (chebRem n) ≤ 4 ^ (chebRem n) = 2 ^ (2 * chebRem n)` yields for all `n : ℕ`:
`lcmUpto n ≤ 2 ^ (3 * n - 2 * (n / 2) - 3 * (n / 3) - 5 * (n / 7) - 5 * (n / 43)) *
  3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7))`. -/
theorem lcmUpto_le_two_pow_mul_three_pow (n : ℕ) :
    lcmUpto n ≤
      2 ^ (3 * n - 2 * (n / 2) - 3 * (n / 3) - 5 * (n / 7) - 5 * (n / 43)) *
        3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) := by
  have hrem : lcmUpto (chebRem n) ≤ 2 ^ (2 * chebRem n) := by
    calc lcmUpto (chebRem n) ≤ 4 ^ chebRem n := lcmUpto_le_four_pow (chebRem n)
      _ = (2 ^ 2) ^ chebRem n := by norm_num
      _ = 2 ^ (2 * chebRem n) := by rw [← pow_mul]
  calc lcmUpto n
      ≤ lcmUpto (chebRem n) * chebMultinom n := lcmUpto_le_chebRem_mul_chebMultinom n
    _ ≤ 2 ^ (2 * chebRem n) *
        (2 ^ (n - n / 3 - 3 * (n / 7) - 3 * (n / 43)) *
          3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7))) :=
          Nat.mul_le_mul hrem (chebMultinom_le_two_pow_mul_three_pow n)
    _ = 2 ^ (2 * chebRem n + (n - n / 3 - 3 * (n / 7) - 3 * (n / 43))) *
        3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) := by
          rw [← mul_assoc, ← pow_add]
    _ = 2 ^ (3 * n - 2 * (n / 2) - 3 * (n / 3) - 5 * (n / 7) - 5 * (n / 43)) *
        3 ^ (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) := by
          congr 2
          unfold chebRem
          omega

/-- Linear upper bound on the exponent of `2` scaled by `84`:
`84 * (3 * n - 2 * (n / 2) - 3 * (n / 3) - 5 * (n / 7) - 5 * (n / 43)) ≤ 15 * n + 12 * 84`. -/
theorem eightyFour_mul_exp2_le (n : ℕ) :
    84 * (3 * n - 2 * (n / 2) - 3 * (n / 3) - 5 * (n / 7) - 5 * (n / 43)) ≤
      15 * n + 12 * 84 := by
  omega

/-- Linear upper bound on the exponent of `3` scaled by `84`:
`84 * (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) ≤ 74 * n + 7 * 84`. -/
theorem eightyFour_mul_exp3_le (n : ℕ) :
    84 * (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)) ≤
      74 * n + 7 * 84 := by
  omega

/-- **Exact `84`-th Power Pure-`(2, 3)` Bound on `lcmUpto n`:**
For every `n : ℕ`,
`(lcmUpto n) ^ 84 ≤ (2 ^ 12 * 3 ^ 7) ^ 84 * (2 ^ 15 * 3 ^ 74) ^ n`
(corresponding to exponential base `(2^15 * 3^74)^(1/84) ≈ 2.97904 < 2.98 < 3`). -/
theorem lcmUpto_pow_84_le (n : ℕ) :
    (lcmUpto n) ^ 84 ≤ (2 ^ 12 * 3 ^ 7) ^ 84 * (2 ^ 15 * 3 ^ 74) ^ n := by
  let e2 := 3 * n - 2 * (n / 2) - 3 * (n / 3) - 5 * (n / 7) - 5 * (n / 43)
  let e3 := 5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)
  calc (lcmUpto n) ^ 84
      ≤ (2 ^ e2 * 3 ^ e3) ^ 84 :=
        Nat.pow_le_pow_left (lcmUpto_le_two_pow_mul_three_pow n) 84
    _ = 2 ^ (84 * e2) * 3 ^ (84 * e3) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e2 84, mul_comm e3 84]
    _ ≤ 2 ^ (15 * n + 12 * 84) * 3 ^ (74 * n + 7 * 84) :=
        Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) (eightyFour_mul_exp2_le n))
          (Nat.pow_le_pow_right (by decide) (eightyFour_mul_exp3_le n))
    _ = (2 ^ (15 * n) * 2 ^ (12 * 84)) * (3 ^ (74 * n) * 3 ^ (7 * 84)) := by
        rw [pow_add, pow_add]
    _ = ((2 ^ 12) ^ 84 * (3 ^ 7) ^ 84) * ((2 ^ 15) ^ n * (3 ^ 74) ^ n) := by
        rw [pow_mul 2 15 n, pow_mul 2 12 84, pow_mul 3 74 n, pow_mul 3 7 84,
          mul_comm ((2 ^ 15) ^ n), mul_comm ((3 ^ 74) ^ n), mul_mul_mul_comm]
    _ = (2 ^ 12 * 3 ^ 7) ^ 84 * (2 ^ 15 * 3 ^ 74) ^ n := by
        rw [← mul_pow, ← mul_pow]

/-- The explicit integer prefactor `C_lcm = 2^12 * 3^7 = 8957952`. -/
def chebSubThreeConst : ℕ := 2 ^ 12 * 3 ^ 7

theorem chebSubThreeConst_pos : 0 < chebSubThreeConst := by decide

/-- Key arithmetic certification that `(2^15 * 3^74)^(1/84) < 149/50 = 2.98 < 3`. -/
theorem two_pow_15_mul_three_pow_74_lt_149_div_50 :
    2 ^ 15 * 3 ^ 74 * 50 ^ 84 < 149 ^ 84 := by
  decide

/-- Key arithmetic certification that `2^15 * 3^74 < 3^84` (since `2^15 = 32768 < 59049 = 3^10`). -/
theorem two_pow_15_mul_three_pow_74_lt_three_pow_84 :
    2 ^ 15 * 3 ^ 74 < 3 ^ 84 := by
  decide

/-- **Pure-`ℕ` Sub-`3` Exponential Bound (`lcmUpto n * 50^n ≤ (2^12 * 3^7) * 149^n`, base `2.98`):**
Proved completely in `ℕ` without real powers via `Nat.pow_le_pow_iff_left`. -/
theorem lcmUpto_mul_50_pow_le (n : ℕ) :
    lcmUpto n * 50 ^ n ≤ chebSubThreeConst * 149 ^ n := by
  rw [← Nat.pow_le_pow_iff_left (by decide : 84 ≠ 0)]
  calc (lcmUpto n * 50 ^ n) ^ 84
      = (lcmUpto n) ^ 84 * (50 ^ 84) ^ n := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 84]
    _ ≤ chebSubThreeConst ^ 84 * (2 ^ 15 * 3 ^ 74) ^ n * (50 ^ 84) ^ n :=
        Nat.mul_le_mul_right _ (lcmUpto_pow_84_le n)
    _ = chebSubThreeConst ^ 84 * (2 ^ 15 * 3 ^ 74 * 50 ^ 84) ^ n := by
        rw [mul_assoc, ← mul_pow]
    _ ≤ chebSubThreeConst ^ 84 * (149 ^ 84) ^ n :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left two_pow_15_mul_three_pow_74_lt_149_div_50.le n)
    _ = (chebSubThreeConst * 149 ^ n) ^ 84 := by
        rw [mul_pow, ← pow_mul 149, mul_comm 84 n, pow_mul 149]

/-- **Pure-`ℕ` Base-`3` Exponential Bound (`lcmUpto n ≤ (2^12 * 3^7) * 3^n`):**
For every `n : ℕ`, `lcmUpto n ≤ (2 ^ 12 * 3 ^ 7) * 3 ^ n`. -/
theorem lcmUpto_le_const_mul_three_pow (n : ℕ) :
    lcmUpto n ≤ chebSubThreeConst * 3 ^ n := by
  rw [← Nat.pow_le_pow_iff_left (by decide : 84 ≠ 0)]
  calc (lcmUpto n) ^ 84
      ≤ chebSubThreeConst ^ 84 * (2 ^ 15 * 3 ^ 74) ^ n := lcmUpto_pow_84_le n
    _ ≤ chebSubThreeConst ^ 84 * (3 ^ 84) ^ n :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left two_pow_15_mul_three_pow_74_lt_three_pow_84.le n)
    _ = (chebSubThreeConst * 3 ^ n) ^ 84 := by
        rw [mul_pow, ← pow_mul 3, mul_comm 84 n, pow_mul 3]

/-- **Pure-`ℕ` Base-`3.03` Exponential Bound (`lcmUpto n * 100^n ≤ (2^12 * 3^7) * 303^n`):**
For every `n : ℕ`, `lcmUpto n * 100 ^ n ≤ (2 ^ 12 * 3 ^ 7) * 303 ^ n`. -/
theorem lcmUpto_mul_100_pow_le (n : ℕ) :
    lcmUpto n * 100 ^ n ≤ chebSubThreeConst * 303 ^ n := by
  calc lcmUpto n * 100 ^ n
      ≤ chebSubThreeConst * 3 ^ n * 100 ^ n :=
        Nat.mul_le_mul_right _ (lcmUpto_le_const_mul_three_pow n)
    _ = chebSubThreeConst * (300 ^ n) := by
        rw [mul_assoc, ← mul_pow]
        norm_num
    _ ≤ chebSubThreeConst * 303 ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) n)

/-- **Real-Cast Sub-`3` Exponential Bound (`lcmUpto n ≤ C * (149 / 50)^n`, base `2.98 < 3`):**
For every `n : ℕ`, `(lcmUpto n : ℝ) ≤ (chebSubThreeConst : ℝ) * (149 / 50 : ℝ) ^ n`. -/
theorem lcmUpto_cast_le_149_div_50_pow (n : ℕ) :
    (lcmUpto n : ℝ) ≤ (chebSubThreeConst : ℝ) * ((149 : ℝ) / 50) ^ n := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast lcmUpto_mul_50_pow_le n

/-- **Real-Cast Base-`3` Exponential Bound (`lcmUpto n ≤ C * 3^n`):**
For every `n : ℕ`, `(lcmUpto n : ℝ) ≤ (chebSubThreeConst : ℝ) * (3 : ℝ) ^ n`. -/
theorem lcmUpto_cast_le_three_pow (n : ℕ) :
    (lcmUpto n : ℝ) ≤ (chebSubThreeConst : ℝ) * (3 : ℝ) ^ n := by
  exact_mod_cast lcmUpto_le_const_mul_three_pow n

/-- **Real-Cast Base-`3.03` Exponential Bound (`lcmUpto n ≤ C * (303 / 100)^n`):**
For every `n : ℕ`, `(lcmUpto n : ℝ) ≤ (chebSubThreeConst : ℝ) * (303 / 100 : ℝ) ^ n`. -/
theorem lcmUpto_cast_le_303_div_100_pow (n : ℕ) :
    (lcmUpto n : ℝ) ≤ (chebSubThreeConst : ℝ) * ((303 : ℝ) / 100) ^ n := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast lcmUpto_mul_100_pow_le n

/-- **Sharpened CDT §3.3 Rank-7 Denominator Bound (`cdtRank7Denom n ≤ C^6 * 15^n`):**
Tightens `PiTower.ChebyshevLcmBound.cdtRank7Denom_le_pow32` (`32^n`) down to exponential base
`15^n` (since `3^(49/20) ≈ 14.755 < 15`, i.e., `3^49 < 15^20`), more than halving the CDT §3.3
denominator growth base while remaining 100% PNT-free. -/
theorem cdtRank7Denom_le_const_mul_pow15 (n : ℕ) :
    cdtRank7Denom n ≤ chebSubThreeConst ^ 6 * 15 ^ n := by
  have hprod : cdtRank7Denom n ≤
      chebSubThreeConst ^ 6 * 3 ^ (∑ i ∈ Finset.range 6, (n / (i + 1))) := by
    unfold cdtRank7Denom
    calc ∏ i ∈ Finset.range 6, lcmUpto (n / (i + 1))
        ≤ ∏ i ∈ Finset.range 6, (chebSubThreeConst * 3 ^ (n / (i + 1))) :=
          Finset.prod_le_prod fun i _ => lcmUpto_le_const_mul_three_pow (n / (i + 1))
      _ = chebSubThreeConst ^ 6 * 3 ^ (∑ i ∈ Finset.range 6, (n / (i + 1))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            Finset.prod_pow_eq_pow_sum]
  rw [← Nat.pow_le_pow_iff_left (by decide : 60 ≠ 0)]
  have h3_15 : 3 ^ 147 ≤ 15 ^ 60 := by decide
  calc (cdtRank7Denom n) ^ 60
      ≤ (chebSubThreeConst ^ 6 * 3 ^ (∑ i ∈ Finset.range 6, (n / (i + 1)))) ^ 60 :=
        Nat.pow_le_pow_left hprod 60
    _ = (chebSubThreeConst ^ 6) ^ 60 *
        3 ^ (60 * (∑ i ∈ Finset.range 6, (n / (i + 1)))) := by
        rw [mul_pow, ← pow_mul 3, mul_comm _ 60]
    _ ≤ (chebSubThreeConst ^ 6) ^ 60 * 3 ^ (147 * n) :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (sixty_mul_sum_div_range_six_le n))
    _ = (chebSubThreeConst ^ 6) ^ 60 * (3 ^ 147) ^ n := by
        rw [pow_mul]
    _ ≤ (chebSubThreeConst ^ 6) ^ 60 * (15 ^ 60) ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3_15 n)
    _ = (chebSubThreeConst ^ 6 * 15 ^ n) ^ 60 := by
        rw [mul_pow, ← pow_mul 15, mul_comm 60 n, pow_mul 15]

/-! ## Section 5: Positive-Margin Corollaries for `π` (`a = i, m = 2`), `ζ(2)`, and `ζ(3)` & O3 Witnesses -/

/-- Rational lower bound `7 / 5 < Real.sqrt 2` (`1.4 < 1.4142...`). -/
theorem seven_div_five_lt_sqrt_two : (7 : ℝ) / 5 < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Rational lower bound `11 / 5 < Real.sqrt 5` (`2.2 < 2.2360...`). -/
theorem eleven_div_five_lt_sqrt_five : (11 : ℝ) / 5 < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Positive Denominator Margin for `π` (`a = i, m = 2` Hankel/Koebe Route over `ℤ[i]`):**
All three elementary bases `c ∈ {149/50, 3, 303/100}` satisfy `c ^ 3 < (4 + 2 * √2) ^ 2`
(`26.4636 < 27 < 27.8181 < 46.6274`), flipping the PNT-free rank-2 holonomy margin strictly positive. -/
theorem pi_rank2_margin_pos_303_div_100 :
    ((303 : ℝ) / 100) ^ (3 : ℕ) < (4 + 2 * Real.sqrt 2) ^ (2 : ℕ) := by
  have hsqrt := seven_div_five_lt_sqrt_two
  have h1 : ((303 : ℝ) / 100) ^ (3 : ℕ) < (4 + 2 * ((7 : ℝ) / 5)) ^ (2 : ℕ) := by norm_num
  have h2 : (4 + 2 * ((7 : ℝ) / 5)) ^ (2 : ℕ) < (4 + 2 * Real.sqrt 2) ^ (2 : ℕ) := by
    gcongr
  exact h1.trans h2

theorem pi_rank2_margin_pos_three :
    (3 : ℝ) ^ (3 : ℕ) < (4 + 2 * Real.sqrt 2) ^ (2 : ℕ) := by
  have h : (3 : ℝ) ^ (3 : ℕ) < ((303 : ℝ) / 100) ^ (3 : ℕ) := by norm_num
  exact h.trans pi_rank2_margin_pos_303_div_100

theorem pi_rank2_margin_pos_149_div_50 :
    ((149 : ℝ) / 50) ^ (3 : ℕ) < (4 + 2 * Real.sqrt 2) ^ (2 : ℕ) := by
  have h : ((149 : ℝ) / 50) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by norm_num
  exact h.trans pi_rank2_margin_pos_three

/-- Logarithmic slope positivity for `π` (`a = i, m = 2`):
`0 < 2 * log (4 + 2√2) - 3 * log c` for `c = 149/50`, `3`, and `303/100`. -/
theorem pi_rank2_log_slope_pos_149_div_50 :
    (0 : ℝ) < 2 * Real.log (4 + 2 * Real.sqrt 2) - 3 * Real.log ((149 : ℝ) / 50) := by
  have hpos : (0 : ℝ) < 4 + 2 * Real.sqrt 2 := by positivity
  have hlt := Real.log_lt_log (by norm_num) pi_rank2_margin_pos_149_div_50
  rw [Real.log_pow, Real.log_pow] at hlt
  norm_num at hlt
  linarith

theorem pi_rank2_log_slope_pos_three :
    (0 : ℝ) < 2 * Real.log (4 + 2 * Real.sqrt 2) - 3 * Real.log 3 := by
  have hlt := Real.log_lt_log (by norm_num) pi_rank2_margin_pos_three
  rw [Real.log_pow, Real.log_pow] at hlt
  norm_num at hlt
  linarith

/-- **Positive Denominator Margin for `ζ(2)` (Beukers Shifted-Legendre Integral Route):**
All three elementary bases `c ∈ {149/50, 3, 303/100}` satisfy `c ^ 2 < ((1 + √5) / 2) ^ 5`
(`8.8804 < 9 < 9.1809 < 11.09017`). -/
theorem zeta2_beukers_margin_pos_303_div_100 :
    ((303 : ℝ) / 100) ^ (2 : ℕ) < ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ) := by
  have hsqrt := eleven_div_five_lt_sqrt_five
  have h1 : ((303 : ℝ) / 100) ^ (2 : ℕ) < ((1 + (11 : ℝ) / 5) / 2) ^ (5 : ℕ) := by norm_num
  have h2 : ((1 + (11 : ℝ) / 5) / 2) ^ (5 : ℕ) < ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ) := by
    gcongr
  exact h1.trans h2

theorem zeta2_beukers_margin_pos_three :
    (3 : ℝ) ^ (2 : ℕ) < ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ) := by
  have h : (3 : ℝ) ^ (2 : ℕ) < ((303 : ℝ) / 100) ^ (2 : ℕ) := by norm_num
  exact h.trans zeta2_beukers_margin_pos_303_div_100

theorem zeta2_beukers_margin_pos_149_div_50 :
    ((149 : ℝ) / 50) ^ (2 : ℕ) < ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ) := by
  have h : ((149 : ℝ) / 50) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
  exact h.trans zeta2_beukers_margin_pos_three

/-- Logarithmic slope positivity for `ζ(2)`:
`0 < 5 * log ((1 + √5) / 2) - 2 * log (149 / 50)` and `0 < 5 * log ((1 + √5) / 2) - 2 * log 3`. -/
theorem zeta2_beukers_log_slope_pos_149_div_50 :
    (0 : ℝ) < 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log ((149 : ℝ) / 50) := by
  have hlt := Real.log_lt_log (by norm_num) zeta2_beukers_margin_pos_149_div_50
  rw [Real.log_pow, Real.log_pow] at hlt
  norm_num at hlt
  linarith

theorem zeta2_beukers_log_slope_pos_three :
    (0 : ℝ) < 5 * Real.log ((1 + Real.sqrt 5) / 2) - 2 * Real.log 3 := by
  have hlt := Real.log_lt_log (by norm_num) zeta2_beukers_margin_pos_three
  rw [Real.log_pow, Real.log_pow] at hlt
  norm_num at hlt
  linarith

/-- **Positive Denominator Margin for `ζ(3)` (Apéry / Beukers Triple-Integral Route):**
All three elementary bases `c ∈ {149/50, 3, 303/100}` satisfy `c ^ 3 < (1 + √2) ^ 4`
(`26.4636 < 27 < 27.8181 < 33.97056`). -/
theorem zeta3_apery_margin_pos_303_div_100 :
    ((303 : ℝ) / 100) ^ (3 : ℕ) < (1 + Real.sqrt 2) ^ (4 : ℕ) := by
  have hsqrt := seven_div_five_lt_sqrt_two
  have h1 : ((303 : ℝ) / 100) ^ (3 : ℕ) < (1 + (7 : ℝ) / 5) ^ (4 : ℕ) := by norm_num
  have h2 : (1 + (7 : ℝ) / 5) ^ (4 : ℕ) < (1 + Real.sqrt 2) ^ (4 : ℕ) := by
    gcongr
  exact h1.trans h2

theorem zeta3_apery_margin_pos_three :
    (3 : ℝ) ^ (3 : ℕ) < (1 + Real.sqrt 2) ^ (4 : ℕ) := by
  have h : (3 : ℝ) ^ (3 : ℕ) < ((303 : ℝ) / 100) ^ (3 : ℕ) := by norm_num
  exact h.trans zeta3_apery_margin_pos_303_div_100

theorem zeta3_apery_margin_pos_149_div_50 :
    ((149 : ℝ) / 50) ^ (3 : ℕ) < (1 + Real.sqrt 2) ^ (4 : ℕ) := by
  have h : ((149 : ℝ) / 50) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by norm_num
  exact h.trans zeta3_apery_margin_pos_three

/-- Logarithmic slope positivity for `ζ(3)`:
`0 < 4 * log (1 + √2) - 3 * log (149 / 50)` and `0 < 4 * log (1 + √2) - 3 * log 3`. -/
theorem zeta3_apery_log_slope_pos_149_div_50 :
    (0 : ℝ) < 4 * Real.log (1 + Real.sqrt 2) - 3 * Real.log ((149 : ℝ) / 50) := by
  have hlt := Real.log_lt_log (by norm_num) zeta3_apery_margin_pos_149_div_50
  rw [Real.log_pow, Real.log_pow] at hlt
  norm_num at hlt
  linarith

theorem zeta3_apery_log_slope_pos_three :
    (0 : ℝ) < 4 * Real.log (1 + Real.sqrt 2) - 3 * Real.log 3 := by
  have hlt := Real.log_lt_log (by norm_num) zeta3_apery_margin_pos_three
  rw [Real.log_pow, Real.log_pow] at hlt
  norm_num at hlt
  linarith

/-- **Master Sub-`3` Sylvester–Chebyshev LCM & Triple Positive-Margin Package:**
Bundles in one theorem:
1. Exact divisibility `lcmUpto n ∣ lcmUpto (chebRem n) * chebMultinom n`,
2. Pure-`ℕ` sub-`3` exponential bound `lcmUpto n * 50 ^ n ≤ (2^12 * 3^7) * 149 ^ n`,
3. Pure-`ℕ` base-`3` exponential bound `lcmUpto n ≤ (2^12 * 3^7) * 3 ^ n`,
4. Real-cast sub-`3` bound `(lcmUpto n : ℝ) ≤ (2^12 * 3^7 : ℝ) * (149 / 50 : ℝ) ^ n`,
5. Tightened CDT §3.3 rank-7 bound `cdtRank7Denom n ≤ (2^12 * 3^7)^6 * 15 ^ n`, and
6. Strictly positive PNT-free margins for `π` (`a = i, m = 2`), `ζ(2)`, and `ζ(3)`. -/
theorem chebyshev_sub_three_master_package :
    (∀ n : ℕ, lcmUpto n ∣ lcmUpto (chebRem n) * chebMultinom n) ∧
    (∀ n : ℕ, lcmUpto n * 50 ^ n ≤ chebSubThreeConst * 149 ^ n) ∧
    (∀ n : ℕ, lcmUpto n ≤ chebSubThreeConst * 3 ^ n) ∧
    (∀ n : ℕ, (lcmUpto n : ℝ) ≤ (chebSubThreeConst : ℝ) * ((149 : ℝ) / 50) ^ n) ∧
    (∀ n : ℕ, cdtRank7Denom n ≤ chebSubThreeConst ^ 6 * 15 ^ n) ∧
    ((149 : ℝ) / 50) ^ (3 : ℕ) < (4 + 2 * Real.sqrt 2) ^ (2 : ℕ) ∧
    ((149 : ℝ) / 50) ^ (2 : ℕ) < ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ) ∧
    ((149 : ℝ) / 50) ^ (3 : ℕ) < (1 + Real.sqrt 2) ^ (4 : ℕ) :=
  ⟨lcmUpto_dvd_chebRem_mul_chebMultinom,
    lcmUpto_mul_50_pow_le,
    lcmUpto_le_const_mul_three_pow,
    lcmUpto_cast_le_149_div_50_pow,
    cdtRank7Denom_le_const_mul_pow15,
    pi_rank2_margin_pos_149_div_50,
    zeta2_beukers_margin_pos_149_div_50,
    zeta3_apery_margin_pos_149_div_50⟩

/-! ## Section 6: O3 True-Negative & Base-Necessity Witnesses -/

/-- Rational upper bound `Real.sqrt 2 < 3 / 2` (`1.4142... < 1.5`). -/
theorem sqrt_two_lt_three_div_two : Real.sqrt 2 < (3 : ℝ) / 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Rational upper bound `Real.sqrt 5 < 9 / 4` (`2.2360... < 2.25`). -/
theorem sqrt_five_lt_nine_div_four : Real.sqrt 5 < (9 : ℝ) / 4 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **O3 Base-Improvement Witness (`4^n` Fails All Three Thresholds):**
At the unrefined Erdős–Chebyshev base `c = 4` (`lcmUpto n ≤ 4^n`), ALL THREE of the
denominator-growth inequalities for `π` (`a = i, m = 2`), `ζ(2)` (Beukers), and `ζ(3)` (Apéry)
fail strictly:
`(4 + 2√2)^2 < 4^3`, `((1 + √5)/2)^5 < 4^2`, and `(1 + √2)^4 < 4^3`. -/
theorem O3_four_base_fails_pi_zeta2_zeta3 :
    (4 + 2 * Real.sqrt 2) ^ (2 : ℕ) < (4 : ℝ) ^ (3 : ℕ) ∧
    ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ) < (4 : ℝ) ^ (2 : ℕ) ∧
    (1 + Real.sqrt 2) ^ (4 : ℕ) < (4 : ℝ) ^ (3 : ℕ) := by
  have hsqrt2 := sqrt_two_lt_three_div_two
  have hsqrt5 := sqrt_five_lt_nine_div_four
  have hpos2 : (0 : ℝ) ≤ 4 + 2 * Real.sqrt 2 := by positivity
  have hpos5 : (0 : ℝ) ≤ (1 + Real.sqrt 5) / 2 := by positivity
  have hpos2' : (0 : ℝ) ≤ 1 + Real.sqrt 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc (4 + 2 * Real.sqrt 2) ^ (2 : ℕ)
        < (4 + 2 * ((3 : ℝ) / 2)) ^ (2 : ℕ) := by gcongr
      _ < (4 : ℝ) ^ (3 : ℕ) := by norm_num
  · calc ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ)
        < ((1 + (9 : ℝ) / 4) / 2) ^ (5 : ℕ) := by gcongr
      _ < (4 : ℝ) ^ (2 : ℕ) := by norm_num
  · calc (1 + Real.sqrt 2) ^ (4 : ℕ)
        < (1 + (3 : ℝ) / 2) ^ (4 : ℕ) := by gcongr
      _ < (4 : ℝ) ^ (3 : ℕ) := by norm_num

/-- O3 lower-bound witness at `n = 11`: `lcmUpto 11 = 27720 > (5/2)^11` (`48828125 < 56770560`),
showing that exponential base `5/2 = 2.5 < e ≈ 2.71828` fails at `n = 11`. -/
theorem O3_lcmUpto_eleven_gt_five_half_pow :
    5 ^ 11 < lcmUpto 11 * 2 ^ 11 := by
  decide

end PiTower.ChebyshevSubThreeLcm
