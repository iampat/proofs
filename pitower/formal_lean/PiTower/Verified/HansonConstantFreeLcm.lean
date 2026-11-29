import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import PiTower.Verified.ChebyshevLcmBound
import PiTower.Verified.ChebyshevSubThreeLcm

/-!
# Constant-Free `C = 1` Global `lcmUpto` Bounds (`lcm[1..n] ≤ (149/50)^n < 3^n`),
# `cdtRank7Denom n ≤ 15^n` & Chebyshev `1852` Alternating Divisibility
(`PiTower.Verified.HansonConstantFreeLcm`)

Clean-room, 100% Prime-Number-Theorem-free (`C1`+`C2`+`C3`-clean) Lean 4 formalization eliminating
the `C = 2^12 * 3^7 = 8957952` prefactor from `PiTower.Verified.ChebyshevSubThreeLcm` and proving
Hanson-strength constant-free (`C = 1`) global exponential bounds on `lcmUpto n = lcm(1, ..., n)`
and `cdtRank7Denom n` alongside Chebyshev's `1852` alternating `(1, 2, 3, 5; 30)` divisibility:

1. **Monotonicity, One-Step Recurrence & Verified Floating-Point Prime-Power Checker (`n ≤ 2260`):**
   - `lcmUpto_mono` and `lcmUpto_succ_eq_lcm`.
   - Structural-recursion prime-power factorizer `vmFactor` (scanning the 15 primes `≤ 47`) proved
     sound for all `k : ℕ`: `lcmUpto (k + 1) ∣ lcmUpto k * vmFactor (k + 1)`.
   - Fixed-mantissa (`S = 10^6`) floating-point upper-bound verifier `checkLcmBoundLoop` maintaining
     the exact `ℕ` invariant `lcmUpto k * S * den ^ k * 2 ^ e ≤ m * num ^ k` with small 64-bit
     arithmetic (`m ≤ 10^6`, `e ≤ 317`), certifying `lcmUpto n * 50 ^ n ≤ 149 ^ n` for all
     `n ≤ 2260` in sub-second C++ kernel reduction without computing giant `Finset.lcm` values.
2. **Constant-Free `C = 1` Global Exponential Bounds on `lcmUpto n`:**
   - Strong induction on `n` for `n ≥ 2261` combining `lcmUpto_le_chebRem_mul_chebMultinom`,
     `chebMultinom_le_two_pow_mul_three_pow`, `2 ^ 19 < 3 ^ 12`, and `3 ^ 163 * 50 ^ 164 ≤ 149 ^ 164`
     (whose linear relaxation closes at `n ≥ 2261` via `omega`) yields:
     * `lcmUpto_mul_50_pow_le_149_pow`: `∀ n : ℕ, lcmUpto n * 50 ^ n ≤ 149 ^ n` (`C = 1`, `2.98^n`),
     * `lcmUpto_cast_le_149_div_50_pow`: `∀ n : ℕ, (lcmUpto n : ℝ) ≤ (149 / 50 : ℝ) ^ n`,
     * `lcmUpto_le_three_pow`: `∀ n : ℕ, lcmUpto n ≤ 3 ^ n` (Hanson `1972` constant-free bound!),
     * `lcmUpto_lt_three_pow`: `∀ n : ℕ, 1 ≤ n → lcmUpto n < 3 ^ n`,
     * `lcmUpto_cast_le_three_pow`: `∀ n : ℕ, (lcmUpto n : ℝ) ≤ (3 : ℝ) ^ n`,
     * `lcmUpto_mul_5_pow_le_16_pow`: `∀ n : ℕ, lcmUpto n * 5 ^ n ≤ 16 ^ n` (`3.2^n`).
3. **Constant-Free `C = 1` CDT §3.3 Rank-7 Denominator Bound (`cdtRank7Denom n ≤ 15^n`):**
   - Completely eliminates the `(2^12 * 3^7)^6 ≈ 5.16 × 10^{41}` prefactor from
     `ChebyshevSubThreeLcm.cdtRank7Denom_le_const_mul_pow15`, proving `cdtRank7Denom n ≤ 15 ^ n`,
     the tighter `cdtRank7Denom n * 5 ^ n ≤ 73 ^ n` (`14.6^n`), unit-prefactor overconvergence
     `(15 : ℝ) < ‖deriv psiPi 0‖ * 7^2 = 49`, `denomCutoff (7^2) 15 1 1 0 = 1`, and the upgraded
     unconditional-denominator holonomy linear relation `cdt_rank7_holonomy_linear_relation_hanson`.
4. **Chebyshev `1852` Alternating `(1, 2, 3, 5; 30)` Divisibility & Binomial Identity:**
   - Floor bounds `m / 2 + m / 3 + m / 5 ≤ m + m / 30 ≤ m / 2 + m / 3 + m / 5 + 1`.
   - Exact Legendre factorial divisibility
     `(n / 2)! * (n / 3)! * (n / 5)! ∣ n! * (n / 30)!`, defining
     `chebAlt30 n := (n! * (n / 30)!) / ((n / 2)! * (n / 3)! * (n / 5)!)`.
   - `chebAlt30_dvd_lcmUpto`: `∀ n : ℕ, chebAlt30 n ∣ lcmUpto n` (and `chebAlt30 n ≤ lcmUpto n`).
   - Exact Stirling-free binomial identity at `30 * k`:
     `chebAlt30 (30 * k) * (16 * k).choose k = (30 * k).choose (15 * k) * (16 * k).choose (10 * k)`,
     plus the immediate PNT-free lower bound `2 ^ (30 * k) ≤ (30 * k + 1) * lcmUpto (30 * k)`.
5. **O3 Sharpness & Lower-Bound Witnesses:**
   - Verified pairwise-coprime prime-power product checker proving:
     * `o3_lcmUpto_gt_five_half_pow_eleven` (`2.5^11 < lcmUpto 11`),
     * `o3_lcmUpto_gt_13_div_5_pow_13` (`2.6^13 < lcmUpto 13`),
     * `o3_lcmUpto_gt_27_div_10_pow_19` (`2.7^19 < lcmUpto 19`),
     * `o3_lcmUpto_gt_11_div_4_pow_19` (`2.75^19 < lcmUpto 19`, beating `e`),
     * `o3_lcmUpto_gt_14_div_5_pow_113` (`2.8^113 < lcmUpto 113`),
     * `o3_lcmUpto_gt_282_div_100_pow_113` (`2.82^113 < lcmUpto 113`),
     * `o3_cdtRank7Denom_gt_10_pow_59` (`10^59 < cdtRank7Denom 59`).
-/

namespace PiTower.HansonConstantFreeLcm

open Finset
open scoped Polynomial
open PiTower.ArcsinDenominatorAndS6
open PiTower.HolonomyCauchyAndVandermonde
open PiTower.HolonomyPullbackEngine
open PiTower.BorelDworkRationality
open PiTower.ChebyshevLcmBound
open PiTower.ChebyshevSubThreeLcm

/-! ## Section 1: Monotonicity, Prime-Power Factorizer & Verified Floating-Point Base-Case Engine -/

/-- `lcmUpto` is monotone increasing in `ℕ`. -/
theorem lcmUpto_mono {m n : ℕ} (h : m ≤ n) : lcmUpto m ≤ lcmUpto n :=
  Nat.le_of_dvd (lcmUpto_pos n) (lcmUpto_dvd_of_le h)

/-- One-step recurrence for `lcmUpto`: `lcmUpto (k + 1) = Nat.lcm (lcmUpto k) (k + 1)`. -/
theorem lcmUpto_succ_eq_lcm (k : ℕ) : lcmUpto (k + 1) = Nat.lcm (lcmUpto k) (k + 1) := by
  refine Nat.dvd_antisymm ?_ ?_
  · unfold lcmUpto
    refine Finset.lcm_dvd fun x hx => ?_
    rw [Finset.mem_Icc] at hx
    simp only [id]
    by_cases hxk : x ≤ k
    · exact dvd_trans (dvd_lcmUpto_of_le hx.1 hxk) (Nat.dvd_lcm_left _ _)
    · have hx_eq : x = k + 1 := by omega
      rw [hx_eq]
      exact Nat.dvd_lcm_right _ _
  · exact Nat.lcm_dvd (lcmUpto_dvd_of_le (Nat.le_succ k))
      (dvd_lcmUpto_of_le (Nat.succ_pos k) le_rfl)

/-- If `k + 1 = a * b` with `a, b ≤ k` and `Nat.Coprime a b`, then `lcmUpto (k + 1) ∣ lcmUpto k`. -/
theorem lcmUpto_succ_dvd_of_coprime_mul {k a b : ℕ}
    (hab : a * b = k + 1) (ha : a ≤ k) (hb : b ≤ k) (hcop : Nat.Coprime a b) :
    lcmUpto (k + 1) ∣ lcmUpto k := by
  have ha1 : 1 ≤ a := by
    rcases eq_or_ne a 0 with rfl | hne
    · simp at hab
    · omega
  have hb1 : 1 ≤ b := by
    rcases eq_or_ne b 0 with rfl | hne
    · simp at hab
    · omega
  have hk1 : k + 1 ∣ lcmUpto k :=
    hab ▸ hcop.mul_dvd_of_dvd_of_dvd (dvd_lcmUpto_of_le ha1 ha) (dvd_lcmUpto_of_le hb1 hb)
  rw [lcmUpto_succ_eq_lcm]
  exact Nat.lcm_dvd dvd_rfl hk1

/-- If `2 ≤ p < k + 1` and `p ∣ k + 1`, then `lcmUpto (k + 1) ∣ lcmUpto k * p`. -/
theorem lcmUpto_succ_dvd_mul_of_dvd {k p : ℕ}
    (hp : p ∣ k + 1) (hplt : p < k + 1) (hp2 : 2 ≤ p) :
    lcmUpto (k + 1) ∣ lcmUpto k * p := by
  have hq_pos : 1 ≤ (k + 1) / p := Nat.div_pos hplt.le (by omega)
  have hq_le : (k + 1) / p ≤ k :=
    Nat.lt_succ_iff.mp (Nat.div_lt_self (Nat.succ_pos k) (by omega))
  have hq_dvd : (k + 1) / p ∣ lcmUpto k := dvd_lcmUpto_of_le hq_pos hq_le
  have hk1 : k + 1 ∣ lcmUpto k * p := by
    rw [← Nat.div_mul_cancel hp]
    exact mul_dvd_mul_right hq_dvd p
  rw [lcmUpto_succ_eq_lcm]
  exact Nat.lcm_dvd (dvd_mul_right _ _) hk1

/-- Trivial one-step divisibility: `lcmUpto (k + 1) ∣ lcmUpto k * (k + 1)`. -/
theorem lcmUpto_succ_dvd_mul_self (k : ℕ) :
    lcmUpto (k + 1) ∣ lcmUpto k * (k + 1) := by
  rw [lcmUpto_succ_eq_lcm]
  exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)

/-- The 15 primes `≤ 47` (covering all prime factors `≤ √2808` of composites up to `2808`). -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- Every element of `smallPrimes` is prime. -/
theorem prime_of_mem_smallPrimes {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Scan a list of candidate primes for the first divisor `p` with `p * p ≤ k`. -/
def findDivInList (k : ℕ) : List ℕ → Option ℕ
  | [] => none
  | p :: ps =>
    if k < p * p then none
    else if k % p == 0 then some p
    else findDivInList k ps

/-- Soundness of `findDivInList`: any returned `p` is prime, satisfies `p * p ≤ k`, and divides `k`. -/
theorem findDivInList_sound {k p : ℕ} :
    ∀ {ps : List ℕ}, (∀ q ∈ ps, q.Prime) → findDivInList k ps = some p →
      p.Prime ∧ p * p ≤ k ∧ p ∣ k
  | [], _, h => by simp [findDivInList] at h
  | q :: qs, hps, h => by
    unfold findDivInList at h
    by_cases hlt : k < q * q
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : k % q = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hps q List.mem_cons_self, Nat.le_of_not_lt hlt, Nat.dvd_of_mod_eq_zero hmod⟩
      · have hbeq : (k % q == 0) = false := beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        exact findDivInList_sound (fun x hx => hps x (List.mem_cons_of_mem q hx)) h

/-- Find a small prime divisor `≤ 47` of `k` with `p * p ≤ k`, if one exists. -/
def findSmallPrimeDiv (k : ℕ) : Option ℕ :=
  findDivInList k smallPrimes

/-- Soundness of `findSmallPrimeDiv`. -/
theorem findSmallPrimeDiv_sound {k p : ℕ} (h : findSmallPrimeDiv k = some p) :
    p.Prime ∧ p * p ≤ k ∧ p ∣ k :=
  findDivInList_sound (fun _ hq => prime_of_mem_smallPrimes hq) h

/-- Strip powers of `p` from `r` into `q` via bounded structural recursion (maintaining `q * r`). -/
def stripPow : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, q, r => (q, r)
  | fuel + 1, p, q, r =>
    if r % p == 0 then stripPow fuel p (q * p) (r / p) else (q, r)

/-- Exact invariant of `stripPow`: preserves `q * r` and keeps `q` a power of `p`. -/
theorem stripPow_spec (fuel p q r : ℕ) (hq : ∃ e, q = p ^ e) :
    (stripPow fuel p q r).1 * (stripPow fuel p q r).2 = q * r ∧
      ∃ e', (stripPow fuel p q r).1 = p ^ e' := by
  induction fuel generalizing q r with
  | zero => exact ⟨rfl, hq⟩
  | succ f ih =>
    unfold stripPow
    by_cases hmod : r % p = 0
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]
      rcases hq with ⟨e, rfl⟩
      have hspec := ih (p ^ e * p) (r / p) ⟨e + 1, by rw [pow_succ]⟩
      refine ⟨?_, hspec.2⟩
      rw [hspec.1, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
    · have hbeq : (r % p == 0) = false := beq_false_of_ne hmod
      simp [hbeq, hq]

/-- Computable upper bound on the von Mangoldt multiplier `lcmUpto k / lcmUpto (k - 1)`
(exact for all `k ≤ 2808` and sound as a multiplicative upper bound for all `k : ℕ`). -/
def vmFactor (k : ℕ) : ℕ :=
  if k ≤ 1 then 1
  else
    match findSmallPrimeDiv k with
    | none => k
    | some p =>
      let qr := stripPow 12 p 1 k
      if 1 < qr.1 && 1 < qr.2 && qr.2 % p != 0 then 1 else p

/-- `vmFactor k` is always strictly positive. -/
theorem vmFactor_pos (k : ℕ) : 0 < vmFactor k := by
  unfold vmFactor
  by_cases hk : k ≤ 1
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    cases h : findSmallPrimeDiv k with
    | none =>
      dsimp only
      omega
    | some p =>
      have hp := (findSmallPrimeDiv_sound h).1
      dsimp only
      split_ifs
      · exact Nat.one_pos
      · exact hp.pos

/-- **Universal One-Step Divisibility for `vmFactor`:**
For every `k : ℕ`, `lcmUpto (k + 1) ∣ lcmUpto k * vmFactor (k + 1)`. -/
theorem lcmUpto_succ_dvd_mul_vmFactor (k : ℕ) :
    lcmUpto (k + 1) ∣ lcmUpto k * vmFactor (k + 1) := by
  unfold vmFactor
  by_cases hk : k + 1 ≤ 1
  · have hk0 : k = 0 := by omega
    subst hk0
    simp
  · simp only [hk, ↓reduceIte]
    cases hfind : findSmallPrimeDiv (k + 1) with
    | none =>
      exact lcmUpto_succ_dvd_mul_self k
    | some p =>
      dsimp only
      obtain ⟨hp, hpp, hdvd⟩ := findSmallPrimeDiv_sound hfind
      have hspec := stripPow_spec 12 p 1 (k + 1) ⟨0, by simp⟩
      have hprod : (stripPow 12 p 1 (k + 1)).1 * (stripPow 12 p 1 (k + 1)).2 = k + 1 := by
        simpa using hspec.1
      obtain ⟨e, hq⟩ := hspec.2
      by_cases hcond : (1 < (stripPow 12 p 1 (k + 1)).1 &&
          1 < (stripPow 12 p 1 (k + 1)).2 &&
          (stripPow 12 p 1 (k + 1)).2 % p != 0) = true
      · simp only [hcond, ↓reduceIte, mul_one]
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
        obtain ⟨⟨hq1, hr1⟩, hrmod⟩ := hcond
        have hndvd : ¬ p ∣ (stripPow 12 p 1 (k + 1)).2 := by
          intro hd
          exact hrmod (Nat.mod_eq_zero_of_dvd hd)
        have hcop : Nat.Coprime (stripPow 12 p 1 (k + 1)).1 (stripPow 12 p 1 (k + 1)).2 := by
          rw [hq]
          exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
        have hqle : (stripPow 12 p 1 (k + 1)).1 ≤ k := by nlinarith
        have hrle : (stripPow 12 p 1 (k + 1)).2 ≤ k := by nlinarith
        exact lcmUpto_succ_dvd_of_coprime_mul hprod hqle hrle hcop
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hp2 : 2 ≤ p := hp.two_le
        have hplt : p < k + 1 := by nlinarith
        exact lcmUpto_succ_dvd_mul_of_dvd hdvd hplt hp2

/-- Inequality form of `lcmUpto_succ_dvd_mul_vmFactor`. -/
theorem lcmUpto_succ_le_mul_vmFactor (k : ℕ) :
    lcmUpto (k + 1) ≤ lcmUpto k * vmFactor (k + 1) :=
  Nat.le_of_dvd (Nat.mul_pos (lcmUpto_pos k) (vmFactor_pos (k + 1)))
    (lcmUpto_succ_dvd_mul_vmFactor k)

/-- Ceiling integer division upper bound: for `0 < b`, `a ≤ ((a + (b - 1)) / b) * b`. -/
theorem le_ceil_div_mul {a b : ℕ} (hb : 0 < b) :
    a ≤ ((a + (b - 1)) / b) * b := by
  have hlt := Nat.lt_div_mul_add (a := a + (b - 1)) hb
  omega

/-- Shift mantissa down (`m ↦ ⌈m/2⌉`, `e ↦ e - 1`) while `S < m` and `0 < e`. -/
def normDown : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, m, e => (m, e)
  | fuel + 1, S, m, e =>
    if S < m && 0 < e then normDown fuel S ((m + 1) / 2) (e - 1) else (m, e)

/-- `normDown` preserves the floating-point upper-bound invariant `X * 2 ^ e ≤ m * Y`. -/
theorem normDown_inv (fuel S m e X Y : ℕ) (h : X * 2 ^ e ≤ m * Y) :
    X * 2 ^ (normDown fuel S m e).2 ≤ (normDown fuel S m e).1 * Y := by
  induction fuel generalizing m e with
  | zero => exact h
  | succ f ih =>
    unfold normDown
    by_cases hc : (S < m && 0 < e) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h2e : 2 ^ e = 2 ^ (e - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hc.2, pow_succ]
      have hm : m ≤ ((m + 1) / 2) * 2 := by omega
      have hstep : X * 2 ^ (e - 1) * 2 ≤ ((m + 1) / 2) * Y * 2 := by
        calc X * 2 ^ (e - 1) * 2 = X * 2 ^ e := by rw [mul_assoc, ← h2e]
          _ ≤ m * Y := h
          _ ≤ ((m + 1) / 2) * 2 * Y := Nat.mul_le_mul_right Y hm
          _ = ((m + 1) / 2) * Y * 2 := by ring
      exact ih ((m + 1) / 2) (e - 1) (Nat.le_of_mul_le_mul_right hstep (by decide))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact h

/-- Shift mantissa up (`m ↦ 2 * m`, `e ↦ e + 1`) while `2 * m ≤ S`. -/
def normUp : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, m, e => (m, e)
  | fuel + 1, S, m, e =>
    if 2 * m ≤ S then normUp fuel S (2 * m) (e + 1) else (m, e)

/-- `normUp` preserves the floating-point upper-bound invariant `X * 2 ^ e ≤ m * Y`. -/
theorem normUp_inv (fuel S m e X Y : ℕ) (h : X * 2 ^ e ≤ m * Y) :
    X * 2 ^ (normUp fuel S m e).2 ≤ (normUp fuel S m e).1 * Y := by
  induction fuel generalizing m e with
  | zero => exact h
  | succ f ih =>
    unfold normUp
    by_cases hc : 2 * m ≤ S
    · simp only [hc, ↓reduceIte]
      have hstep : X * 2 ^ (e + 1) ≤ (2 * m) * Y := by
        calc X * 2 ^ (e + 1) = (X * 2 ^ e) * 2 := by rw [pow_succ, mul_assoc]
          _ ≤ (m * Y) * 2 := Nat.mul_le_mul_right 2 h
          _ = (2 * m) * Y := by ring
      exact ih (2 * m) (e + 1) hstep
    · simp only [hc, ↓reduceIte]
      exact h

/-- Single-step floating-point transition for `checkLcmBoundPow2`:
verifies `m ≤ S` at `k` and advances `(k, m, e)` to `k + 1`. -/
def checkLcmBoundStep (S num den k m e : ℕ) : Option (ℕ × ℕ) :=
  if m ≤ S then
    let m1 := (m * vmFactor (k + 1) * den + (num - 1)) / num
    let p2 := normDown 12 S m1 e
    let p3 := normUp 4 S p2.1 p2.2
    some p3
  else
    none

/-- Binary-splitting floating-point verifier covering `2 ^ d` consecutive integers `[k, k + 2 ^ d)`
with recursion depth `d` (e.g. `d = 11` covers `2048` steps at call depth `11`). -/
def checkLcmBoundPow2 (S num den : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, k, m, e => checkLcmBoundStep S num den k m e
  | d + 1, k, m, e =>
    match checkLcmBoundPow2 S num den d k m e with
    | none => none
    | some (m', e') => checkLcmBoundPow2 S num den d (k + 2 ^ d) m' e'

/-- Extract `lcmUpto k * den ^ k ≤ num ^ k` from the loop invariant when `m ≤ S`. -/
theorem lcmUpto_bound_of_inv {S num den k m e : ℕ}
    (hS : 0 < S) (hm : m ≤ S)
    (hinv : lcmUpto k * S * den ^ k * 2 ^ e ≤ m * num ^ k) :
    lcmUpto k * den ^ k ≤ num ^ k := by
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
  have hmul : (lcmUpto k * den ^ k) * S ≤ num ^ k * S := by
    calc (lcmUpto k * den ^ k) * S
        = lcmUpto k * S * den ^ k * 1 := by ring
      _ ≤ lcmUpto k * S * den ^ k * 2 ^ e := Nat.mul_le_mul_left _ h1
      _ ≤ m * num ^ k := hinv
      _ ≤ S * num ^ k := Nat.mul_le_mul_right _ hm
      _ = num ^ k * S := mul_comm S (num ^ k)
  exact Nat.le_of_mul_le_mul_right hmul hS

/-- Soundness of one floating-point step `checkLcmBoundStep`. -/
theorem checkLcmBoundStep_sound {S num den k m e m' e' : ℕ}
    (hS : 0 < S) (hnum : 0 < num)
    (hinv : lcmUpto k * S * den ^ k * 2 ^ e ≤ m * num ^ k)
    (hchk : checkLcmBoundStep S num den k m e = some (m', e')) :
    (lcmUpto (k + 1) * S * den ^ (k + 1) * 2 ^ e' ≤ m' * num ^ (k + 1)) ∧
    lcmUpto k * den ^ k ≤ num ^ k := by
  unfold checkLcmBoundStep at hchk
  by_cases hm : m ≤ S
  · simp only [hm, ↓reduceIte, Option.some.injEq] at hchk
    set m1 := (m * vmFactor (k + 1) * den + (num - 1)) / num
    set p2 := normDown 12 S m1 e
    set p3 := normUp 4 S p2.1 p2.2
    have hinv1 : lcmUpto (k + 1) * S * den ^ (k + 1) * 2 ^ e ≤ m1 * num ^ (k + 1) := by
      have hceil : m * vmFactor (k + 1) * den ≤ m1 * num := le_ceil_div_mul hnum
      calc lcmUpto (k + 1) * S * den ^ (k + 1) * 2 ^ e
          ≤ (lcmUpto k * vmFactor (k + 1)) * S * den ^ (k + 1) * 2 ^ e :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (lcmUpto_succ_le_mul_vmFactor k)))
        _ = (lcmUpto k * S * den ^ k * 2 ^ e) * (vmFactor (k + 1) * den) := by
            rw [pow_succ]; ring
        _ ≤ (m * num ^ k) * (vmFactor (k + 1) * den) :=
            Nat.mul_le_mul_right _ hinv
        _ = (m * vmFactor (k + 1) * den) * num ^ k := by ring
        _ ≤ (m1 * num) * num ^ k := Nat.mul_le_mul_right _ hceil
        _ = m1 * num ^ (k + 1) := by rw [pow_succ]; ring
    have hinv2 : lcmUpto (k + 1) * S * den ^ (k + 1) * 2 ^ p2.2 ≤ p2.1 * num ^ (k + 1) :=
      normDown_inv 12 S m1 e (lcmUpto (k + 1) * S * den ^ (k + 1)) (num ^ (k + 1)) hinv1
    have hinv3 : lcmUpto (k + 1) * S * den ^ (k + 1) * 2 ^ p3.2 ≤ p3.1 * num ^ (k + 1) :=
      normUp_inv 4 S p2.1 p2.2 (lcmUpto (k + 1) * S * den ^ (k + 1)) (num ^ (k + 1)) hinv2
    have hm' : p3.1 = m' := congrArg Prod.fst hchk
    have he' : p3.2 = e' := congrArg Prod.snd hchk
    rw [hm', he'] at hinv3
    exact ⟨hinv3, lcmUpto_bound_of_inv hS hm hinv⟩
  · simp only [hm, ↓reduceIte, reduceCtorEq] at hchk

/-- **Soundness of `checkLcmBoundPow2`:**
Whenever `checkLcmBoundPow2 S num den d k m e = some (m', e')` from a valid invariant at `k`,
the invariant holds at `k + 2 ^ d` and `lcmUpto n * den ^ n ≤ num ^ n` holds for all
`n ∈ [k, k + 2 ^ d)`. -/
theorem checkLcmBoundPow2_sound {S num den d k m e m' e' : ℕ}
    (hS : 0 < S) (hnum : 0 < num)
    (hinv : lcmUpto k * S * den ^ k * 2 ^ e ≤ m * num ^ k)
    (hchk : checkLcmBoundPow2 S num den d k m e = some (m', e')) :
    (lcmUpto (k + 2 ^ d) * S * den ^ (k + 2 ^ d) * 2 ^ e' ≤ m' * num ^ (k + 2 ^ d)) ∧
    (∀ n : ℕ, k ≤ n → n < k + 2 ^ d → lcmUpto n * den ^ n ≤ num ^ n) := by
  induction d generalizing k m e m' e' with
  | zero =>
    unfold checkLcmBoundPow2 at hchk
    obtain ⟨hinv', hbd⟩ := checkLcmBoundStep_sound hS hnum hinv hchk
    refine ⟨by simpa using hinv', fun n hkn hlt => ?_⟩
    have hEq : n = k := by simp at hlt; omega
    subst hEq
    exact hbd
  | succ d ih =>
    unfold checkLcmBoundPow2 at hchk
    cases h1 : checkLcmBoundPow2 S num den d k m e with
    | none => simp [h1] at hchk
    | some p =>
      simp only [h1] at hchk
      obtain ⟨hinv1, hbd1⟩ := ih hinv h1
      obtain ⟨hinv2, hbd2⟩ := ih hinv1 hchk
      have hadd : k + 2 ^ d + 2 ^ d = k + 2 ^ (d + 1) := by
        rw [pow_succ]; omega
      rw [hadd] at hinv2 hbd2
      refine ⟨hinv2, fun n hkn hlt => ?_⟩
      by_cases hmid : n < k + 2 ^ d
      · exact hbd1 n hkn hmid
      · exact hbd2 n (by omega) hlt

/-- Combined binary-splitting verifier covering `0 ≤ n < 2304` (`2^11 + 2^8 = 2304 > 2260`) at
maximum recursion depth `11`. -/
def checkLcmBound2304 (S num den : ℕ) : Bool :=
  match checkLcmBoundPow2 S num den 11 0 S 0 with
  | none => false
  | some (m1, e1) => (checkLcmBoundPow2 S num den 8 2048 m1 e1).isSome

/-- Kernel-checked floating-point certificate covering `0 ≤ n < 2304` at base `149 / 50 = 2.98`. -/
theorem checkLcmBound_149_50_upto_2304 :
    checkLcmBound2304 1000000 149 50 = true := by
  decide

/-- Base-case certification for all `n ≤ 2260`: `lcmUpto n * 50 ^ n ≤ 149 ^ n`. -/
theorem lcmUpto_mul_50_pow_le_149_pow_of_le_2260 {n : ℕ} (hn : n ≤ 2260) :
    lcmUpto n * 50 ^ n ≤ 149 ^ n := by
  have hchk := checkLcmBound_149_50_upto_2304
  unfold checkLcmBound2304 at hchk
  cases h1 : checkLcmBoundPow2 1000000 149 50 11 0 1000000 0 with
  | none => simp [h1] at hchk
  | some p1 =>
    rcases p1 with ⟨m1, e1⟩
    simp only [h1] at hchk
    cases h2 : checkLcmBoundPow2 1000000 149 50 8 2048 m1 e1 with
    | none => simp [h2] at hchk
    | some p2 =>
      rcases p2 with ⟨m2, e2⟩
      have hinv0 : lcmUpto 0 * 1000000 * 50 ^ 0 * 2 ^ 0 ≤ 1000000 * 149 ^ 0 := by decide
      obtain ⟨hinv1, hbd1⟩ := checkLcmBoundPow2_sound (by decide) (by decide) hinv0 h1
      have h2048 : 0 + 2 ^ 11 = 2048 := by decide
      rw [h2048] at hinv1 hbd1
      obtain ⟨_, hbd2⟩ := checkLcmBoundPow2_sound (by decide) (by decide) hinv1 h2
      have h2304 : 2048 + 2 ^ 8 = 2304 := by decide
      rw [h2304] at hbd2
      by_cases hlt : n < 2048
      · exact hbd1 n (Nat.zero_le n) hlt
      · exact hbd2 n (Nat.le_of_not_lt hlt) (Nat.lt_of_le_of_lt hn (by decide))

/-! ## Section 2: Constant-Free `C = 1` Global Exponential Bounds (`2.98^n`, `3^n`, `3.2^n`) -/

/-- Exact arithmetic comparison `2 ^ 19 < 3 ^ 12` (`524288 < 531441`). -/
theorem two_pow_19_lt_three_pow_12 : 2 ^ 19 < 3 ^ 12 := by
  decide

/-- Exact arithmetic comparison `3 ^ 163 * 50 ^ 164 ≤ 149 ^ 164` (`3 ≤ (149/50)^(164/163)`). -/
theorem three_pow_163_mul_50_pow_164_le_149_pow_164 :
    3 ^ 163 * 50 ^ 164 ≤ 149 ^ 164 := by
  decide

/-- Linear-relaxation exponent step for strong induction at `n ≥ 2261` (closes purely by `omega`). -/
theorem chebMultinom_ind_exp_149 (n : ℕ) (hn : 2261 ≤ n) :
    164 * (12 * (n - n / 3 - 3 * (n / 7) - 3 * (n / 43)) +
      19 * (5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7))) ≤
    19 * 163 * (n / 2 + n / 3 + n / 7 + n / 43) := by
  omega

/-- Strict decrease of `chebRem n` for every `n ≥ 2`: `chebRem n < n`. -/
theorem chebRem_lt_self {n : ℕ} (hn : 2 ≤ n) : chebRem n < n := by
  unfold chebRem
  omega

/-- Inductive step on `chebMultinom n` for all `n ≥ 2261`:
`chebMultinom n * 50 ^ (n - chebRem n) ≤ 149 ^ (n - chebRem n)`. -/
theorem chebMultinom_mul_50_pow_le_149_pow {n : ℕ} (hn : 2261 ≤ n) :
    chebMultinom n * 50 ^ (n - chebRem n) ≤ 149 ^ (n - chebRem n) := by
  set a2 := n - n / 3 - 3 * (n / 7) - 3 * (n / 43)
  set a3 := 5 * n - 5 * (n / 2) - 4 * (n / 3) - 2 * (n / 7)
  set m := n - chebRem n
  have hm_eq : m = n / 2 + n / 3 + n / 7 + n / 43 := by
    have h := chebRem_add_parts n
    omega
  have hexp : 164 * (12 * a2 + 19 * a3) ≤ 19 * 163 * m := by
    rw [hm_eq]
    exact chebMultinom_ind_exp_149 n hn
  have h19_163 : 19 * 163 ≠ 0 := by decide
  rw [← Nat.pow_le_pow_iff_left h19_163]
  have hcm19 : (chebMultinom n) ^ 19 ≤ 3 ^ (12 * a2 + 19 * a3) := by
    calc (chebMultinom n) ^ 19
        ≤ (2 ^ a2 * 3 ^ a3) ^ 19 :=
          Nat.pow_le_pow_left (chebMultinom_le_two_pow_mul_three_pow n) 19
      _ = (2 ^ 19) ^ a2 * 3 ^ (19 * a3) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a2 19, pow_mul, mul_comm a3 19]
      _ ≤ (3 ^ 12) ^ a2 * 3 ^ (19 * a3) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two_pow_19_lt_three_pow_12.le a2)
      _ = 3 ^ (12 * a2 + 19 * a3) := by
          rw [← pow_mul, ← pow_add]
  have hstep1 : (chebMultinom n) ^ (19 * 163) * 50 ^ (164 * (12 * a2 + 19 * a3)) ≤
      149 ^ (164 * (12 * a2 + 19 * a3)) := by
    calc (chebMultinom n) ^ (19 * 163) * 50 ^ (164 * (12 * a2 + 19 * a3))
        = ((chebMultinom n) ^ 19) ^ 163 * (50 ^ 164) ^ (12 * a2 + 19 * a3) := by
          rw [pow_mul, pow_mul]
      _ ≤ (3 ^ (12 * a2 + 19 * a3)) ^ 163 * (50 ^ 164) ^ (12 * a2 + 19 * a3) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcm19 163)
      _ = (3 ^ 163 * 50 ^ 164) ^ (12 * a2 + 19 * a3) := by
          rw [← pow_mul, mul_comm (12 * a2 + 19 * a3) 163, pow_mul, ← mul_pow]
      _ ≤ (149 ^ 164) ^ (12 * a2 + 19 * a3) :=
          Nat.pow_le_pow_left three_pow_163_mul_50_pow_164_le_149_pow_164 _
      _ = 149 ^ (164 * (12 * a2 + 19 * a3)) := by
          rw [← pow_mul]
  set E := 164 * (12 * a2 + 19 * a3)
  set D := 19 * 163 * m - E
  have hED : E + D = 19 * 163 * m := Nat.add_sub_of_le hexp
  have h50_149 : 50 ^ D ≤ 149 ^ D := Nat.pow_le_pow_left (by decide) D
  calc (chebMultinom n * 50 ^ m) ^ (19 * 163)
      = (chebMultinom n) ^ (19 * 163) * 50 ^ (19 * 163 * m) := by
        rw [mul_pow, ← pow_mul, mul_comm m (19 * 163)]
    _ = ((chebMultinom n) ^ (19 * 163) * 50 ^ E) * 50 ^ D := by
        rw [← hED, pow_add, mul_assoc]
    _ ≤ 149 ^ E * 149 ^ D := Nat.mul_le_mul hstep1 h50_149
    _ = 149 ^ (19 * 163 * m) := by rw [← pow_add, hED]
    _ = (149 ^ m) ^ (19 * 163) := by rw [← pow_mul, mul_comm m (19 * 163)]

/-- **Constant-Free (`C = 1`) Global Sub-`3` Bound (`lcm[1..n] ≤ (149/50)^n = 2.98^n`):**
For EVERY `n : ℕ`, `lcmUpto n * 50 ^ n ≤ 149 ^ n`. -/
theorem lcmUpto_mul_50_pow_le_149_pow (n : ℕ) :
    lcmUpto n * 50 ^ n ≤ 149 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 2260
    · exact lcmUpto_mul_50_pow_le_149_pow_of_le_2260 hn
    · have hn_ge : 2261 ≤ n := by omega
      have hrem_lt : chebRem n < n := chebRem_lt_self (by omega)
      have hrem_le : chebRem n ≤ n := hrem_lt.le
      have hih : lcmUpto (chebRem n) * 50 ^ (chebRem n) ≤ 149 ^ (chebRem n) :=
        ih (chebRem n) hrem_lt
      have hcm : chebMultinom n * 50 ^ (n - chebRem n) ≤ 149 ^ (n - chebRem n) :=
        chebMultinom_mul_50_pow_le_149_pow hn_ge
      calc lcmUpto n * 50 ^ n
          ≤ (lcmUpto (chebRem n) * chebMultinom n) * 50 ^ n :=
            Nat.mul_le_mul_right _ (lcmUpto_le_chebRem_mul_chebMultinom n)
        _ = (lcmUpto (chebRem n) * 50 ^ (chebRem n)) *
            (chebMultinom n * 50 ^ (n - chebRem n)) := by
            have hsplit : 50 ^ n = 50 ^ (chebRem n) * 50 ^ (n - chebRem n) := by
              rw [← pow_add, Nat.add_sub_of_le hrem_le]
            rw [hsplit]
            ring
        _ ≤ 149 ^ (chebRem n) * 149 ^ (n - chebRem n) :=
            Nat.mul_le_mul hih hcm
        _ = 149 ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hrem_le]

/-- **Real-Cast Constant-Free (`C = 1`) Global Sub-`3` Bound:**
For every `n : ℕ`, `(lcmUpto n : ℝ) ≤ (149 / 50 : ℝ) ^ n`. -/
theorem lcmUpto_cast_le_149_div_50_pow (n : ℕ) :
    (lcmUpto n : ℝ) ≤ ((149 : ℝ) / 50) ^ n := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast lcmUpto_mul_50_pow_le_149_pow n

/-- **Hanson (`1972`) Constant-Free Global Base-`3` Bound (`lcm[1..n] ≤ 3^n`):**
For EVERY `n : ℕ`, `lcmUpto n ≤ 3 ^ n`. -/
theorem lcmUpto_le_three_pow (n : ℕ) : lcmUpto n ≤ 3 ^ n := by
  have h1 := lcmUpto_mul_50_pow_le_149_pow n
  have h2 : 149 ^ n ≤ (3 * 50) ^ n := Nat.pow_le_pow_left (by decide) n
  rw [mul_pow] at h2
  exact Nat.le_of_mul_le_mul_right (h1.trans h2) (by positivity)

/-- **Strict Constant-Free Global Base-`3` Bound (`lcm[1..n] < 3^n` for `n ≥ 1`):**
For every `n ≥ 1`, `lcmUpto n < 3 ^ n`. -/
theorem lcmUpto_lt_three_pow {n : ℕ} (hn : 1 ≤ n) : lcmUpto n < 3 ^ n := by
  have h1 := lcmUpto_mul_50_pow_le_149_pow n
  have h2 : 149 ^ n < (3 * 50) ^ n := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [mul_pow] at h2
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)

/-- **Real-Cast Constant-Free Base-`3` Bound:**
For every `n : ℕ`, `(lcmUpto n : ℝ) ≤ (3 : ℝ) ^ n`. -/
theorem lcmUpto_cast_le_three_pow (n : ℕ) : (lcmUpto n : ℝ) ≤ (3 : ℝ) ^ n := by
  exact_mod_cast lcmUpto_le_three_pow n

/-- **Constant-Free Base-`16/5 = 3.2` Bound (`lcm[1..n] * 5^n ≤ 16^n`):**
For every `n : ℕ`, `lcmUpto n * 5 ^ n ≤ 16 ^ n`. -/
theorem lcmUpto_mul_5_pow_le_16_pow (n : ℕ) : lcmUpto n * 5 ^ n ≤ 16 ^ n := by
  calc lcmUpto n * 5 ^ n
      ≤ 3 ^ n * 5 ^ n := Nat.mul_le_mul_right _ (lcmUpto_le_three_pow n)
    _ = 15 ^ n := by rw [← mul_pow]; norm_num
    _ ≤ 16 ^ n := Nat.pow_le_pow_left (by decide) n

/-- **Real-Cast Constant-Free Base-`16/5` Bound:**
For every `n : ℕ`, `(lcmUpto n : ℝ) ≤ (16 / 5 : ℝ) ^ n`. -/
theorem lcmUpto_cast_le_16_div_5_pow (n : ℕ) :
    (lcmUpto n : ℝ) ≤ ((16 : ℝ) / 5) ^ n := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast lcmUpto_mul_5_pow_le_16_pow n

/-! ## Section 3: Constant-Free `C = 1` CDT §3.3 Rank-7 Denominator Bound (`cdtRank7Denom n ≤ 15^n`) -/

/-- `cdtRank7Denom n` is bounded above by `3 ^ (∑_{i<6} ⌊n / (i + 1)⌋)` with prefactor `C = 1`. -/
theorem cdtRank7Denom_le_three_pow_sum (n : ℕ) :
    cdtRank7Denom n ≤ 3 ^ (∑ i ∈ Finset.range 6, (n / (i + 1))) := by
  unfold cdtRank7Denom
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => lcmUpto_le_three_pow (n / (i + 1))

/-- `60`-th power `3`-adic bound on `cdtRank7Denom n` with `C = 1`:
`(cdtRank7Denom n) ^ 60 ≤ 3 ^ (147 * n)`. -/
theorem cdtRank7Denom_pow_60_le_three_pow_147 (n : ℕ) :
    (cdtRank7Denom n) ^ 60 ≤ 3 ^ (147 * n) := by
  calc (cdtRank7Denom n) ^ 60
      ≤ (3 ^ (∑ i ∈ Finset.range 6, (n / (i + 1)))) ^ 60 :=
        Nat.pow_le_pow_left (cdtRank7Denom_le_three_pow_sum n) 60
    _ = 3 ^ (60 * (∑ i ∈ Finset.range 6, (n / (i + 1)))) := by
        rw [← pow_mul, mul_comm]
    _ ≤ 3 ^ (147 * n) :=
        Nat.pow_le_pow_right (by decide) (sixty_mul_sum_div_range_six_le n)

/-- **Constant-Free (`C = 1`) CDT §3.3 Rank-7 Denominator Bound (`cdtRank7Denom n ≤ 15^n`):**
Completely eliminates the `(2^12 * 3^7)^6 ≈ 5.16 × 10^{41}` prefactor from
`ChebyshevSubThreeLcm.cdtRank7Denom_le_const_mul_pow15` and improves `ChebyshevLcmBound` (`32^n`)
to `15^n` (`3^(147/60) ≈ 14.755 < 15`) with unit prefactor `C = 1`. -/
theorem cdtRank7Denom_le_pow15 (n : ℕ) : cdtRank7Denom n ≤ 15 ^ n := by
  rw [← Nat.pow_le_pow_iff_left (by decide : 60 ≠ 0)]
  have h3_15 : 3 ^ 147 ≤ 15 ^ 60 := by decide
  calc (cdtRank7Denom n) ^ 60
      ≤ 3 ^ (147 * n) := cdtRank7Denom_pow_60_le_three_pow_147 n
    _ = (3 ^ 147) ^ n := by rw [pow_mul]
    _ ≤ (15 ^ 60) ^ n := Nat.pow_le_pow_left h3_15 n
    _ = (15 ^ n) ^ 60 := by rw [← pow_mul, mul_comm 60 n, pow_mul]

/-- Real-cast constant-free CDT §3.3 bound: `(cdtRank7Denom n : ℝ) ≤ (15 : ℝ) ^ n`. -/
theorem cdtRank7Denom_cast_le_pow15 (n : ℕ) :
    (cdtRank7Denom n : ℝ) ≤ (15 : ℝ) ^ n := by
  exact_mod_cast cdtRank7Denom_le_pow15 n

/-- Unit-prefactor form `(cdtRank7Denom n : ℝ) ≤ 1 * (15 : ℝ) ^ n` matching
`cauchy_sphere_holonomy_linear_relation`. -/
theorem cdtRank7Denom_cast_le_one_mul_pow15 (n : ℕ) :
    (cdtRank7Denom n : ℝ) ≤ 1 * (15 : ℝ) ^ n := by
  simpa using cdtRank7Denom_cast_le_pow15 n

/-- Tighter constant-free CDT §3.3 bound at base `73 / 5 = 14.6` from `(149/50)^(147/60) ≈ 14.515`:
`cdtRank7Denom n * 5 ^ n ≤ 73 ^ n` for every `n : ℕ`. -/
theorem cdtRank7Denom_mul_5_pow_le_73_pow (n : ℕ) :
    cdtRank7Denom n * 5 ^ n ≤ 73 ^ n := by
  set S := ∑ i ∈ Finset.range 6, (n / (i + 1))
  have hprod : cdtRank7Denom n * 50 ^ S ≤ 149 ^ S := by
    unfold cdtRank7Denom
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => lcmUpto_mul_50_pow_le_149_pow (n / (i + 1))
  have hS60 : 60 * S ≤ 147 * n := sixty_mul_sum_div_range_six_le n
  have hkey : 149 ^ 147 * 5 ^ 60 ≤ 73 ^ 60 * 50 ^ 147 := by decide
  rw [← Nat.pow_le_pow_iff_left (by decide : 60 ≠ 0)]
  have hmul : (cdtRank7Denom n * 5 ^ n) ^ 60 * 50 ^ (147 * n) ≤
      (73 ^ n) ^ 60 * 50 ^ (147 * n) := by
    have hsplit : 50 ^ (147 * n) = 50 ^ (60 * S) * 50 ^ (147 * n - 60 * S) := by
      rw [← pow_add, Nat.add_sub_of_le hS60]
    have h149_split : 149 ^ (60 * S) * 50 ^ (147 * n - 60 * S) ≤ 149 ^ (147 * n) := by
      calc 149 ^ (60 * S) * 50 ^ (147 * n - 60 * S)
          ≤ 149 ^ (60 * S) * 149 ^ (147 * n - 60 * S) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = 149 ^ (147 * n) := by rw [← pow_add, Nat.add_sub_of_le hS60]
    calc (cdtRank7Denom n * 5 ^ n) ^ 60 * 50 ^ (147 * n)
        = ((cdtRank7Denom n * 50 ^ S) ^ 60 * 50 ^ (147 * n - 60 * S)) * (5 ^ 60) ^ n := by
          rw [hsplit, mul_pow, mul_pow, ← pow_mul 50 S 60, mul_comm S 60,
            ← pow_mul 5 n 60, mul_comm n 60, pow_mul 5 60 n]
          ring
      _ ≤ (149 ^ (60 * S) * 50 ^ (147 * n - 60 * S)) * (5 ^ 60) ^ n := by
          have hp60 : (cdtRank7Denom n * 50 ^ S) ^ 60 ≤ 149 ^ (60 * S) := by
            calc (cdtRank7Denom n * 50 ^ S) ^ 60
                ≤ (149 ^ S) ^ 60 := Nat.pow_le_pow_left hprod 60
              _ = 149 ^ (60 * S) := by rw [← pow_mul, mul_comm S 60]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp60)
      _ ≤ 149 ^ (147 * n) * (5 ^ 60) ^ n := Nat.mul_le_mul_right _ h149_split
      _ = (149 ^ 147 * 5 ^ 60) ^ n := by rw [pow_mul, ← mul_pow]
      _ ≤ (73 ^ 60 * 50 ^ 147) ^ n := Nat.pow_le_pow_left hkey n
      _ = (73 ^ n) ^ 60 * 50 ^ (147 * n) := by
          rw [mul_pow, ← pow_mul 73 60 n, mul_comm 60 n, pow_mul 73 n 60, ← pow_mul 50 147 n]
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Strict overconvergence of the constant-free Hanson base `D = 15` inside CDT's effective radius
`‖ψ'(0)‖ * 7^2 = 49`. -/
theorem cdt_hanson_overconvergence_psi :
    (15 : ℝ) < ‖deriv PiTower.CalegariDimitrovTangPi.psiPi 0‖ * (7 : ℝ) ^ (2 : ℕ) := by
  rw [PiTower.CalegariDimitrovTangPi.deriv_psiPi_zero, norm_one, one_mul]
  norm_num

/-- Strictly positive CDT §3.3 holonomy denominator slope `0 < 2 * log 7 - log 15`
(more than doubling the log-margin of `ChebyshevLcmBound`'s `2 * log 7 - log 32`). -/
theorem cdt_hanson_slope_pos_at_k6_R7 :
    (0 : ℝ) < 2 * Real.log 7 - Real.log 15 := by
  have hlt : Real.log (15 : ℝ) < Real.log ((7 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hlt
  norm_num at hlt
  linarith

/-- Explicit unit cutoff at `R_eff = 7^2 = 49, D = 15, C = 1, M = 1, N₀ = 0`. -/
theorem denomCutoff_cdt_hanson_unit :
    denomCutoff ((7 : ℝ) ^ (2 : ℕ)) 15 1 1 0 = 1 := by
  unfold denomCutoff
  simp

/-- **Upgraded Constant-Free (`D = 15, C = 1`) Cauchy-Sphere Holonomy Linear Relation for
`cdtRank7Denom`:** tightens `ChebyshevLcmBound.cdt_rank7_holonomy_linear_relation_chebyshev`
from `32 < ‖φ' 0‖ * R` all the way down to `15 < ‖φ' 0‖ * R` with unit prefactor `C = 1`. -/
theorem cdt_rank7_holonomy_linear_relation_hanson {K₀ : ℕ}
    {P : Fin 7 → ℂ[X]} {f : Fin 7 → ℂ → ℂ} {φ Φ G_ext : ℂ → ℂ}
    {R M : ℝ} {U : Set ℂ}
    (hfU : ∀ j : Fin 7, AnalyticOnNhd ℂ (f j) U)
    (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (hDR : (15 : ℝ) < ‖deriv φ 0‖ * R) (hM : 0 < M)
    (hK₀ : denomCutoff (‖deriv φ 0‖ * R) 15 1 (M / ‖Φ 0‖) 0 ≤ K₀)
    (hG_eq : G_ext =ᶠ[nhds (0 : ℂ)]
      (fun z : ℂ => Φ z * ∑ j : Fin 7, (P j).eval (φ z) * f j (φ z)))
    (hG_diff : DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R))
    (hG_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G_ext z‖ ≤ M)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (cdtRank7Denom n : ℂ) * (iteratedDeriv n (fun w : ℂ => ∑ j : Fin 7, (P j).eval w * f j w) 0 /
        (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ →
      iteratedDeriv n (fun w : ℂ => ∑ j : Fin 7, (P j).eval w * f j w) 0 = 0) :
    ∀ w ∈ U, ∑ j : Fin 7, (P j).eval w * f j w = 0 :=
  cauchy_sphere_holonomy_linear_relation (d := cdtRank7Denom) (D := 15) (C := 1)
    hfU hU_conn h0U hφ hΦ hφ0 hΦ0 hdφ0 hR (by norm_num) hDR one_pos hM hK₀
    hG_eq hG_diff hG_sphere (fun n _ => one_le_cdtRank7Denom n)
    (fun n _ => cdtRank7Denom_cast_le_one_mul_pow15 n) hF_int hjet

/-! ## Section 4: Chebyshev `1852` Alternating `(1, 2, 3, 5; 30)` Divisibility & Binomial Identity -/

/-- Chebyshev `1852` lower floor inequality: `⌊m/2⌋ + ⌊m/3⌋ + ⌊m/5⌋ ≤ m + ⌊m/30⌋`. -/
theorem chebAlt30_floor_le (m : ℕ) :
    m / 2 + m / 3 + m / 5 ≤ m + m / 30 := by
  omega

/-- Chebyshev `1852` upper floor inequality: `m + ⌊m/30⌋ ≤ ⌊m/2⌋ + ⌊m/3⌋ + ⌊m/5⌋ + 1`. -/
theorem chebAlt30_floor_add_le_succ (m : ℕ) :
    m + m / 30 ≤ m / 2 + m / 3 + m / 5 + 1 := by
  omega

/-- Chebyshev `1852` gap bound in `ℕ`: `(m + ⌊m/30⌋) - (⌊m/2⌋ + ⌊m/3⌋ + ⌊m/5⌋) ≤ 1`. -/
theorem chebAlt30_floor_gap_le_one (m : ℕ) :
    m + m / 30 - (m / 2 + m / 3 + m / 5) ≤ 1 := by
  omega

/-- Exact signed Chebyshev `1852` step-function bounds in `ℤ`:
`0 ≤ m - ⌊m/2⌋ - ⌊m/3⌋ - ⌊m/5⌋ + ⌊m/30⌋ ≤ 1`. -/
theorem chebAlt30_floor_int_bounds (m : ℕ) :
    (0 : ℤ) ≤ (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ) ∧
    (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ) ≤ 1 := by
  have h1 := chebAlt30_floor_le m
  have h2 := chebAlt30_floor_add_le_succ m
  omega

/-- Chebyshev `1852` alternating `(1, 2, 3, 5; 30)` factorial ratio:
`chebAlt30 n = (n! * ⌊n/30⌋!) / (⌊n/2⌋! * ⌊n/3⌋! * ⌊n/5⌋!)`. -/
def chebAlt30 (n : ℕ) : ℕ :=
  (n.factorial * (n / 30).factorial) /
    ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial)

/-- Legendre `p`-adic valuation of the numerator `n! * ⌊n/30⌋!`. -/
theorem factorization_chebAlt30_num {n p : ℕ} (hp : p.Prime) :
    (n.factorial * (n / 30).factorial).factorization p =
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n / p ^ i + (n / p ^ i) / 30) := by
  have hB : ∀ m ≤ n, Nat.log p m < Nat.log p n + 1 := fun m hm =>
    Nat.lt_succ_of_le (Nat.log_mono_right hm)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_factorial hp (hB n le_rfl),
    Nat.factorization_factorial hp (hB (n / 30) (Nat.div_le_self n 30)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.div_div_eq_div_mul, mul_comm 30, ← Nat.div_div_eq_div_mul]

/-- Legendre `p`-adic valuation of the denominator `⌊n/2⌋! * ⌊n/3⌋! * ⌊n/5⌋!`. -/
theorem factorization_chebAlt30_den {n p : ℕ} (hp : p.Prime) :
    ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial).factorization p =
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
        ((n / p ^ i) / 2 + (n / p ^ i) / 3 + (n / p ^ i) / 5) := by
  have hB : ∀ m ≤ n, Nat.log p m < Nat.log p n + 1 := fun m hm =>
    Nat.lt_succ_of_le (Nat.log_mono_right hm)
  rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [Nat.factorization_factorial hp (hB (n / 2) (Nat.div_le_self n 2)),
    Nat.factorization_factorial hp (hB (n / 3) (Nat.div_le_self n 3)),
    Nat.factorization_factorial hp (hB (n / 5) (Nat.div_le_self n 5)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (n / 2) / p ^ i = (n / p ^ i) / 2 := by
    rw [Nat.div_div_eq_div_mul, mul_comm 2, ← Nat.div_div_eq_div_mul]
  have h3 : (n / 3) / p ^ i = (n / p ^ i) / 3 := by
    rw [Nat.div_div_eq_div_mul, mul_comm 3, ← Nat.div_div_eq_div_mul]
  have h5 : (n / 5) / p ^ i = (n / p ^ i) / 5 := by
    rw [Nat.div_div_eq_div_mul, mul_comm 5, ← Nat.div_div_eq_div_mul]
  rw [h2, h3, h5]

/-- **Exact Chebyshev `1852` Factorial Divisibility:**
For every `n : ℕ`, `⌊n/2⌋! * ⌊n/3⌋! * ⌊n/5⌋! ∣ n! * ⌊n/30⌋!`. -/
theorem chebAlt30_den_dvd_num (n : ℕ) :
    (n / 2).factorial * (n / 3).factorial * (n / 5).factorial ∣
      n.factorial * (n / 30).factorial := by
  have hden_ne : (n / 2).factorial * (n / 3).factorial * (n / 5).factorial ≠ 0 := by positivity
  have hnum_ne : n.factorial * (n / 30).factorial ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hden_ne hnum_ne]
  intro p
  by_cases hp : p.Prime
  · rw [factorization_chebAlt30_den hp, factorization_chebAlt30_num hp]
    exact Finset.sum_le_sum fun i _ => chebAlt30_floor_le (n / p ^ i)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Exact multiplicative form of `chebAlt30 n`:
`chebAlt30 n * (⌊n/2⌋! * ⌊n/3⌋! * ⌊n/5⌋!) = n! * ⌊n/30⌋!`. -/
theorem chebAlt30_mul_den (n : ℕ) :
    chebAlt30 n * ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial) =
      n.factorial * (n / 30).factorial :=
  Nat.div_mul_cancel (chebAlt30_den_dvd_num n)

/-- `chebAlt30 n` is strictly positive for every `n : ℕ`. -/
theorem chebAlt30_pos (n : ℕ) : 0 < chebAlt30 n := by
  have hmul := chebAlt30_mul_den n
  rcases eq_or_ne (chebAlt30 n) 0 with h0 | hne
  · rw [h0, zero_mul] at hmul
    have hpos : 0 < n.factorial * (n / 30).factorial := by positivity
    omega
  · omega

/-- Every prime power dividing `chebAlt30 n` has exponent at most `Nat.log p n`. -/
theorem factorization_chebAlt30_le_log {n p : ℕ} (hp : p.Prime) :
    (chebAlt30 n).factorization p ≤ Nat.log p n := by
  have hden_ne : (n / 2).factorial * (n / 3).factorial * (n / 5).factorial ≠ 0 := by positivity
  have hfac := congrArg (fun x : ℕ => x.factorization p) (chebAlt30_mul_den n)
  rw [Nat.factorization_mul (chebAlt30_pos n).ne' hden_ne, Finsupp.coe_add, Pi.add_apply,
    factorization_chebAlt30_den hp, factorization_chebAlt30_num hp] at hfac
  have hsum : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n / p ^ i + (n / p ^ i) / 30) ≤
      (∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
        ((n / p ^ i) / 2 + (n / p ^ i) / 3 + (n / p ^ i) / 5)) + Nat.log p n := by
    have h1 : ∑ _i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 : ℕ) = Nat.log p n := by
      simp [Nat.card_Ico]
    calc ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n / p ^ i + (n / p ^ i) / 30)
        ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
            ((n / p ^ i) / 2 + (n / p ^ i) / 3 + (n / p ^ i) / 5 + 1) :=
          Finset.sum_le_sum fun i _ => chebAlt30_floor_add_le_succ (n / p ^ i)
      _ = (∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
            ((n / p ^ i) / 2 + (n / p ^ i) / 3 + (n / p ^ i) / 5)) +
          ∑ _i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 : ℕ) := Finset.sum_add_distrib
      _ = (∑ i ∈ Finset.Ico 1 (Nat.log p n + 1),
            ((n / p ^ i) / 2 + (n / p ^ i) / 3 + (n / p ^ i) / 5)) + Nat.log p n := by
          rw [h1]
  omega

/-- **Chebyshev `1852` Alternating LCM Divisibility (`chebAlt30 n ∣ lcmUpto n`):**
For every `n : ℕ`, `chebAlt30 n ∣ lcmUpto n`. -/
theorem chebAlt30_dvd_lcmUpto (n : ℕ) : chebAlt30 n ∣ lcmUpto n := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hdvd
  have hk_le : k ≤ (chebAlt30 n).factorization p :=
    (hp.pow_dvd_iff_le_factorization (chebAlt30_pos n).ne').mp hdvd
  have hk_log : k ≤ Nat.log p n := hk_le.trans (factorization_chebAlt30_le_log hp)
  exact (Nat.pow_dvd_pow p hk_log).trans (pow_log_dvd_lcmUpto hp n)

/-- Inequality corollary of `chebAlt30_dvd_lcmUpto`: `chebAlt30 n ≤ lcmUpto n`. -/
theorem chebAlt30_le_lcmUpto (n : ℕ) : chebAlt30 n ≤ lcmUpto n :=
  Nat.le_of_dvd (lcmUpto_pos n) (chebAlt30_dvd_lcmUpto n)

/-- **Exact Stirling-Free Binomial Identity for `chebAlt30 (30 * k)`:**
For every `k : ℕ`,
`chebAlt30 (30 * k) * Nat.choose (16 * k) k = Nat.choose (30 * k) (15 * k) * Nat.choose (16 * k) (10 * k)`. -/
theorem chebAlt30_mul_choose_eq (k : ℕ) :
    chebAlt30 (30 * k) * Nat.choose (16 * k) k =
      Nat.choose (30 * k) (15 * k) * Nat.choose (16 * k) (10 * k) := by
  have hden_pos : 0 < (15 * k).factorial * (10 * k).factorial * (6 * k).factorial *
      (k.factorial * (15 * k).factorial) := by positivity
  refine Nat.eq_of_mul_eq_mul_right hden_pos ?_
  have hcm : chebAlt30 (30 * k) *
      ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial) =
      (30 * k).factorial * k.factorial := by
    have h := chebAlt30_mul_den (30 * k)
    have h2 : 30 * k / 2 = 15 * k := by omega
    have h3 : 30 * k / 3 = 10 * k := by omega
    have h5 : 30 * k / 5 = 6 * k := by omega
    have h30 : 30 * k / 30 = k := by omega
    rwa [h2, h3, h5, h30] at h
  have hc1 : Nat.choose (16 * k) k * k.factorial * (15 * k).factorial = (16 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 16 * k by omega)
    rwa [show 16 * k - k = 15 * k by omega] at h
  have hc2 : Nat.choose (30 * k) (15 * k) * (15 * k).factorial * (15 * k).factorial =
      (30 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 15 * k ≤ 30 * k by omega)
    rwa [show 30 * k - 15 * k = 15 * k by omega] at h
  have hc3 : Nat.choose (16 * k) (10 * k) * (10 * k).factorial * (6 * k).factorial =
      (16 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 10 * k ≤ 16 * k by omega)
    rwa [show 16 * k - 10 * k = 6 * k by omega] at h
  calc chebAlt30 (30 * k) * Nat.choose (16 * k) k *
        ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial *
          (k.factorial * (15 * k).factorial))
      = (chebAlt30 (30 * k) *
          ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) *
        (Nat.choose (16 * k) k * k.factorial * (15 * k).factorial) := by ring
    _ = ((30 * k).factorial * k.factorial) * (16 * k).factorial := by rw [hcm, hc1]
    _ = (Nat.choose (30 * k) (15 * k) * (15 * k).factorial * (15 * k).factorial) *
        (Nat.choose (16 * k) (10 * k) * (10 * k).factorial * (6 * k).factorial) *
        k.factorial := by rw [hc2, hc3]; ring
    _ = Nat.choose (30 * k) (15 * k) * Nat.choose (16 * k) (10 * k) *
        ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial *
          (k.factorial * (15 * k).factorial)) := by ring

/-- Left-half unimodality of binomial coefficients: `a ≤ b ≤ m / 2 → m.choose a ≤ m.choose b`. -/
theorem choose_le_choose_of_le_half {m a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ m) :
    m.choose a ≤ m.choose b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact le_rfl
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact le_rfl
    · have hab' : a ≤ b := by omega
      have hstep : m.choose b ≤ m.choose (b + 1) := by
        have hmul := Nat.choose_succ_right_eq m b
        have hcmp : b + 1 ≤ m - b := by omega
        have hle : m.choose b * (b + 1) ≤ m.choose (b + 1) * (b + 1) := by
          calc m.choose b * (b + 1) ≤ m.choose b * (m - b) := Nat.mul_le_mul_left _ hcmp
            _ = m.choose (b + 1) * (b + 1) := hmul.symm
        exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos b)
      exact (ih hab' (by omega)).trans hstep

/-- Binomial inequality `Nat.choose (16 * k) k ≤ Nat.choose (16 * k) (10 * k)`. -/
theorem choose_sixteen_mul_le_ten_mul (k : ℕ) :
    Nat.choose (16 * k) k ≤ Nat.choose (16 * k) (10 * k) := by
  have hsym : Nat.choose (16 * k) (10 * k) = Nat.choose (16 * k) (6 * k) := by
    have h := Nat.choose_symm (show 10 * k ≤ 16 * k by omega)
    rw [show 16 * k - 10 * k = 6 * k by omega] at h
    exact h.symm
  rw [hsym]
  exact choose_le_choose_of_le_half (by omega) (by omega)

/-- Central binomial lower bound on `chebAlt30 (30 * k)`:
`Nat.choose (30 * k) (15 * k) ≤ chebAlt30 (30 * k)`. -/
theorem centralBinom_le_chebAlt30 (k : ℕ) :
    Nat.choose (30 * k) (15 * k) ≤ chebAlt30 (30 * k) := by
  have hpos : 0 < Nat.choose (16 * k) k := Nat.choose_pos (by omega)
  have hmul : Nat.choose (30 * k) (15 * k) * Nat.choose (16 * k) k ≤
      chebAlt30 (30 * k) * Nat.choose (16 * k) k := by
    rw [chebAlt30_mul_choose_eq]
    exact Nat.mul_le_mul_left _ (choose_sixteen_mul_le_ten_mul k)
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- PNT-free Chebyshev lower bound along multiples of `30`:
`2 ^ (30 * k) ≤ (30 * k + 1) * lcmUpto (30 * k)`. -/
theorem two_pow_30_mul_le_lcmUpto (k : ℕ) :
    2 ^ (30 * k) ≤ (30 * k + 1) * lcmUpto (30 * k) := by
  have hsum : 2 ^ (30 * k) = ∑ i ∈ Finset.range (30 * k + 1), (30 * k).choose i :=
    (Nat.sum_range_choose (30 * k)).symm
  have hmid : ∑ i ∈ Finset.range (30 * k + 1), (30 * k).choose i ≤
      (30 * k + 1) * (30 * k).choose (15 * k) := by
    calc ∑ i ∈ Finset.range (30 * k + 1), (30 * k).choose i
        ≤ ∑ _i ∈ Finset.range (30 * k + 1), (30 * k).choose ((30 * k) / 2) :=
          Finset.sum_le_sum fun i _ => Nat.choose_le_middle i (30 * k)
      _ = (30 * k + 1) * (30 * k).choose (15 * k) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
            show 30 * k / 2 = 15 * k by omega]
  calc 2 ^ (30 * k)
      ≤ (30 * k + 1) * (30 * k).choose (15 * k) := hsum.le.trans hmid
    _ ≤ (30 * k + 1) * chebAlt30 (30 * k) :=
        Nat.mul_le_mul_left _ (centralBinom_le_chebAlt30 k)
    _ ≤ (30 * k + 1) * lcmUpto (30 * k) :=
        Nat.mul_le_mul_left _ (chebAlt30_le_lcmUpto (30 * k))

/-! ## Section 5: O3 Sharpness & Lower-Bound Witnesses -/

/-- Structural-recursion Euclidean GCD returning `0` on fuel exhaustion (for fast coprimality checks). -/
def fastGcd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => fastGcd fuel b (a % b)

/-- Soundness of `fastGcd`: `fastGcd fuel a b = 1 → Nat.Coprime a b`. -/
theorem coprime_of_fastGcd_eq_one (fuel a b : ℕ) (h : fastGcd fuel a b = 1) :
    Nat.Coprime a b := by
  induction fuel generalizing a b with
  | zero => simp [fastGcd] at h
  | succ f ih =>
    cases b with
    | zero =>
      simp only [fastGcd] at h
      rw [h]
      exact Nat.coprime_one_left 0
    | succ b' =>
      simp only [fastGcd] at h
      have hcop : Nat.gcd (b' + 1) (a % (b' + 1)) = 1 := ih (b' + 1) (a % (b' + 1)) h
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact hcop

/-- If `a` is coprime to every element of `L`, then `a` is coprime to `L.prod`. -/
theorem coprime_list_prod_of_forall {a : ℕ} :
    ∀ {L : List ℕ}, (∀ x ∈ L, Nat.Coprime a x) → Nat.Coprime a L.prod
  | [], _ => Nat.coprime_one_right a
  | x :: xs, h => by
    rw [List.prod_cons]
    exact (h x List.mem_cons_self).mul_right
      (coprime_list_prod_of_forall fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Check that `a` is coprime to every element of `L` using `fastGcd`. -/
def checkAllCoprimeWith (a : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (fastGcd 12 a x = 1) && checkAllCoprimeWith a xs

theorem forall_coprime_of_checkAllCoprimeWith {a : ℕ} :
    ∀ {L : List ℕ}, checkAllCoprimeWith a L = true → ∀ x ∈ L, Nat.Coprime a x
  | [], _, _, hx => nomatch hx
  | y :: ys, h, x, hx => by
    simp only [checkAllCoprimeWith, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact coprime_of_fastGcd_eq_one 12 a x h.1
    · exact forall_coprime_of_checkAllCoprimeWith h.2 x hmem

/-- Check that every element of `L` lies in `[1, n]` and `L` is pairwise coprime. -/
def checkPairwiseCoprimeLe (n : ℕ) : List ℕ → Bool
  | [] => true
  | a :: xs =>
    decide (1 ≤ a) && decide (a ≤ n) && checkAllCoprimeWith a xs && checkPairwiseCoprimeLe n xs

/-- Soundness of `checkPairwiseCoprimeLe`: `L.prod ∣ lcmUpto n`. -/
theorem list_prod_dvd_lcmUpto_of_check {n : ℕ} :
    ∀ {L : List ℕ}, checkPairwiseCoprimeLe n L = true → L.prod ∣ lcmUpto n
  | [], _ => one_dvd _
  | a :: xs, h => by
    simp only [checkPairwiseCoprimeLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha1, han⟩, hcopList⟩, hrest⟩ := h
    rw [List.prod_cons]
    have ha_dvd : a ∣ lcmUpto n := dvd_lcmUpto_of_le ha1 han
    have hxs_dvd : xs.prod ∣ lcmUpto n := list_prod_dvd_lcmUpto_of_check hrest
    have hcop : Nat.Coprime a xs.prod :=
      coprime_list_prod_of_forall (forall_coprime_of_checkAllCoprimeWith hcopList)
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hxs_dvd

/-- Lower-bound form of `list_prod_dvd_lcmUpto_of_check`: `L.prod ≤ lcmUpto n`. -/
theorem list_prod_le_lcmUpto_of_check {n : ℕ} {L : List ℕ}
    (h : checkPairwiseCoprimeLe n L = true) : L.prod ≤ lcmUpto n :=
  Nat.le_of_dvd (lcmUpto_pos n) (list_prod_dvd_lcmUpto_of_check h)

/-- O3 sharpness witness (`2.5 < e`): `5 ^ 11 < lcmUpto 11 * 2 ^ 11`. -/
theorem o3_lcmUpto_gt_five_half_pow_eleven : 5 ^ 11 < lcmUpto 11 * 2 ^ 11 :=
  O3_lcmUpto_eleven_gt_five_half_pow

/-- O3 sharpness witness (`2.6`): `13 ^ 13 < lcmUpto 13 * 5 ^ 13`. -/
theorem o3_lcmUpto_gt_13_div_5_pow_13 : 13 ^ 13 < lcmUpto 13 * 5 ^ 13 := by
  have hle : ([8, 9, 5, 7, 11, 13] : List ℕ).prod ≤ lcmUpto 13 :=
    list_prod_le_lcmUpto_of_check (by decide)
  have hlt : 13 ^ 13 < ([8, 9, 5, 7, 11, 13] : List ℕ).prod * 5 ^ 13 := by decide
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ hle)

/-- O3 sharpness witness (`2.7`): `27 ^ 19 < lcmUpto 19 * 10 ^ 19`. -/
theorem o3_lcmUpto_gt_27_div_10_pow_19 : 27 ^ 19 < lcmUpto 19 * 10 ^ 19 := by
  have hle : ([16, 9, 5, 7, 11, 13, 17, 19] : List ℕ).prod ≤ lcmUpto 19 :=
    list_prod_le_lcmUpto_of_check (by decide)
  have hlt : 27 ^ 19 < ([16, 9, 5, 7, 11, 13, 17, 19] : List ℕ).prod * 10 ^ 19 := by decide
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ hle)

/-- O3 sharpness witness (`2.75 > e`): `11 ^ 19 < lcmUpto 19 * 4 ^ 19`, proving that even
`lcmUpto n ≤ e ^ n` fails globally (`lcmUpto 19 = 232792560 > 2.75^19`). -/
theorem o3_lcmUpto_gt_11_div_4_pow_19 : 11 ^ 19 < lcmUpto 19 * 4 ^ 19 := by
  have hle : ([16, 9, 5, 7, 11, 13, 17, 19] : List ℕ).prod ≤ lcmUpto 19 :=
    list_prod_le_lcmUpto_of_check (by decide)
  have hlt : 11 ^ 19 < ([16, 9, 5, 7, 11, 13, 17, 19] : List ℕ).prod * 4 ^ 19 := by decide
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ hle)

/-- Prime-power witness list for `lcmUpto 113` (exact global maximizer of `(lcmUpto n)^(1/n) ≈ 2.8259`). -/
def primePowers113 : List ℕ :=
  [64, 81, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

theorem primePowers113_le_lcmUpto : primePowers113.prod ≤ lcmUpto 113 :=
  list_prod_le_lcmUpto_of_check (by decide)

/-- O3 sharpness witness (`2.8`): `14 ^ 113 < lcmUpto 113 * 5 ^ 113`. -/
theorem o3_lcmUpto_gt_14_div_5_pow_113 : 14 ^ 113 < lcmUpto 113 * 5 ^ 113 := by
  have hlt : 14 ^ 113 < primePowers113.prod * 5 ^ 113 := by decide
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ primePowers113_le_lcmUpto)

/-- O3 sharpness witness (`2.82`, near global peak `2.82588...`):
`282 ^ 113 < lcmUpto 113 * 100 ^ 113`. -/
theorem o3_lcmUpto_gt_282_div_100_pow_113 : 282 ^ 113 < lcmUpto 113 * 100 ^ 113 := by
  have hlt : 282 ^ 113 < primePowers113.prod * 100 ^ 113 := by decide
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ primePowers113_le_lcmUpto)

/-- Negated universal O3 witnesses: bases `5/2`, `11/4`, `14/5`, and `282/100` all fail globally. -/
theorem o3_not_forall_lcmUpto_le_five_half_pow :
    ¬ (∀ n : ℕ, lcmUpto n * 2 ^ n ≤ 5 ^ n) := by
  intro h
  have h11 := h 11
  have hgt := o3_lcmUpto_gt_five_half_pow_eleven
  omega

theorem o3_not_forall_lcmUpto_le_14_div_5_pow :
    ¬ (∀ n : ℕ, lcmUpto n * 5 ^ n ≤ 14 ^ n) := by
  intro h
  have h113 := h 113
  have hgt := o3_lcmUpto_gt_14_div_5_pow_113
  omega

theorem o3_not_forall_lcmUpto_le_282_div_100_pow :
    ¬ (∀ n : ℕ, lcmUpto n * 100 ^ n ≤ 282 ^ n) := by
  intro h
  have h113 := h 113
  have hgt := o3_lcmUpto_gt_282_div_100_pow_113
  omega

/-- O3 lower-bound witness for `cdtRank7Denom`: `10 ^ 59 < cdtRank7Denom 59`, proving that base
`10` fails globally for `cdtRank7Denom n`. -/
theorem o3_cdtRank7Denom_gt_10_pow_59 : 10 ^ 59 < cdtRank7Denom 59 := by
  let L59 : List ℕ := [32, 27, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
  let L29 : List ℕ := [16, 27, 25, 7, 11, 13, 17, 19, 23, 29]
  let L19 : List ℕ := [16, 9, 5, 7, 11, 13, 17, 19]
  let L14 : List ℕ := [8, 9, 5, 7, 11, 13]
  let L11 : List ℕ := [8, 9, 5, 7, 11]
  let L9 : List ℕ := [8, 9, 5, 7]
  have h59 : L59.prod ≤ lcmUpto 59 := list_prod_le_lcmUpto_of_check (by decide)
  have h29 : L29.prod ≤ lcmUpto 29 := list_prod_le_lcmUpto_of_check (by decide)
  have h19 : L19.prod ≤ lcmUpto 19 := list_prod_le_lcmUpto_of_check (by decide)
  have h14 : L14.prod ≤ lcmUpto 14 := list_prod_le_lcmUpto_of_check (by decide)
  have h11 : L11.prod ≤ lcmUpto 11 := list_prod_le_lcmUpto_of_check (by decide)
  have h9 : L9.prod ≤ lcmUpto 9 := list_prod_le_lcmUpto_of_check (by decide)
  have hprod_le : L59.prod * L29.prod * L19.prod * L14.prod * L11.prod * L9.prod ≤
      cdtRank7Denom 59 := by
    unfold cdtRank7Denom
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h59 h29) h19) h14) h11) h9
  have hlt : 10 ^ 59 < L59.prod * L29.prod * L19.prod * L14.prod * L11.prod * L9.prod := by
    decide
  exact lt_of_lt_of_le hlt hprod_le

/-! ## Section 6: Master Constant-Free `C = 1` Hanson & Chebyshev `1852` Package -/

/-- **Master Constant-Free `C = 1` Hanson LCM, CDT §3.3 & Chebyshev `1852` Package:**
Bundles in one theorem:
1. `∀ n, lcmUpto n * 50 ^ n ≤ 149 ^ n` (constant-free `2.98^n`),
2. `∀ n, (lcmUpto n : ℝ) ≤ (149 / 50 : ℝ) ^ n`,
3. `∀ n, lcmUpto n ≤ 3 ^ n` (Hanson `1972` constant-free bound),
4. `∀ n, (lcmUpto n : ℝ) ≤ (3 : ℝ) ^ n`,
5. `∀ n, lcmUpto n * 5 ^ n ≤ 16 ^ n` (`3.2^n`),
6. `∀ n, cdtRank7Denom n ≤ 15 ^ n` (constant-free CDT §3.3 rank-7 bound),
7. `∀ n, chebAlt30 n ∣ lcmUpto n` (Chebyshev `1852` alternating divisibility),
8. `∀ k, chebAlt30 (30 * k) * (16 * k).choose k = (30 * k).choose (15 * k) * (16 * k).choose (10 * k)`. -/
theorem hanson_constant_free_lcm_master_package :
    (∀ n : ℕ, lcmUpto n * 50 ^ n ≤ 149 ^ n) ∧
    (∀ n : ℕ, (lcmUpto n : ℝ) ≤ ((149 : ℝ) / 50) ^ n) ∧
    (∀ n : ℕ, lcmUpto n ≤ 3 ^ n) ∧
    (∀ n : ℕ, (lcmUpto n : ℝ) ≤ (3 : ℝ) ^ n) ∧
    (∀ n : ℕ, lcmUpto n * 5 ^ n ≤ 16 ^ n) ∧
    (∀ n : ℕ, cdtRank7Denom n ≤ 15 ^ n) ∧
    (∀ n : ℕ, chebAlt30 n ∣ lcmUpto n) ∧
    (∀ k : ℕ, chebAlt30 (30 * k) * Nat.choose (16 * k) k =
      Nat.choose (30 * k) (15 * k) * Nat.choose (16 * k) (10 * k)) :=
  ⟨lcmUpto_mul_50_pow_le_149_pow,
    lcmUpto_cast_le_149_div_50_pow,
    lcmUpto_le_three_pow,
    lcmUpto_cast_le_three_pow,
    lcmUpto_mul_5_pow_le_16_pow,
    cdtRank7Denom_le_pow15,
    chebAlt30_dvd_lcmUpto,
    chebAlt30_mul_choose_eq⟩

end PiTower.HansonConstantFreeLcm
