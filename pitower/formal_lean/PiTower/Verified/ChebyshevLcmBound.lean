import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import PiTower.Verified.HolonomyCauchyAndVandermonde

/-!
# Elementary Chebyshev LCM Bound `lcm[1..n] ≤ 4^n` & Unconditional CDT §3.3 Overconvergence
(`PiTower.Verified.ChebyshevLcmBound`)

Clean-room Lean 4 formalization proving the elementary Erdős–Chebyshev bound
`lcmUpto n ≤ 4 ^ n` (and strict `lcmUpto n < 4 ^ n` for `n ≥ 1`) in pure `ℕ` arithmetic, and
deducing the unconditional Prime-Number-Theorem-free exponential upper bound
`cdtRank7Denom n ≤ 32 ^ n < 49 ^ n` for the Calegari–Dimitrov–Tang (`arXiv:2510.04156` §3.3)
rank-7 (`j ≤ 6`) uniform denominator `cdtRank7Denom n = ∏_{i<6} lcm[1..⌊n/(i+1)⌋]`:

1. **Prime-Power Divisibility of `lcm[1..n]` & Kummer Carry Divisibility (`lcmUpto_add_dvd`):**
   - `prime_pow_dvd_lcm_iff`: for prime `p`, `p ^ k ∣ Nat.lcm x y ↔ p ^ k ∣ x ∨ p ^ k ∣ y`.
   - `prime_pow_le_of_dvd_lcmUpto` and `prime_pow_dvd_lcmUpto_iff`: for prime `p` and `k ≥ 1`,
     `p ^ k ∣ lcmUpto n ↔ p ^ k ≤ n`.
   - `prime_dvd_choose_add_of_lt_pow_le`: if `a < p ^ k`, `b < p ^ k`, and `p ^ k ≤ a + b`, the
     base-`p` addition of `a` and `b` has a carry at digit `k`, so `p ∣ (a + b).choose a`.
   - `lcmUpto_add_dvd` and `lcmUpto_add_le`: for all `b ≤ a`,
     `lcmUpto (a + b) ∣ lcmUpto a * (a + b).choose a` and
     `lcmUpto (a + b) ≤ lcmUpto a * (a + b).choose a`.
2. **Elementary Erdős–Chebyshev Bound (`lcmUpto_lt_four_pow` & `lcmUpto_le_four_pow`):**
   - Strong induction splitting `n` into even `2j = j + j` (using `centralBinom_le_four_pow`) and
     odd `2k + 1 = (k + 1) + k` (using `choose_middle_le_pow`) gives `lcmUpto n < 4 ^ n` for all
     `n ≠ 0` and `lcmUpto n ≤ 4 ^ n` for all `n : ℕ`.
3. **Unconditional CDT §3.3 Rank-7 Denominator Bound (`cdtRank7Denom_le_pow32`):**
   - From `lcmUpto m ≤ 4 ^ m` and `60 * ∑_{i<6} ⌊n/(i+1)⌋ ≤ 147 * n`, pure `ℕ` power arithmetic
     yields `(cdtRank7Denom n) ^ 10 ≤ 2 ^ (49 * n) ≤ (32 ^ n) ^ 10`, hence
     `cdtRank7Denom n ≤ 32 ^ n` for all `n : ℕ` without any real-power calculus or PNT input.
   - Wires `d n = cdtRank7Denom n` (`1 ≤ d n ≤ 1 * 32 ^ n`, `32 < 49 = ‖ψ'(0)‖ * 7^2`) directly
     into `HolonomyCauchyAndVandermonde.cauchy_sphere_holonomy_linear_relation` and
     `holonomy_irrational_of_cauchy_sphere_pullback`, eliminating the denominator-growth hypothesis
     from the CDT §3.3 conditional bridge.
4. **O3 Counterexample Witnesses:**
   - `O3_lcmUpto_three_gt_two_pow_two` (`lcmUpto 3 = 6 > 2^2`),
     `O3_lcmUpto_not_le_two_pow_pred`, and `O3_lcmUpto_not_le_two_pow` (`lcmUpto 5 = 60 > 2^5`).
-/

namespace PiTower.ChebyshevLcmBound

open Finset
open scoped Polynomial
open PiTower.ArcsinDenominatorAndS6
open PiTower.HolonomyCauchyAndVandermonde
open PiTower.HolonomyPullbackEngine
open PiTower.BorelDworkRationality

/-! ## Section 1: Prime-Power Characterization of `lcmUpto` & Kummer Carry Divisibility -/

/-- A prime power divides `Nat.lcm x y` if and only if it divides `x` or `y`. -/
theorem prime_pow_dvd_lcm_iff {p k x y : ℕ} (hp : p.Prime) :
    p ^ k ∣ Nat.lcm x y ↔ p ^ k ∣ x ∨ p ^ k ∣ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hx hy),
    Nat.factorization_lcm hx hy, Finsupp.sup_apply, le_max_iff,
    ← hp.pow_dvd_iff_le_factorization hx, ← hp.pow_dvd_iff_le_factorization hy]

/-- If a positive power of a prime `p` divides `s.lcm f`, then it divides `f x` for some `x ∈ s`. -/
theorem exists_mem_dvd_of_prime_pow_dvd_finset_lcm {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℕ} {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ s.lcm f) : ∃ x ∈ s, p ^ k ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at hdvd
    have h1 : p ^ k ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    have h2 : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  | @insert a s _ ih =>
    rw [Finset.lcm_insert] at hdvd
    change p ^ k ∣ Nat.lcm (f a) (s.lcm f) at hdvd
    rw [prime_pow_dvd_lcm_iff hp] at hdvd
    rcases hdvd with hfa | hs
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨x, hxs, hfx⟩ := ih hs
      exact ⟨x, Finset.mem_insert_of_mem hxs, hfx⟩

/-- Every positive prime power dividing `lcmUpto n` is at most `n`. -/
theorem prime_pow_le_of_dvd_lcmUpto {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ lcmUpto n) : p ^ k ≤ n := by
  unfold lcmUpto at hdvd
  obtain ⟨m, hm, hmdvd⟩ := exists_mem_dvd_of_prime_pow_dvd_finset_lcm hp hk hdvd
  rw [Finset.mem_Icc] at hm
  simp only [id] at hmdvd
  exact (Nat.le_of_dvd hm.1 hmdvd).trans hm.2

/-- Exact prime-power divisibility characterization for `lcmUpto n`:
for any prime `p` and `k ≥ 1`, `p ^ k ∣ lcmUpto n ↔ p ^ k ≤ n`. -/
theorem prime_pow_dvd_lcmUpto_iff {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k ∣ lcmUpto n ↔ p ^ k ≤ n := by
  refine ⟨prime_pow_le_of_dvd_lcmUpto hp hk, fun hle => ?_⟩
  exact dvd_lcmUpto_of_le (Nat.one_le_pow k p hp.pos) hle

/-- Kummer carry lemma at digit `k`: if `p` is prime, `1 ≤ k`, `a < p ^ k`, `b < p ^ k`, and
`p ^ k ≤ a + b`, then `p ∣ (a + b).choose a`. -/
theorem prime_dvd_choose_add_of_lt_pow_le {p k a b : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (ha : a < p ^ k) (hb : b < p ^ k) (hsum : p ^ k ≤ a + b) :
    p ∣ (a + b).choose a := by
  rw [add_comm a b]
  have hsum' : p ^ k ≤ b + a := by omega
  have hlog : k ≤ Nat.log p (b + a) := Nat.le_log_of_pow_le hp.one_lt hsum'
  have hmem : k ∈ Finset.filter (fun i => p ^ i ≤ a % p ^ i + b % p ^ i)
      (Finset.Ico 1 (Nat.log p (b + a) + 1)) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hk, Nat.lt_succ_of_le hlog⟩, ?_⟩
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact hsum
  have hpos : 0 < ((b + a).choose a).factorization p := by
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    exact Finset.card_pos.mpr ⟨k, hmem⟩
  exact Nat.dvd_of_factorization_pos hpos.ne'

/-- **Fundamental Binomial LCM Stepping Divisibility:**
For all `a, b : ℕ` with `b ≤ a`, `lcmUpto (a + b) ∣ lcmUpto a * (a + b).choose a`. -/
theorem lcmUpto_add_dvd {a b : ℕ} (hba : b ≤ a) :
    lcmUpto (a + b) ∣ lcmUpto a * (a + b).choose a := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hdvd
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hpk_le : p ^ k ≤ a + b := prime_pow_le_of_dvd_lcmUpto hp hk hdvd
  by_cases hle : p ^ k ≤ a
  · exact dvd_mul_of_dvd_left (dvd_lcmUpto_of_le (Nat.one_le_pow k p hp.pos) hle) _
  · replace hle : a < p ^ k := Nat.lt_of_not_le hle
    have hpk1_le : p ^ (k - 1) ≤ a := by
      have hpow : p ^ k = p * p ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      have hp2 : 2 * p ^ (k - 1) ≤ p * p ^ (k - 1) :=
        Nat.mul_le_mul_right (p ^ (k - 1)) hp.two_le
      omega
    have hdvd_lcm : p ^ (k - 1) ∣ lcmUpto a :=
      dvd_lcmUpto_of_le (Nat.one_le_pow (k - 1) p hp.pos) hpk1_le
    have hdvd_choose : p ∣ (a + b).choose a :=
      prime_dvd_choose_add_of_lt_pow_le hp hk hle (lt_of_le_of_lt hba hle) hpk_le
    have hmul : p ^ (k - 1) * p ∣ lcmUpto a * (a + b).choose a :=
      mul_dvd_mul hdvd_lcm hdvd_choose
    rwa [← pow_succ, Nat.sub_add_cancel hk] at hmul

/-- Inequality form of `lcmUpto_add_dvd`: for `b ≤ a`,
`lcmUpto (a + b) ≤ lcmUpto a * (a + b).choose a`. -/
theorem lcmUpto_add_le {a b : ℕ} (hba : b ≤ a) :
    lcmUpto (a + b) ≤ lcmUpto a * (a + b).choose a :=
  Nat.le_of_dvd
    (Nat.mul_pos (lcmUpto_pos a) (Nat.choose_pos (Nat.le_add_right a b)))
    (lcmUpto_add_dvd hba)

/-! ## Section 2: Elementary Erdős–Chebyshev Bound `lcm[1..n] ≤ 4^n` -/

@[simp] theorem lcmUpto_zero : lcmUpto 0 = 1 := by decide
@[simp] theorem lcmUpto_one : lcmUpto 1 = 1 := by decide
@[simp] theorem lcmUpto_two : lcmUpto 2 = 2 := by decide
@[simp] theorem lcmUpto_three : lcmUpto 3 = 6 := by decide
@[simp] theorem lcmUpto_four : lcmUpto 4 = 12 := by decide
@[simp] theorem lcmUpto_five : lcmUpto 5 = 60 := by decide

/-- **Strict Elementary Erdős–Chebyshev Bound:**
For every `n ≠ 0`, `lcmUpto n < 4 ^ n`. -/
theorem lcmUpto_lt_four_pow (n : ℕ) (hn : n ≠ 0) : lcmUpto n < 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    rcases n with _ | m
    · contradiction
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · decide
      · calc lcmUpto (k + k + 1)
            = lcmUpto ((k + 1) + k) := by rw [add_right_comm]
          _ ≤ lcmUpto (k + 1) * ((k + 1) + k).choose (k + 1) := lcmUpto_add_le (Nat.le_succ k)
          _ = lcmUpto (k + 1) * (2 * k + 1).choose k := by
              rw [Nat.choose_symm_add, two_mul, add_right_comm]
          _ < 4 ^ (k + 1) * 4 ^ k :=
              Nat.mul_lt_mul_of_lt_of_le
                (ihn (k + 1) (by omega) (by omega))
                (Nat.choose_middle_le_pow k)
                (by positivity)
          _ = 4 ^ (k + k + 1) := by rw [← pow_add, add_right_comm]
    · have h2k2 : 2 * k + 1 + 1 = (k + 1) + (k + 1) := by omega
      rw [h2k2]
      calc lcmUpto ((k + 1) + (k + 1))
          ≤ lcmUpto (k + 1) * ((k + 1) + (k + 1)).choose (k + 1) := lcmUpto_add_le le_rfl
        _ = lcmUpto (k + 1) * (k + 1).centralBinom := by
            rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
        _ < 4 ^ (k + 1) * 4 ^ (k + 1) :=
            Nat.mul_lt_mul_of_lt_of_le
              (ihn (k + 1) (by omega) (by omega))
              (Nat.centralBinom_le_four_pow (k + 1))
              (by positivity)
        _ = 4 ^ ((k + 1) + (k + 1)) := by rw [← pow_add]

/-- **Elementary Erdős–Chebyshev Bound (`lcm[1..n] ≤ 4^n`):**
For every `n : ℕ`, `lcmUpto n ≤ 4 ^ n`. -/
theorem lcmUpto_le_four_pow (n : ℕ) : lcmUpto n ≤ 4 ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · exact (lcmUpto_lt_four_pow n hn).le

/-- Half-row Pascal doubling bound for central binomial coefficients:
`(2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k ≤ 2 * 4 ^ k`. -/
theorem choose_two_mul_succ_le_two_mul_four_pow (k : ℕ) :
    (2 * k + 2).choose (k + 1) ≤ 2 * 4 ^ k := by
  have h1 : (2 * k + 2).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
    Nat.choose_succ_succ (2 * k + 1) k
  have h2 : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rwa [show 2 * k + 1 - k = k + 1 by omega] at h
  have h3 : (2 * k + 1).choose k ≤ 4 ^ k := Nat.choose_middle_le_pow k
  omega

/-- **Sharpened Elementary Erdős–Chebyshev Bound (`lcm[1..n] ≤ 4^(n - 1)` for `n ≥ 1`):**
For every `n ≥ 1`, `lcmUpto n ≤ 4 ^ (n - 1)`. -/
theorem lcmUpto_le_four_pow_pred (n : ℕ) (hn : 1 ≤ n) : lcmUpto n ≤ 4 ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    rcases n with _ | m
    · omega
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · decide
      · calc lcmUpto (k + k + 1)
            = lcmUpto ((k + 1) + k) := by rw [add_right_comm]
          _ ≤ lcmUpto (k + 1) * ((k + 1) + k).choose (k + 1) := lcmUpto_add_le (Nat.le_succ k)
          _ = lcmUpto (k + 1) * (2 * k + 1).choose k := by
              rw [Nat.choose_symm_add, two_mul, add_right_comm]
          _ ≤ 4 ^ k * 4 ^ k :=
              Nat.mul_le_mul
                (ihn (k + 1) (by omega) (by omega))
                (Nat.choose_middle_le_pow k)
          _ = 4 ^ (k + k + 1 - 1) := by
              rw [← pow_add]
              congr 1
    · have h2k2 : 2 * k + 1 + 1 = (k + 1) + (k + 1) := by omega
      rw [h2k2]
      calc lcmUpto ((k + 1) + (k + 1))
          ≤ lcmUpto (k + 1) * ((k + 1) + (k + 1)).choose (k + 1) := lcmUpto_add_le le_rfl
        _ = lcmUpto (k + 1) * (2 * k + 2).choose (k + 1) := by
            rw [show (k + 1) + (k + 1) = 2 * k + 2 by omega]
        _ ≤ 4 ^ k * (2 * 4 ^ k) :=
            Nat.mul_le_mul
              (ihn (k + 1) (by omega) (by omega))
              (choose_two_mul_succ_le_two_mul_four_pow k)
        _ = 2 * 4 ^ (2 * k) := by
            rw [show 4 ^ k * (2 * 4 ^ k) = 2 * (4 ^ k * 4 ^ k) by ring, ← pow_add, ← two_mul]
        _ ≤ 4 * 4 ^ (2 * k) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 ^ ((k + 1) + (k + 1) - 1) := by
            rw [← pow_succ']
            congr 1
            omega

/-! ## Section 3: Unconditional CDT §3.3 Rank-7 Denominator Bound (`cdtRank7Denom n ≤ 32^n`) -/

/-- `cdtRank7Denom n` is bounded above by `4 ^ (∑_{i<6} ⌊n / (i + 1)⌋)`. -/
theorem cdtRank7Denom_le_four_pow_sum (n : ℕ) :
    cdtRank7Denom n ≤ 4 ^ (∑ i ∈ Finset.range 6, (n / (i + 1))) := by
  unfold cdtRank7Denom
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => lcmUpto_le_four_pow (n / (i + 1))

/-- Exact `ℕ`-arithmetic harmonic floor inequality scaled by `lcm(1..6) = 60`:
`60 * ∑_{i<6} ⌊n / (i + 1)⌋ ≤ 147 * n` (since `60 * (1 + 1/2 + 1/3 + 1/4 + 1/5 + 1/6) = 147`). -/
theorem sixty_mul_sum_div_range_six_le (n : ℕ) :
    60 * (∑ i ∈ Finset.range 6, (n / (i + 1))) ≤ 147 * n := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  omega

/-- Sharp `10`-th power `2`-adic bound on `cdtRank7Denom n`:
`(cdtRank7Denom n) ^ 10 ≤ 2 ^ (49 * n)` (corresponding to `4 ^ ((49 / 20) n) = 2 ^ ((49 / 10) n)`). -/
theorem cdtRank7Denom_pow_ten_le (n : ℕ) :
    (cdtRank7Denom n) ^ 10 ≤ 2 ^ (49 * n) := by
  rw [← Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)]
  have h1 : ((cdtRank7Denom n) ^ 10) ^ 6 = (cdtRank7Denom n) ^ 60 := by rw [← pow_mul]
  have h2 : (2 ^ (49 * n)) ^ 6 = 4 ^ (147 * n) := by
    calc (2 ^ (49 * n)) ^ 6 = 2 ^ (2 * (147 * n)) := by rw [← pow_mul]; ring_nf
      _ = (2 ^ 2) ^ (147 * n) := by rw [pow_mul]
      _ = 4 ^ (147 * n) := by norm_num
  rw [h1, h2]
  calc (cdtRank7Denom n) ^ 60
      ≤ (4 ^ (∑ i ∈ Finset.range 6, (n / (i + 1)))) ^ 60 :=
        Nat.pow_le_pow_left (cdtRank7Denom_le_four_pow_sum n) 60
    _ = 4 ^ (60 * (∑ i ∈ Finset.range 6, (n / (i + 1)))) := by
        rw [← pow_mul, mul_comm]
    _ ≤ 4 ^ (147 * n) :=
        Nat.pow_le_pow_right (by decide) (sixty_mul_sum_div_range_six_le n)

/-- **Unconditional CDT §3.3 Rank-7 Denominator Bound (`cdtRank7Denom n ≤ 32^n`):**
For every `n : ℕ`, `cdtRank7Denom n ≤ 32 ^ n`. -/
theorem cdtRank7Denom_le_pow32 (n : ℕ) : cdtRank7Denom n ≤ 32 ^ n := by
  rw [← Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)]
  calc (cdtRank7Denom n) ^ 10
      ≤ 2 ^ (49 * n) := cdtRank7Denom_pow_ten_le n
    _ ≤ 2 ^ (50 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2 ^ 5) ^ (n * 10) := by rw [← pow_mul]; ring_nf
    _ = (32 ^ n) ^ 10 := by rw [pow_mul]; norm_num

/-- Real-cast form of `cdtRank7Denom_le_pow32`: `(cdtRank7Denom n : ℝ) ≤ (32 : ℝ) ^ n`. -/
theorem cdtRank7Denom_cast_le_pow32 (n : ℕ) :
    (cdtRank7Denom n : ℝ) ≤ (32 : ℝ) ^ n := by
  exact_mod_cast cdtRank7Denom_le_pow32 n

/-- Unit-prefactor exponential growth form `(cdtRank7Denom n : ℝ) ≤ 1 * (32 : ℝ) ^ n` matching
`cauchy_sphere_holonomy_linear_relation`. -/
theorem cdtRank7Denom_cast_le_one_mul_pow32 (n : ℕ) :
    (cdtRank7Denom n : ℝ) ≤ 1 * (32 : ℝ) ^ n := by
  simpa using cdtRank7Denom_cast_le_pow32 n

/-- Every `cdtRank7Denom n` is at least `1`. -/
theorem one_le_cdtRank7Denom (n : ℕ) : 1 ≤ cdtRank7Denom n :=
  cdtRank7Denom_pos n

/-! ## Section 4: Unconditional CDT §3.3 Overconvergence & PNT-Free Holonomy Bridge -/

/-- Strict overconvergence of the elementary Chebyshev rate `D = 32` inside CDT's effective radius
`‖ψ'(0)‖ * 7^2 = 49`: `(32 : ℝ) < ‖deriv psiPi 0‖ * 7^2`. -/
theorem cdt_chebyshev_overconvergence_psi :
    (32 : ℝ) < ‖deriv PiTower.CalegariDimitrovTangPi.psiPi 0‖ * (7 : ℝ) ^ (2 : ℕ) := by
  rw [PiTower.CalegariDimitrovTangPi.deriv_psiPi_zero, norm_one, one_mul]
  norm_num

/-- Strictly positive CDT §3.3 holonomy denominator slope `0 < 2 * log 7 - log 32`
achieved purely from the elementary Chebyshev bound `lcm[1..n] ≤ 4^n` without PNT. -/
theorem cdt_chebyshev_slope_pos_at_k6_R7 :
    (0 : ℝ) < 2 * Real.log 7 - Real.log 32 := by
  have hlt : Real.log (32 : ℝ) < Real.log ((7 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hlt
  norm_num at hlt
  linarith

/-- Explicit cutoff evaluation at the PNT-free Chebyshev parameters
`(R_eff = 7^2 = 49, D = 32, C = 1, M = 1, N₀ = 0)`: `denomCutoff (7^2) 32 1 1 0 = 1`. -/
theorem denomCutoff_cdt_chebyshev_unit :
    denomCutoff ((7 : ℝ) ^ (2 : ℕ)) 32 1 1 0 = 1 := by
  unfold denomCutoff
  simp

/-- **Master Unconditional CDT §3.3 Chebyshev Overconvergence Package:**
Bundles in one theorem:
1. `1 ≤ cdtRank7Denom n` for all `n : ℕ`,
2. Uniform `S6` denominator clearing `cdtRank7Denom n * coeff n (Bser ^ j) ∈ ℤ` for all `j < 7`,
3. Exact `ℕ` exponential bound `cdtRank7Denom n ≤ 32 ^ n` (and `(cdtRank7Denom n)^10 ≤ 2^(49n)`),
4. Strict overconvergence `(32 : ℝ) < ‖deriv psiPi 0‖ * 7^2` (`32 < 49`), and
5. Positive holonomy slope `0 < 2 * log 7 - log 32`. -/
theorem cdtRank7_chebyshev_overconvergent :
    (∀ n : ℕ, 1 ≤ cdtRank7Denom n) ∧
    (∀ (j : Fin 7) (n : ℕ), ∃ z : ℤ,
      (cdtRank7Denom n : ℚ) *
        PowerSeries.coeff n (PiTower.ArcsinDenominatorAndS6.Bser ^ (j : ℕ)) = (z : ℚ)) ∧
    (∀ n : ℕ, (cdtRank7Denom n) ^ 10 ≤ 2 ^ (49 * n)) ∧
    (∀ n : ℕ, cdtRank7Denom n ≤ 32 ^ n) ∧
    (∀ n : ℕ, (cdtRank7Denom n : ℝ) ≤ 1 * (32 : ℝ) ^ n) ∧
    (32 : ℝ) < ‖deriv PiTower.CalegariDimitrovTangPi.psiPi 0‖ * (7 : ℝ) ^ (2 : ℕ) ∧
    (0 : ℝ) < 2 * Real.log 7 - Real.log 32 :=
  ⟨one_le_cdtRank7Denom, cdt_rank7_S6_uniform_denominator, cdtRank7Denom_pow_ten_le,
    cdtRank7Denom_le_pow32, cdtRank7Denom_cast_le_one_mul_pow32,
    cdt_chebyshev_overconvergence_psi, cdt_chebyshev_slope_pos_at_k6_R7⟩

/-- **Unconditional-Denominator Cauchy-Sphere Holonomy Linear Relation for `cdtRank7Denom`:**
For any preconnected `U ∋ 0`, uniformizer `φ` (`φ 0 = 0`, `32 < ‖φ' 0‖ * R`), nonvanishing
weight `Φ`, and 7 analytic functions `f : Fin 7 → ℂ → ℂ` on `U` whose combination
`F = ∑_{j<7} P_j f_j` has `cdtRank7Denom n`-integral Taylor coefficients at `0` and vanishes to
order `K₀ ≥ denomCutoff (‖φ' 0‖ * R) 32 1 (M / ‖Φ 0‖) 0`, if the pullback extension `G_ext` is
`DiffContOnCl` on `ball 0 R` and bounded by `M` on `sphere 0 R`, then `∑_{j<7} P_j f_j = 0` on `U`.
Both `1 ≤ cdtRank7Denom n` and `(cdtRank7Denom n : ℝ) ≤ 1 * 32^n` are discharged unconditionally. -/
theorem cdt_rank7_holonomy_linear_relation_chebyshev {K₀ : ℕ}
    {P : Fin 7 → ℂ[X]} {f : Fin 7 → ℂ → ℂ} {φ Φ G_ext : ℂ → ℂ}
    {R M : ℝ} {U : Set ℂ}
    (hfU : ∀ j : Fin 7, AnalyticOnNhd ℂ (f j) U)
    (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (hDR : (32 : ℝ) < ‖deriv φ 0‖ * R) (hM : 0 < M)
    (hK₀ : denomCutoff (‖deriv φ 0‖ * R) 32 1 (M / ‖Φ 0‖) 0 ≤ K₀)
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
  cauchy_sphere_holonomy_linear_relation (d := cdtRank7Denom) (D := 32) (C := 1)
    hfU hU_conn h0U hφ hΦ hφ0 hΦ0 hdφ0 hR (by norm_num) hDR one_pos hM hK₀
    hG_eq hG_diff hG_sphere (fun n _ => one_le_cdtRank7Denom n)
    (fun n _ => cdtRank7Denom_cast_le_one_mul_pow32 n) hF_int hjet

/-- **PNT-Free CDT §3.3 Conditional Holonomy Bridge (`d n = cdtRank7Denom n`, `D = 32`, `C = 1`):**
Compared to `HolonomyCauchyAndVandermonde.cdt_pi_holonomy_contradiction_of_pullback_integrality`,
the denominator sequence `d n` is fixed to the concrete `S6` denominator `cdtRank7Denom n` and its
positivity `1 ≤ cdtRank7Denom n`, exponential growth `(cdtRank7Denom n : ℝ) ≤ 1 * 32^n`, and
overconvergence `32 < ‖ψ'(0)‖ * 7^2 = 49` are all unconditionally discharged from the elementary
Chebyshev bound `lcmUpto_le_four_pow` (tag: `restatement (conditional)`, zero unconditional credit
since `hindep` and `haux` remain explicit parameters). -/
theorem cdt_pi_holonomy_contradiction_chebyshev {U : Set ℂ} {H Φ : ℂ → ℂ}
    (hHU : AnalyticOnNhd ℂ H U) (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 ≠ 0)
    (hindep : ∀ P : Fin 7 → ℂ[X],
      (∀ w ∈ U, ∑ j : Fin 7, (P j).eval w * H w ^ (j : ℕ) = 0) → ∀ j, P j = 0)
    (haux : ∀ q : ℕ, 0 < q →
      ∃ (P : Fin 7 → ℂ[X]) (G : ℂ → ℂ) (M : ℝ) (K₀ : ℕ),
        (∃ j, P j ≠ 0) ∧ 0 < M ∧
        denomCutoff ((7 : ℝ) ^ (2 : ℕ)) 32 1 (M / ‖Φ 0‖) 0 ≤ K₀ ∧
        G =ᶠ[nhds (0 : ℂ)]
          (fun z : ℂ => Φ z * ∑ j : Fin 7,
            (P j).eval (PiTower.CalegariDimitrovTangPi.psiPi z) *
              H (PiTower.CalegariDimitrovTangPi.psiPi z) ^ (j : ℕ)) ∧
        DiffContOnCl ℂ G (Metric.ball (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ))) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ)), ‖G z‖ ≤ M) ∧
        (∀ n : ℕ, n < K₀ → iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w * H w ^ (j : ℕ)) 0 = 0) ∧
        (∀ p : ℤ, Real.pi = (p : ℝ) / (q : ℝ) → ∀ n : ℕ, ∃ a : ℤ,
          (cdtRank7Denom n : ℂ) * (iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w * H w ^ (j : ℕ)) 0 /
              (n.factorial : ℂ)) = (a : ℂ))) :
    Irrational Real.pi := by
  have hReff : ‖deriv PiTower.CalegariDimitrovTangPi.psiPi 0‖ * (7 : ℝ) ^ (2 : ℕ) =
      (7 : ℝ) ^ (2 : ℕ) := by
    rw [PiTower.CalegariDimitrovTangPi.deriv_psiPi_zero, norm_one, one_mul]
  refine holonomy_irrational_of_cauchy_sphere_pullback (R := (7 : ℝ) ^ (2 : ℕ)) (D := 32)
    hHU hU_conn h0U psiPi_analyticAt PiTower.CalegariDimitrovTangPi.psiPi_zero
    (by rw [PiTower.CalegariDimitrovTangPi.deriv_psiPi_zero]; exact one_ne_zero)
    hΦ hΦ0 (by positivity) (by norm_num) cdt_chebyshev_overconvergence_psi hindep ?_
  intro q hq
  obtain ⟨P, G, M, K₀, hPne, hM, hK₀, hG_eq, hG_diff, hG_sphere, hjet, hF_int⟩ := haux q hq
  exact ⟨P, G, cdtRank7Denom, 1, M, K₀, hPne, one_pos, hM, by rwa [hReff], hG_eq, hG_diff,
    hG_sphere, fun n _ => one_le_cdtRank7Denom n,
    fun n _ => cdtRank7Denom_cast_le_one_mul_pow32 n, hjet, hF_int⟩

/-! ## Section 5: O3 True-Negative & Base-Necessity Witnesses -/

/-- O3 witness at `n = 3`: `lcmUpto 3 = 6 > 4 = 2 ^ 2`, showing `lcmUpto n ≤ 2 ^ (n - 1)` fails. -/
theorem O3_lcmUpto_three_gt_two_pow_two : 2 ^ (3 - 1) < lcmUpto 3 := by
  decide

/-- O3 base-necessity witness: `∀ n ≥ 1, lcmUpto n ≤ 2 ^ (n - 1)` is false (`n = 3`). -/
theorem O3_lcmUpto_not_le_two_pow_pred : ¬ (∀ n : ℕ, 1 ≤ n → lcmUpto n ≤ 2 ^ (n - 1)) := by
  intro h
  have h3 := h 3 (by decide)
  have hgt := O3_lcmUpto_three_gt_two_pow_two
  omega

/-- O3 base-necessity witness: `∀ n : ℕ, lcmUpto n ≤ 2 ^ n` is false (`lcmUpto 5 = 60 > 32 = 2^5`). -/
theorem O3_lcmUpto_not_le_two_pow : ¬ (∀ n : ℕ, lcmUpto n ≤ 2 ^ n) := by
  intro h
  have h5 := h 5
  revert h5
  decide

end PiTower.ChebyshevLcmBound
