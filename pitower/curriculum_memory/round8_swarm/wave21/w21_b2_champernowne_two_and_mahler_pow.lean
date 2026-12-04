import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Coprime.Basic
import PiTower.Verified.Round8ChampernowneTranscendence
import PiTower.Verified.Round8RidoutPrimePower
import PiTower.Verified.Round8RidoutTwoSidedCore
import PiTower.Verified.Round8RothTheorem

/-
# Transcendence of Binary Champernowne `C_2`, All Bases `b ≥ 2`, and Mahler's 1957 Integer-Distance Theorem

This staging module establishes:
1. `reduce_prime_pow_mul_frac`: fraction reduction for denominators of the form `ℓ ^ D * w`
   with prime `ℓ` and positive integer cofactor `w`.
2. `transcendental_champernowne_two`: unconditional transcendence of the binary Champernowne
   constant `champernowne 2` via `ridout_two_sided_core` and Roth's theorem.
3. `transcendental_champernowne_all_bases`: unconditional transcendence of `champernowne b`
   for every integer base `b ≥ 2`.
4. `mahler_prime_rational_pow` and `mahler_three_halves_pow`: Mahler's 1957 integer-distance
   lower bound `exp (-ε * n) < |(r / s) ^ n - m|` for primes `r > s ≥ 2` and `(3 / 2) ^ n`.
5. O3 specification controls for `(2 / 3) ^ n`, integer powers `3 ^ n`, and binary digits of `C_2`.
-/

namespace PiTower.Staging.W21B2ChampernowneTwoAndMahlerPow

noncomputable section

open PiTower.Round8ChampernowneTranscendence
open PiTower.Round8RidoutPrimePower
open PiTower.Round8RidoutTwoSidedCore
open PiTower.Round8RothTheorem

/- Section 1: Gate — Prime-Power + Cofactor Fraction Reduction -/

/-- Reduce `p / (ℓ ^ D * w)` to coprime `p' / (v * ℓ ^ m)` with `1 ≤ v`, `v ∣ w`, and `m ≤ D`. -/
theorem reduce_prime_pow_mul_frac
    (ℓ : ℕ) (hℓ : ℓ.Prime) (p : ℤ) (D w : ℕ) (hw : 1 ≤ w) :
    ∃ (p' : ℤ) (v m : ℕ), 1 ≤ v ∧ v ∣ w ∧ m ≤ D ∧
      IsCoprime p' ((v * ℓ ^ m : ℕ) : ℤ) ∧
      (p : ℝ) / ((ℓ ^ D * w : ℕ) : ℝ) = (p' : ℝ) / ((v * ℓ ^ m : ℕ) : ℝ) := by
  let Q : ℕ := ℓ ^ D * w
  let g : ℕ := Nat.gcd p.natAbs Q
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.pow_pos hℓ.pos) (by omega)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs hQ_pos
  have hg_dvd_p : (g : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left p.natAbs Q)
  obtain ⟨p', hp'⟩ := hg_dvd_p
  have hg_dvd_Q : g ∣ ℓ ^ D * w := Nat.gcd_dvd_right p.natAbs Q
  obtain ⟨g₁, g₂, hg₁_dvd, hg₂_dvd, hg_eq⟩ := Nat.dvd_mul.mp hg_dvd_Q
  obtain ⟨j, hj_le, hg₁_eq⟩ := (Nat.dvd_prime_pow hℓ).mp hg₁_dvd
  obtain ⟨v, hw_eq⟩ := hg₂_dvd
  have hv_pos : 1 ≤ v := by
    by_contra hv0
    have hv_zero : v = 0 := by omega
    rw [hv_zero, mul_zero] at hw_eq
    omega
  have hv_dvd : v ∣ w := ⟨g₂, by rw [hw_eq, mul_comm]⟩
  let m : ℕ := D - j
  have hm_le : m ≤ D := Nat.sub_le D j
  have hℓ_split : ℓ ^ D = ℓ ^ j * ℓ ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hj_le]
  have hQ_eq : Q = g * (v * ℓ ^ m) := by
    calc
      Q = ℓ ^ D * w := rfl
      _ = (ℓ ^ j * ℓ ^ m) * (g₂ * v) := by rw [hℓ_split, hw_eq]
      _ = (g₁ * g₂) * (v * ℓ ^ m) := by rw [hg₁_eq]; ring
      _ = g * (v * ℓ ^ m) := by rw [← hg_eq]
  have hp_abs : p.natAbs = g * p'.natAbs := by
    have h := congr_arg Int.natAbs hp'
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hgcd_eq : g * 1 = g * Nat.gcd p'.natAbs (v * ℓ ^ m) := by
    calc
      g * 1 = g := Nat.mul_one g
      _ = Nat.gcd p.natAbs Q := rfl
      _ = Nat.gcd (g * p'.natAbs) (g * (v * ℓ ^ m)) := by rw [hp_abs, hQ_eq]
      _ = g * Nat.gcd p'.natAbs (v * ℓ ^ m) := Nat.gcd_mul_left g p'.natAbs (v * ℓ ^ m)
  have hcop_nat : Nat.Coprime p'.natAbs (v * ℓ ^ m) :=
    (Nat.eq_of_mul_eq_mul_left hg_pos hgcd_eq).symm
  have hcop : IsCoprime p' ((v * ℓ ^ m : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop_nat
  have hfrac : (p : ℝ) / ((ℓ ^ D * w : ℕ) : ℝ) = (p' : ℝ) / ((v * ℓ ^ m : ℕ) : ℝ) := by
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    change (p : ℝ) / (Q : ℝ) = (p' : ℝ) / ((v * ℓ ^ m : ℕ) : ℝ)
    rw [hp', hQ_eq]
    push_cast
    exact mul_div_mul_left (p' : ℝ) ((v : ℝ) * (ℓ : ℝ) ^ m) hg_ne
  exact ⟨p', v, m, hv_pos, hv_dvd, hm_le, hcop, hfrac⟩

/- Section 2: Transcendence of Binary Champernowne `C_2` and All Bases `b ≥ 2` -/

private lemma champernowne_two_pos : 0 < champernowne 2 := by
  have hb : 2 ≤ 2 := le_rfl
  rw [champernowne_eq_tsum 2]
  exact lt_of_lt_of_le (champTerm_pos hb 0)
    ((summable_champTerm hb).le_tsum 0 fun j _ => (champTerm_pos hb j).le)

private lemma two_pow_succ_sub_self (k : ℕ) : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
  rw [pow_succ']
  omega

private lemma prefixDigits_two_ge_linear_mul_pow (k : ℕ) :
    (k + 1) * 2 ^ k ≤ prefixDigits 2 (k + 1) := by
  rw [prefixDigits_succ le_rfl k, two_pow_succ_sub_self k]
  exact Nat.le_add_left _ _

private lemma linear_bound_two_pow_mul (n : ℕ) :
    24 * (n + 6) + 26 ≤ (n + 7) * 2 ^ (n + 6) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 64 ≤ 2 ^ (n + 6) := by
      have : 2 ^ 6 ≤ 2 ^ (n + 6) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    rw [show n + 1 + 6 = (n + 6) + 1 by omega, pow_succ']
    nlinarith

private lemma prefixDigits_two_ge_24 (k : ℕ) (hk : 6 ≤ k) :
    24 * k + 26 ≤ prefixDigits 2 (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (linear_bound_two_pow_mul n).trans (prefixDigits_two_ge_linear_mul_pow (n + 6))

private lemma linear_bound_two_pow_sub_one (n : ℕ) :
    6 * (n + 6) + 10 ≤ 2 * (2 ^ (n + 7) - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow1 : 1 ≤ 2 ^ (n + 7) := Nat.one_le_pow _ _ (by omega)
    have hpow64 : 128 ≤ 2 ^ (n + 7) := by
      have : 2 ^ 7 ≤ 2 ^ (n + 7) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    rw [show n + 1 + 7 = (n + 7) + 1 by omega, pow_succ']
    omega

private lemma prefixDigits_two_twice_ge (k : ℕ) (hk : 6 ≤ k) :
    3 * prefixDigits 2 k + 6 * k + 10 ≤ 2 * prefixDigits 2 (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hrec := prefixDigits_recurrence le_rfl (n + 6)
  rw [show n + 6 + 1 = n + 7 by omega] at hrec ⊢
  have hlin := linear_bound_two_pow_sub_one n
  omega

/-- Unconditional transcendence of the binary Champernowne constant `C_2`. -/
theorem transcendental_champernowne_two :
    Transcendental ℚ (champernowne 2) := by
  intro hAlg
  have hα0 : champernowne 2 ≠ 0 := champernowne_two_pos.ne'
  let S_roth : Set (ℤ × ℕ) :=
    {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * ((1 : ℕ) : ℤ) ^ l ∧ |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (1 : ℝ)) ∧
      (∃ v k : ℕ, x.2 = v * 1 ^ k ∧ (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (1 : ℝ)) ∧
      |champernowne 2 - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(3 : ℝ))}
  let S_ridout : Set (ℤ × ℕ) :=
    {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * ((1 : ℕ) : ℤ) ^ l ∧ |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (1 : ℝ)) ∧
      (∃ v k : ℕ, x.2 = v * 2 ^ k ∧ (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (1 / 4 : ℝ)) ∧
      |champernowne 2 - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(3 / 2 : ℝ))}
  have hS_roth_fin : S_roth.Finite :=
    ridout_two_sided_core (champernowne 2) hAlg hα0 1 1 le_rfl le_rfl 1 1 1 3
      (by norm_num) le_rfl (by norm_num) le_rfl le_rfl (by norm_num)
  have hS_ridout_fin : S_ridout.Finite :=
    ridout_two_sided_core (champernowne 2) hAlg hα0 1 2 le_rfl (by omega) 1 (1 / 4) 1 (3 / 2)
      (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
  let idxBound : ℤ × ℕ → ℕ := fun x => Nat.ceil (3 / |champernowne 2 - (x.1 : ℝ) / (x.2 : ℝ)|)
  obtain ⟨K, hK⟩ := (hS_roth_fin.union hS_ridout_fin).image idxBound |>.bddAbove
  let k : ℕ := max 6 (K + 1)
  have hk6 : 6 ≤ k := le_max_left _ _
  have hw_pos : 1 ≤ (2 ^ (k + 1) - 1) ^ 2 := by
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ k + 1)
      simpa using this
    exact Nat.one_le_pow 2 _ (by omega)
  obtain ⟨p', v, m, hv_pos, hv_dvd, hm_le, hcop, hfrac⟩ :=
    reduce_prime_pow_mul_frac 2 Nat.prime_two (champNum 2 k) (prefixDigits 2 k)
      ((2 ^ (k + 1) - 1) ^ 2) hw_pos
  let q' : ℕ := v * 2 ^ m
  have hq'_pos : 1 ≤ q' := Nat.mul_pos hv_pos (Nat.pow_pos (by omega))
  have hq'_posR : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
  have hv_posR : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv_pos
  have hden_eq : champDen 2 k = 2 ^ (prefixDigits 2 k) * (2 ^ (k + 1) - 1) ^ 2 := rfl
  have hfrac' : (champNum 2 k : ℝ) / (champDen 2 k : ℝ) = (p' : ℝ) / (q' : ℝ) := by
    rw [hden_eq]
    simpa [q'] using hfrac
  obtain ⟨herr_pos, herr_lt⟩ := champApprox_error_bounds le_rfl k
  have herr_abs :
      |champernowne 2 - (p' : ℝ) / (q' : ℝ)| =
        (champNum 2 k : ℝ) / (champDen 2 k : ℝ) - champernowne 2 := by
    rw [← hfrac', abs_sub_comm, abs_of_pos herr_pos]
  have herr_abs_pos : 0 < |champernowne 2 - (p' : ℝ) / (q' : ℝ)| := by
    rw [herr_abs]
    exact herr_pos
  have herr_abs_lt :
      |champernowne 2 - (p' : ℝ) / (q' : ℝ)| < 3 / (2 : ℝ) ^ (prefixDigits 2 (k + 1)) := by
    rw [herr_abs]
    exact herr_lt
  have hmem_union : (p', q') ∈ S_roth ∪ S_ridout := by
    by_cases hroth_lt : |champernowne 2 - (p' : ℝ) / (q' : ℝ)| < (q' : ℝ) ^ (-(3 : ℝ))
    · left
      refine ⟨hq'_pos, hcop, ⟨p', 0, by simp, by simp⟩, ⟨q', 0, by simp, by simp⟩, hroth_lt⟩
    · right
      have hroth_ge : (q' : ℝ) ^ (-(3 : ℝ)) ≤ |champernowne 2 - (p' : ℝ) / (q' : ℝ)| :=
        le_of_not_gt hroth_lt
      have hcmp : (q' : ℝ) ^ (-(3 : ℝ)) < 3 / (2 : ℝ) ^ (prefixDigits 2 (k + 1)) :=
        hroth_ge.trans_lt herr_abs_lt
      have hpow_pref_pos : (0 : ℝ) < (2 : ℝ) ^ (prefixDigits 2 (k + 1)) := by positivity
      have hq3_pos : (0 : ℝ) < (q' : ℝ) ^ (3 : ℕ) := pow_pos hq'_posR 3
      have hqrpow_eq : (q' : ℝ) ^ (-(3 : ℝ)) = 1 / (q' : ℝ) ^ (3 : ℕ) := by
        rw [Real.rpow_neg hq'_posR.le, one_div]
        norm_cast
      rw [hqrpow_eq, div_lt_div_iff₀ hq3_pos hpow_pref_pos, one_mul] at hcmp
      have hv_le_sq : v ≤ (2 ^ (k + 1) - 1) ^ 2 := Nat.le_of_dvd hw_pos hv_dvd
      have hv_le_pow : v ≤ 2 ^ (2 * k + 2) := by
        have hsub : 2 ^ (k + 1) - 1 ≤ 2 ^ (k + 1) := Nat.sub_le _ 1
        have hsq : (2 ^ (k + 1) - 1) ^ 2 ≤ (2 ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left hsub 2
        have hpow2 : (2 ^ (k + 1)) ^ 2 = 2 ^ (2 * k + 2) := by
          rw [← pow_mul]
          ring_nf
        exact hv_le_sq.trans (hsq.trans_eq hpow2)
      have hv12_nat : 3 * v ^ 12 ≤ 2 ^ (prefixDigits 2 (k + 1)) := by
        have h1 : v ^ 12 ≤ (2 ^ (2 * k + 2)) ^ 12 := Nat.pow_le_pow_left hv_le_pow 12
        have hpow12 : (2 ^ (2 * k + 2)) ^ 12 = 2 ^ (24 * k + 24) := by
          rw [← pow_mul]
          ring_nf
        have h2 : 3 * v ^ 12 ≤ 3 * 2 ^ (24 * k + 24) :=
          Nat.mul_le_mul_left 3 (h1.trans_eq hpow12)
        have h3 : 3 * 2 ^ (24 * k + 24) ≤ 2 ^ 2 * 2 ^ (24 * k + 24) :=
          Nat.mul_le_mul_right _ (by decide)
        have h4 : 2 ^ 2 * 2 ^ (24 * k + 24) = 2 ^ (24 * k + 26) := by
          rw [← pow_add]
          ring_nf
        have h5 : 2 ^ (24 * k + 26) ≤ 2 ^ (prefixDigits 2 (k + 1)) :=
          Nat.pow_le_pow_right (by omega) (prefixDigits_two_ge_24 k hk6)
        exact ((h2.trans h3).trans_eq h4).trans h5
      have hv12_real : 3 * (v : ℝ) ^ (12 : ℕ) ≤ (2 : ℝ) ^ (prefixDigits 2 (k + 1)) := by
        exact_mod_cast hv12_nat
      have hv4_lt_q : ((v : ℝ) ^ (4 : ℕ)) ^ (3 : ℕ) < (q' : ℝ) ^ (3 : ℕ) := by
        have hpow : ((v : ℝ) ^ (4 : ℕ)) ^ (3 : ℕ) = (v : ℝ) ^ (12 : ℕ) := by ring
        have hmul : 3 * (v : ℝ) ^ (12 : ℕ) < 3 * (q' : ℝ) ^ (3 : ℕ) := hv12_real.trans_lt hcmp
        rw [hpow]
        exact lt_of_mul_lt_mul_left hmul (by norm_num)
      have hv4_le_q : (v : ℝ) ^ (4 : ℕ) ≤ (q' : ℝ) :=
        (lt_of_pow_lt_pow_left₀ 3 hq'_posR.le hv4_lt_q).le
      have hv_rpow : (v : ℝ) ≤ 1 * (q' : ℝ) ^ (1 / 4 : ℝ) := by
        have hrpow := Real.rpow_le_rpow (by positivity) hv4_le_q (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hlhs : ((v : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (v : ℝ) := by
          rw [← Real.rpow_natCast (v : ℝ) 4, ← Real.rpow_mul hv_posR.le]
          norm_num
        rw [hlhs] at hrpow
        simpa using hrpow
      have hq'_le_nat : q' ≤ 2 ^ (prefixDigits 2 k + 2 * k + 2) := by
        have hpow_m : 2 ^ m ≤ 2 ^ (prefixDigits 2 k) :=
          Nat.pow_le_pow_right (by omega) hm_le
        have h1 : q' ≤ 2 ^ (2 * k + 2) * 2 ^ (prefixDigits 2 k) :=
          Nat.mul_le_mul hv_le_pow hpow_m
        have h2 : 2 ^ (2 * k + 2) * 2 ^ (prefixDigits 2 k) = 2 ^ (prefixDigits 2 k + 2 * k + 2) := by
          rw [← pow_add]
          ring_nf
        exact h1.trans_eq h2
      have hq9_nat : 9 * q' ^ 3 ≤ (2 ^ (prefixDigits 2 (k + 1))) ^ 2 := by
        have h1 : q' ^ 3 ≤ (2 ^ (prefixDigits 2 k + 2 * k + 2)) ^ 3 := Nat.pow_le_pow_left hq'_le_nat 3
        have hpow3 : (2 ^ (prefixDigits 2 k + 2 * k + 2)) ^ 3 =
            2 ^ (3 * prefixDigits 2 k + 6 * k + 6) := by
          rw [← pow_mul]
          ring_nf
        have h2 : 9 * q' ^ 3 ≤ 9 * 2 ^ (3 * prefixDigits 2 k + 6 * k + 6) :=
          Nat.mul_le_mul_left 9 (h1.trans_eq hpow3)
        have h2' : 9 * 2 ^ (3 * prefixDigits 2 k + 6 * k + 6) ≤
            2 ^ 4 * 2 ^ (3 * prefixDigits 2 k + 6 * k + 6) :=
          Nat.mul_le_mul_right _ (by decide)
        have h3 : 2 ^ 4 * 2 ^ (3 * prefixDigits 2 k + 6 * k + 6) =
            2 ^ (3 * prefixDigits 2 k + 6 * k + 10) := by
          rw [← pow_add]
          ring_nf
        have h4 : 2 ^ (3 * prefixDigits 2 k + 6 * k + 10) ≤ 2 ^ (2 * prefixDigits 2 (k + 1)) :=
          Nat.pow_le_pow_right (by omega) (prefixDigits_two_twice_ge k hk6)
        have h5 : 2 ^ (2 * prefixDigits 2 (k + 1)) = (2 ^ (prefixDigits 2 (k + 1))) ^ 2 := by
          rw [← pow_mul]
          ring_nf
        exact (((h2.trans h2').trans_eq h3).trans h4).trans_eq h5
      have hq9_real : 9 * (q' : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ (prefixDigits 2 (k + 1))) ^ 2 := by
        exact_mod_cast hq9_nat
      have hsq_le : (3 * (q' : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (prefixDigits 2 (k + 1))) ^ 2 := by
        have hlhs : (3 * (q' : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 9 * (q' : ℝ) ^ (3 : ℕ) := by
          rw [mul_pow, ← Real.rpow_natCast ((q' : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hq'_posR.le]
          norm_num
        exact hlhs.symm ▸ hq9_real
      have h3q_le : 3 * (q' : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (prefixDigits 2 (k + 1)) := by
        by_contra hlt
        push Not at hlt
        have hsq_lt : ((2 : ℝ) ^ (prefixDigits 2 (k + 1))) ^ 2 < (3 * (q' : ℝ) ^ (3 / 2 : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hlt hpow_pref_pos.le (by decide)
        exact absurd hsq_lt (not_lt.mpr hsq_le)
      have herr_ridout : |champernowne 2 - (p' : ℝ) / (q' : ℝ)| < (q' : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hqr_pos : (0 : ℝ) < (q' : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hq'_posR _
        have hdiv : 3 / (2 : ℝ) ^ (prefixDigits 2 (k + 1)) ≤ (q' : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hq'_posR.le, ← one_div, div_le_div_iff₀ hpow_pref_pos hqr_pos, one_mul]
          exact h3q_le
        exact herr_abs_lt.trans_le hdiv
      refine ⟨hq'_pos, hcop, ⟨p', 0, by simp, by simp⟩, ⟨v, m, rfl, hv_rpow⟩, herr_ridout⟩
  have hk_le_pref : k ≤ prefixDigits 2 (k + 1) := by
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have h1 : k ≤ (k + 1) * 2 ^ k := by nlinarith
    exact h1.trans (prefixDigits_two_ge_linear_mul_pow k)
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (prefixDigits 2 (k + 1)) :=
    pow_le_pow_right₀ (by norm_num) hk_le_pref
  have herr_k : |champernowne 2 - (p' : ℝ) / (q' : ℝ)| < 3 / (2 : ℝ) ^ k :=
    herr_abs_lt.trans_le (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2k_le)
  have hk_lt_2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have h2k_lt_div : (2 : ℝ) ^ k < 3 / |champernowne 2 - (p' : ℝ) / (q' : ℝ)| := by
    rw [lt_div_iff₀ herr_abs_pos]
    calc
      (2 : ℝ) ^ k * |champernowne 2 - (p' : ℝ) / (q' : ℝ)|
          < (2 : ℝ) ^ k * (3 / (2 : ℝ) ^ k) :=
            mul_lt_mul_of_pos_left herr_k (by positivity)
      _ = 3 := by field_simp
  have hk_lt_idx : (k : ℝ) < (idxBound (p', q') : ℝ) :=
    hk_lt_2k.trans (h2k_lt_div.trans_le (Nat.le_ceil _))
  have hk_lt_nat : k < idxBound (p', q') := by exact_mod_cast hk_lt_idx
  have hidx_le_K : idxBound (p', q') ≤ K := hK ⟨(p', q'), hmem_union, rfl⟩
  have hk_ge_K : K + 1 ≤ k := le_max_right _ _
  omega

/-- Unconditional transcendence of `champernowne b` for every integer base `b ≥ 2`. -/
theorem transcendental_champernowne_all_bases (b : ℕ) (hb : 2 ≤ b) :
    Transcendental ℚ (champernowne b) := by
  rcases eq_or_lt_of_le hb with rfl | hb3
  · exact transcendental_champernowne_two
  · exact transcendental_champernowne b hb3

/- Section 3: Mahler's 1957 Integer-Distance Theorem for `(r / s)^n` and `(3 / 2)^n` -/

/-- Mahler's 1957 theorem: for prime `r > s ≥ 2` and `ε > 0`, `dist((r / s)^n, ℤ) > exp(-ε * n)` eventually. -/
theorem mahler_prime_rational_pow
    (r s : ℕ) (hr : r.Prime) (hs : 2 ≤ s) (hsr : s < r)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℤ,
      Real.exp (-ε * (n : ℝ)) < |((r : ℝ) / (s : ℝ)) ^ n - (m : ℝ)| := by
  have hr2 : 2 ≤ r := hr.two_le
  have hs_posR : (0 : ℝ) < (s : ℝ) := by positivity
  have hr_posR : (0 : ℝ) < (r : ℝ) := by positivity
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hs_lt_r : (s : ℝ) < (r : ℝ) := by exact_mod_cast hsr
  have hlog_s : 0 < Real.log (s : ℝ) := Real.log_pos hs_gt1
  have hlog_sr : Real.log (s : ℝ) < Real.log (r : ℝ) := Real.log_lt_log hs_posR hs_lt_r
  have hlog_r : 0 < Real.log (r : ℝ) := hlog_s.trans hlog_sr
  let θ : ℝ := Real.log (s : ℝ) / Real.log (r : ℝ)
  have hθ_pos : 0 < θ := div_pos hlog_s hlog_r
  have hθ_lt1 : θ < 1 := (div_lt_one hlog_r).mpr hlog_sr
  let μ : ℝ := 1 - θ
  have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith
  have hμ1 : μ ≤ 1 := by dsimp [μ]; linarith
  let κ : ℝ := μ + ε / (2 * Real.log (r : ℝ))
  have hκ : μ + 0 < κ := by
    have hterm : 0 < ε / (2 * Real.log (r : ℝ)) := div_pos hε (by linarith)
    dsimp [κ]
    linarith
  let S_mahler : Set (ℤ × ℕ) :=
    {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * (s : ℤ) ^ l ∧ |(u : ℝ)| ≤ 2 * |(x.1 : ℝ)| ^ μ) ∧
      (∃ v k : ℕ, x.2 = v * r ^ k ∧ (v : ℝ) ≤ 2 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
      |(1 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}
  have hS_fin : S_mahler.Finite :=
    ridout_two_sided_core (1 : ℝ) isAlgebraic_one one_ne_zero s r (by omega) (by omega)
      μ 0 2 κ hμ0 hμ1 le_rfl (by norm_num) (by norm_num) hκ
  obtain ⟨K, hK⟩ := (hS_fin.image (fun x : ℤ × ℕ => x.1.natAbs)).bddAbove
  let N₀ : ℕ := max 2 (max (Nat.ceil (1 / ε) + 1) (K + 1))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn m => ?_⟩
  by_contra hnot
  have hle : |((r : ℝ) / (s : ℝ)) ^ n - (m : ℝ)| ≤ Real.exp (-ε * (n : ℝ)) := le_of_not_gt hnot
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ceil : Nat.ceil (1 / ε) + 1 ≤ n :=
    le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hn_K : K + 1 ≤ n :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
  have h1_div_ε : 1 / ε < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (1 / ε) < n))
  have h1_le_εn : 1 ≤ ε * (n : ℝ) := by
    have := (div_lt_iff₀ hε).mp h1_div_ε
    linarith
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (ε * (n : ℝ)) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr h1_le_εn)
  have hexp_le_half : Real.exp (-ε * (n : ℝ)) ≤ 1 / 2 := by
    have hneg : -ε * (n : ℝ) = -(ε * (n : ℝ)) := by ring
    rw [hneg, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp_ge2
  have hrs_ge1 : 1 ≤ (r : ℝ) / (s : ℝ) := (one_le_div hs_posR).mpr hs_lt_r.le
  have hrs_pow_ge1 : 1 ≤ ((r : ℝ) / (s : ℝ)) ^ n := one_le_pow₀ hrs_ge1
  have hm_lo : (1 / 2 : ℝ) ≤ (m : ℝ) := by
    have := (abs_sub_le_iff.mp (hle.trans hexp_le_half)).1
    linarith
  have hm_hi : (m : ℝ) ≤ 2 * ((r : ℝ) / (s : ℝ)) ^ n := by
    have := (abs_sub_le_iff.mp (hle.trans hexp_le_half)).2
    linarith
  have hm_posR : (0 : ℝ) < (m : ℝ) := by linarith
  have hsn_posR : (0 : ℝ) < (s : ℝ) ^ n := pow_pos hs_posR n
  have hrn_posR : (0 : ℝ) < (r : ℝ) ^ n := pow_pos hr_posR n
  have hm_sn_le : (m : ℝ) * (s : ℝ) ^ n ≤ 2 * (r : ℝ) ^ n := by
    have hmul := mul_le_mul_of_nonneg_right hm_hi hsn_posR.le
    rw [mul_assoc, div_pow, div_mul_cancel₀ _ hsn_posR.ne'] at hmul
    exact hmul
  obtain ⟨m', k, hk_le, hcop_m', hfrac_m⟩ := reduce_prime_power_frac r hr m n
  have hrk_posR : (0 : ℝ) < (r : ℝ) ^ k := pow_pos hr_posR k
  have hm'_posR : (0 : ℝ) < (m' : ℝ) := by
    have h1 : (m' : ℝ) = ((m : ℝ) / (r : ℝ) ^ n) * (r : ℝ) ^ k := by
      rw [hfrac_m]
      field_simp [hrk_posR.ne']
    rw [h1]
    exact mul_pos (div_pos hm_posR hrn_posR) hrk_posR
  have hm'_posZ : 1 ≤ m' := by
    have : (0 : ℤ) < m' := by exact_mod_cast hm'_posR
    omega
  have hm'_le_m : (m' : ℝ) ≤ (m : ℝ) := by
    have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hrk_le : (r : ℝ) ^ k ≤ (r : ℝ) ^ n := pow_le_pow_right₀ hr1R hk_le
    have h1 : (m' : ℝ) = (m : ℝ) * ((r : ℝ) ^ k / (r : ℝ) ^ n) := by
      rw [mul_div_assoc', ← div_mul_eq_mul_div, hfrac_m]
      field_simp [hrk_posR.ne']
    rw [h1]
    exact mul_le_of_le_one_right hm_posR.le ((div_le_one hrn_posR).mpr hrk_le)
  let p : ℤ := m' * (s : ℤ) ^ n
  let q : ℕ := r ^ k
  have hq_pos : 1 ≤ q := Nat.one_le_pow k r hr.pos
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hp_posR : (0 : ℝ) < (p : ℝ) := by
    dsimp [p]
    push_cast
    exact mul_pos hm'_posR hsn_posR
  have hcop_sr : Nat.Coprime (s ^ n) (r ^ k) := by
    have hndvd : ¬ r ∣ s := Nat.not_dvd_of_pos_of_lt (by omega) hsr
    have hcop_base : Nat.Coprime s r := (hr.coprime_iff_not_dvd.mpr hndvd).symm
    exact hcop_base.pow n k
  have hcop_pq : IsCoprime p (q : ℤ) := by
    have hcop_sn : IsCoprime ((s : ℤ) ^ n) (q : ℤ) := by
      refine Int.isCoprime_iff_nat_coprime.mpr ?_
      simpa [q, Int.natAbs_natCast] using hcop_sr
    exact hcop_m'.mul_left hcop_sn
  have hp_le_2rn : (p : ℝ) ≤ 2 * (r : ℝ) ^ n := by
    have h1 : (p : ℝ) = (m' : ℝ) * (s : ℝ) ^ n := by
      dsimp [p]
      push_cast
      rfl
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hm'_le_m hsn_posR.le).trans hm_sn_le
  have hrn_rpow_θ : ((r : ℝ) ^ n) ^ θ = (s : ℝ) ^ n := by
    rw [Real.rpow_def_of_pos hrn_posR, Real.log_pow]
    have harg : (n : ℝ) * Real.log (r : ℝ) * θ = (n : ℝ) * Real.log (s : ℝ) := by
      dsimp [θ]
      field_simp [hlog_r.ne']
    rw [harg, Real.exp_nat_mul, Real.exp_log hs_posR]
  have hp_rpow_θ : (p : ℝ) ^ θ ≤ 2 * (s : ℝ) ^ n := by
    have h1 : (p : ℝ) ^ θ ≤ (2 * (r : ℝ) ^ n) ^ θ :=
      Real.rpow_le_rpow hp_posR.le hp_le_2rn hθ_pos.le
    have h2 : (2 * (r : ℝ) ^ n) ^ θ = (2 : ℝ) ^ θ * ((r : ℝ) ^ n) ^ θ :=
      Real.mul_rpow (by norm_num) hrn_posR.le
    have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ_lt1.le
      simpa using this
    rw [h2, hrn_rpow_θ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2θ hsn_posR.le)
  have hu_bd : |(m' : ℝ)| ≤ 2 * |(p : ℝ)| ^ μ := by
    rw [abs_of_pos hm'_posR, abs_of_pos hp_posR]
    have hmul : (m' : ℝ) * (s : ℝ) ^ n ≤ 2 * (p : ℝ) ^ μ * (s : ℝ) ^ n := by
      calc
        (m' : ℝ) * (s : ℝ) ^ n = (p : ℝ) := by dsimp [p]; push_cast; rfl
        _ = (p : ℝ) ^ θ * (p : ℝ) ^ μ := by
              rw [← Real.rpow_add hp_posR, show θ + μ = 1 by dsimp [μ]; ring, Real.rpow_one]
        _ ≤ (2 * (s : ℝ) ^ n) * (p : ℝ) ^ μ :=
              mul_le_mul_of_nonneg_right hp_rpow_θ (Real.rpow_nonneg hp_posR.le μ)
        _ = 2 * (p : ℝ) ^ μ * (s : ℝ) ^ n := by ring
    exact le_of_mul_le_mul_right hmul hsn_posR
  have herr_pow : |(1 : ℝ) - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-κ) := by
    have hpq_eq : (p : ℝ) / (q : ℝ) = (m : ℝ) * ((s : ℝ) ^ n / (r : ℝ) ^ n) := by
      have h1 : (p : ℝ) / (q : ℝ) = ((m' : ℝ) / (r : ℝ) ^ k) * (s : ℝ) ^ n := by
        dsimp [p, q]
        push_cast
        ring
      rw [h1, ← hfrac_m]
      ring
    have hsub_eq :
        (1 : ℝ) - (p : ℝ) / (q : ℝ) =
          (((r : ℝ) / (s : ℝ)) ^ n - (m : ℝ)) * ((s : ℝ) ^ n / (r : ℝ) ^ n) := by
      rw [hpq_eq, div_pow]
      field_simp [hsn_posR.ne', hrn_posR.ne']
    have habs_eq :
        |(1 : ℝ) - (p : ℝ) / (q : ℝ)| =
          |((r : ℝ) / (s : ℝ)) ^ n - (m : ℝ)| * ((s : ℝ) ^ n / (r : ℝ) ^ n) := by
      rw [hsub_eq, abs_mul, abs_of_pos (div_pos hsn_posR hrn_posR)]
    have herr_exp :
        |(1 : ℝ) - (p : ℝ) / (q : ℝ)| ≤
          Real.exp (-ε * (n : ℝ) + (n : ℝ) * Real.log (s : ℝ) - (n : ℝ) * Real.log (r : ℝ)) := by
      have hratio : (s : ℝ) ^ n / (r : ℝ) ^ n =
          Real.exp ((n : ℝ) * Real.log (s : ℝ) - (n : ℝ) * Real.log (r : ℝ)) := by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hs_posR,
          Real.exp_log hr_posR]
      rw [habs_eq, hratio]
      calc
        |((r : ℝ) / (s : ℝ)) ^ n - (m : ℝ)| *
              Real.exp ((n : ℝ) * Real.log (s : ℝ) - (n : ℝ) * Real.log (r : ℝ))
            ≤ Real.exp (-ε * (n : ℝ)) *
                Real.exp ((n : ℝ) * Real.log (s : ℝ) - (n : ℝ) * Real.log (r : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = Real.exp (-ε * (n : ℝ) + (n : ℝ) * Real.log (s : ℝ) - (n : ℝ) * Real.log (r : ℝ)) := by
              rw [← Real.exp_add]
              ring_nf
    have hrn_rpow_κ :
        ((r : ℝ) ^ n) ^ (-κ) =
          Real.exp (-(ε / 2) * (n : ℝ) + (n : ℝ) * Real.log (s : ℝ) - (n : ℝ) * Real.log (r : ℝ)) := by
      rw [Real.rpow_def_of_pos hrn_posR, Real.log_pow]
      congr 1
      dsimp [κ, μ, θ]
      field_simp [hlog_r.ne']
      ring
    have hexp_lt :
        Real.exp (-ε * (n : ℝ) + (n : ℝ) * Real.log (s : ℝ) - (n : ℝ) * Real.log (r : ℝ)) <
          ((r : ℝ) ^ n) ^ (-κ) := by
      rw [hrn_rpow_κ]
      refine Real.exp_lt_exp.mpr ?_
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      nlinarith
    have hq_le_rn : (q : ℝ) ≤ (r : ℝ) ^ n := by
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      dsimp [q]
      push_cast
      exact pow_le_pow_right₀ hr1R hk_le
    have hrn_le_q : ((r : ℝ) ^ n) ^ (-κ) ≤ (q : ℝ) ^ (-κ) :=
      Real.rpow_le_rpow_of_nonpos hq_posR hq_le_rn (by linarith)
    exact herr_exp.trans_lt (hexp_lt.trans_le hrn_le_q)
  have hmem : (p, q) ∈ S_mahler :=
    ⟨hq_pos, hcop_pq, ⟨m', n, rfl, hu_bd⟩, ⟨1, k, by simp [q], by simp⟩, herr_pow⟩
  have hp_nat_le : p.natAbs ≤ K := hK ⟨(p, q), hmem, rfl⟩
  have hm'_nat : 1 ≤ m'.natAbs := by omega
  have hsn_nat : n < s ^ n := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ s ^ n := Nat.pow_le_pow_left hs n
    exact lt_of_lt_of_le h1 h2
  have hp_nat_ge : s ^ n ≤ p.natAbs := by
    have hp_abs : p.natAbs = m'.natAbs * s ^ n := by
      dsimp [p]
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rw [hp_abs]
    exact Nat.le_mul_of_pos_left (s ^ n) hm'_nat
  omega

/-- Mahler's 1957 theorem for `(3 / 2)^n`: for every `ε > 0`, `exp(-ε * n) < |(3 / 2)^n - m|` eventually. -/
theorem mahler_three_halves_pow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℤ,
      Real.exp (-ε * (n : ℝ)) < |(3 / 2 : ℝ) ^ n - (m : ℝ)| := by
  simpa using mahler_prime_rational_pow 3 2 Nat.prime_three le_rfl (by omega) ε hε

/- Section 4: O3 Specification Controls -/

/-- O3 base-order control: when `r < s`, `(2 / 3)^n` converges to `0` faster than `exp(-n / 10)`. -/
theorem o3_mahler_pow_fails_below_one :
    ¬ ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℤ,
      Real.exp (-(1 / 10 : ℝ) * (n : ℝ)) < |(2 / 3 : ℝ) ^ n - (m : ℝ)| := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  have hspec := hN N le_rfl 0
  have hstep : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have hpow : (2 / 3 : ℝ) ^ N ≤ Real.exp (-(1 / 10 : ℝ) * (N : ℝ)) := by
    have h1 : (2 / 3 : ℝ) ^ N ≤ (Real.exp (-(1 / 10 : ℝ))) ^ N :=
      pow_le_pow_left₀ (by norm_num) hstep N
    have h2 : (Real.exp (-(1 / 10 : ℝ))) ^ N = Real.exp (-(1 / 10 : ℝ) * (N : ℝ)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    exact h1.trans_eq h2
  have habs : |(2 / 3 : ℝ) ^ N - ((0 : ℤ) : ℝ)| = (2 / 3 : ℝ) ^ N := by
    simp [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) N)]
  linarith

/-- O3 integer-base control: for integral `(3 / 1)^n`, the distance to `ℤ` vanishes for every `n`. -/
theorem o3_mahler_pow_fails_for_integers :
    ∀ n : ℕ, ∃ m : ℤ, |((3 : ℝ) / (1 : ℝ)) ^ n - (m : ℝ)| = 0 :=
  fun n => ⟨(3 : ℤ) ^ n, by push_cast; simp⟩

/-- O3 numerical control: `champernowne 2` matches `0.11011100..._2` on its first 8 binary bits. -/
theorem o3_champernowne_two_digits :
    (220 : ℝ) / 2 ^ 8 < champernowne 2 ∧ champernowne 2 < (221 : ℝ) / 2 ^ 8 := by
  have hb : 2 ≤ 2 := le_rfl
  have hsplit := (summable_champTerm hb).sum_add_tsum_nat_add 5
  rw [← champernowne_eq_tsum 2] at hsplit
  have h0 : champExp 2 1 = 1 := by decide
  have h1 : champExp 2 2 = 3 := by decide
  have h2 : champExp 2 3 = 5 := by decide
  have h3 : champExp 2 4 = 8 := by decide
  have h4 : champExp 2 5 = 11 := by decide
  have hsum_pref :
      (∑ m ∈ Finset.range 5, champTerm 2 m) = (1765 : ℝ) / 2 ^ 11 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    unfold champTerm
    rw [h0, h1, h2, h3, h4]
    norm_num
  have htail_summ : Summable (fun j : ℕ => champTerm 2 (j + 5)) :=
    (summable_nat_add_iff 5).mpr (summable_champTerm hb)
  have htail_pos : 0 < ∑' j : ℕ, champTerm 2 (j + 5) := by
    have hle := htail_summ.le_tsum 0 (fun j _ => (champTerm_pos hb _).le)
    exact lt_of_lt_of_le (champTerm_pos hb _) hle
  have htail_upper : ∑' j : ℕ, champTerm 2 (j + 5) ≤ 2 / 2 ^ 11 := by
    have hle := tsum_champTerm_add_le hb 5
    rw [h4] at hle
    norm_num at hle ⊢
    exact hle
  rw [← hsplit, hsum_pref]
  constructor <;> linarith

end

end PiTower.Staging.W21B2ChampernowneTwoAndMahlerPow
