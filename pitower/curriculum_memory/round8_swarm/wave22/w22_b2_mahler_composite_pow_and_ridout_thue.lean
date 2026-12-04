import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.IntervalCases
import PiTower.Verified.Round8ChampernowneTwoAndMahlerPow
import PiTower.Verified.Round8RidoutFiniteSet
import PiTower.Verified.Round8RothThueAndPrimePowerNorm
import PiTower.Verified.Round8ThueEquationFiniteness

/-
# Mahler's Integer-Distance Theorem for Composite Rational Powers, Waring Threshold, and Smooth-Denominator Thue Inequalities

This module proves:
1. `reduce_smooth_denom_frac`: reduces `m / r ^ n` to a coprime fraction `m' / q`
   with `|m'| ≤ |m|` and `q = ∏ ℓ ∈ r.primeFactors, ℓ ^ σ ℓ`.
2. `mahler_coprime_rational_pow`, `mahler_rat_pow`, and `mahler_four_thirds_pow`:
   Mahler's 1957 integer-distance lower bound `exp (-ε * n) < |(r / s) ^ n - m|`
   for all coprime `2 ≤ s < r`, rational `θ > 1` with `θ.den ≠ 1`, and `(4 / 3) ^ n`.
3. `dickson_pillai_condition_eventually` and `mahler_waring_three_halves_threshold`:
   the eventual Waring / Dickson-Pillai inequality for `(3 / 2) ^ k`.
4. `smooth_denom_thue_inequality_finite`: finiteness of coprime solutions `(x, y)`
   to `|thueEval F x y| ≤ C * y ^ κ` when `y` is `T`-smooth and `κ < deg F - 1`.
5. O3 controls for integer bases, small `k`, equality at `k = 1`, `ridout_finite_set`,
   and non-coprime bases.
-/

namespace PiTower.Staging.W22B2MahlerCompositePowAndRidoutThue

noncomputable section

open Filter Polynomial
open PiTower.Round8ChampernowneTwoAndMahlerPow
open PiTower.Round8RidoutFiniteSet
open PiTower.Round8RothThueAndPrimePowerNorm
open PiTower.Round8ThueEquationFiniteness

/- ## Section 1: Gate - Smooth-Denominator Fraction Reduction -/

/-- Reduce `m / r ^ n` to coprime `m' / q` with `q ∣ r ^ n`, `|m'| ≤ |m|`, and
`q` factored over `r.primeFactors`. -/
theorem reduce_smooth_denom_frac :
    ∀ (r n : ℕ) (m : ℤ), 2 ≤ r →
      ∃ (m' : ℤ) (q : ℕ) (σ : ℕ → ℕ),
        1 ≤ q ∧ q ∣ r ^ n ∧ |m'| ≤ |m| ∧ IsCoprime m' (q : ℤ) ∧
        q = ∏ ℓ ∈ r.primeFactors, ℓ ^ σ ℓ ∧
        (m : ℝ) / ((r ^ n : ℕ) : ℝ) = (m' : ℝ) / (q : ℝ) := by
  intro r n m hr
  let Q : ℕ := r ^ n
  let g : ℕ := Nat.gcd m.natAbs Q
  have hQ_pos : 0 < Q := Nat.pow_pos (by omega : 0 < r)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m.natAbs hQ_pos
  have hg_dvd_m : (g : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_left m.natAbs Q)
  obtain ⟨m', hm'⟩ := hg_dvd_m
  have hg_dvd_Q : g ∣ Q := Nat.gcd_dvd_right m.natAbs Q
  obtain ⟨q, hQ_eq⟩ := hg_dvd_Q
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hq_zero : q = 0 := by omega
    rw [hq_zero, mul_zero] at hQ_eq
    omega
  have hq_dvd : q ∣ r ^ n := ⟨g, by rw [show r ^ n = Q from rfl, hQ_eq, mul_comm]⟩
  have hm'_abs : |m'| ≤ |m| := by
    have hm_abs : |m| = (g : ℤ) * |m'| := by
      rw [hm', abs_mul, abs_of_nonneg (Int.natCast_nonneg g)]
    have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg_pos
    rw [hm_abs]
    exact le_mul_of_one_le_left (abs_nonneg m') hg1
  have hm_natAbs : m.natAbs = g * m'.natAbs := by
    have h := congr_arg Int.natAbs hm'
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hgcd_eq : g * 1 = g * Nat.gcd m'.natAbs q := by
    calc
      g * 1 = g := Nat.mul_one g
      _ = Nat.gcd m.natAbs Q := rfl
      _ = Nat.gcd (g * m'.natAbs) (g * q) := by rw [hm_natAbs, hQ_eq]
      _ = g * Nat.gcd m'.natAbs q := Nat.gcd_mul_left g m'.natAbs q
  have hcop_nat : Nat.Coprime m'.natAbs q :=
    (Nat.eq_of_mul_eq_mul_left hg_pos hgcd_eq).symm
  have hcop : IsCoprime m' (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop_nat
  have hq_ne : q ≠ 0 := by omega
  have hr_ne : r ≠ 0 := by omega
  have hq_sub_r : q.primeFactors ⊆ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    refine ⟨hℓ.1, hℓ.1.dvd_of_dvd_pow (hℓ.2.1.trans hq_dvd), hr_ne⟩
  have hq_fac : q = ∏ ℓ ∈ r.primeFactors, ℓ ^ q.factorization ℓ := by
    have hself : q.factorization.prod (fun ℓ e => ℓ ^ e) = q :=
      Nat.prod_factorization_pow_eq_self hq_ne
    have hsupp : q.factorization.support = q.primeFactors := Nat.support_factorization q
    have hprod_eq : ∏ ℓ ∈ q.primeFactors, ℓ ^ q.factorization ℓ = q := by
      rw [← hsupp]
      exact hself
    calc
      q = ∏ ℓ ∈ q.primeFactors, ℓ ^ q.factorization ℓ := hprod_eq.symm
      _ = ∏ ℓ ∈ r.primeFactors, ℓ ^ q.factorization ℓ := by
          refine Finset.prod_subset hq_sub_r ?_
          intro ℓ _ hℓ_not
          have hzero : q.factorization ℓ = 0 := by
            rw [← hsupp] at hℓ_not
            exact Finsupp.notMem_support_iff.mp hℓ_not
          rw [hzero, pow_zero]
  have hfrac : (m : ℝ) / ((r ^ n : ℕ) : ℝ) = (m' : ℝ) / (q : ℝ) := by
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    change (m : ℝ) / (Q : ℝ) = (m' : ℝ) / (q : ℝ)
    rw [hm', hQ_eq]
    push_cast
    exact mul_div_mul_left (m' : ℝ) (q : ℝ) hg_ne
  exact ⟨m', q, q.factorization, hq_pos, hq_dvd, hm'_abs, hcop, hq_fac, hfrac⟩

/- ## Section 2: Mahler's Theorem for Composite Coprime Powers and Rationals -/

/-- Mahler's 1957 theorem for arbitrary coprime `2 ≤ s < r`: for every `ε > 0`,
`exp (-ε * n) < |(r / s) ^ n - m|` eventually for all `m : ℤ`. -/
theorem mahler_coprime_rational_pow :
    ∀ r s : ℕ, 2 ≤ s → s < r → Nat.Coprime r s →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℤ, Real.exp (-ε * (n : ℝ)) < |((r : ℝ) / (s : ℝ)) ^ n - (m : ℝ)| := by
  intro r s hs hsr hcop ε hε
  have hr2 : 2 ≤ r := by omega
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
  let κ : ℝ := μ + ε / (2 * Real.log (r : ℝ))
  have hκ : μ + 0 < κ := by
    have hterm : 0 < ε / (2 * Real.log (r : ℝ)) := div_pos hε (by linarith)
    dsimp [κ]
    linarith
  let S_finset : Finset ℕ := {s}
  let T_finset : Finset ℕ := r.primeFactors
  have hS_ge2 : ∀ P ∈ S_finset, 2 ≤ P := by
    intro P hP
    rw [Finset.mem_singleton.mp hP]
    exact hs
  have hT_ge2 : ∀ Q ∈ T_finset, 2 ≤ Q := fun Q hQ =>
    (Nat.prime_of_mem_primeFactors hQ).two_le
  let S_mahler : Set (ℤ × ℕ) :=
    {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (ρ : ℕ → ℕ), x.1 = u * ∏ P ∈ S_finset, (P : ℤ) ^ ρ P ∧ |(u : ℝ)| ≤ 2 * |(x.1 : ℝ)| ^ μ) ∧
      (∃ (v : ℕ) (σ : ℕ → ℕ), x.2 = v * ∏ Q ∈ T_finset, Q ^ σ Q ∧ (v : ℝ) ≤ 2 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
      |(1 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}
  have hS_fin : S_mahler.Finite :=
    ridout_finite_set (1 : ℝ) isAlgebraic_one one_ne_zero S_finset T_finset hS_ge2 hT_ge2
      μ 0 2 κ hμ0 le_rfl (by norm_num) hκ
  obtain ⟨K, hK⟩ := (hS_fin.image (fun x : ℤ × ℕ => x.1.natAbs)).bddAbove
  let N₀ : ℕ := max 2 (max (Nat.ceil (1 / ε) + 1) (K + 1))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn m => ?_⟩
  by_contra hnot
  have hle : |((r : ℝ) / (s : ℝ)) ^ n - (m : ℝ)| ≤ Real.exp (-ε * (n : ℝ)) := le_of_not_gt hnot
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
  obtain ⟨m', q, σ, hq_pos, hq_dvd, _, hcop_m', hq_prod, hfrac_m⟩ :=
    reduce_smooth_denom_frac r n m hr2
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hm'_posR : (0 : ℝ) < (m' : ℝ) := by
    have h1 : (m' : ℝ) = ((m : ℝ) / ((r ^ n : ℕ) : ℝ)) * (q : ℝ) := by
      rw [hfrac_m]
      field_simp [hq_posR.ne']
    rw [h1, Nat.cast_pow]
    exact mul_pos (div_pos hm_posR hrn_posR) hq_posR
  have hq_le_rn_nat : q ≤ r ^ n := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < r)) hq_dvd
  have hq_le_rn : (q : ℝ) ≤ (r : ℝ) ^ n := by exact_mod_cast hq_le_rn_nat
  have hm'_le_m : (m' : ℝ) ≤ (m : ℝ) := by
    have h1 : (m' : ℝ) = (m : ℝ) * ((q : ℝ) / (r : ℝ) ^ n) := by
      have hfrac' : (m : ℝ) / (r : ℝ) ^ n = (m' : ℝ) / (q : ℝ) := by
        simpa [Nat.cast_pow] using hfrac_m
      rw [mul_div_assoc', ← div_mul_eq_mul_div, hfrac']
      field_simp [hq_posR.ne']
    rw [h1]
    exact mul_le_of_le_one_right hm_posR.le ((div_le_one hrn_posR).mpr hq_le_rn)
  let p : ℤ := m' * (s : ℤ) ^ n
  have hp_posR : (0 : ℝ) < (p : ℝ) := by
    dsimp [p]
    push_cast
    exact mul_pos hm'_posR hsn_posR
  have hcop_sq : Nat.Coprime (s ^ n) q := (hcop.symm.pow n n).coprime_dvd_right hq_dvd
  have hcop_pq : IsCoprime p (q : ℤ) := by
    have hcop_sn : IsCoprime ((s : ℤ) ^ n) (q : ℤ) := by
      refine Int.isCoprime_iff_nat_coprime.mpr ?_
      simpa [Int.natAbs_natCast] using hcop_sq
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
      have h1 : (p : ℝ) / (q : ℝ) = ((m' : ℝ) / (q : ℝ)) * (s : ℝ) ^ n := by
        dsimp [p]
        push_cast
        ring
      have hfrac' : (m' : ℝ) / (q : ℝ) = (m : ℝ) / (r : ℝ) ^ n := by
        simpa [Nat.cast_pow] using hfrac_m.symm
      rw [h1, hfrac']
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
    have hrn_le_q : ((r : ℝ) ^ n) ^ (-κ) ≤ (q : ℝ) ^ (-κ) :=
      Real.rpow_le_rpow_of_nonpos hq_posR hq_le_rn (by linarith)
    exact herr_exp.trans_lt (hexp_lt.trans_le hrn_le_q)
  have hmem : (p, q) ∈ S_mahler :=
    ⟨hq_pos, hcop_pq, ⟨m', fun _ => n, by simp [p, S_finset], hu_bd⟩,
      ⟨1, σ, by simpa [T_finset] using hq_prod, by simp⟩, herr_pow⟩
  have hp_nat_le : p.natAbs ≤ K := hK ⟨(p, q), hmem, rfl⟩
  have hm'_nat : 1 ≤ m'.natAbs := by
    have : m' ≠ 0 := by
      intro h0
      rw [h0] at hm'_posR
      exact lt_irrefl 0 hm'_posR
    exact Int.natAbs_pos.mpr this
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

/-- Mahler's 1957 theorem for any rational `θ > 1` with `θ.den ≠ 1`. -/
theorem mahler_rat_pow :
    ∀ θ : ℚ, 1 < θ → θ.den ≠ 1 →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℤ, Real.exp (-ε * (n : ℝ)) < |(θ : ℝ) ^ n - (m : ℝ)| := by
  intro θ hθ1 hden ε hε
  have hden_pos : 0 < θ.den := θ.pos
  have hs : 2 ≤ θ.den := by omega
  have hnum_gt : (θ.den : ℤ) < θ.num := by
    have h1 : (1 : ℚ) < (θ.num : ℚ) / (θ.den : ℚ) := by
      rwa [Rat.num_div_den]
    have hdenQ_pos : (0 : ℚ) < (θ.den : ℚ) := by exact_mod_cast hden_pos
    have h2 : (θ.den : ℚ) < (θ.num : ℚ) := by
      rwa [one_lt_div hdenQ_pos] at h1
    exact_mod_cast h2
  have hnum_nonneg : 0 ≤ θ.num := by omega
  let r : ℕ := θ.num.natAbs
  let s : ℕ := θ.den
  have hr_eq : (r : ℤ) = θ.num := Int.natAbs_of_nonneg hnum_nonneg
  have hsr : s < r := by
    have : (s : ℤ) < (r : ℤ) := by rw [hr_eq]; exact hnum_gt
    exact_mod_cast this
  have hcop : Nat.Coprime r s := θ.reduced
  have hcast : (θ : ℝ) = (r : ℝ) / (s : ℝ) := by
    rw [Rat.cast_def]
    have hrR : (θ.num : ℝ) = (r : ℝ) := by exact_mod_cast hr_eq.symm
    rw [hrR]
  simpa [hcast] using mahler_coprime_rational_pow r s hs hsr hcop ε hε

/-- Mahler's 1957 theorem for `(4 / 3) ^ n`. -/
theorem mahler_four_thirds_pow :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℤ, Real.exp (-ε * (n : ℝ)) < |(4 / 3 : ℝ) ^ n - (m : ℝ)| := by
  intro ε hε
  simpa using mahler_coprime_rational_pow 4 3 (by omega) (by omega) (by decide) ε hε

/- ## Section 3: Waring / Dickson-Pillai Threshold -/

/-- The Dickson-Pillai inequality `3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k` holds eventually. -/
theorem dickson_pillai_condition_eventually :
    ∀ᶠ k : ℕ in Filter.atTop, 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k := by
  have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  let ε : ℝ := Real.log (4 / 3 : ℝ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hev := (mahler_three_halves_pow ε hε).and (Filter.eventually_ge_atTop 1)
  refine hev.mono fun k hk => ?_
  rcases hk with ⟨hmahler, hk1⟩
  by_contra hnot
  have hge : 2 ^ k ≤ 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k := Nat.le_of_not_lt hnot
  let q : ℕ := 3 ^ k / 2 ^ k
  let r : ℕ := 3 ^ k % 2 ^ k
  have hdm : 2 ^ k * q + r = 3 ^ k := Nat.div_add_mod (3 ^ k) (2 ^ k)
  have hrlt : r < 2 ^ k := Nat.mod_lt (3 ^ k) (by positivity)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdmR : (2 : ℝ) ^ k * (q : ℝ) + (r : ℝ) = (3 : ℝ) ^ k := by exact_mod_cast hdm
  have hrltR : (r : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hrlt
  have hgeR : (2 : ℝ) ^ k ≤ (r : ℝ) + (q : ℝ) := by exact_mod_cast hge
  have hq_le_pow : (q : ℝ) ≤ (3 / 2 : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ k * (q : ℝ) ≤ (2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k := by
      have h32 : (2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k = (3 : ℝ) ^ k := by
        rw [← mul_pow]
        norm_num
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    exact le_of_mul_le_mul_left h1 h2k_pos
  let m : ℤ := ((q + 1 : ℕ) : ℤ)
  have hdiff_eq : (m : ℝ) - (3 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k - (r : ℝ)) / (2 : ℝ) ^ k := by
    have hmR : (m : ℝ) = (q : ℝ) + 1 := by
      dsimp [m]
      push_cast
      rfl
    have h32 : (3 / 2 : ℝ) ^ k = (3 : ℝ) ^ k / (2 : ℝ) ^ k := by rw [div_pow]
    rw [hmR, h32]
    field_simp [h2k_pos.ne']
    linarith
  have hdiff_pos : 0 < (m : ℝ) - (3 / 2 : ℝ) ^ k := by
    rw [hdiff_eq]
    exact div_pos (by linarith) h2k_pos
  have habs_le : |(3 / 2 : ℝ) ^ k - (m : ℝ)| ≤ (3 / 4 : ℝ) ^ k := by
    rw [abs_sub_comm, abs_of_pos hdiff_pos, hdiff_eq]
    calc
      ((2 : ℝ) ^ k - (r : ℝ)) / (2 : ℝ) ^ k
          ≤ (q : ℝ) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right (by linarith) h2k_pos.le
      _ ≤ (3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hq_le_pow h2k_pos.le
      _ = (3 / 4 : ℝ) ^ k := by rw [← div_pow]; norm_num
  have h34_exp : (3 / 4 : ℝ) ^ k = Real.exp (-Real.log (4 / 3 : ℝ) * (k : ℝ)) := by
    have hpos34 : (0 : ℝ) < (3 / 4 : ℝ) ^ k := by positivity
    rw [← Real.exp_log hpos34, Real.log_pow]
    have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hinv]
    congr 1
    ring
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hexp_le : Real.exp (-Real.log (4 / 3 : ℝ) * (k : ℝ)) ≤ Real.exp (-ε * (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    dsimp [ε]
    nlinarith
  have hspec := hmahler m
  linarith

/-- The two forms of the Dickson-Pillai quantity agree. -/
theorem two_pow_mul_fract_three_halves_pow :
    ∀ k : ℕ, (2 : ℝ) ^ k * Int.fract ((3 / 2 : ℝ) ^ k) + (⌊(3 / 2 : ℝ) ^ k⌋ : ℝ) =
      ((3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k : ℕ) : ℝ) := by
  intro k
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdm : 3 ^ k = 2 ^ k * (3 ^ k / 2 ^ k) + 3 ^ k % 2 ^ k := (Nat.div_add_mod _ _).symm
  have hrlt : 3 ^ k % 2 ^ k < 2 ^ k := Nat.mod_lt (3 ^ k) (by positivity : 0 < 2 ^ k)
  generalize 3 ^ k / 2 ^ k = q at hdm ⊢
  generalize 3 ^ k % 2 ^ k = r at hdm hrlt ⊢
  have hdm' : ((3 : ℝ) ^ k) = (2 : ℝ) ^ k * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdm
  have hr : (r : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hrlt
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have h32 : (2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k = (3 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  have hfl : ⌊(3 / 2 : ℝ) ^ k⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · have : (2 : ℝ) ^ k * (q : ℝ) ≤ (2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k := by linarith
      exact le_of_mul_le_mul_left this h2
    · have : (2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k < (2 : ℝ) ^ k * ((q : ℝ) + 1) := by linarith
      exact lt_of_mul_lt_mul_left this h2.le
  rw [Int.fract, hfl]
  push_cast
  linear_combination h32 + hdm'

/-- Waring / Mahler threshold in fractional-part form:
`(2 : ℝ) ^ k * Int.fract ((3 / 2 : ℝ) ^ k) + ⌊(3 / 2 : ℝ) ^ k⌋ < 2 ^ k` eventually. -/
theorem mahler_waring_three_halves_threshold :
    ∀ᶠ k : ℕ in Filter.atTop, (2 : ℝ) ^ k * Int.fract ((3 / 2 : ℝ) ^ k) + (⌊(3 / 2 : ℝ) ^ k⌋ : ℝ) < (2 : ℝ) ^ k := by
  refine dickson_pillai_condition_eventually.mono fun k hk => ?_
  rw [two_pow_mul_fract_three_halves_pow k]
  exact_mod_cast hk

/- ## Section 4: Smooth-Denominator Thue Inequality Finiteness -/

private lemma exists_smooth_denom_y_bound (F : Polynomial ℤ)
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ F.natDegree) (T : Finset ℕ) (hT : ∀ Q ∈ T, 2 ≤ Q)
    (C₁ κ : ℝ) (hκ : κ < (F.natDegree : ℝ) - 1) :
    ∃ B : ℕ, ∀ x : ℤ, ∀ y : ℕ, 1 ≤ y → IsCoprime x (y : ℤ) →
      (∃ σ : ℕ → ℕ, y = ∏ Q ∈ T, Q ^ σ Q) → B ≤ y →
        C₁ * (y : ℝ) ^ κ < |((thueEval F x (y : ℤ) : ℤ) : ℝ)| := by
  by_contra hnot
  push Not at hnot
  let d : ℕ := F.natDegree
  let μ : ℝ := (d : ℝ) - κ
  have hμ_gt1 : 1 < μ := by
    dsimp [μ, d]
    linarith
  obtain ⟨α, hα_inj, hα_root, hFC_norm⟩ := complex_root_factorization F hF_irr
  let P : Fin d → ℕ → Prop := fun i B =>
    ∃ x : ℤ, ∃ y : ℕ, B ≤ y ∧ 1 ≤ y ∧ IsCoprime x (y : ℤ) ∧
      (∃ σ : ℕ → ℕ, y = ∏ Q ∈ T, Q ^ σ Q) ∧
      ‖(x : ℂ) / (y : ℂ) - α i‖ ≤ (C₁ / rootSepProd α i) / (y : ℝ) ^ μ
  have hP_mono : ∀ i {a b : ℕ}, a ≤ b → P i b → P i a := by
    rintro i a b hab ⟨x, y, hby, hy1, hcop, hσ, hdist⟩
    exact ⟨x, y, hab.trans hby, hy1, hcop, hσ, hdist⟩
  have hP_all : ∀ B : ℕ, ∃ i : Fin d, P i B := by
    intro B
    obtain ⟨x, y, hy1, hcop, hσ, hBy, hleC⟩ := hnot B
    obtain ⟨i₀, hi₀⟩ := exists_root_approx_of_thueEval_le_rpow F (by omega) hα_inj hFC_norm hy1 hleC
    exact ⟨i₀, x, y, hBy, hy1, hcop, hσ, hi₀⟩
  obtain ⟨i₀, hi₀⟩ := fin_pigeonhole_unbounded P hP_mono hP_all
  let C₀ : ℝ := max 1 (C₁ / rootSepProd α i₀)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hi₀' : ∀ B : ℕ, ∃ x : ℤ, ∃ y : ℕ, B ≤ y ∧ 1 ≤ y ∧ IsCoprime x (y : ℤ) ∧
      (∃ σ : ℕ → ℕ, y = ∏ Q ∈ T, Q ^ σ Q) ∧
      ‖(x : ℂ) / (y : ℂ) - α i₀‖ ≤ C₀ / (y : ℝ) ^ μ := by
    intro B
    obtain ⟨x, y, hBy, hy1, hcop, hσ, hdist⟩ := hi₀ B
    have hy_pow_pos : (0 : ℝ) < (y : ℝ) ^ μ := Real.rpow_pos_of_pos (by exact_mod_cast hy1) μ
    refine ⟨x, y, hBy, hy1, hcop, hσ, hdist.trans ?_⟩
    exact div_le_div_of_nonneg_right (le_max_right _ _) hy_pow_pos.le
  by_cases him : (α i₀).im = 0
  · let r : ℝ := (α i₀).re
    obtain ⟨hα_alg, _, hrat_ne, hnorm_eq⟩ :=
      real_root_isAlgebraic_and_minpoly_deg F hF_irr hd him (hα_root i₀)
    have hr0 : r ≠ 0 := by simpa using hrat_ne 0 1 le_rfl
    let ε : ℝ := (μ - 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let S_set : Set (ℤ × ℕ) :=
      {xy : ℤ × ℕ | 1 ≤ xy.2 ∧ IsCoprime xy.1 (xy.2 : ℤ) ∧
        (∃ (u : ℤ) (ρ : ℕ → ℕ), xy.1 = u * ∏ P ∈ (∅ : Finset ℕ), (P : ℤ) ^ ρ P ∧
          |(u : ℝ)| ≤ 1 * |(xy.1 : ℝ)| ^ (1 : ℝ)) ∧
        (∃ (v : ℕ) (σ : ℕ → ℕ), xy.2 = v * ∏ Q ∈ T, Q ^ σ Q ∧ (v : ℝ) ≤ 1 * (xy.2 : ℝ) ^ (0 : ℝ)) ∧
        |r - (xy.1 : ℝ) / (xy.2 : ℝ)| < (xy.2 : ℝ) ^ (-(1 + ε))}
    have hS_fin : S_set.Finite :=
      ridout_finite_set r hα_alg hr0 ∅ T (fun _ h => by simp at h) hT 1 0 1 (1 + ε)
        zero_le_one le_rfl le_rfl (by linarith)
    obtain ⟨M, hM⟩ := (hS_fin.image Prod.snd).bddAbove
    let B₀ : ℕ := max (Nat.ceil (C₀ ^ (1 / ε)) + 1) (M + 1)
    obtain ⟨x, y, hBy, hy1, hcop, ⟨σ, hσ⟩, hdist⟩ := hi₀' B₀
    have hy_gt_ceil : C₀ ^ (1 / ε) < (y : ℝ) := by
      have h1 : Nat.ceil (C₀ ^ (1 / ε)) + 1 ≤ B₀ := le_max_left _ _
      have h2 : Nat.ceil (C₀ ^ (1 / ε)) < y := by omega
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h2)
    have hC₀_lt : C₀ < (y : ℝ) ^ ε := by
      have h1 := Real.rpow_lt_rpow (by positivity) hy_gt_ceil hε
      rwa [← Real.rpow_mul hC₀_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
    have hdist_lt : |r - (x : ℝ) / (y : ℝ)| < (y : ℝ) ^ (-(1 + ε)) := by
      have hdiv_lt : C₀ / (y : ℝ) ^ μ < (y : ℝ) ^ ε / (y : ℝ) ^ μ :=
        div_lt_div_of_pos_right hC₀_lt (Real.rpow_pos_of_pos hy_pos μ)
      have hexp : (y : ℝ) ^ ε / (y : ℝ) ^ μ = (y : ℝ) ^ (-(1 + ε)) := by
        rw [← Real.rpow_sub hy_pos]
        congr 1
        dsimp [ε]
        ring
      rw [hnorm_eq x y]
      exact hdist.trans_lt (hdiv_lt.trans_eq hexp)
    have hmem_S : (x, y) ∈ S_set :=
      ⟨hy1, hcop, ⟨x, fun _ => 0, by simp, by simp [Real.rpow_one]⟩,
        ⟨1, σ, by simp [hσ], by simp [Real.rpow_zero]⟩, hdist_lt⟩
    have hy_le_M : y ≤ M := hM ⟨(x, y), hmem_S, rfl⟩
    have hM_lt_B₀ : M + 1 ≤ B₀ := le_max_right _ _
    omega
  · let B : ℕ := Nat.ceil (C₀ / |(α i₀).im|) + 1
    obtain ⟨x, y, hBy, hy1, _, _, hdist⟩ := hi₀' B
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
    have hy1_R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
    have hym : |(α i₀).im| ≤ ‖(x : ℂ) / (y : ℂ) - α i₀‖ := by
      have him_eq : ((x : ℂ) / (y : ℂ) - α i₀).im = - (α i₀).im := by
        have hreal : (x : ℂ) / (y : ℂ) = (((x : ℝ) / (y : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [Complex.sub_im, hreal, Complex.ofReal_im, zero_sub]
      calc
        |(α i₀).im| = |- (α i₀).im| := (abs_neg _).symm
        _ = |((x : ℂ) / (y : ℂ) - α i₀).im| := by rw [him_eq]
        _ ≤ ‖(x : ℂ) / (y : ℂ) - α i₀‖ := Complex.abs_im_le_norm _
    have hy_le_pow : (y : ℝ) ≤ (y : ℝ) ^ μ := by
      calc
        (y : ℝ) = (y : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (y : ℝ) ^ μ := Real.rpow_le_rpow_of_exponent_le hy1_R (by linarith)
    have hdiv_le : C₀ / (y : ℝ) ^ μ ≤ C₀ / (y : ℝ) :=
      div_le_div_of_nonneg_left hC₀_pos.le hy_pos hy_le_pow
    have him_pos : 0 < |(α i₀).im| := abs_pos.mpr him
    have hy_le_ceil : (y : ℝ) ≤ C₀ / |(α i₀).im| := by
      have h1 : |(α i₀).im| ≤ C₀ / (y : ℝ) := hym.trans (hdist.trans hdiv_le)
      exact (le_div_iff₀ him_pos).mpr (by rwa [le_div_iff₀ hy_pos, mul_comm] at h1)
    have hB_lt : C₀ / |(α i₀).im| < (B : ℝ) := by
      have hceil := Nat.le_ceil (C₀ / |(α i₀).im|)
      dsimp [B]
      push_cast
      linarith
    have hBy_R : (B : ℝ) ≤ (y : ℝ) := by exact_mod_cast hBy
    linarith

/-- Smooth-denominator Thue inequality finiteness: for irreducible `F : ℤ[X]` over `ℚ`
with `2 ≤ F.natDegree`, finite `T` of bases `≥ 2`, and `κ < F.natDegree - 1`, there are
only finitely many coprime pairs `(x, y)` with `T`-smooth `y` satisfying
`|thueEval F x y| ≤ C * y ^ κ`. -/
theorem smooth_denom_thue_inequality_finite :
    ∀ (F : Polynomial ℤ), Irreducible (F.map (Int.castRingHom ℚ)) → 2 ≤ F.natDegree →
      ∀ (T : Finset ℕ), (∀ Q ∈ T, 2 ≤ Q) →
      ∀ (C κ : ℝ), κ < (F.natDegree : ℝ) - 1 →
        {xy : ℤ × ℕ | 1 ≤ xy.2 ∧ IsCoprime xy.1 (xy.2 : ℤ) ∧
          (∃ σ : ℕ → ℕ, xy.2 = ∏ Q ∈ T, Q ^ σ Q) ∧
          |(thueEval F xy.1 (xy.2 : ℤ) : ℝ)| ≤ C * (xy.2 : ℝ) ^ κ}.Finite := by
  intro F hF hd T hT C κ hκ
  let C' : ℝ := max C 1
  let κ' : ℝ := max κ 0
  have hC' : 1 ≤ C' := le_max_right C 1
  have hκ'0 : 0 ≤ κ' := le_max_right κ 0
  have hκ' : κ' < (F.natDegree : ℝ) - 1 := by
    refine max_lt hκ ?_
    have hdR : (2 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨B, hB⟩ := exists_smooth_denom_y_bound F hF hd T hT C' κ' hκ'
  let M : ℝ := leadDomConst F
  have hM1 : 1 ≤ M := leadDomConst_ge_one F
  let K : ℤ := ⌈max (2 * C') (M * (B : ℝ))⌉
  let S_fin : Finset (ℤ × ℕ) := Finset.Icc (-K) K ×ˢ Finset.range B
  refine S_fin.finite_toSet.subset ?_
  rintro ⟨x, y⟩ ⟨hy1, hcop, hσ, hmem⟩
  change |((thueEval F x (y : ℤ) : ℤ) : ℝ)| ≤ C * (y : ℝ) ^ κ at hmem
  have hy1_R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
  have hmem' : |((thueEval F x (y : ℤ) : ℤ) : ℝ)| ≤ C' * (y : ℝ) ^ κ' := by
    have hrpow_nn : (0 : ℝ) ≤ (y : ℝ) ^ κ := Real.rpow_nonneg (by linarith) κ
    have hrpow_le : (y : ℝ) ^ κ ≤ (y : ℝ) ^ κ' :=
      Real.rpow_le_rpow_of_exponent_le hy1_R (le_max_left κ 0)
    calc
      |((thueEval F x (y : ℤ) : ℤ) : ℝ)| ≤ C * (y : ℝ) ^ κ := hmem
      _ ≤ C' * (y : ℝ) ^ κ := mul_le_mul_of_nonneg_right (le_max_left C 1) hrpow_nn
      _ ≤ C' * (y : ℝ) ^ κ' := mul_le_mul_of_nonneg_left hrpow_le (by linarith)
  have hy_lt : y < B := by
    by_contra hge
    exact absurd hmem' (not_le_of_gt (hB x y hy1 hcop hσ (Nat.le_of_not_lt hge)))
  have hy_abs : |((y : ℤ) : ℝ)| = (y : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg y)]
  have hx_bd : |(x : ℝ)| ≤ max (2 * C') (M * (B : ℝ)) := by
    by_cases hdom : M * (y : ℝ) ≤ |(x : ℝ)|
    · have hy_le_x : (y : ℝ) ≤ |(x : ℝ)| := by
        calc
          (y : ℝ) = 1 * (y : ℝ) := (one_mul _).symm
          _ ≤ M * (y : ℝ) := mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg y)
          _ ≤ |(x : ℝ)| := hdom
      have hrpow_x : (y : ℝ) ^ κ' ≤ |(x : ℝ)| ^ κ' :=
        Real.rpow_le_rpow (Nat.cast_nonneg y) hy_le_x hκ'0
      have heval_x : |((thueEval F x (y : ℤ) : ℤ) : ℝ)| ≤ C' * |(x : ℝ)| ^ κ' :=
        hmem'.trans (mul_le_mul_of_nonneg_left hrpow_x (by linarith))
      have hdom' : leadDomConst F * |((y : ℤ) : ℝ)| ≤ |(x : ℝ)| := by rwa [hy_abs]
      exact (abs_x_le_of_lead_dom_rpow F hd hC' hκ' hdom' heval_x).1.trans (le_max_left _ _)
    · have hx_lt : |(x : ℝ)| < M * (y : ℝ) := lt_of_not_ge hdom
      have hy_le_B : (y : ℝ) ≤ (B : ℝ) := by exact_mod_cast hy_lt.le
      have hx_le : |(x : ℝ)| ≤ M * (B : ℝ) :=
        hx_lt.le.trans (mul_le_mul_of_nonneg_left hy_le_B (by linarith))
      exact hx_le.trans (le_max_right _ _)
  have hx_int : -K ≤ x ∧ x ≤ K :=
    abs_le.mp (by exact_mod_cast hx_bd.trans (Int.le_ceil _))
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨hx_int, hy_lt⟩

/- ## Section 5: O3 Specification Controls -/

/-- O3 integer-base control for `mahler_rat_pow`: the `θ.den ≠ 1` hypothesis is
necessary because integer `θ = 2` hits `m = 2 ^ n` with zero error. -/
theorem o3_mahler_rat_pow_fails_for_integers :
    ¬ ∀ θ : ℚ, 1 < θ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℤ, Real.exp (-ε * (n : ℝ)) < |(θ : ℝ) ^ n - (m : ℝ)| := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h 2 (by norm_num) 1 zero_lt_one)
  have hspec := hN N le_rfl ((2 : ℤ) ^ N)
  have hzero : |((2 : ℚ) : ℝ) ^ N - (((2 : ℤ) ^ N : ℤ) : ℝ)| = 0 := by
    push_cast
    simp
  rw [hzero] at hspec
  exact absurd hspec (not_lt_of_gt (Real.exp_pos _))

/-- The Dickson-Pillai condition, strict, for `2 ≤ k ≤ 40`. -/
theorem o3_dickson_pillai_small_cases :
    ∀ k : ℕ, 2 ≤ k → k ≤ 40 → 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k := by
  intro k h1 h2
  interval_cases k <;> norm_num

/-- Equality at `k = 1`: the strict inequality needs `2 ≤ k`. -/
theorem o3_dickson_pillai_equality_at_one : 3 ^ 1 % 2 ^ 1 + 3 ^ 1 / 2 ^ 1 = 2 ^ 1 := by norm_num

open PiTower.Round8RidoutFiniteSet (ridout_finite_set) in
/-- O3 control: `ridout_finite_set` needs no upper bound on `μ` and `ν`. -/
theorem o3_ridout_finite_set_statement :
    ∀ α : ℝ, IsAlgebraic ℚ α → α ≠ 0 → ∀ S T : Finset ℕ, (∀ P ∈ S, 2 ≤ P) → (∀ Q ∈ T, 2 ≤ Q) →
      ∀ μ ν c κ : ℝ, 0 ≤ μ → 0 ≤ ν → 1 ≤ c → μ + ν < κ →
      {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
        (∃ (u : ℤ) (ρ : ℕ → ℕ), x.1 = u * ∏ P ∈ S, (P : ℤ) ^ ρ P ∧ |(u : ℝ)| ≤ c * |(x.1 : ℝ)| ^ μ) ∧
        (∃ (v : ℕ) (σ : ℕ → ℕ), x.2 = v * ∏ Q ∈ T, Q ^ σ Q ∧ (v : ℝ) ≤ c * (x.2 : ℝ) ^ ν) ∧
        |α - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}.Finite :=
  fun α hα hα0 S T hS hT μ ν c κ hμ hν hc hκ =>
    ridout_finite_set α hα hα0 S T hS hT μ ν c κ hμ hν hc hκ

/-- O3 control: coprimality is needed in the theorem on rational powers. -/
theorem o3_mahler_pow_requires_coprime :
    ∀ n : ℕ, ∃ m : ℤ, |((6 : ℝ) / (3 : ℝ)) ^ n - (m : ℝ)| = 0 := by
  intro n
  refine ⟨2 ^ n, ?_⟩
  have : ((6 : ℝ) / 3) = 2 := by norm_num
  rw [this]
  push_cast
  simp

end

end PiTower.Staging.W22B2MahlerCompositePowAndRidoutThue
