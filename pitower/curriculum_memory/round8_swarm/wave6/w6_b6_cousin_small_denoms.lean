/-
Copyright (c) 2026 PiTower Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PiTower.Verified.IntervalBounds
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.FunctionalTowerAndModularDenom
import Mathlib.Tactic

/-!
# Round 8 Wave 6: Unconditional Small-Denominator Exclusions & Sharp Functional Independence

This module establishes:
1. **Generic strict-bracket denominator exclusion** (`rat_den_gt_of_strict_bracket` and
   `rat_den_ge_of_strict_bracket`): if `a < x < b` with `a, b : ℚ` and no fraction `p / q`
   lies in `(a, b)` for `1 ≤ q < N`, then any rational `r = x` must satisfy `N ≤ r.den`.
2. **Unconditional small-denominator exclusions** via certified rational enclosures:
   - `pi_pow_pi_rat_den_ge_eleven`: `∀ r : ℚ, (r : ℝ) = Real.pi ^ Real.pi → 11 ≤ r.den`
     (from `3646 / 100 < Real.pi ^ Real.pi < 3647 / 100`, which excludes all `1 ≤ q ≤ 10`).
   - `two_pow_two_sqrt2_rat_den_ge_twenty_one`:
     `∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) → 21 ≤ r.den`
     (from `634 / 100 < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < 6349 / 1000`, which excludes all `1 ≤ q ≤ 20`).
   - `superRoot4_two_rat_den_ge_twenty_one`:
     `∀ r : ℚ, (r : ℝ) = PiTower.superRoot4 2 → 21 ≤ r.den`
     (from `MoonshotSuperRootDichotomyAndBounds.superRoot4_two_bounds`, excluding all `1 ≤ q ≤ 20`).
3. **Sharp functional algebraic independence of `(x, e^x, x^x, ^3 x)` on `(1, ∞)`**:
   `algIndep_real_id_exp_tet2_tet3_Ioi` (and `algIndep_real_id_exp_tet2_tet3_Ioi_real`),
   proved unconditionally via asymptotic tower dominance (`^3 x ≫ (x^x)^M ≫ (e^x)^M ≫ x^M`).
4. **O3 Control**: `o3_wide_bracket_allows_den_two` verifies `365 / 10 = 73 / 2` has `den = 2`
   and lies in `(36.4, 36.6)`, demonstrating why the tighter bracket `(36.46, 36.47)` is needed.
-/

namespace PiTower.Staging.W6B6CousinSmallDenoms

open Filter Topology PiTower.FunctionalTowerAndModularDenom

/-! ## Section 1: Generic Strict-Bracket Denominator Exclusion -/

/-- If `a < x < b` for `a, b : ℚ` and no rational `p / q` (`p : ℤ`) lies strictly
between `a` and `b`, then no rational `r` with `(r : ℝ) = x` can have denominator `q`. -/
theorem rat_den_gt_of_strict_bracket {x : ℝ} {a b : ℚ}
    (hlo : (a : ℝ) < x) (hhi : x < (b : ℝ))
    (q : ℕ) (_hq : 0 < q)
    (hno : ∀ p : ℤ, ¬ (a < (p : ℚ) / q ∧ (p : ℚ) / q < b)) :
    ∀ r : ℚ, (r : ℝ) = x → r.den ≠ q := by
  intro r hr hden
  have har : a < r := by
    exact_mod_cast (hr ▸ hlo : (a : ℝ) < (r : ℝ))
  have hrb : r < b := by
    exact_mod_cast (hr ▸ hhi : (r : ℝ) < (b : ℝ))
  have hfrac : r = (r.num : ℚ) / q := by
    rw [← hden]
    exact (Rat.num_div_den r).symm
  rw [hfrac] at har hrb
  exact hno r.num ⟨har, hrb⟩

/-- Uniform small-denominator exclusion: if `a < x < b` and no fraction `p / q` with `1 ≤ q < N`
lies in `(a, b)`, then every rational `r` with `(r : ℝ) = x` has `N ≤ r.den`. -/
theorem rat_den_ge_of_strict_bracket {x : ℝ} {a b : ℚ}
    (hlo : (a : ℝ) < x) (hhi : x < (b : ℝ)) (N : ℕ)
    (hno : ∀ q ∈ Finset.Ico 1 N, ∀ p : ℤ, ¬ (a < (p : ℚ) / q ∧ (p : ℚ) / q < b)) :
    ∀ r : ℚ, (r : ℝ) = x → N ≤ r.den := by
  intro r hr
  by_contra hlt
  push Not at hlt
  have hmem : r.den ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨r.pos, hlt⟩
  exact rat_den_gt_of_strict_bracket hlo hhi r.den r.pos (hno r.den hmem) r hr rfl

/-- Pure-natural exclusion helper: if `B * (q + 1) ≤ D * ((A * (q + 1)) / D + 1)` for all
`q : Fin M`, then no rational `p / q` with `1 ≤ q < M + 1` lies in `(A / D, B / D)`. -/
private lemma no_rat_in_Ioo_of_fin_nat {A B D : ℕ} (hD : 0 < D) (M : ℕ)
    (h : ∀ q : Fin M, B * (q.1 + 1) ≤ D * ((A * (q.1 + 1)) / D + 1)) :
    ∀ q ∈ Finset.Ico 1 (M + 1), ∀ p : ℤ,
      ¬ ((A : ℚ) / D < (p : ℚ) / q ∧ (p : ℚ) / q < (B : ℚ) / D) := by
  intro q hq p ⟨hp1, hp2⟩
  rcases Finset.mem_Ico.mp hq with ⟨hq1, hqM⟩
  have hqpos : (0 : ℚ) < q := Nat.cast_pos.mpr hq1
  have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have h1 : (A : ℚ) * q < (p : ℚ) * D := by
    rw [div_lt_div_iff₀ hDpos hqpos] at hp1
    linarith
  have h2 : (p : ℚ) * D < (B : ℚ) * q := by
    rw [div_lt_div_iff₀ hqpos hDpos] at hp2
    linarith
  have hp_nonneg : 0 ≤ p := by
    have : (0 : ℚ) < (p : ℚ) * D := lt_of_le_of_lt (by positivity) h1
    have : (0 : ℚ) < p := pos_of_mul_pos_left this hDpos.le
    exact_mod_cast this.le
  lift p to ℕ using hp_nonneg
  have h1n : A * q < p * D := by exact_mod_cast h1
  have h2n : p * D < B * q := by exact_mod_cast h2
  have hdiv : (A * q) / D + 1 ≤ p := by
    have hlt : (A * q) / D < p := (Nat.div_lt_iff_lt_mul hD).mpr h1n
    omega
  have hmul : D * ((A * q) / D + 1) ≤ D * p := Nat.mul_le_mul_left D hdiv
  have hqfin := h ⟨q - 1, by omega⟩
  have hqeq : (⟨q - 1, by omega⟩ : Fin M).1 + 1 = q := by simp; omega
  rw [hqeq] at hqfin
  nlinarith

/-! ## Section 2: Certified Rational Enclosures & Small-Denominator Exclusions -/

/-- Helper: `Real.exp` enclosure on `|x| ≤ 1` from `IntervalBounds.exp_taylor_bounds` at `n = 7`. -/
private lemma exp_bounds_n7 {x : ℝ} (hx : |x| ≤ 1) :
    (∑ m ∈ Finset.range 7, x ^ m / m.factorial) - |x| ^ 7 * (8 / 35280) ≤ Real.exp x ∧
      Real.exp x ≤
        (∑ m ∈ Finset.range 7, x ^ m / m.factorial) + |x| ^ 7 * (8 / 35280) := by
  have h := PiTower.exp_taylor_bounds hx (n := 7) (by norm_num)
  norm_num [Nat.factorial] at h ⊢
  exact h

/-- Certified rational enclosure `3646 / 100 < Real.pi ^ Real.pi < 3647 / 100`. -/
theorem pi_pow_pi_bounds :
    (3646 / 100 : ℝ) < Real.pi ^ Real.pi ∧ Real.pi ^ Real.pi < 3647 / 100 := by
  have hpi := PiTower.pi_bounds_d28
  have hlog := PiTower.log_pi_bounds_d27
  have hpi_lo : (31415926 / 10 ^ 7 : ℝ) < Real.pi := by linarith [hpi.1]
  have hpi_hi : Real.pi < (31415927 / 10 ^ 7 : ℝ) := by linarith [hpi.2]
  have hlog_lo : (11447298 / 10 ^ 7 : ℝ) < Real.log Real.pi := by linarith [hlog.1]
  have hlog_hi : Real.log Real.pi < (11447299 / 10 ^ 7 : ℝ) := by linarith [hlog.2]
  set x : ℝ := Real.pi * Real.log Real.pi / 8
  have hx_lo : (449534 / 10 ^ 6 : ℝ) ≤ x := by
    have hmul : (31415926 / 10 ^ 7 : ℝ) * (11447298 / 10 ^ 7) ≤ Real.pi * Real.log Real.pi :=
      mul_le_mul hpi_lo.le hlog_lo.le (by norm_num) (by linarith)
    calc (449534 / 10 ^ 6 : ℝ)
        ≤ (31415926 / 10 ^ 7 : ℝ) * (11447298 / 10 ^ 7) / 8 := by norm_num
      _ ≤ x := by dsimp [x]; linarith
  have hx_hi : x ≤ (449535 / 10 ^ 6 : ℝ) := by
    have hmul : Real.pi * Real.log Real.pi ≤ (31415927 / 10 ^ 7 : ℝ) * (11447299 / 10 ^ 7) :=
      mul_le_mul hpi_hi.le hlog_hi.le (by linarith) (by norm_num)
    calc x
        ≤ (31415927 / 10 ^ 7 : ℝ) * (11447299 / 10 ^ 7) / 8 := by dsimp [x]; linarith
      _ ≤ (449535 / 10 ^ 6 : ℝ) := by norm_num
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx_abs_hi : |x| ≤ 45 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_raw := exp_bounds_n7 hx_abs
  have hexp_x : (1567579 / 10 ^ 6 : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ (1567584 / 10 ^ 6 : ℝ) := by
    have hpow_lo : ∀ m : ℕ, (449534 / 10 ^ 6 : ℝ) ^ m ≤ x ^ m :=
      fun m => pow_le_pow_left₀ (by norm_num) hx_lo m
    have hpow_hi : ∀ m : ℕ, x ^ m ≤ (449535 / 10 ^ 6 : ℝ) ^ m :=
      fun m => pow_le_pow_left₀ (by linarith) hx_hi m
    have herr : |x| ^ 7 * (8 / 35280 : ℝ) ≤ (45 / 100 : ℝ) ^ 7 * (8 / 35280) := by gcongr
    have hsum_lo :
        (∑ m ∈ Finset.range 7, (449534 / 10 ^ 6 : ℝ) ^ m / m.factorial) ≤
          ∑ m ∈ Finset.range 7, x ^ m / m.factorial :=
      Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right (hpow_lo m) (by positivity)
    have hsum_hi :
        (∑ m ∈ Finset.range 7, x ^ m / m.factorial) ≤
          ∑ m ∈ Finset.range 7, (449535 / 10 ^ 6 : ℝ) ^ m / m.factorial :=
      Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right (hpow_hi m) (by positivity)
    have hnum_lo : (1567579 / 10 ^ 6 : ℝ) ≤
        (∑ m ∈ Finset.range 7, (449534 / 10 ^ 6 : ℝ) ^ m / m.factorial) -
          (45 / 100 : ℝ) ^ 7 * (8 / 35280) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    have hnum_hi :
        (∑ m ∈ Finset.range 7, (449535 / 10 ^ 6 : ℝ) ^ m / m.factorial) +
          (45 / 100 : ℝ) ^ 7 * (8 / 35280) ≤ (1567584 / 10 ^ 6 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    exact ⟨by linarith [hexp_raw.1], by linarith [hexp_raw.2]⟩
  have hexp_2x := PiTower.exp_sq_step (lo := 1567579 / 10 ^ 6) (hi := 1567584 / 10 ^ 6)
    (lo' := 2457303 / 10 ^ 6) (hi' := 2457320 / 10 ^ 6)
    (by norm_num) hexp_x (by norm_num) (by norm_num)
  have hexp_4x := PiTower.exp_sq_step (lo := 2457303 / 10 ^ 6) (hi := 2457320 / 10 ^ 6)
    (lo' := 6038338 / 10 ^ 6) (hi' := 6038422 / 10 ^ 6)
    (by norm_num) hexp_2x (by norm_num) (by norm_num)
  have hexp_8x := PiTower.exp_sq_step (lo := 6038338 / 10 ^ 6) (hi := 6038422 / 10 ^ 6)
    (lo' := 3646152 / 10 ^ 5) (hi' := 3646255 / 10 ^ 5)
    (by norm_num) hexp_4x (by norm_num) (by norm_num)
  have h8x_eq : 2 * (2 * (2 * x)) = Real.pi * Real.log Real.pi := by simp [x]; ring
  rw [Real.rpow_def_of_pos Real.pi_pos, mul_comm (Real.log Real.pi) Real.pi, ← h8x_eq]
  exact ⟨by linarith [hexp_8x.1], by linarith [hexp_8x.2]⟩

/-- **Unconditional small-denominator exclusion (`q ≤ 10`) for `π^π`:**
Every rational `r = π^π` satisfies `11 ≤ r.den`. -/
theorem pi_pow_pi_rat_den_ge_eleven :
    ∀ r : ℚ, (r : ℝ) = Real.pi ^ Real.pi → 11 ≤ r.den :=
  rat_den_ge_of_strict_bracket (a := (3646 : ℚ) / 100) (b := (3647 : ℚ) / 100)
    (by push_cast; exact pi_pow_pi_bounds.1) (by push_cast; exact pi_pow_pi_bounds.2) 11
    (no_rat_in_Ioo_of_fin_nat (A := 3646) (B := 3647) (D := 100) (by norm_num) 10 (by decide))

/-- Certified enclosure `141421 / 10 ^ 5 < Real.sqrt 2 < 141422 / 10 ^ 5`. -/
private lemma sqrt_two_bounds :
    (141421 / 10 ^ 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 141422 / 10 ^ 5 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Certified enclosure `693147 / 10 ^ 6 < Real.log 2 < 693148 / 10 ^ 6` from `IntervalBounds`. -/
private lemma log_two_bounds :
    (693147 / 10 ^ 6 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 10 ^ 6 := by
  have h2 : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
  have hlog2 : Real.log 2 = 2 * Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) := by
    conv_lhs => rw [h2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h43 := PiTower.log_four_div_three_bounds
  have h98 := PiTower.log_nine_div_eight_bounds
  rw [hlog2]
  exact ⟨by linarith [h43.1, h98.1], by linarith [h43.2, h98.2]⟩

/-- Certified rational enclosure `634 / 100 < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < 6349 / 1000`. -/
theorem two_pow_two_sqrt2_bounds :
    (634 / 100 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < 6349 / 1000 := by
  have hs2 := sqrt_two_bounds
  have hl2 := log_two_bounds
  set u : ℝ := Real.sqrt 2 * Real.log 2 / 2
  have hu_lo : (490127 / 10 ^ 6 : ℝ) ≤ u := by
    have hmul : (141421 / 10 ^ 5 : ℝ) * (693147 / 10 ^ 6) ≤ Real.sqrt 2 * Real.log 2 :=
      mul_le_mul hs2.1.le hl2.1.le (by norm_num) (by linarith)
    calc (490127 / 10 ^ 6 : ℝ)
        ≤ (141421 / 10 ^ 5 : ℝ) * (693147 / 10 ^ 6) / 2 := by norm_num
      _ ≤ u := by dsimp [u]; linarith
  have hu_hi : u ≤ (490132 / 10 ^ 6 : ℝ) := by
    have hmul : Real.sqrt 2 * Real.log 2 ≤ (141422 / 10 ^ 5 : ℝ) * (693148 / 10 ^ 6) :=
      mul_le_mul hs2.2.le hl2.2.le (by linarith) (by norm_num)
    calc u
        ≤ (141422 / 10 ^ 5 : ℝ) * (693148 / 10 ^ 6) / 2 := by dsimp [u]; linarith
      _ ≤ (490132 / 10 ^ 6 : ℝ) := by norm_num
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_abs_hi : |u| ≤ 5 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_u_raw := exp_bounds_n7 hu_abs
  have hexp_u : (1632520 / 10 ^ 6 : ℝ) ≤ Real.exp u ∧ Real.exp u ≤ (1632533 / 10 ^ 6 : ℝ) := by
    have hpow_lo : ∀ m : ℕ, (490127 / 10 ^ 6 : ℝ) ^ m ≤ u ^ m :=
      fun m => pow_le_pow_left₀ (by norm_num) hu_lo m
    have hpow_hi : ∀ m : ℕ, u ^ m ≤ (490132 / 10 ^ 6 : ℝ) ^ m :=
      fun m => pow_le_pow_left₀ (by linarith) hu_hi m
    have herr : |u| ^ 7 * (8 / 35280 : ℝ) ≤ (5 / 10 : ℝ) ^ 7 * (8 / 35280) := by gcongr
    have hsum_lo :
        (∑ m ∈ Finset.range 7, (490127 / 10 ^ 6 : ℝ) ^ m / m.factorial) ≤
          ∑ m ∈ Finset.range 7, u ^ m / m.factorial :=
      Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right (hpow_lo m) (by positivity)
    have hsum_hi :
        (∑ m ∈ Finset.range 7, u ^ m / m.factorial) ≤
          ∑ m ∈ Finset.range 7, (490132 / 10 ^ 6 : ℝ) ^ m / m.factorial :=
      Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right (hpow_hi m) (by positivity)
    have hnum_lo : (1632520 / 10 ^ 6 : ℝ) ≤
        (∑ m ∈ Finset.range 7, (490127 / 10 ^ 6 : ℝ) ^ m / m.factorial) -
          (5 / 10 : ℝ) ^ 7 * (8 / 35280) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    have hnum_hi :
        (∑ m ∈ Finset.range 7, (490132 / 10 ^ 6 : ℝ) ^ m / m.factorial) +
          (5 / 10 : ℝ) ^ 7 * (8 / 35280) ≤ (1632533 / 10 ^ 6 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    exact ⟨by linarith [hexp_u_raw.1], by linarith [hexp_u_raw.2]⟩
  have hexp_2u := PiTower.exp_sq_step (lo := 1632520 / 10 ^ 6) (hi := 1632533 / 10 ^ 6)
    (lo' := 266512 / 10 ^ 5) (hi' := 266517 / 10 ^ 5)
    (by norm_num) hexp_u (by norm_num) (by norm_num)
  have h2s2_eq : (2 : ℝ) ^ Real.sqrt 2 = Real.exp (2 * u) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) (Real.sqrt 2)]
    congr 1; simp [u]; ring
  have h2s2_lo : (266512 / 10 ^ 5 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt 2 := h2s2_eq ▸ hexp_2u.1
  have h2s2_hi : (2 : ℝ) ^ Real.sqrt 2 ≤ (266517 / 10 ^ 5 : ℝ) := h2s2_eq ▸ hexp_2u.2
  set v : ℝ := (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 / 4
  have hv_lo : (461829 / 10 ^ 6 : ℝ) ≤ v := by
    have hmul : (266512 / 10 ^ 5 : ℝ) * (693147 / 10 ^ 6) ≤ (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 :=
      mul_le_mul h2s2_lo hl2.1.le (by norm_num) (by linarith)
    calc (461829 / 10 ^ 6 : ℝ)
        ≤ (266512 / 10 ^ 5 : ℝ) * (693147 / 10 ^ 6) / 4 := by norm_num
      _ ≤ v := by dsimp [v]; linarith
  have hv_hi : v ≤ (461840 / 10 ^ 6 : ℝ) := by
    have hmul : (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 ≤ (266517 / 10 ^ 5 : ℝ) * (693148 / 10 ^ 6) :=
      mul_le_mul h2s2_hi hl2.2.le (by linarith) (by norm_num)
    calc v
        ≤ (266517 / 10 ^ 5 : ℝ) * (693148 / 10 ^ 6) / 4 := by dsimp [v]; linarith
      _ ≤ (461840 / 10 ^ 6 : ℝ) := by norm_num
  have hv_abs : |v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hv_abs_hi : |v| ≤ 47 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_v_raw := exp_bounds_n7 hv_abs
  have hexp_v : (1586971 / 10 ^ 6 : ℝ) ≤ Real.exp v ∧ Real.exp v ≤ (1586992 / 10 ^ 6 : ℝ) := by
    have hpow_lo : ∀ m : ℕ, (461829 / 10 ^ 6 : ℝ) ^ m ≤ v ^ m :=
      fun m => pow_le_pow_left₀ (by norm_num) hv_lo m
    have hpow_hi : ∀ m : ℕ, v ^ m ≤ (461840 / 10 ^ 6 : ℝ) ^ m :=
      fun m => pow_le_pow_left₀ (by linarith) hv_hi m
    have herr : |v| ^ 7 * (8 / 35280 : ℝ) ≤ (47 / 100 : ℝ) ^ 7 * (8 / 35280) := by gcongr
    have hsum_lo :
        (∑ m ∈ Finset.range 7, (461829 / 10 ^ 6 : ℝ) ^ m / m.factorial) ≤
          ∑ m ∈ Finset.range 7, v ^ m / m.factorial :=
      Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right (hpow_lo m) (by positivity)
    have hsum_hi :
        (∑ m ∈ Finset.range 7, v ^ m / m.factorial) ≤
          ∑ m ∈ Finset.range 7, (461840 / 10 ^ 6 : ℝ) ^ m / m.factorial :=
      Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right (hpow_hi m) (by positivity)
    have hnum_lo : (1586971 / 10 ^ 6 : ℝ) ≤
        (∑ m ∈ Finset.range 7, (461829 / 10 ^ 6 : ℝ) ^ m / m.factorial) -
          (47 / 100 : ℝ) ^ 7 * (8 / 35280) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    have hnum_hi :
        (∑ m ∈ Finset.range 7, (461840 / 10 ^ 6 : ℝ) ^ m / m.factorial) +
          (47 / 100 : ℝ) ^ 7 * (8 / 35280) ≤ (1586992 / 10 ^ 6 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    exact ⟨by linarith [hexp_v_raw.1], by linarith [hexp_v_raw.2]⟩
  have hexp_2v := PiTower.exp_sq_step (lo := 1586971 / 10 ^ 6) (hi := 1586992 / 10 ^ 6)
    (lo' := 251847 / 10 ^ 5) (hi' := 251855 / 10 ^ 5)
    (by norm_num) hexp_v (by norm_num) (by norm_num)
  have hexp_4v := PiTower.exp_sq_step (lo := 251847 / 10 ^ 5) (hi := 251855 / 10 ^ 5)
    (lo' := 634269 / 10 ^ 5) (hi' := 634310 / 10 ^ 5)
    (by norm_num) hexp_2v (by norm_num) (by norm_num)
  have h4v_eq : 2 * (2 * v) = (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 := by simp [v]; ring
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_comm (Real.log 2) ((2 : ℝ) ^ Real.sqrt 2), ← h4v_eq]
  exact ⟨by linarith [hexp_4v.1], by linarith [hexp_4v.2]⟩

/-- **Unconditional small-denominator exclusion (`q ≤ 20`) for `2^(2^√2)`:**
Every rational `r = 2^(2^√2)` satisfies `21 ≤ r.den`. -/
theorem two_pow_two_sqrt2_rat_den_ge_twenty_one :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) → 21 ≤ r.den :=
  rat_den_ge_of_strict_bracket (a := (6340 : ℚ) / 1000) (b := (6349 : ℚ) / 1000)
    (by push_cast; linarith [two_pow_two_sqrt2_bounds.1])
    (by push_cast; exact two_pow_two_sqrt2_bounds.2) 21
    (no_rat_in_Ioo_of_fin_nat (A := 6340) (B := 6349) (D := 1000) (by norm_num) 20 (by decide))

/-- **Unconditional small-denominator exclusion (`q ≤ 20`) for `t_2 = superRoot4 2`:**
Every rational `r = PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 2` satisfies `21 ≤ r.den`. -/
theorem superRoot4_two_rat_den_ge_twenty_one :
    ∀ r : ℚ, (r : ℝ) = PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 2 → 21 ≤ r.den :=
  rat_den_ge_of_strict_bracket (a := (1446 : ℚ) / 1000) (b := (1447 : ℚ) / 1000)
    (by push_cast; exact PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_two_bounds.1)
    (by push_cast; exact PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_two_bounds.2) 21
    (no_rat_in_Ioo_of_fin_nat (A := 1446) (B := 1447) (D := 1000) (by norm_num) 20 (by decide))

/-! ## Section 3: Sharp Functional Independence of `(x, e^x, x^x, ^3 x)` on `(1, ∞)` -/

/-- Asymptotic scale sequence `[ ^3 x, x^x, e^x, x ]` in descending order of growth. -/
private noncomputable def scale4 : Fin 4 → ℝ → ℝ :=
  ![fun x => PiTower.tetration x 3,
    fun x => PiTower.tetration x 2,
    Real.exp,
    fun x => x]

private lemma scale4_tendsto_atTop (i : Fin 4) : Tendsto (scale4 i) atTop atTop := by
  fin_cases i
  · exact realTowerScale_tendsto_atTop 3
  · exact realTowerScale_tendsto_atTop 2
  · exact Real.tendsto_exp_atTop
  · exact tendsto_id

private lemma scale4_eventually_ge_one (i : Fin 4) : ∀ᶠ x in atTop, 1 ≤ scale4 i x :=
  (scale4_tendsto_atTop i).eventually_ge_atTop 1

private lemma exp_pow_div_tet2_tendsto_zero (d : ℕ) :
    Tendsto (fun x : ℝ => (Real.exp x) ^ d / PiTower.tetration x 2) atTop (nhds 0) := by
  have hexp_neg : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine squeeze_zero' ?_ ?_ hexp_neg
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_nonneg (pow_nonneg (Real.exp_pos x).le d)
      (PiTower.tetration_nonneg (by linarith) 2)
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop ((d : ℝ) + 1)] with x hx hlog
    rw [PiTower.tetration_exp_log (by linarith) 1, PiTower.tetration_one,
      ← Real.exp_nat_mul, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith

private lemma id_pow_div_exp_tendsto_zero (d : ℕ) :
    Tendsto (fun x : ℝ => x ^ d / Real.exp x) atTop (nhds 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  refine h.congr (fun x => ?_)
  rw [Real.exp_neg, div_eq_mul_inv]

private lemma id_eventually_le_exp : ∀ᶠ x in atTop, x ≤ Real.exp x := by
  have h := (id_pow_div_exp_tendsto_zero 1).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h] with x hx1
  rw [pow_one] at hx1
  exact (div_lt_one (Real.exp_pos x)).mp hx1 |>.le

private lemma exp_eventually_le_tet2 : ∀ᶠ x in atTop, Real.exp x ≤ PiTower.tetration x 2 := by
  have h := (exp_pow_div_tet2_tendsto_zero 1).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h, realTowerScale_eventually_ge_one 2] with x hx1 hxpos
  change 1 ≤ PiTower.tetration x 2 at hxpos
  rw [pow_one] at hx1
  exact (div_lt_one (by linarith : (0 : ℝ) < PiTower.tetration x 2)).mp hx1 |>.le

private lemma scale4_eventually_le_one (i : Fin 3) :
    ∀ᶠ x in atTop, scale4 i.succ x ≤ PiTower.tetration x 2 := by
  fin_cases i
  · exact Eventually.of_forall fun _ => le_rfl
  · exact exp_eventually_le_tet2
  · have h0 := realTowerScale_eventually_le (i := 1) (j := 2) (by omega)
    simpa [realTowerScale, PiTower.tetration_one, scale4] using h0

private lemma tendstoZeroImpliesZero_scale4_tail {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    TendstoZeroImpliesZero (fun (i : Fin 3) k => (scale4 i.succ (a k) : ℂ)) := by
  have h1 : TendstoZeroImpliesZero (fun (_ : Fin 0) _ => (0 : ℂ)) :=
    tendstoZeroImpliesZero_fin_zero _
  have h2 : TendstoZeroImpliesZero
      (Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (a k : ℂ)) (fun (_ : Fin 0) _ => (0 : ℂ))) := by
    refine tendstoZeroImpliesZero_cons _ _ h1 ?_ ?_
    · filter_upwards [ha.eventually_ge_atTop 1] with k hk
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hk
    · intro q
      have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
        ext m
        rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
        simp [MvPolynomial.constantCoeff]
      rw [hqC]
      simp only [MvPolynomial.eval_C]
      have hinv : Tendsto (fun k => (a k)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ha
      have h0 : Tendsto (fun k => ‖MvPolynomial.constantCoeff q‖ * (a k)⁻¹) atTop (nhds 0) := by
        simpa using hinv.const_mul ‖MvPolynomial.constantCoeff q‖
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [ha.eventually_ge_atTop 1] with k hk
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv]
  have h3 : TendstoZeroImpliesZero
      (Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (Real.exp (a k) : ℂ))
        (Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (a k : ℂ)) (fun (_ : Fin 0) _ => (0 : ℂ)))) := by
    refine tendstoZeroImpliesZero_cons _ _ h2 ?_ ?_
    · filter_upwards [ha.eventually (scale4_eventually_ge_one 2)] with k hk
      dsimp [scale4] at hk
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hk
    · intro q
      obtain ⟨C, _hC, d, hbound⟩ := mvPoly_eventually_norm_le
        (Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (a k : ℂ)) (fun (_ : Fin 0) _ => (0 : ℂ)))
        (fun k => a k)
        (ha.eventually_ge_atTop 1)
        (fun i => by
          fin_cases i
          filter_upwards [ha.eventually_ge_atTop 0] with k hk
          simp [Complex.norm_real, Real.norm_of_nonneg hk])
        q
      have hdiv0 := ((id_pow_div_exp_tendsto_zero d).comp ha).const_mul C
      rw [mul_zero] at hdiv0
      refine squeeze_zero_norm' ?_ hdiv0
      filter_upwards [hbound] with k hbk
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp [Function.comp]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hbk (Real.exp_pos _).le
  have h4 : TendstoZeroImpliesZero
      (Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (PiTower.tetration (a k) 2 : ℂ))
        (Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (Real.exp (a k) : ℂ))
          (Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (a k : ℂ)) (fun (_ : Fin 0) _ => (0 : ℂ))))) := by
    refine tendstoZeroImpliesZero_cons _ _ h3 ?_ ?_
    · filter_upwards [ha.eventually (scale4_eventually_ge_one 1)] with k hk
      change 1 ≤ PiTower.tetration (a k) 2 at hk
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hk
    · intro q
      obtain ⟨C, _hC, d, hbound⟩ := mvPoly_eventually_norm_le
        (Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (Real.exp (a k) : ℂ))
          (Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (a k : ℂ)) (fun (_ : Fin 0) _ => (0 : ℂ))))
        (fun k => Real.exp (a k))
        (ha.eventually (scale4_eventually_ge_one 2))
        (fun i => by
          fin_cases i
          · filter_upwards with k
            change ‖(Real.exp (a k) : ℂ)‖ ≤ Real.exp (a k)
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          · filter_upwards [ha.eventually id_eventually_le_exp,
              ha.eventually_ge_atTop 0] with k hle hk0
            change ‖(a k : ℂ)‖ ≤ Real.exp (a k)
            rw [Complex.norm_real, Real.norm_of_nonneg hk0]
            exact hle)
        q
      have hdiv0 := ((exp_pow_div_tet2_tendsto_zero d).comp ha).const_mul C
      rw [mul_zero] at hdiv0
      refine squeeze_zero_norm' ?_ hdiv0
      filter_upwards [hbound, ha.eventually (scale4_eventually_ge_one 1)] with k hbk hk1
      change 1 ≤ PiTower.tetration (a k) 2 at hk1
      have hpos : 0 ≤ PiTower.tetration (a k) 2 := le_trans (by norm_num) hk1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos]
      dsimp [Function.comp]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hbk hpos
  refine fun P hP => h4 P (hP.congr' (Eventually.of_forall fun k => ?_))
  have hvec : (fun (i : Fin 3) => (scale4 i.succ (a k) : ℂ)) =
      (fun (i : Fin 3) => (Fin.cons (α := fun _ => ℕ → ℂ) (fun m => (PiTower.tetration (a m) 2 : ℂ))
        (Fin.cons (α := fun _ => ℕ → ℂ) (fun m => (Real.exp (a m) : ℂ))
          (Fin.cons (α := fun _ => ℕ → ℂ) (fun m => (a m : ℂ)) (fun (_ : Fin 0) _ => (0 : ℂ))))) i k) := by
    ext i; fin_cases i <;> rfl
  rw [hvec]

private lemma tendstoZeroImpliesZero_scale4 {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    TendstoZeroImpliesZero (fun (i : Fin 4) k => (scale4 i (a k) : ℂ)) := by
  have hcons : (fun (i : Fin 4) k => (scale4 i (a k) : ℂ)) =
      Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (PiTower.tetration (a k) 3 : ℂ))
        (fun (i : Fin 3) k => (scale4 i.succ (a k) : ℂ)) := by
    ext i k; refine Fin.cases rfl (fun _ => rfl) i
  rw [hcons]
  refine tendstoZeroImpliesZero_cons _ _ (tendstoZeroImpliesZero_scale4_tail ha) ?_ ?_
  · filter_upwards [ha.eventually (scale4_eventually_ge_one 0)] with k hk
    change 1 ≤ PiTower.tetration (a k) 3 at hk
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hk
  · intro q
    obtain ⟨C, _hC, d, hbound⟩ := mvPoly_eventually_norm_le
      (fun (i : Fin 3) k => (scale4 i.succ (a k) : ℂ))
      (fun k => PiTower.tetration (a k) 2)
      (ha.eventually (scale4_eventually_ge_one 1))
      (fun i => by
        filter_upwards [ha.eventually (scale4_eventually_le_one i),
          ha.eventually (scale4_eventually_ge_one i.succ)] with k hle hk1
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact hle)
      q
    have hdiv0 := ((realTowerScale_pow_div_succ_tendsto_zero 2 d).comp ha).const_mul C
    rw [mul_zero] at hdiv0
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [hbound, ha.eventually (scale4_eventually_ge_one 0)] with k hbk hk1
    change 1 ≤ PiTower.tetration (a k) 3 at hk1
    have hpos : 0 ≤ PiTower.tetration (a k) 3 := le_trans (by norm_num) hk1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos]
    dsimp [Function.comp]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbk hpos

/-- **Sharp Unconditional Functional Algebraic Independence of `(x, e^x, x^x, ^3 x)` on `(1, ∞)`**
over `ℂ`. -/
theorem algIndep_real_id_exp_tet2_tet3_Ioi :
    AlgebraicIndependent ℂ
      (![fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 2 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 3 : ℂ)] :
        Fin 4 → Set.Ioi (1 : ℝ) → ℂ) := by
  let σ : Fin 4 → Fin 4 := ![3, 2, 1, 0]
  have hσ_inj : Function.Injective σ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hdesc : AlgebraicIndependent ℂ
      (fun i (x : Set.Ioi (1 : ℝ)) => (scale4 i x.1 : ℂ)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    let a : ℕ → ℝ := fun k => (k : ℝ) + 2
    have ha : Tendsto a atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine tendstoZeroImpliesZero_scale4 ha P ?_
    refine Tendsto.congr' (Eventually.of_forall fun k => ?_) tendsto_const_nhds
    have hmem : (1 : ℝ) < a k := by dsimp [a]; linarith
    have hPx := congrFun hP ⟨a k, hmem⟩
    rw [Pi.zero_apply] at hPx
    simpa [aeval_fun_apply] using hPx.symm
  have hcomp := hdesc.comp σ hσ_inj
  have heq : (fun i (x : Set.Ioi (1 : ℝ)) => (scale4 (σ i) x.1 : ℂ)) =
      (![fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 2 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 3 : ℂ)] :
        Fin 4 → Set.Ioi (1 : ℝ) → ℂ) := by
    ext i x
    fin_cases i <;> rfl
  rwa [← heq]

private lemma aeval_Ioi_apply {R : Type*} [CommRing R] (f : Fin 4 → Set.Ioi (1 : ℝ) → R)
    (P : MvPolynomial (Fin 4) R) (x : Set.Ioi (1 : ℝ)) :
    MvPolynomial.aeval f P x = MvPolynomial.eval (fun i => f i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.eval_C]
  | add p q hp hq => simp [map_add, Pi.add_apply, hp, hq]
  | mul_X p i hp => simp [map_mul, Pi.mul_apply, hp]

private lemma eval_map_ofReal (g : Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.eval (fun i => (g i : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) P) =
      ((MvPolynomial.eval g P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Real-scalar version of `algIndep_real_id_exp_tet2_tet3_Ioi`:
`x, e^x, x^x, ^3 x` on `(1, ∞)` are algebraically independent over `ℝ`. -/
theorem algIndep_real_id_exp_tet2_tet3_Ioi_real :
    AlgebraicIndependent ℝ
      (![fun x : Set.Ioi (1 : ℝ) => x.1,
         fun x : Set.Ioi (1 : ℝ) => Real.exp x.1,
         fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 2,
         fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 3] :
        Fin 4 → Set.Ioi (1 : ℝ) → ℝ) := by
  rw [algebraicIndependent_iff]
  intro P hP
  let PC : MvPolynomial (Fin 4) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) P
  have hPC : MvPolynomial.aeval
      (![fun x : Set.Ioi (1 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 2 : ℂ),
         fun x : Set.Ioi (1 : ℝ) => (PiTower.tetration x.1 3 : ℂ)] :
        Fin 4 → Set.Ioi (1 : ℝ) → ℂ) PC = 0 := by
    ext x
    have hPx := congrFun hP x
    rw [Pi.zero_apply, aeval_Ioi_apply] at hPx
    rw [Pi.zero_apply, aeval_Ioi_apply]
    have hv : (fun i : Fin 4 =>
        (![fun y : Set.Ioi (1 : ℝ) => (y.1 : ℂ),
           fun y : Set.Ioi (1 : ℝ) => (Real.exp y.1 : ℂ),
           fun y : Set.Ioi (1 : ℝ) => (PiTower.tetration y.1 2 : ℂ),
           fun y : Set.Ioi (1 : ℝ) => (PiTower.tetration y.1 3 : ℂ)] :
          Fin 4 → Set.Ioi (1 : ℝ) → ℂ) i x) =
        (fun i : Fin 4 => ((![fun y : Set.Ioi (1 : ℝ) => y.1,
           fun y : Set.Ioi (1 : ℝ) => Real.exp y.1,
           fun y : Set.Ioi (1 : ℝ) => PiTower.tetration y.1 2,
           fun y : Set.Ioi (1 : ℝ) => PiTower.tetration y.1 3] :
          Fin 4 → Set.Ioi (1 : ℝ) → ℝ) i x : ℂ)) := by
      ext i; fin_cases i <;> rfl
    rw [hv, eval_map_ofReal, hPx, Complex.ofReal_zero]
  have hPC0 := (algebraicIndependent_iff.mp algIndep_real_id_exp_tet2_tet3_Ioi) PC hPC
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa [PC] using hPC0)

/-! ## Section 4: O3 Control -/

/-- **O3 Control:** The wide bracket `(36.4, 36.6)` does NOT exclude denominator `2`,
since `365 / 10 = 73 / 2` lies strictly inside `(36.4, 36.6)` and has `den = 2`.
This certifies why the tighter enclosure `(36.46, 36.47)` is needed for `q ≤ 10`. -/
theorem o3_wide_bracket_allows_den_two :
    ∃ r : ℚ, (364 / 10 : ℝ) < (r : ℝ) ∧ (r : ℝ) < (366 / 10 : ℝ) ∧ r.den = 2 :=
  ⟨365 / 10, by norm_num, by norm_num, by norm_num⟩

end PiTower.Staging.W6B6CousinSmallDenoms
