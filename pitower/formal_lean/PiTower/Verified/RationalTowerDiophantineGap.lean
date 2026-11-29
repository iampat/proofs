import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.GCD.Basic
import PiTower.Verified.FrozenRound4

/-!
# Unconditional Rational-Tower Diophantine Gap (`PiTower.Verified.RationalTowerDiophantineGap`)

Clean-room Lean 4 formalization of the unconditional quantitative rational-exponent linear-form
lower bound and super-exponential approximation contrapositive for rational power towers
`${}^4 (p / q)` (`r = 22/7, 5/2, 3/2`, etc.):

1. **Coprime Power Non-Collision (`pow_ne_pow_mul_pow`):**
   For `2 ≤ q`, `Nat.Coprime p q`, `2 ≤ N`, and `1 ≤ b`, `p ^ a ≠ q ^ a * N ^ b` for all `a : ℕ`.
2. **Unconditional Quantitative Rational-Exponent Gap (`rational_pow_int_linear_form_gap`):**
   If `r = p / q` (`2 ≤ q < p`, `Nat.Coprime p q`), `0 < x`, `2 ≤ N`, and `r ^ x = (N : ℝ)`, then
   for EVERY `a, b : ℕ` with `1 ≤ b`:
   `1 / (((p ^ a : ℕ) + 1 : ℝ) * Real.log r) ≤ |(b : ℝ) * x - (a : ℝ)|`.
   Crucially, the lower bound is **completely independent of `N`**.
3. **Irrationality & Super-Exponential Approximation Contrapositives:**
   - `rational_pow_irrational_of_int`: `r ^ x = (N : ℝ)` (`2 ≤ N`) forces `Irrational x`.
   - `tet4_rational_not_int_of_superexp_approx`: if `∃ a b : ℕ, 1 ≤ b` with
     `|(b : ℝ) * tetration (p / q) 3 - (a : ℝ)| < 1 / (((p ^ a : ℕ) + 1 : ℝ) * Real.log (p / q))`,
     then `tetration (p / q) 4` is not an integer (`¬ ∃ z : ℤ, tetration (p / q) 4 = (z : ℝ)`).
   - Concrete instantiations for `r = 22/7` (implying `PiTower.FrozenRound4.T_R4_4b`), `5/2`, and `3/2`.
-/

namespace PiTower.RationalTowerDiophantineGap

open PiTower.FrozenRound4

/-! ## Section 1: Coprime Power Non-Collision & Quantitative Linear-Form Gap -/

/-- If `2 ≤ q`, `Nat.Coprime p q`, `2 ≤ N`, and `1 ≤ b`, then `p ^ a ≠ q ^ a * N ^ b`
for every `a : ℕ`. -/
theorem pow_ne_pow_mul_pow {p q N a b : ℕ}
    (hq : 2 ≤ q) (hcop : Nat.Coprime p q) (hN : 2 ≤ N) (hb : 1 ≤ b) :
    p ^ a ≠ q ^ a * N ^ b := by
  cases a with
  | zero =>
    simp only [pow_zero, one_mul]
    have h2le : 2 ≤ N ^ b := by
      calc 2 ≤ N := hN
        _ = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  | succ k =>
    intro heq
    have hq_dvd_rhs : q ∣ q ^ (k + 1) * N ^ b := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right q (q ^ k)) (N ^ b)
    have hq_dvd_lhs : q ∣ p ^ (k + 1) := heq ▸ hq_dvd_rhs
    have hcop_pow : Nat.Coprime (p ^ (k + 1)) q := hcop.pow_left (k + 1)
    have hq_dvd_one : q ∣ 1 := by
      have hg : Nat.gcd (p ^ (k + 1)) q = 1 := hcop_pow.gcd_eq_one
      rw [← hg]
      exact Nat.dvd_gcd hq_dvd_lhs (dvd_refl q)
    have hq_eq_one : q = 1 := Nat.dvd_one.mp hq_dvd_one
    omega

/-- **Unconditional Quantitative Rational-Exponent Gap:**
Let `p, q : ℕ` satisfy `2 ≤ q < p` and `Nat.Coprime p q`, and put `r := (p : ℝ) / (q : ℝ)`.
If `0 < x`, `2 ≤ N`, and `r ^ x = (N : ℝ)`, then for every `a, b : ℕ` with `1 ≤ b`:
`1 / (((p ^ a : ℕ) + 1 : ℝ) * Real.log r) ≤ |(b : ℝ) * x - (a : ℝ)|`. -/
theorem rational_pow_int_linear_form_gap {p q N a b : ℕ} {x : ℝ}
    (hq : 2 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hN : 2 ≤ N) (hb : 1 ≤ b)
    (hrx : ((p : ℝ) / (q : ℝ)) ^ x = (N : ℝ)) :
    1 / ((((p ^ a : ℕ) : ℝ) + 1) * Real.log ((p : ℝ) / (q : ℝ))) ≤
      |(b : ℝ) * x - (a : ℝ)| := by
  let r : ℝ := (p : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hr_gt_one : 1 < r := (one_lt_div hq_pos).mpr (by exact_mod_cast hqp)
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt_one
  have hpa_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (show 0 < p by omega)
  have hpa1_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) + 1 := by linarith
  have hqNb_pos : (0 : ℝ) < ((q ^ a * N ^ b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (show 0 < q by omega))
      (Nat.pow_pos (show 0 < N by omega))
  have hrpow_eq : r ^ ((b : ℝ) * x - (a : ℝ)) =
      ((q ^ a * N ^ b : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) := by
    rw [Real.rpow_sub hr_pos, mul_comm (b : ℝ) x, Real.rpow_mul hr_pos.le, hrx,
      Real.rpow_natCast, Real.rpow_natCast]
    dsimp only [r]
    rw [div_pow, div_div_eq_mul_div]
    push_cast
    ring
  have hne : p ^ a ≠ q ^ a * N ^ b := pow_ne_pow_mul_pow hq hcop hN hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc_le : p ^ a + 1 ≤ q ^ a * N ^ b := Nat.succ_le_of_lt hlt
    have hsucc_le_real : ((p ^ a : ℕ) : ℝ) + 1 ≤ ((q ^ a * N ^ b : ℕ) : ℝ) := by
      exact_mod_cast hsucc_le
    have hratio_le : (((p ^ a : ℕ) : ℝ) + 1) / ((p ^ a : ℕ) : ℝ) ≤
        r ^ ((b : ℝ) * x - (a : ℝ)) := by
      rw [hrpow_eq]
      exact div_le_div_of_nonneg_right hsucc_le_real hpa_pos.le
    have hratio_pos : 0 < (((p ^ a : ℕ) : ℝ) + 1) / ((p ^ a : ℕ) : ℝ) :=
      div_pos hpa1_pos hpa_pos
    have hlog_le : Real.log ((((p ^ a : ℕ) : ℝ) + 1) / ((p ^ a : ℕ) : ℝ)) ≤
        ((b : ℝ) * x - (a : ℝ)) * Real.log r := by
      have h := Real.log_le_log hratio_pos hratio_le
      rwa [Real.log_rpow hr_pos] at h
    have hone_sub : 1 / (((p ^ a : ℕ) : ℝ) + 1) ≤
        Real.log ((((p ^ a : ℕ) : ℝ) + 1) / ((p ^ a : ℕ) : ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos hratio_pos
      have hsimp : 1 - ((((p ^ a : ℕ) : ℝ) + 1) / ((p ^ a : ℕ) : ℝ))⁻¹ =
          1 / (((p ^ a : ℕ) : ℝ) + 1) := by
        field_simp [hpa_pos.ne', hpa1_pos.ne']
        ring
      rwa [hsimp] at h
    have hmul_le : 1 / (((p ^ a : ℕ) : ℝ) + 1) ≤ ((b : ℝ) * x - (a : ℝ)) * Real.log r :=
      hone_sub.trans hlog_le
    have hdiv_le : 1 / ((((p ^ a : ℕ) : ℝ) + 1) * Real.log r) ≤ (b : ℝ) * x - (a : ℝ) := by
      rw [div_mul_eq_div_div]
      exact (div_le_iff₀ hlogr_pos).mpr hmul_le
    exact hdiv_le.trans (le_abs_self _)
  · have hsucc_le : q ^ a * N ^ b + 1 ≤ p ^ a := Nat.succ_le_of_lt hgt
    have hsucc_le_real : ((q ^ a * N ^ b : ℕ) : ℝ) + 1 ≤ ((p ^ a : ℕ) : ℝ) := by
      exact_mod_cast hsucc_le
    have hrpow_inv : r ^ ((a : ℝ) - (b : ℝ) * x) =
        ((p ^ a : ℕ) : ℝ) / ((q ^ a * N ^ b : ℕ) : ℝ) := by
      have hneg : (a : ℝ) - (b : ℝ) * x = -((b : ℝ) * x - (a : ℝ)) := by ring
      rw [hneg, Real.rpow_neg hr_pos.le, hrpow_eq, inv_div]
    have hu_pos : 0 < ((p ^ a : ℕ) : ℝ) / ((q ^ a * N ^ b : ℕ) : ℝ) :=
      div_pos hpa_pos hqNb_pos
    have hlog_eq : Real.log (((p ^ a : ℕ) : ℝ) / ((q ^ a * N ^ b : ℕ) : ℝ)) =
        ((a : ℝ) - (b : ℝ) * x) * Real.log r := by
      rw [← hrpow_inv, Real.log_rpow hr_pos]
    have hone_sub : 1 - (((p ^ a : ℕ) : ℝ) / ((q ^ a * N ^ b : ℕ) : ℝ))⁻¹ ≤
        ((a : ℝ) - (b : ℝ) * x) * Real.log r := by
      rw [← hlog_eq]
      exact Real.one_sub_inv_le_log_of_pos hu_pos
    have hlow : 1 / (((p ^ a : ℕ) : ℝ) + 1) ≤
        1 - (((p ^ a : ℕ) : ℝ) / ((q ^ a * N ^ b : ℕ) : ℝ))⁻¹ := by
      rw [inv_div]
      have hdiff : 1 - ((q ^ a * N ^ b : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) =
          (((p ^ a : ℕ) : ℝ) - ((q ^ a * N ^ b : ℕ) : ℝ)) / ((p ^ a : ℕ) : ℝ) := by
        field_simp [hpa_pos.ne']
      rw [hdiff]
      have h1_le_diff : (1 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) - ((q ^ a * N ^ b : ℕ) : ℝ) := by linarith
      calc 1 / (((p ^ a : ℕ) : ℝ) + 1)
          ≤ 1 / ((p ^ a : ℕ) : ℝ) :=
            one_div_le_one_div_of_le hpa_pos (by linarith)
        _ ≤ (((p ^ a : ℕ) : ℝ) - ((q ^ a * N ^ b : ℕ) : ℝ)) / ((p ^ a : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right h1_le_diff hpa_pos.le
    have hmul_le : 1 / (((p ^ a : ℕ) : ℝ) + 1) ≤ ((a : ℝ) - (b : ℝ) * x) * Real.log r :=
      hlow.trans hone_sub
    have hdiv_le : 1 / ((((p ^ a : ℕ) : ℝ) + 1) * Real.log r) ≤ (a : ℝ) - (b : ℝ) * x := by
      rw [div_mul_eq_div_div]
      exact (div_le_iff₀ hlogr_pos).mpr hmul_le
    have hneg_abs : (a : ℝ) - (b : ℝ) * x ≤ |(b : ℝ) * x - (a : ℝ)| := by
      rw [show (a : ℝ) - (b : ℝ) * x = -((b : ℝ) * x - (a : ℝ)) by ring]
      exact neg_le_abs _
    exact hdiv_le.trans hneg_abs

/-- Immediate irrationality corollary: if `(p / q) ^ x = N` (`2 ≤ q < p`, `Coprime p q`,
`0 < x`, `2 ≤ N`), then `x` is irrational. -/
theorem rational_pow_irrational_of_int {p q N : ℕ} {x : ℝ}
    (hq : 2 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hx : 0 < x) (hN : 2 ≤ N)
    (hrx : ((p : ℝ) / (q : ℝ)) ^ x = (N : ℝ)) :
    Irrational x := by
  intro ⟨y, hy⟩
  have hy_pos : (0 : ℚ) < y := by
    have : (0 : ℝ) < (y : ℝ) := hy ▸ hx
    exact_mod_cast this
  have hnum_nonneg : 0 ≤ y.num := Rat.num_nonneg.mpr hy_pos.le
  let a : ℕ := y.num.toNat
  let b : ℕ := y.den
  have hb_pos : 1 ≤ b := Nat.succ_le_of_lt y.pos
  have ha_cast : (a : ℤ) = y.num := Int.toNat_of_nonneg hnum_nonneg
  have hbx_eq_a : (b : ℝ) * x - (a : ℝ) = 0 := by
    rw [← hy]
    have hmul : (y.den : ℚ) * y = (y.num : ℚ) := Rat.den_mul_eq_num y
    have hmul_real : (b : ℝ) * (y : ℝ) = (a : ℝ) := by
      have h1 : ((y.den : ℚ) : ℝ) * (y : ℝ) = ((y.num : ℚ) : ℝ) := by exact_mod_cast hmul
      rw [← ha_cast] at h1
      simpa [b] using h1
    linarith
  have hgap := rational_pow_int_linear_form_gap (a := a) (b := b) hq hqp hcop hN hb_pos hrx
  rw [hbx_eq_a, abs_zero] at hgap
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr_gt_one : 1 < (p : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr (by exact_mod_cast hqp)
  have hpos : 0 < 1 / ((((p ^ a : ℕ) : ℝ) + 1) * Real.log ((p : ℝ) / (q : ℝ))) :=
    div_pos zero_lt_one (mul_pos (by positivity) (Real.log_pos hr_gt_one))
  linarith

/-! ## Section 2: Tower Specialization & Super-Exponential Approximation Contrapositive -/

/-- For every `r > 1` and `h ≥ 1`, `1 < tetration r h`. -/
theorem one_lt_tetration {r : ℝ} (hr : 1 < r) : ∀ {h : ℕ}, 1 ≤ h → 1 < tetration r h
  | 0, hh => absurd hh (by omega)
  | 1, _ => by
    change 1 < r ^ (1 : ℝ)
    simpa using hr
  | k + 2, _ => by
    have ih : 1 < tetration r (k + 1) := one_lt_tetration hr (by omega)
    have hpos : 0 < tetration r (k + 1) := lt_trans zero_lt_one ih
    change 1 < r ^ tetration r (k + 1)
    exact Real.one_lt_rpow hr hpos

/-- **Tower Specialization & Super-Exponential Approximation Contrapositive:**
For any coprime `p, q : ℕ` with `2 ≤ q < p`, if there exist `a, b : ℕ` with `1 ≤ b` such that
`|(b : ℝ) * tetration (p / q) 3 - (a : ℝ)| < 1 / (((p ^ a : ℕ) + 1 : ℝ) * Real.log (p / q))`,
then `tetration (p / q) 4` is not equal to any integer `N ≥ 2` and in fact is not equal to ANY
integer `z : ℤ`. -/
theorem tet4_rational_not_int_of_superexp_approx {p q : ℕ}
    (hq : 2 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (happrox : ∃ a b : ℕ, 1 ≤ b ∧
      |(b : ℝ) * tetration ((p : ℝ) / (q : ℝ)) 3 - (a : ℝ)| <
        1 / ((((p ^ a : ℕ) : ℝ) + 1) * Real.log ((p : ℝ) / (q : ℝ)))) :
    (∀ N : ℕ, 2 ≤ N → tetration ((p : ℝ) / (q : ℝ)) 4 ≠ (N : ℝ)) ∧
    ¬ ∃ z : ℤ, tetration ((p : ℝ) / (q : ℝ)) 4 = (z : ℝ) := by
  rcases happrox with ⟨a, b, hb, hlt⟩
  have hnat : ∀ N : ℕ, 2 ≤ N → tetration ((p : ℝ) / (q : ℝ)) 4 ≠ (N : ℝ) := by
    intro N hN hEq
    have hrx : ((p : ℝ) / (q : ℝ)) ^ tetration ((p : ℝ) / (q : ℝ)) 3 = (N : ℝ) := hEq
    have hgap := rational_pow_int_linear_form_gap (a := a) (b := b) hq hqp hcop hN hb hrx
    linarith
  refine ⟨hnat, ?_⟩
  rintro ⟨z, hz⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr_gt_one : 1 < (p : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr (by exact_mod_cast hqp)
  have hgt1 : (1 : ℝ) < (z : ℝ) := hz ▸ one_lt_tetration hr_gt_one (by omega : 1 ≤ 4)
  have hz_gt1 : (1 : ℤ) < z := by exact_mod_cast hgt1
  have hz_ge2 : (2 : ℤ) ≤ z := by omega
  let N : ℕ := z.toNat
  have hN_ge2 : 2 ≤ N := by omega
  have hN_cast : (N : ℝ) = (z : ℝ) := by
    have : (N : ℤ) = z := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  exact hnat N hN_ge2 (hz.trans hN_cast.symm)

/-- **Concrete Benchmark Instantiation for `r = 22 / 7` (`T_R4_4b` Reduction):**
Any super-exponential rational approximation `|b * ({}^3 (22/7)) - a| < 1 / ((22^a + 1) * log(22/7))`
unconditionally implies `PiTower.FrozenRound4.T_R4_4b` (`¬ ∃ N : ℤ, tetration (22/7) 4 = N`). -/
theorem tet4_22_div_7_not_int_of_superexp_approx
    (happrox : ∃ a b : ℕ, 1 ≤ b ∧
      |(b : ℝ) * tetration ((22 : ℝ) / 7) 3 - (a : ℝ)| <
        1 / ((((22 ^ a : ℕ) : ℝ) + 1) * Real.log ((22 : ℝ) / 7))) :
    PiTower.FrozenRound4.T_R4_4b := by
  have h := tet4_rational_not_int_of_superexp_approx (p := 22) (q := 7)
    (by decide) (by decide) (by decide)
  simpa [T_R4_4b] using (h (by simpa using happrox)).2

/-- **Concrete Benchmark Instantiation for `r = 5 / 2`:** -/
theorem tet4_5_div_2_not_int_of_superexp_approx
    (happrox : ∃ a b : ℕ, 1 ≤ b ∧
      |(b : ℝ) * tetration ((5 : ℝ) / 2) 3 - (a : ℝ)| <
        1 / ((((5 ^ a : ℕ) : ℝ) + 1) * Real.log ((5 : ℝ) / 2))) :
    ¬ ∃ z : ℤ, tetration ((5 : ℝ) / 2) 4 = (z : ℝ) := by
  have h := tet4_rational_not_int_of_superexp_approx (p := 5) (q := 2)
    (by decide) (by decide) (by decide)
  simpa using (h (by simpa using happrox)).2

/-- **Concrete Benchmark Instantiation for `r = 3 / 2`:** -/
theorem tet4_3_div_2_not_int_of_superexp_approx
    (happrox : ∃ a b : ℕ, 1 ≤ b ∧
      |(b : ℝ) * tetration ((3 : ℝ) / 2) 3 - (a : ℝ)| <
        1 / ((((3 ^ a : ℕ) : ℝ) + 1) * Real.log ((3 : ℝ) / 2))) :
    ¬ ∃ z : ℤ, tetration ((3 : ℝ) / 2) 4 = (z : ℝ) := by
  have h := tet4_rational_not_int_of_superexp_approx (p := 3) (q := 2)
    (by decide) (by decide) (by decide)
  simpa using (h (by simpa using happrox)).2

end PiTower.RationalTowerDiophantineGap
