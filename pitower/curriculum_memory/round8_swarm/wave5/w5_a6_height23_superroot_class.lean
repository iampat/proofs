import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import PiTower.Verified.Defs
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.GelfondSchneiderCorollaries

/-!
# Complete Unconditional Classification of Rational Solutions to `^2 r = N` and `^3 r = N` (`∀ N ≥ 2`)
(`PiTower.Staging.W5A6Height23SuperRoot`)

Round 8 Wave 5 (Track A: `tet4_pi`, Niche: `N1_backward_reduction`).

Formalizes the complete, unconditional classification of rational solutions to `^2 r = N` and `^3 r = N`
for ALL natural numbers `N ≥ 2`:

1. **Height 2 (`r^r = N`) Complete Rational Classification (`∀ N ≥ 2`):**
   - `tetration_two_rat_ne_nat_of_den_ne_one`: if `r : ℚ` has `r.den ≠ 1`, then `^2 r ≠ N` for all `N ≥ 2`.
     Clean elementary coprimality proof: `(a / b)^a = N^b ⟹ a^a = N^b * b^a ⟹ b^a ∣ a^a`, contradicting `Coprime a b`.
   - `exists_rat_tet2_eq_nat_iff`: `(∃ r : ℚ, 0 < r ∧ ^2 r = N) ↔ (∃ a : ℕ, 2 ≤ a ∧ a^a = N)`.
   - `irrational_superRoot2_of_not_selfPow`: for every `N ≥ 2` not of the form `a^a`, the unique real root `x > 1`
     with `x^x = N` is unconditionally irrational.
   - Instantiations at `N = 2, 3, 5, 6, 10`.

2. **Height 3 (`^3 r = N`) Complete Rational Classification (`∀ N ≥ 2`, via Gelfond–Schneider):**
   - `transcendental_tetration_three_of_rat_den_ne_one`: for every `r : ℚ` with `0 < r` and `r.den ≠ 1`,
     `PiTower.tetration (r : ℝ) 3` is transcendental over `ℚ` via Gelfond–Schneider.
   - `tetration_three_rat_ne_nat_of_den_ne_one`: `^3 r ≠ N` for all non-integer rationals `r > 0` and all `N : ℕ`.
   - `exists_rat_tet3_eq_nat_iff`: `(∃ r : ℚ, 0 < r ∧ ^3 r = N) ↔ (∃ a : ℕ, 2 ≤ a ∧ ^3 a = N)`.
   - `irrational_superRoot3_of_not_int_tet3`: for every `N ≥ 2` not of the form `a^(a^a)`, `superRoot3 N` is irrational.
   - Instantiations at `N = 2, 3, 4, 5, 10, 15, 17`.

3. **O3 Positive-Integer Controls:**
   - `o3_height2_four_has_rat_root` (`2^2 = 4`)
   - `o3_height2_twentyseven_has_rat_root` (`3^3 = 27`)
   - `o3_height3_sixteen_has_rat_root` (`^3 2 = 16`)
   - `o3_height3_two_three_ten_no_rat_root` (`N = 2, 3, 10`).
-/

namespace PiTower.Staging.W5A6Height23SuperRoot

open PiTower.MoonshotSuperRootDichotomyAndBounds (existsUnique_superRoot superRoot3 superRoot3_spec superRoot3_unique tetration_strictMonoOn_Ici_one)

/-! ## 1. Height 2 (`r^r = N`) Complete Rational Classification (`∀ N ≥ 2`) -/

/-- Height 2 (`r^r = N`) rational classification: if `r : ℚ` has denominator `≠ 1`,
then `^2 r ≠ N` for all integers `N ≥ 2`. Proved cleanly by coprimality:
`(a / b)^a = N^b ⟹ a^a = N^b * b^a ⟹ b^a ∣ a^a`, contradicting `Coprime a b`. -/
theorem tetration_two_rat_ne_nat_of_den_ne_one {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1)
    (N : ℕ) (_hN : 2 ≤ N) : PiTower.tetration (r : ℝ) 2 ≠ (N : ℝ) := by
  intro h_eq
  rw [PiTower.tetration_two] at h_eq
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := r.pos
  have hb_ge2 : 2 ≤ b := by omega
  have hcop_ab : Nat.Coprime a b := by
    have h1 : Nat.Coprime r.num.natAbs r.den := r.reduced
    have h2 : r.num.natAbs = a := by
      have := Int.natAbs_of_nonneg hnum_pos.le
      omega
    rwa [h2] at h1
  have hr_cast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    have : (r.num : ℝ) = (a : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
    rw [this]
  have h1 : ((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ)) = (N : ℝ) := by
    rw [← hr_cast, h_eq]
  have hpow_R : ((a : ℝ) / (b : ℝ)) ^ a = (N : ℝ) ^ b := by
    have h2 := congrArg (fun x : ℝ => x ^ b) h1
    rw [← Real.rpow_natCast (((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ))) b,
      ← Real.rpow_mul (by positivity)] at h2
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb_pos.ne'), Real.rpow_natCast] at h2
    exact h2
  have hcross_R : (a : ℝ) ^ a = (N : ℝ) ^ b * (b : ℝ) ^ a := by
    rw [div_pow] at hpow_R
    have hba_ne : (b : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr hb_pos.ne')
    exact (div_eq_iff hba_ne).mp hpow_R
  have hcross_N : a ^ a = N ^ b * b ^ a := by exact_mod_cast hcross_R
  have hdvd : b ^ a ∣ a ^ a := ⟨N ^ b, by rw [hcross_N, mul_comm]⟩
  have hcop_ba_aa : Nat.Coprime (b ^ a) (a ^ a) := (hcop_ab.symm).pow a a
  have hba_eq_one : b ^ a = 1 := by
    have hgcd1 := hcop_ba_aa.gcd_eq_one
    have hgcd2 := Nat.gcd_eq_left hdvd
    rw [hgcd2] at hgcd1
    exact hgcd1
  have hba_ge2 : 2 ≤ b ^ a := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_pos
      _ ≤ b ^ a := Nat.pow_le_pow_left hb_ge2 a
  omega

/-- For any natural `a`, `PiTower.tetration (a : ℝ) 2 = ((a ^ a : ℕ) : ℝ)`. -/
theorem tetration_two_natCast (a : ℕ) :
    PiTower.tetration (a : ℝ) 2 = ((a ^ a : ℕ) : ℝ) := by
  rw [PiTower.tetration_two, Real.rpow_natCast, Nat.cast_pow]

/-- **Complete Rational Classification for Height 2 (`∀ N ≥ 2`):**
There exists a rational root `r > 0` with `r^r = N` if and only if `N` is an integer self-power
`a^a` with `a ≥ 2`. -/
theorem exists_rat_tet2_eq_nat_iff {N : ℕ} (hN : 2 ≤ N) :
    (∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 2 = (N : ℝ)) ↔ (∃ a : ℕ, 2 ≤ a ∧ a ^ a = N) := by
  constructor
  · rintro ⟨r, hr_pos, hr_tet⟩
    have hden : r.den = 1 := by
      by_contra hden_ne
      exact tetration_two_rat_ne_nat_of_den_ne_one hr_pos hden_ne N hN hr_tet
    have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos
    let a : ℕ := r.num.toNat
    have ha_cast : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    have hr_cast : (r : ℝ) = (a : ℝ) := by
      rw [Rat.cast_def, hden]
      have : (r.num : ℝ) = (a : ℝ) := by exact_mod_cast ha_cast.symm
      rw [this]
      simp
    have htet_a : PiTower.tetration (a : ℝ) 2 = (N : ℝ) := by
      rw [← hr_cast, hr_tet]
    rw [tetration_two_natCast] at htet_a
    have ha_pow_N : a ^ a = N := by exact_mod_cast htet_a
    have ha_ge2 : 2 ≤ a := by
      by_contra hlt
      push Not at hlt
      interval_cases a
      · rw [← ha_pow_N] at hN
        norm_num at hN
      · rw [← ha_pow_N] at hN
        norm_num at hN
    exact ⟨a, ha_ge2, ha_pow_N⟩
  · rintro ⟨a, ha_ge2, ha_eq⟩
    let r : ℚ := (a : ℚ)
    have hr_pos : 0 < r := by
      change (0 : ℚ) < (a : ℚ)
      exact_mod_cast (show 0 < a by omega)
    have hr_cast : (r : ℝ) = (a : ℝ) := by
      change ((a : ℚ) : ℝ) = (a : ℝ)
      push_cast
      rfl
    have hr_tet : PiTower.tetration (r : ℝ) 2 = (N : ℝ) := by
      rw [hr_cast, tetration_two_natCast, ha_eq]
    exact ⟨r, hr_pos, hr_tet⟩

/-- The unique real second super-root `superRoot2 y > 1` satisfying `^2 (superRoot2 y) = y`
for `y > 1` (and `1` for `y ≤ 1`). -/
noncomputable def superRoot2 (y : ℝ) : ℝ :=
  if h : 1 < y then Classical.choose (existsUnique_superRoot (h := 2) (by decide) h).exists else 1

/-- Specification of `superRoot2 y` for `y > 1`: `1 < superRoot2 y` and
`PiTower.tetration (superRoot2 y) 2 = y`. -/
theorem superRoot2_spec {y : ℝ} (hy : 1 < y) :
    1 < superRoot2 y ∧ PiTower.tetration (superRoot2 y) 2 = y := by
  simp only [superRoot2, hy, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_superRoot (h := 2) (by decide) hy).exists

/-- Uniqueness of `superRoot2 y` on `(1, ∞)`. -/
theorem superRoot2_unique {y x : ℝ} (hy : 1 < y) (hx : 1 < x)
    (hxy : PiTower.tetration x 2 = y) : x = superRoot2 y := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hy
  have hmono := tetration_strictMonoOn_Ici_one 2 (by decide)
  exact hmono.injOn hx.le hs1.le (hxy.trans hseq.symm)

/-- **Unconditional Irrationality of ALL Real Second Super-Roots `superRoot2 N`:**
For every integer `N ≥ 2` not of the form `a^a` (`a ≥ 2`), the unique real solution
`s = superRoot2 N > 1` of `s^s = N` is unconditionally irrational. -/
theorem irrational_superRoot2_of_not_selfPow (N : ℕ) (hN : 2 ≤ N)
    (hno : ¬ ∃ a : ℕ, 2 ≤ a ∧ a ^ a = N) :
    Irrational (superRoot2 (N : ℝ)) := by
  rintro ⟨r, hr_eq⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨hs1, hstet⟩ := superRoot2_spec hN1
  have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hr_eq]; exact hs1
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr1
  have htet_eq : PiTower.tetration (r : ℝ) 2 = (N : ℝ) := by
    rw [hr_eq, hstet]
  have hex : ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 2 = (N : ℝ) := ⟨r, hr_pos, htet_eq⟩
  have ha := (exists_rat_tet2_eq_nat_iff hN).mp hex
  exact hno ha

/-- Auxiliary lemma: for any `N ≤ 26` with `N ≠ 4`, `N` is not an integer self-power `a^a`. -/
lemma not_selfPow_of_le_twenty_six {N : ℕ} (hN : N ≤ 26) (hne4 : N ≠ 4) :
    ¬ ∃ a : ℕ, 2 ≤ a ∧ a ^ a = N := by
  rintro ⟨a, ha, heq⟩
  rcases eq_or_lt_of_le ha with rfl | ha3
  · norm_num at heq; exact hne4 heq.symm
  · have hge : 27 ≤ a ^ a := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha3
        _ ≤ a ^ a := Nat.pow_le_pow_left ha3 a
    omega

/-- Unconditional irrationality of `superRoot2 2` (`s^s = 2`). -/
theorem irrational_superRoot2_two : Irrational (superRoot2 2) :=
  irrational_superRoot2_of_not_selfPow 2 (by decide) (not_selfPow_of_le_twenty_six (by decide) (by decide))

/-- Unconditional irrationality of `superRoot2 3` (`s^s = 3`). -/
theorem irrational_superRoot2_three : Irrational (superRoot2 3) :=
  irrational_superRoot2_of_not_selfPow 3 (by decide) (not_selfPow_of_le_twenty_six (by decide) (by decide))

/-- Unconditional irrationality of `superRoot2 5` (`s^s = 5`). -/
theorem irrational_superRoot2_five : Irrational (superRoot2 5) :=
  irrational_superRoot2_of_not_selfPow 5 (by decide) (not_selfPow_of_le_twenty_six (by decide) (by decide))

/-- Unconditional irrationality of `superRoot2 6` (`s^s = 6`). -/
theorem irrational_superRoot2_six : Irrational (superRoot2 6) :=
  irrational_superRoot2_of_not_selfPow 6 (by decide) (not_selfPow_of_le_twenty_six (by decide) (by decide))

/-- Unconditional irrationality of `superRoot2 10` (`s^s = 10`). -/
theorem irrational_superRoot2_ten : Irrational (superRoot2 10) :=
  irrational_superRoot2_of_not_selfPow 10 (by decide) (not_selfPow_of_le_twenty_six (by decide) (by decide))


/-! ## 2. Height 3 (`^3 r = N`) Complete Rational Classification (`∀ N ≥ 2`, via Gelfond–Schneider) -/

/-- A non-integer rational `r` has denominator `≠ 1`. -/
lemma not_int_of_den_ne_one {r : ℚ} (hden : r.den ≠ 1) : ¬ ∃ m : ℤ, r = (m : ℚ) := by
  rintro ⟨m, rfl⟩
  exact hden (Rat.den_intCast m)

/-- Height 3 (`^3 r`) transcendence: for every positive rational `r` with denominator `≠ 1`,
`PiTower.tetration (r : ℝ) 3` is transcendental over `ℚ`, by Gelfond–Schneider. -/
theorem transcendental_tetration_three_of_rat_den_ne_one {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1) :
    Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
  have hnot_int : ¬ ∃ m : ℤ, r = (m : ℚ) := not_int_of_den_ne_one hden
  have htr := PiTower.GelfondSchneiderCorollaries.t1_1b r hr hnot_int
  rw [PiTower.tetration_three]
  exact htr

/-- Height 3 (`^3 r = N`) non-integrality for non-integer rationals:
for every rational `r > 0` with `r.den ≠ 1`, `^3 r ≠ N` for all natural `N`. -/
theorem tetration_three_rat_ne_nat_of_den_ne_one {r : ℚ} (hr : 0 < r) (hden : r.den ≠ 1) (N : ℕ) :
    PiTower.tetration (r : ℝ) 3 ≠ (N : ℝ) := by
  intro h_eq
  have htr := transcendental_tetration_three_of_rat_den_ne_one hr hden
  rw [h_eq] at htr
  have halg : IsAlgebraic ℚ (N : ℝ) := by
    have : (N : ℝ) = ((N : ℚ) : ℝ) := by push_cast; rfl
    rw [this]
    exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ)
  exact htr halg

/-- For any natural `a`, `PiTower.tetration (a : ℝ) 3 = ((a ^ (a ^ a) : ℕ) : ℝ)`. -/
theorem tetration_three_natCast (a : ℕ) :
    PiTower.tetration (a : ℝ) 3 = ((a ^ (a ^ a) : ℕ) : ℝ) := by
  rw [PiTower.tetration_three, Real.rpow_natCast, ← Nat.cast_pow, Real.rpow_natCast, Nat.cast_pow]

/-- **Complete Rational Classification for Height 3 (`∀ N ≥ 2`):**
There exists a rational root `r > 0` with `^3 r = N` if and only if there exists an integer
`a ≥ 2` such that `^3 a = N`. -/
theorem exists_rat_tet3_eq_nat_iff {N : ℕ} (hN : 2 ≤ N) :
    (∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (N : ℝ)) ↔
    (∃ a : ℕ, 2 ≤ a ∧ PiTower.tetration (a : ℝ) 3 = (N : ℝ)) := by
  constructor
  · rintro ⟨r, hr_pos, hr_tet⟩
    have hden : r.den = 1 := by
      by_contra hden_ne
      exact tetration_three_rat_ne_nat_of_den_ne_one hr_pos hden_ne N hr_tet
    have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos
    let a : ℕ := r.num.toNat
    have ha_cast : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    have hr_cast : (r : ℝ) = (a : ℝ) := by
      rw [Rat.cast_def, hden]
      have : (r.num : ℝ) = (a : ℝ) := by exact_mod_cast ha_cast.symm
      rw [this]
      simp
    have htet_a : PiTower.tetration (a : ℝ) 3 = (N : ℝ) := by
      rw [← hr_cast, hr_tet]
    have ha_ge2 : 2 ≤ a := by
      by_contra hlt
      push Not at hlt
      interval_cases a
      · rw [tetration_three_natCast] at htet_a
        have : (0 : ℝ) = (N : ℝ) := by exact_mod_cast htet_a
        have : 0 = N := by exact_mod_cast this
        omega
      · rw [tetration_three_natCast] at htet_a
        have : (1 : ℝ) = (N : ℝ) := by exact_mod_cast htet_a
        have : 1 = N := by exact_mod_cast this
        omega
    exact ⟨a, ha_ge2, htet_a⟩
  · rintro ⟨a, ha_ge2, ha_tet⟩
    let r : ℚ := (a : ℚ)
    have hr_pos : 0 < r := by
      change (0 : ℚ) < (a : ℚ)
      exact_mod_cast (show 0 < a by omega)
    have hr_cast : (r : ℝ) = (a : ℝ) := by
      change ((a : ℚ) : ℝ) = (a : ℝ)
      push_cast
      rfl
    have hr_tet : PiTower.tetration (r : ℝ) 3 = (N : ℝ) := by
      rw [hr_cast, ha_tet]
    exact ⟨r, hr_pos, hr_tet⟩

/-- Rational classification for height 3 in terms of `a ^ (a ^ a) = N`. -/
theorem exists_rat_tet3_eq_nat_iff_selfPow {N : ℕ} (hN : 2 ≤ N) :
    (∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (N : ℝ)) ↔
    (∃ a : ℕ, 2 ≤ a ∧ a ^ (a ^ a) = N) := by
  rw [exists_rat_tet3_eq_nat_iff hN]
  constructor
  · rintro ⟨a, ha2, htet⟩
    rw [tetration_three_natCast] at htet
    exact ⟨a, ha2, by exact_mod_cast htet⟩
  · rintro ⟨a, ha2, heq⟩
    refine ⟨a, ha2, ?_⟩
    rw [tetration_three_natCast, heq]

/-- **Unconditional Irrationality of Real Third Super-Roots `superRoot3 N`:**
For every integer `N ≥ 2` not of the form `a^(a^a)` (`a ≥ 2`), the unique real solution
`s = superRoot3 N > 1` of `s^(s^s) = N` is unconditionally irrational. -/
theorem irrational_superRoot3_of_not_int_tet3 (N : ℕ) (hN : 2 ≤ N)
    (hno : ¬ ∃ a : ℕ, 2 ≤ a ∧ a ^ (a ^ a) = N) :
    Irrational (superRoot3 (N : ℝ)) := by
  rintro ⟨r, hr_eq⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  obtain ⟨hs1, hstet⟩ := superRoot3_spec hN1
  have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hr_eq]; exact hs1
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr1
  have htet_eq : PiTower.tetration (r : ℝ) 3 = (N : ℝ) := by
    rw [hr_eq, hstet]
  have hex : ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (N : ℝ) := ⟨r, hr_pos, htet_eq⟩
  have ha := (exists_rat_tet3_eq_nat_iff_selfPow hN).mp hex
  exact hno ha

/-- Auxiliary lemma: for any `N ≤ 15`, `N` is not of the form `a ^ (a ^ a)` for any `a ≥ 2`. -/
lemma not_int_tet3_of_le_fifteen {N : ℕ} (hN : N ≤ 15) :
    ¬ ∃ a : ℕ, 2 ≤ a ∧ a ^ (a ^ a) = N := by
  rintro ⟨a, ha, heq⟩
  have hge : 16 ≤ a ^ (a ^ a) := by
    calc 16 = 2 ^ (2 ^ 2) := by norm_num
      _ ≤ 2 ^ (a ^ a) := Nat.pow_le_pow_right (by decide)
          (le_trans (Nat.pow_le_pow_left ha 2) (Nat.pow_le_pow_right (by omega) ha))
      _ ≤ a ^ (a ^ a) := Nat.pow_le_pow_left ha _
  omega

/-- Auxiliary lemma: `17` is not of the form `a ^ (a ^ a)` for any `a ≥ 2`. -/
lemma not_int_tet3_seventeen :
    ¬ ∃ a : ℕ, 2 ≤ a ∧ a ^ (a ^ a) = 17 := by
  rintro ⟨a, ha, heq⟩
  rcases eq_or_lt_of_le ha with rfl | ha3
  · norm_num at heq
  · have hge : 3 ^ 27 ≤ a ^ (a ^ a) := by
      calc 3 ^ 27 = 3 ^ (3 ^ 3) := by norm_num
        _ ≤ 3 ^ (a ^ a) := Nat.pow_le_pow_right (by decide)
            (le_trans (Nat.pow_le_pow_left ha3 3) (Nat.pow_le_pow_right (by omega) ha3))
        _ ≤ a ^ (a ^ a) := Nat.pow_le_pow_left ha3 _
    have : 17 < 3 ^ 27 := by decide
    omega

/-- Unconditional irrationality of `superRoot3 2`. -/
theorem irrational_superRoot3_two : Irrational (superRoot3 (2 : ℝ)) :=
  irrational_superRoot3_of_not_int_tet3 2 (by decide) (not_int_tet3_of_le_fifteen (by decide))

/-- Unconditional irrationality of `superRoot3 3`. -/
theorem irrational_superRoot3_three : Irrational (superRoot3 (3 : ℝ)) :=
  irrational_superRoot3_of_not_int_tet3 3 (by decide) (not_int_tet3_of_le_fifteen (by decide))

/-- Unconditional irrationality of `superRoot3 4`. -/
theorem irrational_superRoot3_four : Irrational (superRoot3 (4 : ℝ)) :=
  irrational_superRoot3_of_not_int_tet3 4 (by decide) (not_int_tet3_of_le_fifteen (by decide))

/-- Unconditional irrationality of `superRoot3 5`. -/
theorem irrational_superRoot3_five : Irrational (superRoot3 (5 : ℝ)) :=
  irrational_superRoot3_of_not_int_tet3 5 (by decide) (not_int_tet3_of_le_fifteen (by decide))

/-- Unconditional irrationality of `superRoot3 10`. -/
theorem irrational_superRoot3_ten : Irrational (superRoot3 (10 : ℝ)) :=
  irrational_superRoot3_of_not_int_tet3 10 (by decide) (not_int_tet3_of_le_fifteen (by decide))

/-- Unconditional irrationality of `superRoot3 15`. -/
theorem irrational_superRoot3_fifteen : Irrational (superRoot3 (15 : ℝ)) :=
  irrational_superRoot3_of_not_int_tet3 15 (by decide) (not_int_tet3_of_le_fifteen (by decide))

/-- Unconditional irrationality of `superRoot3 17`. -/
theorem irrational_superRoot3_seventeen : Irrational (superRoot3 (17 : ℝ)) :=
  irrational_superRoot3_of_not_int_tet3 17 (by decide) not_int_tet3_seventeen


/-! ## 3. O3 Positive-Integer Controls -/

/-- O3 Control: `2^2 = 4` has rational root `r = 2`. -/
theorem o3_height2_four_has_rat_root :
    ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 2 = (4 : ℝ) := by
  refine ⟨(2 : ℚ), by norm_num, by norm_num [PiTower.tetration_two]⟩

/-- O3 Control: `3^3 = 27` has rational root `r = 3`. -/
theorem o3_height2_twentyseven_has_rat_root :
    ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 2 = (27 : ℝ) := by
  refine ⟨(3 : ℚ), by norm_num, by norm_num [PiTower.tetration_two]⟩

/-- O3 Control: `^3 2 = 16` has rational root `r = 2`. -/
theorem o3_height3_sixteen_has_rat_root :
    ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (16 : ℝ) := by
  refine ⟨(2 : ℚ), by norm_num, by norm_num [PiTower.tetration_three]⟩

/-- O3 Control: `^3 r = 2` has no rational root. -/
theorem o3_height3_two_no_rat_root :
    ¬ ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (2 : ℝ) := by
  intro h
  have ha := (exists_rat_tet3_eq_nat_iff_selfPow (by decide)).mp h
  exact not_int_tet3_of_le_fifteen (by decide) ha

/-- O3 Control: `^3 r = 3` has no rational root. -/
theorem o3_height3_three_no_rat_root :
    ¬ ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (3 : ℝ) := by
  intro h
  have ha := (exists_rat_tet3_eq_nat_iff_selfPow (by decide)).mp h
  exact not_int_tet3_of_le_fifteen (by decide) ha

/-- O3 Control: `^3 r = 10` has no rational root. -/
theorem o3_height3_ten_no_rat_root :
    ¬ ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (10 : ℝ) := by
  intro h
  have ha := (exists_rat_tet3_eq_nat_iff_selfPow (by decide)).mp h
  exact not_int_tet3_of_le_fifteen (by decide) ha

/-- O3 Control: joint negative controls for `N = 2, 3, 10` at height 3. -/
theorem o3_height3_two_three_ten_no_rat_root :
    (¬ ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (2 : ℝ)) ∧
    (¬ ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (3 : ℝ)) ∧
    (¬ ∃ r : ℚ, 0 < r ∧ PiTower.tetration (r : ℝ) 3 = (10 : ℝ)) :=
  ⟨o3_height3_two_no_rat_root, o3_height3_three_no_rat_root, o3_height3_ten_no_rat_root⟩

end PiTower.Staging.W5A6Height23SuperRoot
