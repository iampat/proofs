import PiTower.Verified.Defs
import PiTower.Verified.PiTranscendental

/-!
# Rung 2: Unconditional Consecutive-Integer Exclusion (`PiTower.Verified.ConsecutiveExclusion`)

Proves unconditionally (using `PiTower.transcendental_pi`, fully machine-checked)
that for every `n : ℕ`:
1. If `tetration Real.pi n` is rational, then `tetration Real.pi (n + 1)` is transcendental over `ℚ`.
2. In particular, `tetration Real.pi n` and `tetration Real.pi (n + 1)` cannot both be integers.
3. Explicitly for `n = 3`, `tetration Real.pi 3` and `tetration Real.pi 4` cannot both be integers.
-/

namespace PiTower

/-- If `tetration Real.pi n` is rational, then `tetration Real.pi (n + 1)` is transcendental over `ℚ`. -/
theorem tetration_pi_succ_transcendental_of_rat {n : ℕ} {q : ℚ}
    (hq : tetration Real.pi n = (q : ℝ)) :
    Transcendental ℚ (tetration Real.pi (n + 1)) := by
  cases n with
  | zero =>
    simpa [tetration_one] using transcendental_pi
  | succ m =>
    have hgt1 : (1 : ℝ) < (q : ℝ) := by
      rw [← hq]
      exact one_lt_tetration_pi (Nat.succ_pos m)
    have hq_pos : (0 : ℚ) < q := by
      exact_mod_cast (zero_lt_one.trans hgt1)
    have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
    let p : ℕ := q.num.toNat
    let d : ℕ := q.den
    have hp_pos : 0 < p := by
      have : (0 : ℤ) < (p : ℤ) := by
        simpa [p, Int.toNat_of_nonneg hnum_pos.le] using hnum_pos
      exact_mod_cast this
    have hd_pos : 0 < d := q.pos
    have hq_cast : (q : ℝ) = (p : ℝ) / (d : ℝ) := by
      rw [Rat.cast_def]
      have hp_eq : (q.num : ℝ) = (p : ℝ) := by
        have : (q.num : ℤ) = (p : ℤ) := (Int.toNat_of_nonneg hnum_pos.le).symm
        exact_mod_cast this
      rw [hp_eq]
    have hpow_eq : (tetration Real.pi (m + 2)) ^ d = Real.pi ^ p := by
      rw [tetration_succ, hq, hq_cast]
      rw [← Real.rpow_natCast (Real.pi ^ ((p : ℝ) / (d : ℝ))) d]
      rw [← Real.rpow_mul Real.pi_pos.le]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [div_mul_cancel₀ _ hd_ne, Real.rpow_natCast]
    intro halg
    have halg_pow : IsAlgebraic ℚ ((tetration Real.pi (m + 2)) ^ d) := halg.pow d
    rw [hpow_eq] at halg_pow
    exact (transcendental_pi.pow hp_pos) halg_pow

/-- Unconditional rational/algebraic consecutive exclusion for all `n : ℕ`. -/
theorem consecutive_tetration_pi_not_rat_and_algebraic (n : ℕ) :
    ¬ ((∃ q : ℚ, tetration Real.pi n = (q : ℝ)) ∧ IsAlgebraic ℚ (tetration Real.pi (n + 1))) := by
  rintro ⟨⟨q, hq⟩, halg⟩
  exact tetration_pi_succ_transcendental_of_rat hq halg

/-- Unconditional Rung 2 theorem: for all `n : ℕ`, `tetration Real.pi n` and
`tetration Real.pi (n + 1)` cannot both be integers. -/
theorem consecutive_tetration_pi_not_both_int (n : ℕ) :
    ¬ ((∃ a : ℤ, tetration Real.pi n = (a : ℝ)) ∧
       (∃ b : ℤ, tetration Real.pi (n + 1) = (b : ℝ))) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hrat : ∃ q : ℚ, tetration Real.pi n = (q : ℝ) := ⟨(a : ℚ), by simpa using ha⟩
  have halg : IsAlgebraic ℚ (tetration Real.pi (n + 1)) := by
    rw [hb]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (b : ℚ))
  exact consecutive_tetration_pi_not_rat_and_algebraic n ⟨hrat, halg⟩

/-- Explicit Rung 2 specialization for `n = 3`: `tetration Real.pi 3` and
`tetration Real.pi 4` cannot both be integers. -/
theorem tet3_and_tet4_pi_not_both_int :
    ¬ ((∃ a : ℤ, tetration Real.pi 3 = (a : ℝ)) ∧
       (∃ b : ℤ, tetration Real.pi 4 = (b : ℝ))) :=
  consecutive_tetration_pi_not_both_int 3

end PiTower
