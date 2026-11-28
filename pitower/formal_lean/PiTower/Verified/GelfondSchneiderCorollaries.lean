import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import PiTower.Verified.Defs
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.FrozenRound3

/-!
# Track I Bronze: Unconditional Corollaries of Gelfond–Schneider
(`PiTower.Verified.GelfondSchneiderCorollaries`)

Proves the Round 3 Track I Bronze frozen targets directly against `PiTower.FrozenRound3`:
- `t1_1a : PiTower.FrozenRound3.T_T1_1a`: for every non-integer rational `r > 0`, `r ^ r` is irrational.
- `t1_1b : PiTower.FrozenRound3.T_T1_1b`: for every non-integer rational `r > 0`, `r ^ (r ^ r)` is transcendental.
- `t1_1c : PiTower.FrozenRound3.T_T1_1c`: uniform O2 non-integrality for `h ∈ {1, 2, 3}`.
- `t1_2 : PiTower.FrozenRound3.T_T1_2`: if `a ≠ 0` is real algebraic and `log π` is algebraic, then `π ^ (a * π)` is transcendental.
- `t1_3 : PiTower.FrozenRound3.T_T1_3`: for every nonzero real algebraic `a`, `exp (a * π)` is transcendental.
-/

namespace PiTower.GelfondSchneiderCorollaries

open scoped Polynomial

/-! ## Shared Helpers -/

/-- Identification between the inlined `FrozenRound3.tetration` and `PiTower.tetration`. -/
theorem frozen_tetration_eq (x : ℝ) :
    ∀ n : ℕ, PiTower.FrozenRound3.tetration x n = PiTower.tetration x n
  | 0 => rfl
  | n + 1 => by
    simp [PiTower.FrozenRound3.tetration, PiTower.tetration, frozen_tetration_eq x n]

/-- Lift `IsAlgebraic ℚ x` from `ℝ` to `ℂ`. -/
theorem isAlgebraic_ofReal {x : ℝ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) := by
  rcases hx with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval (x : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) x p)
  rw [hcomp, hpeval, Complex.ofReal_zero]

/-- For every positive rational `r`, `(r : ℝ) ^ (r : ℝ)` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_rpow_self {r : ℚ} (hr : 0 < r) :
    IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) := by
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have hb_pos : 0 < b := r.pos
  have ha_cast : (r.num : ℤ) = (a : ℤ) := (Int.toNat_of_nonneg hnum_pos.le).symm
  have hr_cast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    have : (r.num : ℝ) = (a : ℝ) := by exact_mod_cast ha_cast
    rw [this]
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hpow_eq : ((r : ℝ) ^ (r : ℝ)) ^ b = ((r ^ a : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast ((r : ℝ) ^ (r : ℝ)) b, ← Real.rpow_mul hr_pos_R.le]
    have hmul : (r : ℝ) * (b : ℝ) = (a : ℝ) := by
      rw [hr_cast, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb_pos.ne')]
    rw [hmul, Real.rpow_natCast, Rat.cast_pow]
  refine ⟨Polynomial.X ^ b - Polynomial.C (r ^ a), ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : ℚ[X] => p.coeff b) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      if_pos rfl, if_neg hb_pos.ne', Polynomial.coeff_zero, sub_zero] at hc
    exact one_ne_zero hc
  · simp [hpow_eq]

/-- A non-integer rational `r` has denominator at least `2`. -/
theorem two_le_den_of_not_int {r : ℚ} (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) : 2 ≤ r.den := by
  have hpos : 0 < r.den := r.pos
  have hne1 : r.den ≠ 1 := by
    intro h1
    apply hnonint
    refine ⟨r.num, ?_⟩
    rw [← Rat.num_div_den r, h1]
    simp
  omega

/-! ## Track I Bronze Targets -/

/-- **T1.1a (Bronze):** For every positive non-integer rational `r`, `r ^ r` is irrational. -/
theorem t1_1a : PiTower.FrozenRound3.T_T1_1a := by
  unfold PiTower.FrozenRound3.T_T1_1a
  intro r hr_pos hr_nonint
  rintro ⟨q, hq_eq⟩
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
  have hq_pos_R : (0 : ℝ) < (q : ℝ) := by
    rw [hq_eq]
    exact Real.rpow_pos_of_pos hr_pos_R (r : ℝ)
  have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos_R
  -- Write `r = a / b` and `q = c / d` in lowest terms.
  have hnum_r_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos
  have hnum_q_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  let c : ℕ := q.num.toNat
  let d : ℕ := q.den
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := r.pos
  have hb_ge2 : 2 ≤ b := two_le_den_of_not_int hr_nonint
  have hc_pos : 0 < c := by omega
  have hd_pos : 0 < d := q.pos
  have hcop_ab : Nat.Coprime a b := by
    have h1 : Nat.Coprime r.num.natAbs r.den := r.reduced
    have h2 : r.num.natAbs = a := by
      have := Int.natAbs_of_nonneg hnum_r_pos.le
      omega
    rwa [h2] at h1
  have hcop_cd : Nat.Coprime c d := by
    have h1 : Nat.Coprime q.num.natAbs q.den := q.reduced
    have h2 : q.num.natAbs = c := by
      have := Int.natAbs_of_nonneg hnum_q_pos.le
      omega
    rwa [h2] at h1
  have hr_cast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    have : (r.num : ℝ) = (a : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum_r_pos.le).symm
    rw [this]
  have hq_cast : (q : ℝ) = (c : ℝ) / (d : ℝ) := by
    rw [Rat.cast_def]
    have : (q.num : ℝ) = (c : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum_q_pos.le).symm
    rw [this]
  -- Raise `(a / b) ^ (a / b) = c / d` to the `b`-th power to obtain `a ^ a * d ^ b = c ^ b * b ^ a`.
  have hpow_R : ((a : ℝ) / (b : ℝ)) ^ a = ((c : ℝ) / (d : ℝ)) ^ b := by
    have h1 : ((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ)) = (c : ℝ) / (d : ℝ) := by
      rw [← hr_cast, ← hq_cast, hq_eq]
    have h2 := congrArg (fun x : ℝ => x ^ b) h1
    rw [← Real.rpow_natCast (((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ))) b,
      ← Real.rpow_mul (by positivity)] at h2
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb_pos.ne'), Real.rpow_natCast] at h2
    exact h2
  have hcross_R : (a : ℝ) ^ a * (d : ℝ) ^ b = (c : ℝ) ^ b * (b : ℝ) ^ a := by
    rw [div_pow, div_pow] at hpow_R
    have hba_ne : (b : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr hb_pos.ne')
    have hdb_ne : (d : ℝ) ^ b ≠ 0 := pow_ne_zero b (Nat.cast_ne_zero.mpr hd_pos.ne')
    field_simp [hba_ne, hdb_ne] at hpow_R
    linarith
  have hcross_N : a ^ a * d ^ b = c ^ b * b ^ a := by exact_mod_cast hcross_R
  -- Coprimality forces `b ^ a = d ^ b`.
  have hcop_ba_aa : Nat.Coprime (b ^ a) (a ^ a) := (hcop_ab.symm).pow a a
  have hcop_db_cb : Nat.Coprime (d ^ b) (c ^ b) := (hcop_cd.symm).pow b b
  have hba_dvd_db : b ^ a ∣ d ^ b := by
    have hdvd : b ^ a ∣ a ^ a * d ^ b := by
      rw [hcross_N]
      exact dvd_mul_left _ _
    exact hcop_ba_aa.dvd_of_dvd_mul_left hdvd
  have hdb_dvd_ba : d ^ b ∣ b ^ a := by
    have hdvd : d ^ b ∣ c ^ b * b ^ a := by
      rw [← hcross_N]
      exact dvd_mul_left _ _
    exact hcop_db_cb.dvd_of_dvd_mul_left hdvd
  have hpow_eq : b ^ a = d ^ b := Nat.dvd_antisymm hba_dvd_db hdb_dvd_ba
  -- Pick a prime factor `p ∣ b` and compare `p`-adic valuations in `b ^ a = d ^ b`.
  obtain ⟨p, hp_prime, hp_dvd_b⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hval_eq : a * b.factorization p = b * d.factorization p := by
    have h1 := congrArg (fun n : ℕ => n.factorization p) hpow_eq
    simpa [Nat.factorization_pow] using h1
  have hb_dvd_val : b ∣ b.factorization p := by
    have hdvd : b ∣ a * b.factorization p := ⟨d.factorization p, hval_eq⟩
    exact (hcop_ab.symm).dvd_of_dvd_mul_left hdvd
  have hval_pos : 0 < b.factorization p :=
    hp_prime.factorization_pos_of_dvd hb_pos.ne' hp_dvd_b
  have hb_le_val : b ≤ b.factorization p := Nat.le_of_dvd hval_pos hb_dvd_val
  have hpow_le_b : p ^ b.factorization p ≤ b :=
    Nat.le_of_dvd hb_pos (Nat.ordProj_dvd b p)
  have h2pow_le : 2 ^ b.factorization p ≤ b.factorization p := by
    calc 2 ^ b.factorization p
        ≤ p ^ b.factorization p := Nat.pow_le_pow_left hp_prime.two_le _
      _ ≤ b := hpow_le_b
      _ ≤ b.factorization p := hb_le_val
  exact absurd h2pow_le (not_le.mpr (Nat.lt_two_pow_self (n := b.factorization p)))

/-- **T1.1b (Bronze):** For every positive non-integer rational `r`, `r ^ (r ^ r)` is
transcendental over `ℚ`. -/
theorem t1_1b : PiTower.FrozenRound3.T_T1_1b := by
  unfold PiTower.FrozenRound3.T_T1_1b
  intro r hr_pos hr_nonint
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
  have hr_ne1 : (r : ℝ) ≠ 1 := by
    intro h1
    apply hr_nonint
    refine ⟨1, ?_⟩
    have : (r : ℝ) = ((1 : ℚ) : ℝ) := by simpa using h1
    exact_mod_cast this
  have hr_alg : IsAlgebraic ℚ (r : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
  have hrr_alg : IsAlgebraic ℚ ((r : ℝ) ^ (r : ℝ)) := isAlgebraic_rat_rpow_self hr_pos
  have hrr_irr : Irrational ((r : ℝ) ^ (r : ℝ)) := t1_1a r hr_pos hr_nonint
  exact PiTower.gelfond_schneider_real (r : ℝ) ((r : ℝ) ^ (r : ℝ))
    hr_pos_R hr_ne1 hr_alg hrr_alg hrr_irr

/-- **T1.1c (Bronze, O2 uniform):** For every positive rational `r` and every height
`h ∈ {1, 2, 3}`, if `tetration r h` is an integer, then `r` is an integer. -/
theorem t1_1c : PiTower.FrozenRound3.T_T1_1c := by
  unfold PiTower.FrozenRound3.T_T1_1c
  intro r hr_pos h hh hN
  by_contra hr_nonint
  rcases hN with ⟨N, hN⟩
  rw [frozen_tetration_eq] at hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · rw [PiTower.tetration_one] at hN
    apply hr_nonint
    refine ⟨N, ?_⟩
    have : (r : ℝ) = ((N : ℚ) : ℝ) := by simpa using hN
    exact Rat.cast_injective this
  · rw [PiTower.tetration_two] at hN
    exact t1_1a r hr_pos hr_nonint ⟨N, by simpa using hN.symm⟩
  · rw [PiTower.tetration_three] at hN
    apply t1_1b r hr_pos hr_nonint
    rw [hN]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- **T1.2 (Bronze):** For every nonzero real algebraic `a`, if `Real.log Real.pi` is algebraic,
then `Real.pi ^ (a * Real.pi)` is transcendental over `ℚ`. -/
theorem t1_2 : PiTower.FrozenRound3.T_T1_2 := by
  unfold PiTower.FrozenRound3.T_T1_2
  intro a ha_ne ha_alg hlogpi_alg
  have hneg1_alg : IsAlgebraic ℚ (-1 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ))
  have hnegI_alg : IsAlgebraic ℚ (-Complex.I) := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun p : ℚ[X] => p.eval 0) h0
      simp at this
    · simp
  have ha_C : IsAlgebraic ℚ (a : ℂ) := isAlgebraic_ofReal ha_alg
  have hlogpi_C : IsAlgebraic ℚ ((Real.log Real.pi : ℝ) : ℂ) := isAlgebraic_ofReal hlogpi_alg
  let β : ℂ := -Complex.I * (a : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)
  have hβ_alg : IsAlgebraic ℚ β :=
    ((hnegI_alg.isIntegral.mul ha_C.isIntegral).mul hlogpi_C.isIntegral).isAlgebraic
  have hlogpi_ne : Real.log Real.pi ≠ 0 := (Real.log_pos PiTower.one_lt_pi).ne'
  have hβ_irr : ¬ ∃ q : ℚ, β = (q : ℂ) := by
    rintro ⟨q, hq⟩
    have him := congrArg Complex.im hq
    simp only [β, Complex.mul_im, Complex.mul_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ratCast_im, zero_mul, mul_zero, sub_zero, neg_mul, one_mul] at him
    have hprod0 : a * Real.log Real.pi = 0 := by linarith
    exact mul_ne_zero ha_ne hlogpi_ne hprod0
  have hIpi_ne : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp_Ipi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have htrans_C := PiTower.gelfond_schneider_complex hneg1_alg hβ_alg hβ_irr hIpi_ne hexp_Ipi
  have harg : β * (Complex.I * (Real.pi : ℂ)) = ((Real.log Real.pi * (a * Real.pi) : ℝ) : ℂ) := by
    dsimp only [β]
    push_cast
    calc -Complex.I * (a : ℂ) * (Real.log Real.pi : ℂ) * (Complex.I * (Real.pi : ℂ))
        = (-(Complex.I * Complex.I)) * ((Real.log Real.pi : ℂ) * ((a : ℂ) * (Real.pi : ℂ))) := by ring
      _ = (Real.log Real.pi : ℂ) * ((a : ℂ) * (Real.pi : ℂ)) := by simp
  rw [harg, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos] at htrans_C
  exact PiTower.transcendental_real_of_ofReal htrans_C

/-- **T1.3 (Bronze):** For every nonzero real algebraic `a`, `Real.exp (a * Real.pi)` is
transcendental over `ℚ`. -/
theorem t1_3 : PiTower.FrozenRound3.T_T1_3 := by
  unfold PiTower.FrozenRound3.T_T1_3
  intro a ha_ne ha_alg
  have hneg1_alg : IsAlgebraic ℚ (-1 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ))
  have hnegI_alg : IsAlgebraic ℚ (-Complex.I) := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun p : ℚ[X] => p.eval 0) h0
      simp at this
    · simp
  have ha_C : IsAlgebraic ℚ (a : ℂ) := isAlgebraic_ofReal ha_alg
  let β : ℂ := -Complex.I * (a : ℂ)
  have hβ_alg : IsAlgebraic ℚ β := (hnegI_alg.isIntegral.mul ha_C.isIntegral).isAlgebraic
  have hβ_irr : ¬ ∃ q : ℚ, β = (q : ℂ) := by
    rintro ⟨q, hq⟩
    have him := congrArg Complex.im hq
    simp only [β, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_im, mul_zero,
      neg_mul, one_mul] at him
    exact ha_ne (by linarith)
  have hIpi_ne : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp_Ipi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have htrans_C := PiTower.gelfond_schneider_complex hneg1_alg hβ_alg hβ_irr hIpi_ne hexp_Ipi
  have harg : β * (Complex.I * (Real.pi : ℂ)) = ((a * Real.pi : ℝ) : ℂ) := by
    dsimp only [β]
    push_cast
    calc -Complex.I * (a : ℂ) * (Complex.I * (Real.pi : ℂ))
        = (-(Complex.I * Complex.I)) * ((a : ℂ) * (Real.pi : ℂ)) := by ring
      _ = (a : ℂ) * (Real.pi : ℂ) := by simp
  rw [harg, ← Complex.ofReal_exp] at htrans_C
  exact PiTower.transcendental_real_of_ofReal htrans_C

end PiTower.GelfondSchneiderCorollaries
