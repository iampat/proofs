import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import PiTower.Verified.Round8BakerGeneralN
import PiTower.Verified.Round8LindemannWeierstrass
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.FrozenRound4
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.SixExponentials

/-
Baker corollaries over C, the classical transcendence suite for `(C, complexExpUnit)`,
and pairing with the T4.2 exponential-field model.
-/

namespace PiTower.Staging.W15A1BakerCorollariesAndComplexSuite

open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierModelsSatisfyAil
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.FrozenRound4
open PiTower.Round8BakerGeneralN
open PiTower.Round8LindemannWeierstrass

/- Section 1: Rational linear independence of `(I * pi, log 2, log 3)` -/

private theorem not_two_pow_eq_three_pow {m n : ℕ} (hm : 0 < m) (h : 2 ^ m = 3 ^ n) : False := by
  have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 hm.ne'
  rw [h] at h2dvd
  have h2dvd3 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2dvd
  omega

private theorem nat_mul_log_two_eq_nat_mul_log_three {m n : ℕ}
    (h : (m : ℝ) * Real.log 2 = (n : ℝ) * Real.log 3) : m = 0 ∧ n = 0 := by
  have hexp := congrArg Real.exp h
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
    Real.exp_log (by norm_num)] at hexp
  have hnat : 2 ^ m = 3 ^ n := by exact_mod_cast hexp
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero] at hnat
    have hn : n = 0 := by
      by_contra hn0
      have h3dvd : 3 ∣ 3 ^ n := dvd_pow_self 3 hn0
      rw [← hnat] at h3dvd
      omega
    exact ⟨rfl, hn⟩
  · exact absurd hnat (fun heq => not_two_pow_eq_three_pow (Nat.pos_of_ne_zero hm) heq)

private theorem int_mul_log_two_add_int_mul_log_three_eq_zero {a b : ℤ}
    (h : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = 0) : a = 0 ∧ b = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · have ha_nn : 0 ≤ (a : ℝ) * Real.log 2 := mul_nonneg (Int.cast_nonneg ha) hlog2.le
    have hb_nn : 0 ≤ (b : ℝ) * Real.log 3 := mul_nonneg (Int.cast_nonneg hb) hlog3.le
    have ha0 : (a : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hlog2.ne'
    have hb0 : (b : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hlog3.ne'
    exact ⟨Int.cast_eq_zero.mp ha0, Int.cast_eq_zero.mp hb0⟩
  · let m : ℕ := a.toNat
    let n : ℕ := (-b).toNat
    have hm_eq : (m : ℤ) = a := Int.toNat_of_nonneg ha
    have hn_eq : (n : ℤ) = -b := Int.toNat_of_nonneg (neg_nonneg.mpr hb)
    have hnat : (m : ℝ) * Real.log 2 = (n : ℝ) * Real.log 3 := by
      have hm_R : (m : ℝ) = (a : ℝ) := by exact_mod_cast hm_eq
      have hn_R : (n : ℝ) = -(b : ℝ) := by exact_mod_cast hn_eq
      rw [hm_R, hn_R]
      linarith
    obtain ⟨hm0, hn0⟩ := nat_mul_log_two_eq_nat_mul_log_three hnat
    omega
  · let m : ℕ := (-a).toNat
    let n : ℕ := b.toNat
    have hm_eq : (m : ℤ) = -a := Int.toNat_of_nonneg (neg_nonneg.mpr ha)
    have hn_eq : (n : ℤ) = b := Int.toNat_of_nonneg hb
    have hnat : (m : ℝ) * Real.log 2 = (n : ℝ) * Real.log 3 := by
      have hm_R : (m : ℝ) = -(a : ℝ) := by exact_mod_cast hm_eq
      have hn_R : (n : ℝ) = (b : ℝ) := by exact_mod_cast hn_eq
      rw [hm_R, hn_R]
      linarith
    obtain ⟨hm0, hn0⟩ := nat_mul_log_two_eq_nat_mul_log_three hnat
    omega
  · have ha_np : (a : ℝ) * Real.log 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr ha) hlog2.le
    have hb_np : (b : ℝ) * Real.log 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hb) hlog3.le
    have ha0 : (a : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hlog2.ne'
    have hb0 : (b : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hlog3.ne'
    exact ⟨Int.cast_eq_zero.mp ha0, Int.cast_eq_zero.mp hb0⟩

private theorem rat_mul_log_two_add_rat_mul_log_three_eq_zero {q₁ q₂ : ℚ}
    (h : (q₁ : ℝ) * Real.log 2 + (q₂ : ℝ) * Real.log 3 = 0) : q₁ = 0 ∧ q₂ = 0 := by
  let a : ℤ := q₁.num * (q₂.den : ℤ)
  let b : ℤ := q₂.num * (q₁.den : ℤ)
  have h1 : ((q₁.den : ℝ) * (q₂.den : ℝ)) * ((q₁ : ℝ) * Real.log 2 + (q₂ : ℝ) * Real.log 3) = 0 := by
    rw [h, mul_zero]
  have h2 : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = 0 := by
    dsimp only [a, b]
    rw [Rat.cast_def q₁, Rat.cast_def q₂] at h1
    push_cast
    have hd1 : (q₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_ne_zero
    have hd2 : (q₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_ne_zero
    field_simp [hd1, hd2] at h1
    linarith
  obtain ⟨ha0, hb0⟩ := int_mul_log_two_add_int_mul_log_three_eq_zero h2
  have hnum1 : q₁.num = 0 := (mul_eq_zero.mp ha0).resolve_right (Int.natCast_ne_zero.mpr q₂.den_ne_zero)
  have hnum2 : q₂.num = 0 := (mul_eq_zero.mp hb0).resolve_right (Int.natCast_ne_zero.mpr q₁.den_ne_zero)
  refine ⟨?_, ?_⟩
  · rw [← Rat.num_div_den q₁, hnum1]
    simp
  · rw [← Rat.num_div_den q₂, hnum2]
    simp

/-- `I * pi`, `log 2`, and `log 3` are linearly independent over `Q`. -/
theorem linearIndependent_I_mul_pi_log_two_log_three :
    LinearIndependent ℚ
      ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro q hsum
  rw [Fin.sum_univ_three] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Rat.smul_def] at hsum
  have him : q 0 = 0 := by
    have h := congrArg Complex.im hsum
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul] at h
    have hq0_R : (q 0 : ℝ) = 0 := (mul_eq_zero.mp h).resolve_right Real.pi_ne_zero
    exact Rat.cast_injective hq0_R
  have hre : (q 1 : ℝ) * Real.log 2 + (q 2 : ℝ) * Real.log 3 = 0 := by
    have h := congrArg Complex.re hsum
    simp only [him, Rat.cast_zero, zero_mul, zero_add, Complex.add_re, Complex.mul_re,
      Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, mul_zero, sub_zero] at h
    exact h
  obtain ⟨hq1, hq2⟩ := rat_mul_log_two_add_rat_mul_log_three_eq_zero hre
  intro i
  fin_cases i <;> assumption

/-- `I * pi` and `log 2` are linearly independent over `Q`. -/
theorem linearIndependent_I_mul_pi_log_two :
    LinearIndependent ℚ ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)] := by
  let f : Fin 2 → Fin 3 := ![0, 1]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hcomp := linearIndependent_I_mul_pi_log_two_log_three.comp f hf
  convert hcomp using 1
  ext i
  fin_cases i <;> rfl

/-- `log 2` and `log 3` are linearly independent over `Q`. -/
theorem linearIndependent_log_two_log_three :
    LinearIndependent ℚ ![((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ)] := by
  let f : Fin 2 → Fin 3 := ![1, 2]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hcomp := linearIndependent_I_mul_pi_log_two_log_three.comp f hf
  convert hcomp using 1
  ext i
  fin_cases i <;> rfl

/- Section 2: Baker corollaries -/

private theorem isAlgebraic_exp_I_mul_pi :
    IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ))) := by
  rw [mul_comm, Complex.exp_pi_mul_I]
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)

private theorem isAlgebraic_exp_log_two :
    IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)

private theorem isAlgebraic_exp_log_three :
    IsAlgebraic ℚ (Complex.exp ((Real.log 3 : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (3 : ℚ)

private theorem isAlgebraic_sqrt_two_C : IsAlgebraic ℚ ((Real.sqrt 2 : ℝ) : ℂ) := by
  refine IsAlgebraic.of_pow (n := 2) two_pos ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)

private theorem isAlgebraic_sqrt_three_C : IsAlgebraic ℚ ((Real.sqrt 3 : ℝ) : ℂ) := by
  refine IsAlgebraic.of_pow (n := 2) two_pos ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (3 : ℚ)

private theorem irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨k, hk⟩
  have hk_lt : k < 3 := by nlinarith
  interval_cases k <;> omega

/-- `pi + log 2` is transcendental over `Q`. -/
theorem transcendental_pi_add_log_two :
    Transcendental ℚ (Real.pi + Real.log 2) := by
  intro halg_sum
  have halg_sum_C : IsAlgebraic ℚ ((Real.pi + Real.log 2 : ℝ) : ℂ) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg_sum
  let lam : Fin 2 → ℂ := ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ)]
  have hexp_alg : ∀ i : Fin 2, IsAlgebraic ℚ ((complexExpUnit (lam i) : ℂˣ) : ℂ) := by
    intro i
    fin_cases i
    · exact isAlgebraic_exp_I_mul_pi
    · exact isAlgebraic_exp_log_two
  have hB := satisfiesBaker_complex lam linearIndependent_I_mul_pi_log_two hexp_alg
  let qb := algebraicClosure ℚ ℂ
  let c0 : ↥qb := ⟨-((Real.pi + Real.log 2 : ℝ) : ℂ),
    mem_algebraicClosure_iff.mpr halg_sum_C.neg⟩
  let c1 : ↥qb := ⟨-Complex.I, mem_algebraicClosure_iff.mpr isAlgebraic_I.neg⟩
  have hzero := Fintype.linearIndependent_iff.mp hB ![c0, c1, (1 : ↥qb)] (by
    rw [Fin.sum_univ_three]
    simp [Algebra.smul_def, c0, c1, lam]
    linear_combination (-((Real.pi : ℂ))) * Complex.I_mul_I) 2
  simp at hzero

/-- `pi + log 2 + sqrt 2 * log 3` is transcendental over `Q`. -/
theorem transcendental_pi_add_log_two_add_sqrt2_mul_log_three :
    Transcendental ℚ (Real.pi + Real.log 2 + Real.sqrt 2 * Real.log 3) := by
  intro halg_sum
  have halg_sum_C : IsAlgebraic ℚ ((Real.pi + Real.log 2 + Real.sqrt 2 * Real.log 3 : ℝ) : ℂ) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg_sum
  let lam : Fin 3 → ℂ :=
    ![Complex.I * (Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ)]
  have hexp_alg : ∀ i : Fin 3, IsAlgebraic ℚ ((complexExpUnit (lam i) : ℂˣ) : ℂ) := by
    intro i
    fin_cases i
    · exact isAlgebraic_exp_I_mul_pi
    · exact isAlgebraic_exp_log_two
    · exact isAlgebraic_exp_log_three
  have hB := satisfiesBaker_complex lam linearIndependent_I_mul_pi_log_two_log_three hexp_alg
  let qb := algebraicClosure ℚ ℂ
  let c0 : ↥qb := ⟨-((Real.pi + Real.log 2 + Real.sqrt 2 * Real.log 3 : ℝ) : ℂ),
    mem_algebraicClosure_iff.mpr halg_sum_C.neg⟩
  let c1 : ↥qb := ⟨-Complex.I, mem_algebraicClosure_iff.mpr isAlgebraic_I.neg⟩
  let c3 : ↥qb := ⟨((Real.sqrt 2 : ℝ) : ℂ), mem_algebraicClosure_iff.mpr isAlgebraic_sqrt_two_C⟩
  have hzero := Fintype.linearIndependent_iff.mp hB ![c0, c1, (1 : ↥qb), c3] (by
    rw [Fin.sum_univ_four]
    simp [Algebra.smul_def, c0, c1, c3, lam]
    linear_combination (-((Real.pi : ℂ))) * Complex.I_mul_I) 2
  simp at hzero

/-- `2 ^ sqrt 2 * 3 ^ sqrt 3` is transcendental over `Q`. -/
theorem transcendental_two_pow_sqrt2_mul_three_pow_sqrt3 :
    Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2 * (3 : ℝ) ^ Real.sqrt 3) := by
  intro halg_γ
  let γ : ℝ := (2 : ℝ) ^ Real.sqrt 2 * (3 : ℝ) ^ Real.sqrt 3
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ Real.sqrt 2 := Real.rpow_pos_of_pos (by norm_num) _
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ Real.sqrt 3 := Real.rpow_pos_of_pos (by norm_num) _
  have hγ_pos : 0 < γ := mul_pos h2_pos h3_pos
  have hlogγ : Real.log γ = Real.sqrt 2 * Real.log 2 + Real.sqrt 3 * Real.log 3 := by
    dsimp only [γ]
    rw [Real.log_mul h2_pos.ne' h3_pos.ne', Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  have halg_γ_C : IsAlgebraic ℚ (γ : ℂ) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg_γ
  have hexp_γ : Complex.exp ((Real.log γ : ℝ) : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hγ_pos]
  let qb := algebraicClosure ℚ ℂ
  let s2 : ↥qb := ⟨((Real.sqrt 2 : ℝ) : ℂ), mem_algebraicClosure_iff.mpr isAlgebraic_sqrt_two_C⟩
  let s3 : ↥qb := ⟨((Real.sqrt 3 : ℝ) : ℂ), mem_algebraicClosure_iff.mpr isAlgebraic_sqrt_three_C⟩
  let lam3 : Fin 3 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ), ((Real.log γ : ℝ) : ℂ)]
  by_cases hli3 : LinearIndependent ℚ lam3
  · have hexp_alg3 : ∀ i : Fin 3, IsAlgebraic ℚ ((complexExpUnit (lam3 i) : ℂˣ) : ℂ) := by
      intro i
      fin_cases i
      · exact isAlgebraic_exp_log_two
      · exact isAlgebraic_exp_log_three
      · change IsAlgebraic ℚ (Complex.exp ((Real.log γ : ℝ) : ℂ))
        rw [hexp_γ]
        exact halg_γ_C
    have hB3 := satisfiesBaker_complex lam3 hli3 hexp_alg3
    have hzero := Fintype.linearIndependent_iff.mp hB3 ![(0 : ↥qb), s2, s3, (-1 : ↥qb)] (by
      rw [Fin.sum_univ_four]
      simp [Algebra.smul_def, s2, s3, lam3, hlogγ]) 3
    simp at hzero
  · rw [Fintype.not_linearIndependent_iff] at hli3
    obtain ⟨g, hg_sum, i₀, hi₀⟩ := hli3
    have hg_R : (g 0 : ℝ) * Real.log 2 + (g 1 : ℝ) * Real.log 3 + (g 2 : ℝ) * Real.log γ = 0 := by
      rw [Fin.sum_univ_three] at hg_sum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Rat.smul_def, lam3] at hg_sum
      exact Complex.ofReal_injective (by simpa [add_assoc] using hg_sum)
    have hg2_ne : g 2 ≠ 0 := by
      intro hg2
      have h2 : (g 0 : ℝ) * Real.log 2 + (g 1 : ℝ) * Real.log 3 = 0 := by
        simpa [hg2] using hg_R
      obtain ⟨hg0, hg1⟩ := rat_mul_log_two_add_rat_mul_log_three_eq_zero h2
      fin_cases i₀ <;> exact hi₀ (by assumption)
    let lam2 : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((Real.log 3 : ℝ) : ℂ)]
    have hexp_alg2 : ∀ i : Fin 2, IsAlgebraic ℚ ((complexExpUnit (lam2 i) : ℂˣ) : ℂ) := by
      intro i
      fin_cases i
      · exact isAlgebraic_exp_log_two
      · exact isAlgebraic_exp_log_three
    have hB2 := satisfiesBaker_complex lam2 linearIndependent_log_two_log_three hexp_alg2
    let a1 : ↥qb := (g 0 : ↥qb) + (g 2 : ↥qb) * s2
    let a2 : ↥qb := (g 1 : ↥qb) + (g 2 : ↥qb) * s3
    have ha2_zero : a2 = 0 :=
      Fintype.linearIndependent_iff.mp hB2 ![(0 : ↥qb), a1, a2] (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.cons_zero, Algebra.smul_def,
          a1, a2, s2, s3, lam2]
        have hC : ((g 0 : ℂ) + (g 2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.log 2 : ℝ) : ℂ) +
            ((g 1 : ℂ) + (g 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)) * ((Real.log 3 : ℝ) : ℂ) = 0 := by
          have hR' : ((g 0 : ℝ) + (g 2 : ℝ) * Real.sqrt 2) * Real.log 2 +
              ((g 1 : ℝ) + (g 2 : ℝ) * Real.sqrt 3) * Real.log 3 = 0 := by
            rw [hlogγ] at hg_R
            linarith
          exact_mod_cast hR'
        simpa using hC) 2
    have ha2_C : ((a2 : ↥qb) : ℂ) = 0 := congrArg (fun x : ↥qb => (x : ℂ)) ha2_zero
    have ha2_R : (g 1 : ℝ) + (g 2 : ℝ) * Real.sqrt 3 = 0 := by
      apply Complex.ofReal_injective
      simpa [a2, s3] using ha2_C
    have hg2_R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg2_ne
    have hsqrt3_rat : Real.sqrt 3 = ((-g 1 / g 2 : ℚ) : ℝ) := by
      push_cast
      field_simp [hg2_R]
      linarith
    exact irrational_sqrt_three.ne_rat (-g 1 / g 2) hsqrt3_rat

/- Section 3: Classical transcendence suite for `(C, complexExpUnit)` -/

/-- `(C, complexExpUnit)` satisfies Hermite-Lindemann. -/
theorem satisfiesHermiteLindemann_complex :
    SatisfiesHermiteLindemann ℂ complexExpUnit := by
  intro a ha halg
  exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero halg ha

/-- `(C, complexExpUnit)` satisfies Gelfond-Schneider. -/
theorem satisfiesGelfondSchneider_complex :
    SatisfiesGelfondSchneider ℂ complexExpUnit :=
  satisfiesGelfondSchneider_of_satisfiesBaker satisfiesBaker_complex

/-- `(C, complexExpUnit)` satisfies the Six Exponentials property. -/
theorem satisfiesSixExp_complex :
    SatisfiesSixExp ℂ complexExpUnit :=
  PiTower.SixExponentials.t1_4a

/-- Classical transcendence suite for `(C, complexExpUnit)`: Hermite-Lindemann, Gelfond-Schneider,
Baker, Six Exponentials, and Lindemann-Weierstrass over `QBar` and `Q`. -/
theorem complex_classical_transcendence_suite :
    SatisfiesHermiteLindemann ℂ complexExpUnit ∧
      SatisfiesGelfondSchneider ℂ complexExpUnit ∧
      SatisfiesBaker ℂ complexExpUnit ∧
      SatisfiesSixExp ℂ complexExpUnit ∧
      SatisfiesLWOverQBar ℂ complexExpUnit ∧
      SatisfiesLW ℂ complexExpUnit :=
  ⟨satisfiesHermiteLindemann_complex,
    satisfiesGelfondSchneider_complex,
    satisfiesBaker_complex,
    satisfiesSixExp_complex,
    satisfiesLWOverQBar_complex,
    satisfiesLW_complex⟩

/- Section 4: Pairing with the T4.2 exponential-field model -/

/-- Juxtaposes `complex_classical_transcendence_suite` on `(C, complexExpUnit)` with
`t4_2_barrier_lw_and_schanuel_four`, showing that for every `N >= 2` there exists an
exponential field with `E (w_3 * ell) = N` satisfying all six properties and more. -/
theorem lock1_and_complex_classical_suite_contrast :
    (SatisfiesHermiteLindemann ℂ complexExpUnit ∧
      SatisfiesGelfondSchneider ℂ complexExpUnit ∧
      SatisfiesBaker ℂ complexExpUnit ∧
      SatisfiesSixExp ℂ complexExpUnit ∧
      SatisfiesLWOverQBar ℂ complexExpUnit ∧
      SatisfiesLW ℂ complexExpUnit) ∧
    (∀ N : ℤ, 2 ≤ N →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
        (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (D₀ : Submodule ℚ K),
        E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
        i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
        ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
        ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
        ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
        (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
        D₀ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
        Module.finrank ℚ D₀ = 5 ∧
        SatisfiesHermiteLindemann K E ∧ SatisfiesGelfondSchneider K E ∧
        SatisfiesBaker K E ∧ SatisfiesSixExp K E ∧
        SatisfiesLWOverQBar K E ∧ SatisfiesLW K E ∧
        SatisfiesAIL K E ∧ SatisfiesFourExp K E ∧ SatisfiesFiveExp K E ∧
        SatisfiesSchanuelPredimUpTo K E 4 ∧
        ¬ ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) D₀ le_top) := by
  refine ⟨complex_classical_transcendence_suite, fun N hN => ?_⟩
  obtain ⟨K, _, _, _, _, E, i_K, π_K, ℓ, w₂, w₃, D₀, h0, hadd, hsurj, hi, hπ, hE0, hE1, hE2, hE3,
    hE4, hker, hspan, hrank, hLWQ, hLW, hAIL, hHL, hGS, hB, h4, h5, h6, hSC, hneg⟩ :=
    t4_2_barrier_lw_and_schanuel_four N hN
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, i_K, π_K, ℓ, w₂, w₃,
    D₀, h0, hadd, hsurj, hi, hπ, hE0, hE1, hE2, hE3, hE4, hker, hspan, hrank,
    hHL, hGS, hB, h6, hLWQ, hLW, hAIL, h4, h5, hSC, hneg⟩

/- Section 5: Controls -/

/-- Control: `(1, pi)` is `Q`-linearly independent, fails algebraicity of all exponentials
(since `exp 1` is transcendental), and `(1, 1, pi)` fails `QBar`-linear independence. -/
theorem o3_baker_fails_for_transcendental_exp :
    let lam : Fin 2 → ℂ := ![(1 : ℂ), (Real.pi : ℂ)]
    LinearIndependent ℚ lam ∧
      ¬ (∀ i : Fin 2, IsAlgebraic ℚ (Complex.exp (lam i))) ∧
      ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (Fin.cons (1 : ℂ) lam) := by
  intro lam
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hsum
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, mul_one, lam] at hsum
    have hR : (c 0 : ℝ) + (c 1 : ℝ) * Real.pi = 0 :=
      Complex.ofReal_injective (by simpa using hsum)
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      apply PiTower.transcendental_pi
      have hc1_R : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc1_ne
      have hpi_rat : Real.pi = ((-c 0 / c 1 : ℚ) : ℝ) := by
        push_cast
        field_simp [hc1_R]
        linarith
      rw [hpi_rat]
      exact isAlgebraic_algebraMap _
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hR
      exact Rat.cast_injective hR
    intro i
    fin_cases i <;> assumption
  · intro hall
    have hexp1 : IsAlgebraic ℚ (Complex.exp (1 : ℂ)) := by
      simpa [lam] using hall 0
    exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero isAlgebraic_one one_ne_zero hexp1
  · intro hli
    let qb := algebraicClosure ℚ ℂ
    have h0 := Fintype.linearIndependent_iff.mp hli ![(-1 : ↥qb), 1, 0] (by
      rw [Fin.sum_univ_three]
      simp [lam, Algebra.smul_def]) 1
    simp at h0

/-- Control: `pi + log 2 + log 3` reduces to the two-logarithm expression `pi + log 6`. -/
theorem o3_pi_add_log_two_add_log_three_reduces_to_two_logs :
    Real.pi + Real.log 2 + Real.log 3 = Real.pi + Real.log 6 := by
  rw [add_assoc, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

end PiTower.Staging.W15A1BakerCorollariesAndComplexSuite
