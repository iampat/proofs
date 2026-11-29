import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import PiTower.Verified.Defs
import PiTower.Verified.PiTranscendental
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound3

/-!
# O3 Hypothesis-Necessity & True-Negative Witnesses (`PiTower.Verified.O3Witnesses`)

Proves all 24 frozen O3 witness specifications `PiTower.FrozenRound3.W_<id>_<tag>` with exact
Gate 5 theorem names `PiTower.O3Witnesses.o3_<wname> : PiTower.FrozenRound3.<wname>`.
-/

namespace PiTower.O3Witnesses

open PiTower.GelfondSchneiderCorollaries

/-! ## Shared Elementary Witness Helpers -/

private theorem not_transcendental_rat_real (q : ℚ) : ¬ Transcendental ℚ (q : ℝ) := by
  intro h
  exact h (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q))

private theorem not_transcendental_one_complex : ¬ Transcendental ℚ (1 : ℂ) := by
  intro h
  exact h (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1 : ℚ)))

private theorem neg_half_not_int : ¬ ∃ m : ℤ, (-1 / 2 : ℚ) = (m : ℚ) := by
  rintro ⟨m, hm⟩
  have h2 : (2 : ℚ) * (m : ℚ) = -1 := by linarith
  have h2z : (2 : ℤ) * m = -1 := by exact_mod_cast h2
  omega

private theorem half_not_int : ¬ ∃ m : ℤ, (1 / 2 : ℚ) = (m : ℚ) := by
  rintro ⟨m, hm⟩
  have h2 : (2 : ℚ) * (m : ℚ) = 1 := by linarith
  have h2z : (2 : ℤ) * m = 1 := by exact_mod_cast h2
  omega

private theorem three_halves_not_int : ¬ ∃ m : ℤ, (3 / 2 : ℚ) = (m : ℚ) := by
  rintro ⟨m, hm⟩
  have h2 : (2 : ℚ) * (m : ℚ) = 3 := by linarith
  have h2z : (2 : ℤ) * m = 3 := by exact_mod_cast h2
  omega

private theorem neg_half_rpow_neg_half_real :
    ((-1 / 2 : ℝ) ^ (-1 / 2 : ℝ)) = 0 := by
  rw [Real.rpow_def_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
  have hcos : Real.cos ((-1 / 2 : ℝ) * Real.pi) = 0 := by
    have harg : (-1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) := by ring
    rw [harg, Real.cos_neg, Real.cos_pi_div_two]
  rw [hcos, mul_zero]

private theorem neg_half_rpow_neg_half :
    (((-1 / 2 : ℚ) : ℝ) ^ ((-1 / 2 : ℚ) : ℝ)) = 0 := by
  have hcast : ((-1 / 2 : ℚ) : ℝ) = (-1 / 2 : ℝ) := by norm_num
  rw [hcast, neg_half_rpow_neg_half_real]

private theorem tetration_one_four : PiTower.FrozenRound3.tetration (1 : ℝ) 4 = 1 := by
  simp [PiTower.FrozenRound3.tetration]

private theorem tetration_zero_four : PiTower.FrozenRound3.tetration (0 : ℝ) 4 = 1 := by
  simp [PiTower.FrozenRound3.tetration]

/-! ## Track I O3 Witnesses -/

theorem o3_W_T1_1a_nonint : PiTower.FrozenRound3.W_T1_1a_nonint := by
  refine ⟨1, by norm_num, ?_⟩
  intro hirr
  exact hirr ⟨1, by simp⟩

theorem o3_W_T1_1a_pos : PiTower.FrozenRound3.W_T1_1a_pos := by
  refine ⟨-1 / 2, neg_half_not_int, ?_⟩
  rw [neg_half_rpow_neg_half]
  intro hirr
  exact hirr ⟨0, by simp⟩

theorem o3_W_T1_1b_nonint : PiTower.FrozenRound3.W_T1_1b_nonint := by
  refine ⟨1, by norm_num, ?_⟩
  simpa using not_transcendental_rat_real 1

theorem o3_W_T1_1b_pos : PiTower.FrozenRound3.W_T1_1b_pos := by
  refine ⟨-1 / 2, neg_half_not_int, ?_⟩
  rw [neg_half_rpow_neg_half, Real.rpow_zero]
  simpa using not_transcendental_rat_real 1

theorem o3_W_T1_1c_pos : PiTower.FrozenRound3.W_T1_1c_pos := by
  refine ⟨-1 / 2, 2, by decide, ⟨0, ?_⟩, neg_half_not_int⟩
  simp only [PiTower.FrozenRound3.tetration, Real.rpow_one, Int.cast_zero]
  exact neg_half_rpow_neg_half

theorem o3_W_T1_1c_height : PiTower.FrozenRound3.W_T1_1c_height := by
  refine ⟨1 / 2, by norm_num, 0, ⟨1, ?_⟩, half_not_int⟩
  simp [PiTower.FrozenRound3.tetration]

theorem o3_W_T1_2_a_ne_zero : PiTower.FrozenRound3.W_T1_2_a_ne_zero := by
  unfold PiTower.FrozenRound3.W_T1_2_a_ne_zero
  rw [zero_mul, Real.rpow_zero]
  simpa using not_transcendental_rat_real 1

theorem o3_W_T1_2_a_alg : PiTower.FrozenRound3.W_T1_2_a_alg := by
  let a : ℝ := Real.log 2 / (Real.pi * Real.log Real.pi)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpi_pos : (0 : ℝ) < Real.log Real.pi := Real.log_pos PiTower.one_lt_pi
  have ha_ne : a ≠ 0 := by
    dsimp only [a]
    exact div_ne_zero hlog2_pos.ne' (mul_ne_zero Real.pi_ne_zero hlogpi_pos.ne')
  refine ⟨a, ha_ne, ?_⟩
  have hval : Real.pi ^ (a * Real.pi) = 2 := by
    rw [Real.rpow_def_of_pos Real.pi_pos]
    have hexp_arg : Real.log Real.pi * (a * Real.pi) = Real.log 2 := by
      dsimp only [a]
      field_simp [Real.pi_ne_zero, hlogpi_pos.ne']
    rw [hexp_arg, Real.exp_log (by norm_num)]
  rw [hval]
  simpa using not_transcendental_rat_real 2

theorem o3_W_T1_3_a_ne_zero : PiTower.FrozenRound3.W_T1_3_a_ne_zero := by
  refine ⟨0, isAlgebraic_zero, ?_⟩
  rw [zero_mul, Real.exp_zero]
  simpa using not_transcendental_rat_real 1

theorem o3_W_T1_3_a_alg : PiTower.FrozenRound3.W_T1_3_a_alg := by
  let a : ℝ := Real.log 2 / Real.pi
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ha_ne : a ≠ 0 := div_ne_zero hlog2_pos.ne' Real.pi_ne_zero
  refine ⟨a, ha_ne, ?_⟩
  have hval : Real.exp (a * Real.pi) = 2 := by
    dsimp only [a]
    rw [div_mul_cancel₀ _ Real.pi_ne_zero, Real.exp_log (by norm_num)]
  rw [hval]
  simpa using not_transcendental_rat_real 2

theorem o3_W_T1_4a_x_indep : PiTower.FrozenRound3.W_T1_4a_x_indep := by
  refine ⟨![0, 0], ![1, Complex.I, (Real.pi : ℂ)], ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I + (g 2 : ℂ) * (Real.pi : ℂ) = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have him := congrArg Complex.im hsum
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im, Complex.zero_im,
      zero_mul, mul_zero, mul_one, add_zero, zero_add] at him
    have hg1 : g 1 = 0 := Rat.cast_eq_zero.mp him
    have hre := congrArg Complex.re hsum
    simp only [hg1, Rat.cast_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.zero_re, mul_zero, sub_zero] at hre
    have hg2 : g 2 = 0 := by
      by_contra hg2_ne
      apply PiTower.transcendental_pi
      have hpi_eq : Real.pi = ((-(g 0 / g 2) : ℚ) : ℝ) := by
        have hg2_R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg2_ne
        push_cast
        field_simp [hg2_R]
        linarith
      rw [hpi_eq]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (-(g 0 / g 2)))
    have hg0 : g 0 = 0 := by
      rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hre
      exact Rat.cast_eq_zero.mp hre
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  · intro i j
    fin_cases i <;> simp [not_transcendental_one_complex]

theorem o3_W_T1_4a_y_indep : PiTower.FrozenRound3.W_T1_4a_y_indep := by
  refine ⟨![1, Complex.I], ![0, 0, 0], ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have him := congrArg Complex.im hsum
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.zero_im,
      mul_zero, mul_one, add_zero, zero_add] at him
    have hg1 : g 1 = 0 := Rat.cast_eq_zero.mp him
    have hre := congrArg Complex.re hsum
    simp only [hg1, Rat.cast_zero, zero_mul, add_zero, Complex.ratCast_re, Complex.zero_re] at hre
    have hg0 : g 0 = 0 := Rat.cast_eq_zero.mp hre
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  · intro i j
    fin_cases j <;> simp [not_transcendental_one_complex]

theorem o3_W_T1_4b_a_ne_zero : PiTower.FrozenRound3.W_T1_4b_a_ne_zero := by
  unfold PiTower.FrozenRound3.W_T1_4b_a_ne_zero
  simp only [zero_mul, Real.rpow_zero]
  have h1 : ¬ Transcendental ℚ (1 : ℝ) := by simpa using not_transcendental_rat_real 1
  tauto

/-! ## Track II O3 Witnesses -/

theorem o3_W_T2_1a_i_pos : PiTower.FrozenRound3.W_T2_1a_i_pos := by
  refine ⟨0, by norm_num, ?_⟩
  intro h
  have hlt := h.2.1
  rw [tetration_zero_four] at hlt
  linarith

theorem o3_W_T2_1a_i_lt_one : PiTower.FrozenRound3.W_T2_1a_i_lt_one := by
  refine ⟨1, by norm_num, ?_⟩
  intro h
  have hlt := h.2.1
  rw [tetration_one_four] at hlt
  linarith

theorem o3_W_T2_1a_ii_gt_one : PiTower.FrozenRound3.W_T2_1a_ii_gt_one := by
  refine ⟨1, by norm_num, ?_⟩
  intro h
  have hgt := h.1
  rw [tetration_one_four] at hgt
  linarith

theorem o3_W_T2_1a_iii_nonint : PiTower.FrozenRound3.W_T2_1a_iii_nonint := by
  refine ⟨2, by norm_num, 2, by omega, ?_⟩
  intro hlin
  rw [Fintype.linearIndependent_iff] at hlin
  have hg := hlin ![1, 0, -1] (by
    simp [Fin.sum_univ_three, Rat.smul_def])
  have h0 := hg 0
  norm_num at h0

theorem o3_W_T2_1a_iii_gt_one : PiTower.FrozenRound3.W_T2_1a_iii_gt_one := by
  refine ⟨1 / 2, by norm_num, half_not_int, 2, by omega, ?_⟩
  intro hlin
  rw [Fintype.linearIndependent_iff] at hlin
  have hg := hlin ![1, 0, 1] (by
    simp [Fin.sum_univ_three, Rat.smul_def])
  have h0 := hg 0
  norm_num at h0

theorem o3_W_T2_1a_iii_N_ge_two : PiTower.FrozenRound3.W_T2_1a_iii_N_ge_two := by
  refine ⟨3 / 2, by norm_num, three_halves_not_int, 1, by omega, ?_⟩
  intro hlin
  rw [Fintype.linearIndependent_iff] at hlin
  have hg := hlin ![0, 0, 1] (by
    simp [Fin.sum_univ_three, Rat.smul_def])
  have h2 := hg 2
  norm_num at h2

theorem o3_W_T2_2_nonint : PiTower.FrozenRound3.W_T2_2_nonint := by
  refine ⟨2, by norm_num, 65536, by omega, ?_, ?_⟩
  · intro hlin
    rw [Fintype.linearIndependent_iff] at hlin
    have hg := hlin ![-4, 1, 0] (by
      simp [Fin.sum_univ_three, Rat.smul_def]
      ring)
    have h1 := hg 1
    norm_num at h1
  · have h2 : ((2 : ℚ) : ℝ) = (2 : ℝ) := by norm_num
    rw [h2, frozen_tetration_eq, PiTower.tetration_four]
    have h22 : (2 : ℝ) ^ (2 : ℝ) = (4 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h24 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h216 : (2 : ℝ) ^ (16 : ℝ) = (65536 : ℝ) := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h22, h24, h216]
    norm_num

/-- Shared ultra-close decoy extraction from `ObstructionTheory.exists_fourth_super_root_decoy_within_inv_floor`:
provides `t ∈ (3, 4)` with `t > π` and `FrozenRound3.tetration t 4 = N`. -/
private theorem exists_frozen_decoy_in_three_four :
    ∃ (t : ℝ) (N : ℤ),
      3 < t ∧ t < 4 ∧ t ≠ Real.pi ∧ PiTower.FrozenRound3.tetration t 4 = (N : ℝ) := by
  obtain ⟨t, N, hpi_lt, hsub_lt, htet, _⟩ :=
    PiTower.exists_fourth_super_root_decoy_within_inv_floor
  have htet4_gt3 : (3 : ℝ) < PiTower.tetration Real.pi 4 :=
    PiTower.tetration_pi_gt_three (by decide)
  have hfloor_ge3 : 3 ≤ Nat.floor (PiTower.tetration Real.pi 4) :=
    Nat.le_floor (by rw [Nat.cast_ofNat]; exact htet4_gt3.le)
  have hfloor_ge3_R : (3 : ℝ) ≤ (Nat.floor (PiTower.tetration Real.pi 4) : ℝ) := by
    exact_mod_cast hfloor_ge3
  have hinv_le : (1 : ℝ) / (Nat.floor (PiTower.tetration Real.pi 4) : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hfloor_ge3_R
  have h3_lt : (3 : ℝ) < t := lt_trans Real.pi_gt_three hpi_lt
  have ht_lt4 : t < 4 := by linarith [Real.pi_lt_d2]
  refine ⟨t, N, h3_lt, ht_lt4, hpi_lt.ne', ?_⟩
  rw [frozen_tetration_eq]
  exact htet

theorem o3_W_T2_3a_real_superroot : PiTower.FrozenRound3.W_T2_3a_real_superroot := by
  obtain ⟨t, N, h3_lt, ht_lt4, _, htet⟩ := exists_frozen_decoy_in_three_four
  refine ⟨t, by linarith, ?_, N, htet⟩
  rintro ⟨m, rfl⟩
  have h3m : (3 : ℤ) < m := by exact_mod_cast h3_lt
  have hm4 : m < 4 := by exact_mod_cast ht_lt4
  omega

theorem o3_W_T2_3d_decoy : PiTower.FrozenRound3.W_T2_3d_decoy := by
  obtain ⟨t, N, h3_lt, ht_lt4, hne_pi, htet⟩ := exists_frozen_decoy_in_three_four
  exact ⟨t, h3_lt, ht_lt4, hne_pi, N, htet⟩

/-! ## Track IV O3 Witnesses -/

theorem o3_W_T4_2_N_ge_two : PiTower.FrozenRound3.W_T4_2_N_ge_two := by
  refine ⟨1, le_rfl, ?_⟩
  rintro ⟨K, _, _, D₀, E₀, i_K, π_K, y, hy0, hEy4, hy_ind, hker⟩
  exact PiTower.ExponentialFieldBarrier.w_t4_2_N_ge_two
    ⟨K, inferInstance, inferInstance, D₀, E₀, i_K, π_K, y, hy0, by simpa using hEy4, hy_ind, hker⟩

theorem o3_W_T4_2_proper_subspace : PiTower.FrozenRound3.W_T4_2_proper_subspace :=
  PiTower.ExponentialFieldBarrier.w_t4_2_proper_subspace

end PiTower.O3Witnesses
