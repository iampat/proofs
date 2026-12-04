import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EllipticValenceAndComplexMultiplication
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8SchneiderLatticePeriods
import PiTower.Verified.Round8SchneiderTauExtrapolation
import PiTower.Verified.Round8SchneiderTauJetArithmetic
import PiTower.Verified.Round8WeierstrassDifferentialRing

/-
# Schneider's 1937 Theorem on `τ = ω₂ / ω₁` and the Modular `j`-Invariant

Formalizes the asymptotic schedule inequality (`schneider_tau_schedule_bound`),
Schneider's quadraticity theorem for algebraic period ratios with algebraic invariants
(`schneider_tau_quadratic`, `schneider_tau_quadratic_of_algebraic`), transcendence of
the modular `j`-invariant for non-quadratic algebraic `τ`
(`schneider_j_invariant_transcendental`, `transcendental_periodPairJ_of_tau_not_quadratic`,
`exists_periodPair_alg_tau_transcendental_j`), and O3 controls.
-/

namespace PiTower.Round8SchneiderTauAndJInvariant

open Filter Topology
open PiTower.Round8EllipticValenceAndComplexMultiplication
  (discriminant_ne_zero exists_periodPair_homothety quadratic_tau_of_tauEval_eq_zero)
open PiTower.Round8SchneiderEllipticFoundation
  (omega1_ne_zero ratio_im_ne_zero)
open PiTower.Round8SchneiderLatticePeriods
  (hexagonalPeriodPair hexagonalPeriodPair_g2_eq_zero linearIndependent_one_of_im_ne_zero
   squarePeriodPair squarePeriodPair_g2_ne_zero squarePeriodPair_g3_eq_zero)
open PiTower.Round8SchneiderTauExtrapolation
  (analyticAt_tauEval tauEval tau_extrapolation_bound)
open PiTower.Round8SchneiderTauJetArithmetic
  (o3_tauE0_and_tauE1_ge_one schneider_tau_jet_arithmetic tauE0 tauE1)
open PiTower.Round8WeierstrassDifferentialRing
  (eventually_eq_zero_of_iteratedDeriv_eq_zero)

/-- Modular `j`-invariant of a `PeriodPair`. -/
noncomputable def periodPairJ (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

/-- The period pair `(1, √2 + i)`. -/
noncomputable def sqrtTwoPeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := ((Real.sqrt 2 : ℝ) : ℂ) + Complex.I
  indep := linearIndependent_one_of_im_ne_zero (by simp)

private lemma pow_four_le_32_mul_two_pow : ∀ k : ℕ, k ^ 4 ≤ 32 * 2 ^ k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | k + 7 => by
    have ih := pow_four_le_32_mul_two_pow (k + 6)
    have hstep : (k + 7) ^ 4 ≤ 2 * (k + 6) ^ 4 := by
      have h : (k + 7) ^ 4 + (k ^ 4 + 20 * k ^ 3 + 138 * k ^ 2 + 356 * k + 191) =
          2 * (k + 6) ^ 4 := by ring
      omega
    calc (k + 7) ^ 4
        ≤ 2 * (k + 6) ^ 4 := hstep
      _ ≤ 2 * (32 * 2 ^ (k + 6)) := Nat.mul_le_mul_left 2 ih
      _ = 32 * 2 ^ (k + 7) := by rw [pow_succ]; ring

/-- `tauE0 C n M` is nonnegative for `0 ≤ C`. -/
lemma tauE0_nonneg {C : ℝ} (hC : 0 ≤ C) (n M : ℕ) : 0 ≤ tauE0 C n M := by
  unfold tauE0
  positivity

/-- `tauE1 C n M t` is nonnegative for `0 ≤ C`. -/
lemma tauE1_nonneg {C : ℝ} (hC : 0 ≤ C) (n M t : ℕ) : 0 ≤ tauE1 C n M t := by
  unfold tauE1
  have h0 := tauE0_nonneg hC n M
  positivity

/-- For `n ≤ M ≤ t₀` the budget `tauE0 C n M` is at most `(2 * C ^ 2) ^ t₀ * t₀ ^ t₀`. -/
lemma tauE0_schedule_bound {C : ℝ} (hC : 1 ≤ C) {n M t₀ : ℕ}
    (hM : 1 ≤ M) (hn : n ≤ M) (hMt : M ≤ t₀) :
    tauE0 C n M ≤ (2 * C ^ 2) ^ t₀ * (t₀ : ℝ) ^ t₀ := by
  unfold tauE0
  have ht₀_ge1 : 1 ≤ t₀ := le_trans hM hMt
  have hexp : n + M ≤ 2 * t₀ := by omega
  have hC_bd : C ^ (n + M) ≤ (C ^ 2) ^ t₀ :=
    (pow_le_pow_right₀ hC hexp).trans_eq (pow_mul C 2 t₀)
  have hsum_le : ((n + M : ℕ) : ℝ) ≤ 2 * (t₀ : ℝ) := by
    exact_mod_cast (by omega : n + M ≤ 2 * t₀)
  have h2t₀_ge1 : (1 : ℝ) ≤ 2 * (t₀ : ℝ) := by
    have : (1 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht₀_ge1
    linarith
  have hpow_bd : ((n + M : ℕ) : ℝ) ^ M ≤ 2 ^ t₀ * (t₀ : ℝ) ^ t₀ := by
    calc ((n + M : ℕ) : ℝ) ^ M
        ≤ (2 * (t₀ : ℝ)) ^ M := pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_le M
      _ ≤ (2 * (t₀ : ℝ)) ^ t₀ := pow_le_pow_right₀ h2t₀_ge1 hMt
      _ = 2 ^ t₀ * (t₀ : ℝ) ^ t₀ := mul_pow 2 (t₀ : ℝ) t₀
  calc C ^ (n + M) * ((n + M : ℕ) : ℝ) ^ M
      ≤ (C ^ 2) ^ t₀ * (2 ^ t₀ * (t₀ : ℝ) ^ t₀) := by gcongr
    _ = (2 * C ^ 2) ^ t₀ * (t₀ : ℝ) ^ t₀ := by
        rw [mul_pow]
        ring

/-- For `n ≤ M ≤ t₀` the budget `tauE1 C n M t₀` is at most `(4 * C ^ 4) ^ t₀ * t₀ ^ (2 * t₀)`. -/
lemma tauE1_schedule_bound {C : ℝ} (hC : 1 ≤ C) {n M t₀ : ℕ}
    (hM : 1 ≤ M) (hn : n ≤ M) (hMt : M ≤ t₀) :
    tauE1 C n M t₀ ≤ (4 * C ^ 4) ^ t₀ * (t₀ : ℝ) ^ (2 * t₀) := by
  unfold tauE1
  have hexp : n + t₀ ≤ 2 * t₀ := by omega
  have hC_bd : C ^ (n + t₀) ≤ (C ^ 2) ^ t₀ :=
    (pow_le_pow_right₀ hC hexp).trans_eq (pow_mul C 2 t₀)
  have hE0_bd : tauE0 C n M ≤ (2 * C ^ 2) ^ t₀ * (t₀ : ℝ) ^ t₀ :=
    tauE0_schedule_bound hC hM hn hMt
  have hE0_nn : 0 ≤ tauE0 C n M := tauE0_nonneg (by linarith) n M
  have hsum_le : ((n + t₀ : ℕ) : ℝ) ≤ 2 * (t₀ : ℝ) := by
    exact_mod_cast (by omega : n + t₀ ≤ 2 * t₀)
  have hpow_bd : ((n + t₀ : ℕ) : ℝ) ^ t₀ ≤ 2 ^ t₀ * (t₀ : ℝ) ^ t₀ := by
    calc ((n + t₀ : ℕ) : ℝ) ^ t₀
        ≤ (2 * (t₀ : ℝ)) ^ t₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_le t₀
      _ = 2 ^ t₀ * (t₀ : ℝ) ^ t₀ := mul_pow 2 (t₀ : ℝ) t₀
  calc C ^ (n + t₀) * tauE0 C n M * ((n + t₀ : ℕ) : ℝ) ^ t₀
      ≤ (C ^ 2) ^ t₀ * ((2 * C ^ 2) ^ t₀ * (t₀ : ℝ) ^ t₀) * (2 ^ t₀ * (t₀ : ℝ) ^ t₀) := by
        gcongr
    _ = (4 * C ^ 4) ^ t₀ * (t₀ : ℝ) ^ (2 * t₀) := by
        have hbase : (C ^ 2) ^ t₀ * (2 * C ^ 2) ^ t₀ * 2 ^ t₀ = (4 * C ^ 4) ^ t₀ := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
        have htt : (t₀ : ℝ) ^ t₀ * (t₀ : ℝ) ^ t₀ = (t₀ : ℝ) ^ (2 * t₀) := by
          rw [← pow_add, two_mul]
        rw [← hbase, ← htt]
        ring

/-- Asymptotic schedule inequality for Schneider's theorem on `τ = ω₂ / ω₁`. -/
theorem schneider_tau_schedule_bound
    (d : ℕ) (C A w : ℝ) (_hd : 1 ≤ d) (hC : 1 ≤ C) (hA : 1 ≤ A) (hw : 0 < w) :
    ∃ n M : ℕ, 1 ≤ M ∧ 2 * M ≤ (n + 1) * (n + 1) ∧
      ∀ t₀ : ℕ, M ≤ t₀ →
        ∃ (S : ℕ) (R : ℝ), 2 ≤ R ∧ 4 * ((S : ℝ) + 1) * w ≤ R ∧
          (t₀.factorial : ℝ) * tauE0 C n M * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) *
            (3 * ((S : ℝ) + 1) * w / R) ^ (t₀ * (S - 1)) * tauE1 C n M t₀ ^ d < 1 := by
  let w₁ : ℝ := max 1 w
  have hw₁_ge1 : 1 ≤ w₁ := le_max_left 1 w
  have hw_le_w₁ : w ≤ w₁ := le_max_right 1 w
  let K_R : ℝ := 6 * ((2 * d + 5 : ℕ) : ℝ) * w₁
  let K_tot : ℝ := (2 * C ^ 2) * A * Real.exp (16 * A * K_R ^ 2) * (4 * C ^ 4) ^ d
  have hK_tot_pos : 0 < K_tot := by dsimp [K_tot, K_R]; positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 5 K_tot)
  have hM_gt5 : (5 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hM_ge5 : 5 ≤ M := by exact_mod_cast hM_gt5.le
  have hM1 : 1 ≤ M := by omega
  have hK_tot_lt_M : K_tot < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
  let s : ℕ := Nat.sqrt (2 * M)
  let n : ℕ := s + 1
  have hs_ge3 : 3 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s * s ≤ 2 * M := by simpa [sq] using Nat.sqrt_le' (2 * M)
  have h2M_lt_nsq : 2 * M < n * n := by
    simpa [sq, n, s, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (2 * M)
  have hnM_grid : 2 * M ≤ (n + 1) * (n + 1) := by
    have h1 : n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
    omega
  have hnsq_le_4M : n * n ≤ 4 * M := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hs_ge3
    have h2s1 : 2 * (3 + m) + 1 ≤ (3 + m) * (3 + m) := by
      have h : 2 * (3 + m) + 1 + (m * m + 4 * m + 2) = (3 + m) * (3 + m) := by ring
      omega
    have hn_eq : n * n = (3 + m) * (3 + m) + (2 * (3 + m) + 1) := by
      dsimp [n]
      rw [hm]
      ring
    rw [← hm] at hn_eq h2s1
    omega
  have hn_le_M : n ≤ M := by
    have hsq : n ^ 2 ≤ M ^ 2 := by
      calc n ^ 2 = n * n := by ring
        _ ≤ 4 * M := hnsq_le_4M
        _ ≤ M * M := Nat.mul_le_mul_right M (by omega)
        _ = M ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  refine ⟨n, M, hM1, hnM_grid, ?_⟩
  intro t₀ ht₀
  have ht₀_ge5 : 5 ≤ t₀ := le_trans hM_ge5 ht₀
  have ht₀_ne : t₀ ≠ 0 := by omega
  have ht₀_pos_nat : 0 < t₀ := by omega
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht₀_pos_nat
  have ht₀_ne_real : (t₀ : ℝ) ≠ 0 := ht₀_pos.ne'
  have hn_le_t₀ : n ≤ t₀ := le_trans hn_le_M ht₀
  let k : ℕ := Nat.log 2 t₀ + 1
  have hk_ge1 : 1 ≤ k := by dsimp [k]; omega
  have ht₀_lt_pow : t₀ < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t₀
  have hpow_le_2t₀ : 2 ^ k ≤ 2 * t₀ := by
    have hlog : 2 ^ Nat.log 2 t₀ ≤ t₀ := Nat.pow_log_le_self 2 ht₀_ne
    calc 2 ^ k = 2 ^ Nat.log 2 t₀ * 2 := by dsimp [k]; rw [pow_succ]
      _ ≤ t₀ * 2 := Nat.mul_le_mul_right 2 hlog
      _ = 2 * t₀ := by ring
  let S : ℕ := (2 * d + 3) * k + 1
  let R : ℝ := 6 * ((S : ℝ) + 1) * w₁
  have hS_ge1 : 1 ≤ S := by dsimp [S]; omega
  have hS1_ge2 : (2 : ℝ) ≤ (S : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge1
    linarith
  have hR_ge2 : 2 ≤ R := by
    dsimp [R]
    nlinarith [hw₁_ge1, hS1_ge2]
  have hR_pos : 0 < R := by linarith
  have hR4 : 4 * ((S : ℝ) + 1) * w ≤ R := by
    dsimp [R]
    nlinarith [hw_le_w₁, hS1_ge2]
  refine ⟨S, R, hR_ge2, hR4, ?_⟩
  have hb1 : (t₀.factorial : ℝ) ≤ (t₀ : ℝ) ^ t₀ := by exact_mod_cast Nat.factorial_le_pow t₀
  have hb2 : tauE0 C n M ≤ (2 * C ^ 2) ^ t₀ * (t₀ : ℝ) ^ t₀ :=
    tauE0_schedule_bound hC hM1 hn_le_M ht₀
  have hb3 : A ^ n ≤ A ^ t₀ := pow_le_pow_right₀ hA hn_le_t₀
  have hb4 : Real.exp (A * (n : ℝ) * R ^ 2) ≤ (Real.exp (16 * A * K_R ^ 2)) ^ t₀ := by
    have hS1_nat : S + 1 ≤ (2 * d + 5) * k := by
      have h1 : (2 * d + 5) * k = (2 * d + 3) * k + 2 * k := by ring
      dsimp [S]
      omega
    have hS1_real : (S : ℝ) + 1 ≤ ((2 * d + 5 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hS1_nat
    have hR_le : R ≤ K_R * (k : ℝ) := by
      calc R = 6 * ((S : ℝ) + 1) * w₁ := rfl
        _ ≤ 6 * (((2 * d + 5 : ℕ) : ℝ) * (k : ℝ)) * w₁ := by gcongr
        _ = K_R * (k : ℝ) := by dsimp [K_R]; ring
    have hR_sq : R ^ 2 ≤ K_R ^ 2 * (k : ℝ) ^ 2 := by
      calc R ^ 2 ≤ (K_R * (k : ℝ)) ^ 2 := pow_le_pow_left₀ hR_pos.le hR_le 2
        _ = K_R ^ 2 * (k : ℝ) ^ 2 := mul_pow K_R (k : ℝ) 2
    have hnk_nat : n * k ^ 2 ≤ 16 * t₀ := by
      have h1 : n * n ≤ 4 * t₀ := le_trans hnsq_le_4M (Nat.mul_le_mul_left 4 ht₀)
      have h2 : k ^ 4 ≤ 64 * t₀ := by
        calc k ^ 4 ≤ 32 * 2 ^ k := pow_four_le_32_mul_two_pow k
          _ ≤ 32 * (2 * t₀) := Nat.mul_le_mul_left 32 hpow_le_2t₀
          _ = 64 * t₀ := by ring
      have hsq : (n * k ^ 2) ^ 2 ≤ (16 * t₀) ^ 2 := by
        calc (n * k ^ 2) ^ 2 = (n * n) * k ^ 4 := by ring
          _ ≤ (4 * t₀) * (64 * t₀) := Nat.mul_le_mul h1 h2
          _ = (16 * t₀) ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
    have hnk_real : (n : ℝ) * (k : ℝ) ^ 2 ≤ 16 * (t₀ : ℝ) := by
      exact_mod_cast hnk_nat
    have hA_nn : 0 ≤ A := by linarith
    have hexp_arg : A * (n : ℝ) * R ^ 2 ≤ (t₀ : ℝ) * (16 * A * K_R ^ 2) := by
      calc A * (n : ℝ) * R ^ 2
          ≤ A * (n : ℝ) * (K_R ^ 2 * (k : ℝ) ^ 2) := by gcongr
        _ = (A * K_R ^ 2) * ((n : ℝ) * (k : ℝ) ^ 2) := by ring
        _ ≤ (A * K_R ^ 2) * (16 * (t₀ : ℝ)) := by gcongr
        _ = (t₀ : ℝ) * (16 * A * K_R ^ 2) := by ring
    calc Real.exp (A * (n : ℝ) * R ^ 2)
        ≤ Real.exp ((t₀ : ℝ) * (16 * A * K_R ^ 2)) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (16 * A * K_R ^ 2)) ^ t₀ := Real.exp_nat_mul (16 * A * K_R ^ 2) t₀
  have hb5 : (3 * ((S : ℝ) + 1) * w / R) ^ (t₀ * (S - 1)) ≤
      (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀) := by
    have hrat_le : 3 * ((S : ℝ) + 1) * w / R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 3 * ((S : ℝ) + 1) * w * 2 ≤ 6 * ((S : ℝ) + 1) * w₁ := by
        nlinarith [hw_le_w₁, hS1_ge2]
      dsimp [R]
      linarith
    have hrat_nn : 0 ≤ 3 * ((S : ℝ) + 1) * w / R := by positivity
    have hexp_eq : t₀ * (S - 1) = k * ((2 * d + 3) * t₀) := by
      dsimp [S]
      ring
    have h2k_ge : (t₀ : ℝ) ≤ (2 ^ k : ℝ) := by
      exact_mod_cast ht₀_lt_pow.le
    have hinv_le : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 / (t₀ : ℝ) := by
      simpa using one_div_le_one_div_of_le ht₀_pos h2k_ge
    calc (3 * ((S : ℝ) + 1) * w / R) ^ (t₀ * (S - 1))
        ≤ (1 / 2 : ℝ) ^ (t₀ * (S - 1)) := pow_le_pow_left₀ hrat_nn hrat_le _
      _ = ((1 / 2 : ℝ) ^ k) ^ ((2 * d + 3) * t₀) := by rw [hexp_eq, pow_mul]
      _ = (1 / (2 : ℝ) ^ k) ^ ((2 * d + 3) * t₀) := by rw [one_div_pow]
      _ ≤ (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀) :=
          pow_le_pow_left₀ (by positivity) hinv_le _
  have hb6 : tauE1 C n M t₀ ^ d ≤ ((4 * C ^ 4) ^ d) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀) := by
    have hj1 := tauE1_schedule_bound hC hM1 hn_le_M ht₀
    have hj1_nn : 0 ≤ tauE1 C n M t₀ := tauE1_nonneg (by linarith) n M t₀
    calc tauE1 C n M t₀ ^ d
        ≤ ((4 * C ^ 4) ^ t₀ * (t₀ : ℝ) ^ (2 * t₀)) ^ d := pow_le_pow_left₀ hj1_nn hj1 d
      _ = ((4 * C ^ 4) ^ t₀) ^ d * ((t₀ : ℝ) ^ (2 * t₀)) ^ d := mul_pow _ _ d
      _ = ((4 * C ^ 4) ^ d) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀) := by
          rw [← pow_mul (4 * C ^ 4) t₀ d, mul_comm t₀ d, pow_mul (4 * C ^ 4) d t₀,
            ← pow_mul (t₀ : ℝ) (2 * t₀) d, show 2 * t₀ * d = 2 * d * t₀ by ring]
  have hE0_nn : 0 ≤ tauE0 C n M := tauE0_nonneg (by linarith) n M
  have hE1_pow_nn : 0 ≤ tauE1 C n M t₀ ^ d := pow_nonneg (tauE1_nonneg (by linarith) n M t₀) d
  have hrat_nn : 0 ≤ 3 * ((S : ℝ) + 1) * w / R := by positivity
  have hprod_le :
      (t₀.factorial : ℝ) * tauE0 C n M * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) *
        (3 * ((S : ℝ) + 1) * w / R) ^ (t₀ * (S - 1)) * tauE1 C n M t₀ ^ d ≤
      K_tot ^ t₀ * ((t₀ : ℝ) ^ ((2 * d + 2) * t₀) * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) := by
    calc (t₀.factorial : ℝ) * tauE0 C n M * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) *
          (3 * ((S : ℝ) + 1) * w / R) ^ (t₀ * (S - 1)) * tauE1 C n M t₀ ^ d
        ≤ ((t₀ : ℝ) ^ t₀) * ((2 * C ^ 2) ^ t₀ * (t₀ : ℝ) ^ t₀) * (A ^ t₀) *
            ((Real.exp (16 * A * K_R ^ 2)) ^ t₀) *
            ((1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) *
            (((4 * C ^ 4) ^ d) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀)) := by
          gcongr
      _ = ((2 * C ^ 2) ^ t₀ * A ^ t₀ * (Real.exp (16 * A * K_R ^ 2)) ^ t₀ *
            ((4 * C ^ 4) ^ d) ^ t₀) *
            (((t₀ : ℝ) ^ t₀ * (t₀ : ℝ) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀)) *
              (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) := by ring
      _ = K_tot ^ t₀ * ((t₀ : ℝ) ^ ((2 * d + 2) * t₀) * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) := by
          have hK : (2 * C ^ 2) ^ t₀ * A ^ t₀ * (Real.exp (16 * A * K_R ^ 2)) ^ t₀ *
              ((4 * C ^ 4) ^ d) ^ t₀ = K_tot ^ t₀ := by
            dsimp [K_tot]
            simp only [mul_pow]
          have hT : (t₀ : ℝ) ^ t₀ * (t₀ : ℝ) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀) =
              (t₀ : ℝ) ^ ((2 * d + 2) * t₀) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
          rw [hK, hT]
  have hpow_collapse :
      (t₀ : ℝ) ^ ((2 * d + 2) * t₀) * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀) =
        (1 / (t₀ : ℝ)) ^ t₀ := by
    rw [show (2 * d + 3) * t₀ = (2 * d + 2) * t₀ + t₀ by ring, pow_add, ← mul_assoc,
      ← mul_pow, mul_one_div_cancel ht₀_ne_real, one_pow, one_mul]
  have hK_lt_t₀ : K_tot < (t₀ : ℝ) :=
    lt_of_lt_of_le hK_tot_lt_M (Nat.cast_le.mpr ht₀)
  have hfin : K_tot ^ t₀ * (1 / (t₀ : ℝ)) ^ t₀ < 1 := by
    rw [← mul_pow, mul_one_div]
    exact pow_lt_one₀ (div_nonneg hK_tot_pos.le ht₀_pos.le) ((div_lt_one ht₀_pos).mpr hK_lt_t₀)
      ht₀_ne
  calc (t₀.factorial : ℝ) * tauE0 C n M * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) *
        (3 * ((S : ℝ) + 1) * w / R) ^ (t₀ * (S - 1)) * tauE1 C n M t₀ ^ d
      ≤ K_tot ^ t₀ * ((t₀ : ℝ) ^ ((2 * d + 2) * t₀) * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) :=
        hprod_le
    _ = K_tot ^ t₀ * (1 / (t₀ : ℝ)) ^ t₀ := by rw [hpow_collapse]
    _ < 1 := hfin

/-- Endgame of the `τ` theorem: if every jet of `tauEval L P` at `ω₁ / 2` vanishes, `τ` is quadratic. -/
theorem schneider_tau_all_jets_zero_imp_quadratic :
    ∀ (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ), P ≠ 0 →
      (∀ t : ℕ, iteratedDeriv t (tauEval L P) (L.ω₁ / 2) = 0) →
      ∃ (m : ℕ) (a b : ℤ), 1 ≤ m ∧
        (m : ℂ) * (L.ω₂ / L.ω₁) ^ 2 = (a : ℂ) + (b : ℂ) * (L.ω₂ / L.ω₁) := by
  intro L P hP hder
  refine quadratic_tau_of_tauEval_eq_zero L P hP ?_
  have hω₁ : L.ω₁ ≠ 0 := omega1_ne_zero L
  have hω₂ : L.ω₂ ≠ 0 := fun h => L.ω₂_div_two_notMem_lattice (by rw [h]; simp)
  have hτ0 : L.ω₂ / L.ω₁ ≠ 0 := div_ne_zero hω₂ hω₁
  let U : Set ℂ := ((L.lattice : Set ℂ) ∪ (fun l => l / (L.ω₂ / L.ω₁)) '' (L.lattice : Set ℂ))ᶜ
  have hc : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := L.lattice))
  have hcount : ((L.lattice : Set ℂ) ∪ (fun l => l / (L.ω₂ / L.ω₁)) '' (L.lattice : Set ℂ)).Countable :=
    hc.union (hc.image _)
  have hUpre : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ)
      hcount).isPreconnected
  have hmemU : ∀ z, z ∈ U ↔ z ∉ L.lattice ∧ L.ω₂ / L.ω₁ * z ∉ L.lattice := by
    intro z
    simp only [U, Set.mem_compl_iff, Set.mem_union, Set.mem_image, SetLike.mem_coe, not_or]
    constructor
    · rintro ⟨hz1, hz2⟩
      exact ⟨hz1, fun h => hz2 ⟨L.ω₂ / L.ω₁ * z, h, by field_simp⟩⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨hz1, ?_⟩
      rintro ⟨l, hl, rfl⟩
      exact hz2 (by rw [mul_div_cancel₀ _ hτ0]; exact hl)
  have hFan : AnalyticOnNhd ℂ (tauEval L P) U := fun z hz =>
    analyticAt_tauEval L P ((hmemU z).mp hz).1 ((hmemU z).mp hz).2
  have hhalf : L.ω₂ / L.ω₁ * (L.ω₁ / 2) = L.ω₂ / 2 := by field_simp
  have h0U : L.ω₁ / 2 ∈ U :=
    (hmemU _).mpr ⟨L.ω₁_div_two_notMem_lattice, by rw [hhalf]; exact L.ω₂_div_two_notMem_lattice⟩
  have hloc : ∀ᶠ z in 𝓝 (L.ω₁ / 2), tauEval L P z = 0 :=
    eventually_eq_zero_of_iteratedDeriv_eq_zero (tauEval L P) (L.ω₁ / 2) (hFan _ h0U) hder
  have hzero : Set.EqOn (tauEval L P) 0 U :=
    hFan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUpre h0U hloc
  intro z hz1 hz2
  exact hzero ((hmemU z).mpr ⟨hz1, hz2⟩)

/-- A period ratio satisfying an integer quadratic relation has minimal polynomial of degree 2. -/
theorem natDegree_eq_two_of_quad :
    ∀ L : PeriodPair,
      (∃ (m : ℕ) (a b : ℤ), 1 ≤ m ∧
        (m : ℂ) * (L.ω₂ / L.ω₁) ^ 2 = (a : ℂ) + (b : ℂ) * (L.ω₂ / L.ω₁)) →
      (minpoly ℚ (L.ω₂ / L.ω₁)).natDegree = 2 := by
  rintro L ⟨m, a, b, hm, h⟩
  have hm0 : (m : ℚ) ≠ 0 := by
    have : 0 < m := hm
    exact_mod_cast this.ne'
  have hpdeg : (Polynomial.C (m : ℚ) * Polynomial.X ^ 2 + Polynomial.C (-(b : ℚ)) * Polynomial.X +
      Polynomial.C (-(a : ℚ))).natDegree = 2 := Polynomial.natDegree_quadratic hm0
  have hp0 : (Polynomial.C (m : ℚ) * Polynomial.X ^ 2 + Polynomial.C (-(b : ℚ)) * Polynomial.X +
      Polynomial.C (-(a : ℚ))) ≠ 0 := by
    intro h0
    rw [h0] at hpdeg
    simp at hpdeg
  have hroot : Polynomial.aeval (L.ω₂ / L.ω₁) (Polynomial.C (m : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (-(b : ℚ)) * Polynomial.X + Polynomial.C (-(a : ℚ))) = 0 := by
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_neg,
      eq_ratCast, Rat.cast_natCast, Rat.cast_intCast]
    linear_combination h
  have hint : IsIntegral ℚ (L.ω₂ / L.ω₁) := (IsAlgebraic.isIntegral ⟨_, hp0, hroot⟩)
  have hle : (minpoly ℚ (L.ω₂ / L.ω₁)).natDegree ≤ 2 := by
    rw [← hpdeg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ hroot) hp0
  have hpos : 0 < (minpoly ℚ (L.ω₂ / L.ω₁)).natDegree := minpoly.natDegree_pos hint
  have hne1 : (minpoly ℚ (L.ω₂ / L.ω₁)).natDegree ≠ 1 := by
    intro h1
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h1
    apply ratio_im_ne_zero L
    rw [← hq]
    simp
  omega

/-- Schneider's 1937 theorem on `τ = ω₂ / ω₁`: if `g₂`, `g₃`, `τ` are algebraic, `τ` is quadratic. -/
theorem schneider_tau_quadratic :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → IsAlgebraic ℚ (L.ω₂ / L.ω₁) →
      ∃ (m : ℕ) (a b : ℤ), 1 ≤ m ∧
        (m : ℂ) * (L.ω₂ / L.ω₁) ^ 2 = (a : ℂ) + (b : ℂ) * (L.ω₂ / L.ω₁) := by
  intro L hg₂ hg₃ hτ
  obtain ⟨d, C, hd, hC, hjet⟩ := schneider_tau_jet_arithmetic L hg₂ hg₃ hτ
  obtain ⟨A, hA, hext⟩ := tau_extrapolation_bound L
  have hw : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (omega1_ne_zero L)
  obtain ⟨n, M, hM, hnM, hsched⟩ := schneider_tau_schedule_bound d C A ‖L.ω₁‖ hd hC hA hw
  obtain ⟨P, hP, hdeg0, hdeg1, hnorm, hvan, hliou⟩ := hjet n M hM hnM
  refine schneider_tau_all_jets_zero_imp_quadratic L P hP ?_
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases htM : t < M
    · exact hvan t htM
    · have htM' : M ≤ t := Nat.le_of_not_lt htM
      obtain ⟨S, R, hR2, hR4, hlt⟩ := hsched t htM'
      have hbound := hext n S t P hdeg0 hdeg1 ih R hR2 hR4
      rcases hliou t with h0 | h1
      · exact h0
      · exfalso
        have hRpos : 0 < R := by linarith
        have hE1 : 0 ≤ tauE1 C n M t ^ d :=
          pow_nonneg (le_trans zero_le_one (o3_tauE0_and_tauE1_ge_one C n M t hC).2) d
        have hA0 : 0 ≤ A := by linarith
        have hρ : 0 ≤ 3 * ((S : ℝ) + 1) * ‖L.ω₁‖ / R := by positivity
        have h2 := mul_le_mul_of_nonneg_right hbound hE1
        have h3 : (t.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n *
              Real.exp (A * (n : ℝ) * R ^ 2) * (3 * ((S : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (t * (S - 1)) ≤
            (t.factorial : ℝ) * tauE0 C n M * A ^ n *
              Real.exp (A * (n : ℝ) * R ^ 2) * (3 * ((S : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (t * (S - 1)) := by
          gcongr
        have h4 := mul_le_mul_of_nonneg_right h3 hE1
        linarith

/-- Minimal-polynomial degree form of Schneider's theorem on `τ = ω₂ / ω₁`. -/
theorem schneider_tau_quadratic_of_algebraic :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → IsAlgebraic ℚ (L.ω₂ / L.ω₁) →
      (minpoly ℚ (L.ω₂ / L.ω₁)).natDegree = 2 :=
  fun L h2 h3 ht => natDegree_eq_two_of_quad L (schneider_tau_quadratic L h2 h3 ht)

/-- Transcendence of the modular `j`-invariant for algebraic non-quadratic `τ` (quadratic-relation form). -/
theorem schneider_j_invariant_transcendental :
    ∀ L : PeriodPair, IsAlgebraic ℚ (L.ω₂ / L.ω₁) →
      (¬ ∃ (m : ℕ) (a b : ℤ), 1 ≤ m ∧
        (m : ℂ) * (L.ω₂ / L.ω₁) ^ 2 = (a : ℂ) + (b : ℂ) * (L.ω₂ / L.ω₁)) →
      Transcendental ℚ (periodPairJ L) := by
  intro L hτalg hnq hj
  unfold periodPairJ at hj
  have hdisc := discriminant_ne_zero L
  have key : ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ (L.g₂ / c ^ 4) ∧ IsAlgebraic ℚ (L.g₃ / c ^ 6) := by
    by_cases h3 : L.g₃ = 0
    · have h2 : L.g₂ ≠ 0 := by
        intro h2
        apply hdisc
        rw [h2, h3]
        ring
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq L.g₂ (by norm_num : 0 < 4)
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact h2 (by rw [← hc]; norm_num)
      refine ⟨c, hc0, ?_, ?_⟩
      · rw [hc, div_self h2]
        exact isAlgebraic_one
      · rw [h3, zero_div]
        exact isAlgebraic_zero
    · by_cases h2 : L.g₂ = 0
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq L.g₃ (by norm_num : 0 < 6)
        have hc0 : c ≠ 0 := by
          rintro rfl
          exact h3 (by rw [← hc]; norm_num)
        refine ⟨c, hc0, ?_, ?_⟩
        · rw [h2, zero_div]
          exact isAlgebraic_zero
        · rw [hc, div_self h3]
          exact isAlgebraic_one
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (L.g₃ / L.g₂) (by norm_num : 0 < 2)
        have hq : L.g₃ / L.g₂ ≠ 0 := div_ne_zero h3 h2
        have hc0 : c ≠ 0 := by
          rintro rfl
          exact hq (by rw [← hc]; norm_num)
        have hjm : 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) - 1728 =
            46656 * L.g₃ ^ 2 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
          field_simp
          ring
        have hjm_ne : 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) - 1728 ≠ 0 := by
          rw [hjm]
          exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)) hdisc
        have hx_eq : L.g₂ ^ 3 / L.g₃ ^ 2 = 27 * (1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)) /
            (1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) - 1728) := by
          rw [eq_div_iff hjm_ne, hjm]
          field_simp
          norm_num
        have h27 : IsAlgebraic ℚ (27 : ℂ) := by
          simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (27 : ℚ)
        have h1728 : IsAlgebraic ℚ (1728 : ℂ) := by
          simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1728 : ℚ)
        have hx : IsAlgebraic ℚ (L.g₂ ^ 3 / L.g₃ ^ 2) := by
          rw [hx_eq, div_eq_mul_inv]
          exact (h27.mul hj).mul (hj.sub h1728).inv
        refine ⟨c, hc0, ?_, ?_⟩
        · have h4 : L.g₂ / c ^ 4 = L.g₂ ^ 3 / L.g₃ ^ 2 := by
            rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]
            field_simp
          rw [h4]
          exact hx
        · have h6 : L.g₃ / c ^ 6 = L.g₂ ^ 3 / L.g₃ ^ 2 := by
            rw [show c ^ 6 = (c ^ 2) ^ 3 by ring, hc]
            field_simp
          rw [h6]
          exact hx
  obtain ⟨c, hc0, ha2, ha3⟩ := key
  obtain ⟨L', h1, h2, hg₂, hg₃, _⟩ := exists_periodPair_homothety L c hc0
  have hτ' : L'.ω₂ / L'.ω₁ = L.ω₂ / L.ω₁ := by rw [h1, h2, mul_div_mul_left _ _ hc0]
  have hq := schneider_tau_quadratic L' (hg₂ ▸ ha2) (hg₃ ▸ ha3) (hτ' ▸ hτalg)
  rw [hτ'] at hq
  exact hnq hq

/-- Transcendence of `periodPairJ L` whenever `τ = L.ω₂ / L.ω₁` is algebraic of degree not 2. -/
theorem transcendental_periodPairJ_of_tau_not_quadratic :
    ∀ L : PeriodPair, IsAlgebraic ℚ (L.ω₂ / L.ω₁) → (minpoly ℚ (L.ω₂ / L.ω₁)).natDegree ≠ 2 →
      Transcendental ℚ (periodPairJ L) :=
  fun L ht hdeg => schneider_j_invariant_transcendental L ht (fun hq => hdeg (natDegree_eq_two_of_quad L hq))

/-- O3 control: `(1, √2 + i)` has algebraic non-quadratic period ratio `τ`. -/
theorem o3_exists_periodPair_alg_nonquad_tau :
    ∃ L : PeriodPair, IsAlgebraic ℚ (L.ω₂ / L.ω₁) ∧
      ¬ ∃ (m : ℕ) (a b : ℤ), 1 ≤ m ∧
        (m : ℂ) * (L.ω₂ / L.ω₁) ^ 2 = (a : ℂ) + (b : ℂ) * (L.ω₂ / L.ω₁) := by
  refine ⟨sqrtTwoPeriodPair, ?_, ?_⟩
  · have h2 : IsAlgebraic ℚ (2 : ℂ) := by
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
    have hs : IsAlgebraic ℚ (((Real.sqrt 2 : ℝ) : ℂ)) := by
      refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
      have : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [this]
      exact h2
    have hi : IsAlgebraic ℚ Complex.I := by
      refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
      rw [Complex.I_sq]
      exact isAlgebraic_one.neg
    simpa [sqrtTwoPeriodPair] using hs.add hi
  · rintro ⟨m, _a, b, hm, h⟩
    have him := congrArg Complex.im h
    simp [sqrtTwoPeriodPair, pow_two, Complex.add_im, Complex.mul_im] at him
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    apply irrational_sqrt_two
    refine ⟨(b : ℚ) / (2 * (m : ℚ)), ?_⟩
    push_cast
    rw [div_eq_iff (by positivity)]
    linarith

/-- Existence of a period pair with algebraic `τ = ω₂ / ω₁` and transcendental `j`-invariant. -/
theorem exists_periodPair_alg_tau_transcendental_j :
    ∃ L : PeriodPair, IsAlgebraic ℚ (L.ω₂ / L.ω₁) ∧ Transcendental ℚ (periodPairJ L) := by
  obtain ⟨L, h1, h2⟩ := o3_exists_periodPair_alg_nonquad_tau
  exact ⟨L, h1, schneider_j_invariant_transcendental L h1 h2⟩

/-- O3 control: positive witness with algebraic `g₂`, `g₃` and quadratic `τ = i`. -/
theorem o3_exists_periodPair_alg_g2_g3_ratio_I :
    ∃ L : PeriodPair, IsAlgebraic ℚ L.g₂ ∧ IsAlgebraic ℚ L.g₃ ∧ L.ω₂ / L.ω₁ = Complex.I := by
  have hg := squarePeriodPair_g2_ne_zero
  obtain ⟨c, hc4⟩ := IsAlgClosed.exists_pow_nat_eq squarePeriodPair.g₂ (by norm_num : 0 < 4)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg (by rw [← hc4]; norm_num)
  obtain ⟨L', h1, h2, hg₂, hg₃, _⟩ := exists_periodPair_homothety squarePeriodPair c hc
  refine ⟨L', ?_, ?_, ?_⟩
  · rw [hg₂, hc4, div_self hg]
    exact isAlgebraic_one
  · rw [hg₃, squarePeriodPair_g3_eq_zero, zero_div]
    exact isAlgebraic_zero
  · rw [h1, h2, mul_div_mul_left _ _ hc]
    simp [squarePeriodPair]

/-- O3 control: explicit algebraic `j`-invariant values at square and hexagonal lattices. -/
theorem o3_periodPairJ_square_and_hexagonal :
    periodPairJ squarePeriodPair = 1728 ∧ periodPairJ hexagonalPeriodPair = 0 := by
  constructor
  · have h3 : squarePeriodPair.g₂ ^ 3 ≠ 0 := pow_ne_zero 3 squarePeriodPair_g2_ne_zero
    unfold periodPairJ
    rw [squarePeriodPair_g3_eq_zero,
      show squarePeriodPair.g₂ ^ 3 - 27 * (0 : ℂ) ^ 2 = squarePeriodPair.g₂ ^ 3 by ring,
      mul_div_assoc, div_self h3, mul_one]
  · unfold periodPairJ
    rw [hexagonalPeriodPair_g2_eq_zero]
    simp

/-- O3 control: `periodPairJ` is invariant under nonzero lattice homothety. -/
theorem o3_periodPairJ_homothety_invariant :
    ∀ (L L' : PeriodPair) (c : ℂ), c ≠ 0 → L'.g₂ = L.g₂ / c ^ 4 → L'.g₃ = L.g₃ / c ^ 6 →
      periodPairJ L' = periodPairJ L := by
  intro L L' c hc h2 h3
  have hd := discriminant_ne_zero L
  unfold periodPairJ
  rw [h2, h3]
  have hden : (L.g₂ / c ^ 4) ^ 3 - 27 * (L.g₃ / c ^ 6) ^ 2 = (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) / c ^ 12 := by
    field_simp
  rw [hden]
  field_simp

end PiTower.Round8SchneiderTauAndJInvariant
