import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Algebraic.Basic
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.Round8EllipticMultiplicitySchwarz
import PiTower.Verified.Round8SchneiderEllipticFoundation

/-
# Schneider's 1937 Period Theorem for omega1 from SchneiderJetArithmetic

Derives the transcendence of the first period `L.ω₁` for any `PeriodPair` with algebraic
invariants `L.g₂, L.g₃` conditionally from the jet-arithmetic interface `SchneiderJetArithmetic`.

Main components:
1. Pinned verbatim interface definitions (`jetE0`, `jetE1`, `SchneiderJetArithmetic`,
   `SchneiderPeriodOmega1`).
2. Asymptotic single-phase schedule gate (`schneider_schedule_gate`).
3. Headline theorem (`schneider_omega1_of_jet_arithmetic`).
4. O3 necessity controls (`o3_schedule_gate_fails_at_S_eq_one`,
   `o3_exists_periodPair_isAlgebraic_omega1`).
-/

namespace PiTower.Staging.W19A2SchneiderOmega1OfJet

open Complex Real Filter Topology
open PiTower.Round8SchneiderEllipticFoundation
  (omega1_ne_zero weierstrassP_alg_indep)
open PiTower.Round8WeierstrassDifferentialRing
  (isPreconnected_compl_lattice eventually_eq_zero_of_iteratedDeriv_eq_zero
   analyticAt_eval_weierstrassP)
open PiTower.Round8EllipticMultiplicitySchwarz
  (elliptic_extrapolation_bound)

noncomputable section

def jetE0 (C : ℝ) (n S M L₀ : ℕ) : ℝ := C ^ (L₀ + n + M) * ((S : ℝ) + 1) ^ L₀ * ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M

def jetE1 (C : ℝ) (n S M L₀ t : ℕ) : ℝ := C ^ (L₀ + n + t) * ((S : ℝ) + 1) ^ L₀ * jetE0 C n S M L₀ * ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t

def SchneiderJetArithmetic : Prop := ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → IsAlgebraic ℚ L.ω₁ → ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 1 ≤ C ∧ ∀ n S M L₀ : ℕ, 1 ≤ S → 1 ≤ M → 2 * (S * M) ≤ (n + 1) * L₀ → ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 0 < L₀ ∧ P.degreeOf 1 ≤ n ∧ (∑ a ∈ P.support, ‖P.coeff a‖) ≤ jetE0 C n S M L₀ ∧ (∀ k < S, ∀ t < M, iteratedDeriv t (fun w => MvPolynomial.eval (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P) (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0) ∧ ∀ k < S, ∀ t : ℕ, iteratedDeriv t (fun w => MvPolynomial.eval (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P) (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0 ∨ 1 ≤ ‖iteratedDeriv t (fun w => MvPolynomial.eval (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P) (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ * jetE1 C n S M L₀ t ^ d

def SchneiderPeriodOmega1 : Prop := ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → Transcendental ℚ L.ω₁

private lemma jetE0_nonneg {C : ℝ} (hC : 0 ≤ C) (n S M L₀ : ℕ) :
    0 ≤ jetE0 C n S M L₀ := by
  unfold jetE0
  positivity

private lemma jetE1_nonneg {C : ℝ} (hC : 0 ≤ C) (n S M L₀ t : ℕ) :
    0 ≤ jetE1 C n S M L₀ t := by
  unfold jetE1
  have h0 : 0 ≤ jetE0 C n S M L₀ := jetE0_nonneg hC n S M L₀
  positivity

private lemma one_le_jetE0 {C : ℝ} (hC : 1 ≤ C) {n S M L₀ : ℕ} (hM : 1 ≤ M) :
    1 ≤ jetE0 C n S M L₀ := by
  unfold jetE0
  have h1 : 1 ≤ C ^ (L₀ + n + M) := one_le_pow₀ hC
  have h2 : 1 ≤ ((S : ℝ) + 1) ^ L₀ :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) S])
  have h3_base : (1 : ℝ) ≤ ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ L₀ + 6 * n + 3 * M)
  have h3 : 1 ≤ ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M := one_le_pow₀ h3_base
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

private lemma one_le_jetE1 {C : ℝ} (hC : 1 ≤ C) {n S M L₀ t : ℕ} (hM : 1 ≤ M) (ht : 1 ≤ t) :
    1 ≤ jetE1 C n S M L₀ t := by
  unfold jetE1
  have h1 : 1 ≤ C ^ (L₀ + n + t) := one_le_pow₀ hC
  have h2 : 1 ≤ ((S : ℝ) + 1) ^ L₀ :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) S])
  have h3 : 1 ≤ jetE0 C n S M L₀ := one_le_jetE0 hC hM
  have h4_base : (1 : ℝ) ≤ ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ L₀ + 6 * n + 3 * t)
  have h4 : 1 ≤ ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := one_le_pow₀ h4_base
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4

private lemma jetE0_schedule_bound {C : ℝ} (hC : 1 ≤ C) {n S lam M₀ s : ℕ}
    (hM₀ : 1 ≤ M₀) (hMs : M₀ ≤ s) :
    jetE0 C n S M₀ (lam * M₀) ≤
      (C ^ (lam + n + 1) * ((S : ℝ) + 1) ^ lam * ((lam + 6 * n + 3 : ℕ) : ℝ)) ^ s *
        (s : ℝ) ^ s := by
  unfold jetE0
  have hs1 : 1 ≤ s := le_trans hM₀ hMs
  have hexp1 : lam * M₀ + n + M₀ ≤ (lam + n + 1) * s := by
    have h1 : lam * M₀ ≤ lam * s := Nat.mul_le_mul_left lam hMs
    have h2 : n ≤ n * s := Nat.le_mul_of_pos_right n (by omega)
    have h3 : (lam + n + 1) * s = lam * s + n * s + s := by ring
    omega
  have hC_bd : C ^ (lam * M₀ + n + M₀) ≤ (C ^ (lam + n + 1)) ^ s :=
    (pow_le_pow_right₀ hC hexp1).trans_eq (pow_mul C (lam + n + 1) s)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S]
  have hexp2 : lam * M₀ ≤ lam * s := Nat.mul_le_mul_left lam hMs
  have hS_bd : ((S : ℝ) + 1) ^ (lam * M₀) ≤ (((S : ℝ) + 1) ^ lam) ^ s :=
    (pow_le_pow_right₀ hS1 hexp2).trans_eq (pow_mul _ lam s)
  have hnat3 : lam * M₀ + 6 * n + 3 * M₀ ≤ (lam + 6 * n + 3) * s := by
    have h1 : lam * M₀ ≤ lam * s := Nat.mul_le_mul_left lam hMs
    have h2 : 6 * n ≤ 6 * n * s := Nat.le_mul_of_pos_right (6 * n) (by omega)
    have h3 : 3 * M₀ ≤ 3 * s := Nat.mul_le_mul_left 3 hMs
    have h4 : (lam + 6 * n + 3) * s = lam * s + 6 * n * s + 3 * s := by ring
    omega
  have hreal3 :
      ((lam * M₀ + 6 * n + 3 * M₀ : ℕ) : ℝ) ≤ ((lam + 6 * n + 3 : ℕ) : ℝ) * (s : ℝ) := by
    exact_mod_cast hnat3
  have hprod_ge1 : (1 : ℝ) ≤ ((lam + 6 * n + 3 : ℕ) : ℝ) * (s : ℝ) := by
    have hA1 : (1 : ℝ) ≤ ((lam + 6 * n + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ lam + 6 * n + 3)
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    exact one_le_mul_of_one_le_of_one_le hA1 hs_ge1
  have h3_bd :
      ((lam * M₀ + 6 * n + 3 * M₀ : ℕ) : ℝ) ^ M₀ ≤
        ((lam + 6 * n + 3 : ℕ) : ℝ) ^ s * (s : ℝ) ^ s := by
    calc ((lam * M₀ + 6 * n + 3 * M₀ : ℕ) : ℝ) ^ M₀
        ≤ (((lam + 6 * n + 3 : ℕ) : ℝ) * (s : ℝ)) ^ M₀ :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hreal3 M₀
      _ ≤ (((lam + 6 * n + 3 : ℕ) : ℝ) * (s : ℝ)) ^ s := pow_le_pow_right₀ hprod_ge1 hMs
      _ = ((lam + 6 * n + 3 : ℕ) : ℝ) ^ s * (s : ℝ) ^ s := mul_pow _ _ s
  calc C ^ (lam * M₀ + n + M₀) * ((S : ℝ) + 1) ^ (lam * M₀) *
        ((lam * M₀ + 6 * n + 3 * M₀ : ℕ) : ℝ) ^ M₀
      ≤ (C ^ (lam + n + 1)) ^ s * (((S : ℝ) + 1) ^ lam) ^ s *
          (((lam + 6 * n + 3 : ℕ) : ℝ) ^ s * (s : ℝ) ^ s) := by gcongr
    _ = (C ^ (lam + n + 1) * ((S : ℝ) + 1) ^ lam * ((lam + 6 * n + 3 : ℕ) : ℝ)) ^ s *
          (s : ℝ) ^ s := by
        simp only [mul_pow]
        ring

private lemma jetE1_schedule_bound {C : ℝ} (hC : 1 ≤ C) {n S lam M₀ s : ℕ}
    (hM₀ : 1 ≤ M₀) (hMs : M₀ ≤ s) :
    jetE1 C n S M₀ (lam * M₀) s ≤
      ((C ^ (lam + n + 1) * ((S : ℝ) + 1) ^ lam * ((lam + 6 * n + 3 : ℕ) : ℝ)) ^ 2) ^ s *
        (s : ℝ) ^ (2 * s) := by
  unfold jetE1
  have hs1 : 1 ≤ s := le_trans hM₀ hMs
  have hexp1 : lam * M₀ + n + s ≤ (lam + n + 1) * s := by
    have h1 : lam * M₀ ≤ lam * s := Nat.mul_le_mul_left lam hMs
    have h2 : n ≤ n * s := Nat.le_mul_of_pos_right n (by omega)
    have h3 : (lam + n + 1) * s = lam * s + n * s + s := by ring
    omega
  have hC_bd : C ^ (lam * M₀ + n + s) ≤ (C ^ (lam + n + 1)) ^ s :=
    (pow_le_pow_right₀ hC hexp1).trans_eq (pow_mul C (lam + n + 1) s)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S]
  have hexp2 : lam * M₀ ≤ lam * s := Nat.mul_le_mul_left lam hMs
  have hS_bd : ((S : ℝ) + 1) ^ (lam * M₀) ≤ (((S : ℝ) + 1) ^ lam) ^ s :=
    (pow_le_pow_right₀ hS1 hexp2).trans_eq (pow_mul _ lam s)
  have hj0 : jetE0 C n S M₀ (lam * M₀) ≤
      (C ^ (lam + n + 1) * ((S : ℝ) + 1) ^ lam * ((lam + 6 * n + 3 : ℕ) : ℝ)) ^ s *
        (s : ℝ) ^ s := jetE0_schedule_bound hC hM₀ hMs
  have hnat3 : lam * M₀ + 6 * n + 3 * s ≤ (lam + 6 * n + 3) * s := by
    have h1 : lam * M₀ ≤ lam * s := Nat.mul_le_mul_left lam hMs
    have h2 : 6 * n ≤ 6 * n * s := Nat.le_mul_of_pos_right (6 * n) (by omega)
    have h3 : (lam + 6 * n + 3) * s = lam * s + 6 * n * s + 3 * s := by ring
    omega
  have hreal3 :
      ((lam * M₀ + 6 * n + 3 * s : ℕ) : ℝ) ≤ ((lam + 6 * n + 3 : ℕ) : ℝ) * (s : ℝ) := by
    exact_mod_cast hnat3
  have h3_bd :
      ((lam * M₀ + 6 * n + 3 * s : ℕ) : ℝ) ^ s ≤
        ((lam + 6 * n + 3 : ℕ) : ℝ) ^ s * (s : ℝ) ^ s := by
    calc ((lam * M₀ + 6 * n + 3 * s : ℕ) : ℝ) ^ s
        ≤ (((lam + 6 * n + 3 : ℕ) : ℝ) * (s : ℝ)) ^ s :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hreal3 s
      _ = ((lam + 6 * n + 3 : ℕ) : ℝ) ^ s * (s : ℝ) ^ s := mul_pow _ _ s
  have hj0_nn : 0 ≤ jetE0 C n S M₀ (lam * M₀) := jetE0_nonneg (by linarith) _ _ _ _
  calc C ^ (lam * M₀ + n + s) * ((S : ℝ) + 1) ^ (lam * M₀) * jetE0 C n S M₀ (lam * M₀) *
        ((lam * M₀ + 6 * n + 3 * s : ℕ) : ℝ) ^ s
      ≤ (C ^ (lam + n + 1)) ^ s * (((S : ℝ) + 1) ^ lam) ^ s *
          ((C ^ (lam + n + 1) * ((S : ℝ) + 1) ^ lam * ((lam + 6 * n + 3 : ℕ) : ℝ)) ^ s *
            (s : ℝ) ^ s) *
          (((lam + 6 * n + 3 : ℕ) : ℝ) ^ s * (s : ℝ) ^ s) := by gcongr
    _ = ((C ^ (lam + n + 1) * ((S : ℝ) + 1) ^ lam * ((lam + 6 * n + 3 : ℕ) : ℝ)) ^ 2) ^ s *
          (s : ℝ) ^ (2 * s) := by
        have hss : (s : ℝ) ^ s * (s : ℝ) ^ s = (s : ℝ) ^ (2 * s) := by
          rw [← pow_add, two_mul]
        have hbase :
            ((C ^ (lam + n + 1) * ((S : ℝ) + 1) ^ lam * ((lam + 6 * n + 3 : ℕ) : ℝ)) ^ 2) ^ s =
              (C ^ (lam + n + 1)) ^ s * (((S : ℝ) + 1) ^ lam) ^ s *
                (C ^ (lam + n + 1) * ((S : ℝ) + 1) ^ lam *
                  ((lam + 6 * n + 3 : ℕ) : ℝ)) ^ s *
                ((lam + 6 * n + 3 : ℕ) : ℝ) ^ s := by
          rw [sq, mul_pow]
          simp only [mul_pow]
          ring
        rw [hbase, ← hss]
        ring

/-- Asymptotic single-phase schedule inequality for Schneider's period theorem. -/
theorem schneider_schedule_gate (d : ℕ) (C A w : ℝ)
    (_hd : 1 ≤ d) (hC : 1 ≤ C) (hA : 1 ≤ A) (hw : 0 < w) :
    ∃ n S lam M₀ : ℕ, 1 ≤ S ∧ 1 ≤ M₀ ∧ 2 * S ≤ (n + 1) * lam ∧
      ∀ s : ℕ, M₀ ≤ s → ∃ R : ℝ, 2 ≤ R ∧ 4 * (2 * (S : ℝ)) * w ≤ R ∧
        (s.factorial : ℝ) * jetE0 C n S M₀ (lam * M₀) * (1 + R) ^ (lam * M₀) * A ^ n *
          Real.exp (A * (n : ℝ) * R ^ 2) * (3 * (2 * (S : ℝ)) * w / R) ^ (s * (S - 1)) *
          jetE1 C n S M₀ (lam * M₀) s ^ d < 1 := by
  let n : ℕ := 3
  let p : ℕ := 2 * d + 4
  let lam : ℕ := 2 * p
  let q : ℕ := 4 * d + 7
  let S : ℕ := 2 * q + 1
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hparam : 2 * S ≤ (n + 1) * lam := by dsimp [S, q, n, lam, p]; omega
  let K₀ : ℝ := C ^ (lam + n + 1) * ((S : ℝ) + 1) ^ lam * ((lam + 6 * n + 3 : ℕ) : ℝ)
  let K₁ : ℝ := 1 + 6 * (S : ℝ) * w
  let K_tot : ℝ :=
    K₀ * K₁ ^ lam * A ^ n * Real.exp (A * (n : ℝ) * (6 * (S : ℝ) * w) ^ 2) * (K₀ ^ 2) ^ d
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hK_tot_pos : 0 < K_tot := by dsimp [K_tot]; positivity
  obtain ⟨M₀, hM₀_gt⟩ := exists_nat_gt (max 4 (max ((2 / (6 * (S : ℝ) * w)) ^ 2) K_tot))
  have hM₀_gt4 : (4 : ℝ) < M₀ := lt_of_le_of_lt (le_max_left _ _) hM₀_gt
  have hM₀_ge4 : 4 ≤ M₀ := by exact_mod_cast hM₀_gt4.le
  have hM₀1 : 1 ≤ M₀ := by omega
  refine ⟨n, S, lam, M₀, hS1, hM₀1, hparam, ?_⟩
  intro s hs
  have hs_ge4 : 4 ≤ s := le_trans hM₀_ge4 hs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hs_ne_zero : s ≠ 0 := by omega
  have hs_ge1 : 1 ≤ s := by omega
  have hsw_pos : 0 < 6 * (S : ℝ) * w := by positivity
  let R : ℝ := 6 * (S : ℝ) * w * Real.sqrt (s : ℝ)
  have hsqrt_ge2 : 2 ≤ Real.sqrt (s : ℝ) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hs_ge4)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (s : ℝ) := by linarith
  have hR2 : 2 ≤ R := by
    have hsq_le : (2 / (6 * (S : ℝ) * w)) ^ 2 ≤ (s : ℝ) := by
      have h1 : (2 / (6 * (S : ℝ) * w)) ^ 2 < (M₀ : ℝ) :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM₀_gt
      have h2 : (M₀ : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
      linarith
    have hdiv_le : 2 / (6 * (S : ℝ) * w) ≤ Real.sqrt (s : ℝ) := by
      calc 2 / (6 * (S : ℝ) * w)
          = Real.sqrt ((2 / (6 * (S : ℝ) * w)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt hsq_le
    calc (2 : ℝ) = 6 * (S : ℝ) * w * (2 / (6 * (S : ℝ) * w)) := by field_simp
      _ ≤ 6 * (S : ℝ) * w * Real.sqrt (s : ℝ) := mul_le_mul_of_nonneg_left hdiv_le hsw_pos.le
  have hR4 : 4 * (2 * (S : ℝ)) * w ≤ R := by
    dsimp [R]
    have h1 : 12 * (S : ℝ) * w ≤ 6 * (S : ℝ) * w * Real.sqrt (s : ℝ) := by nlinarith
    have h2 : 0 < (S : ℝ) * w := by positivity
    linarith
  refine ⟨R, hR2, hR4, ?_⟩
  have hb1 : (s.factorial : ℝ) ≤ (s : ℝ) ^ s := by exact_mod_cast Nat.factorial_le_pow s
  have hb2 : jetE0 C n S M₀ (lam * M₀) ≤ K₀ ^ s * (s : ℝ) ^ s :=
    jetE0_schedule_bound hC hM₀1 hs
  have hb3 : (1 + R) ^ (lam * M₀) ≤ (K₁ ^ lam) ^ s * (s : ℝ) ^ (p * s) := by
    have h1R : 1 + R ≤ K₁ * Real.sqrt (s : ℝ) := by
      dsimp [K₁, R]
      nlinarith
    have hK1_ge1 : 1 ≤ K₁ := by
      dsimp [K₁]
      linarith [show 0 ≤ 6 * (S : ℝ) * w by positivity]
    have hK1s_ge1 : 1 ≤ K₁ * Real.sqrt (s : ℝ) :=
      one_le_mul_of_one_le_of_one_le hK1_ge1 hsqrt_ge1
    have hexp_lam : lam * M₀ ≤ lam * s := Nat.mul_le_mul_left lam hs
    have hlam_s : lam * s = 2 * (p * s) := by dsimp [lam]; ring
    calc (1 + R) ^ (lam * M₀)
        ≤ (K₁ * Real.sqrt (s : ℝ)) ^ (lam * M₀) := pow_le_pow_left₀ (by linarith) h1R _
      _ ≤ (K₁ * Real.sqrt (s : ℝ)) ^ (lam * s) := pow_le_pow_right₀ hK1s_ge1 hexp_lam
      _ = K₁ ^ (lam * s) * Real.sqrt (s : ℝ) ^ (lam * s) := mul_pow _ _ _
      _ = (K₁ ^ lam) ^ s * (Real.sqrt (s : ℝ) ^ 2) ^ (p * s) := by
            rw [pow_mul K₁ lam s, hlam_s, pow_mul (Real.sqrt (s : ℝ)) 2 (p * s)]
      _ = (K₁ ^ lam) ^ s * (s : ℝ) ^ (p * s) := by
            rw [Real.sq_sqrt (Nat.cast_nonneg s)]
  have hb4 : A ^ n ≤ (A ^ n) ^ s := by
    calc A ^ n = (A ^ n) ^ 1 := (pow_one _).symm
      _ ≤ (A ^ n) ^ s := pow_le_pow_right₀ (one_le_pow₀ hA) hs_ge1
  have hb5 : Real.exp (A * (n : ℝ) * R ^ 2) =
      (Real.exp (A * (n : ℝ) * (6 * (S : ℝ) * w) ^ 2)) ^ s := by
    have hRsq : R ^ 2 = (6 * (S : ℝ) * w) ^ 2 * (s : ℝ) := by
      dsimp [R]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
    rw [hRsq, show A * (n : ℝ) * ((6 * (S : ℝ) * w) ^ 2 * (s : ℝ)) =
      (s : ℝ) * (A * (n : ℝ) * (6 * (S : ℝ) * w) ^ 2) by ring, Real.exp_nat_mul]
  have hb6 : (3 * (2 * (S : ℝ)) * w / R) ^ (s * (S - 1)) = (1 / (s : ℝ)) ^ (q * s) := by
    have hrat : 3 * (2 * (S : ℝ)) * w / R = 1 / Real.sqrt (s : ℝ) := by
      dsimp [R]
      have hsqrt_ne : Real.sqrt (s : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have hexp_q : s * (S - 1) = 2 * (q * s) := by
      dsimp [S]
      ring
    rw [hrat, hexp_q, pow_mul, one_div_pow, Real.sq_sqrt (Nat.cast_nonneg s), one_div_pow]
  have hb7 : jetE1 C n S M₀ (lam * M₀) s ^ d ≤ ((K₀ ^ 2) ^ d) ^ s * (s : ℝ) ^ (2 * d * s) := by
    have hj1 : jetE1 C n S M₀ (lam * M₀) s ≤ (K₀ ^ 2) ^ s * (s : ℝ) ^ (2 * s) :=
      jetE1_schedule_bound hC hM₀1 hs
    have hj1_nn : 0 ≤ jetE1 C n S M₀ (lam * M₀) s := jetE1_nonneg (by linarith) _ _ _ _ _
    calc jetE1 C n S M₀ (lam * M₀) s ^ d
        ≤ ((K₀ ^ 2) ^ s * (s : ℝ) ^ (2 * s)) ^ d := pow_le_pow_left₀ hj1_nn hj1 d
      _ = ((K₀ ^ 2) ^ s) ^ d * ((s : ℝ) ^ (2 * s)) ^ d := mul_pow _ _ d
      _ = ((K₀ ^ 2) ^ d) ^ s * (s : ℝ) ^ (2 * d * s) := by
            rw [← pow_mul (K₀ ^ 2) s d, mul_comm s d, pow_mul (K₀ ^ 2) d s,
              ← pow_mul (s : ℝ) (2 * s) d, show 2 * s * d = 2 * d * s by ring]
  have hj0_nn : 0 ≤ jetE0 C n S M₀ (lam * M₀) := jetE0_nonneg (by linarith) _ _ _ _
  have hj1_nn : 0 ≤ jetE1 C n S M₀ (lam * M₀) s := jetE1_nonneg (by linarith) _ _ _ _ _
  have hR1_nn : 0 ≤ 1 + R := by linarith
  have hprod_le :
      (s.factorial : ℝ) * jetE0 C n S M₀ (lam * M₀) * (1 + R) ^ (lam * M₀) * A ^ n *
        Real.exp (A * (n : ℝ) * R ^ 2) * (3 * (2 * (S : ℝ)) * w / R) ^ (s * (S - 1)) *
        jetE1 C n S M₀ (lam * M₀) s ^ d ≤
      K_tot ^ s * ((s : ℝ) ^ ((1 + 1 + p + 2 * d) * s) * (1 / (s : ℝ)) ^ (q * s)) := by
    calc (s.factorial : ℝ) * jetE0 C n S M₀ (lam * M₀) * (1 + R) ^ (lam * M₀) * A ^ n *
          Real.exp (A * (n : ℝ) * R ^ 2) * (3 * (2 * (S : ℝ)) * w / R) ^ (s * (S - 1)) *
          jetE1 C n S M₀ (lam * M₀) s ^ d
        ≤ ((s : ℝ) ^ s) * (K₀ ^ s * (s : ℝ) ^ s) * ((K₁ ^ lam) ^ s * (s : ℝ) ^ (p * s)) *
            (A ^ n) ^ s * (Real.exp (A * (n : ℝ) * (6 * (S : ℝ) * w) ^ 2)) ^ s *
            (1 / (s : ℝ)) ^ (q * s) * (((K₀ ^ 2) ^ d) ^ s * (s : ℝ) ^ (2 * d * s)) := by
            rw [← hb5, ← hb6]
            gcongr
      _ = (K₀ ^ s * (K₁ ^ lam) ^ s * (A ^ n) ^ s *
            (Real.exp (A * (n : ℝ) * (6 * (S : ℝ) * w) ^ 2)) ^ s * ((K₀ ^ 2) ^ d) ^ s) *
            (((s : ℝ) ^ s * (s : ℝ) ^ s * (s : ℝ) ^ (p * s) * (s : ℝ) ^ (2 * d * s)) *
              (1 / (s : ℝ)) ^ (q * s)) := by ring
      _ = K_tot ^ s * ((s : ℝ) ^ ((1 + 1 + p + 2 * d) * s) * (1 / (s : ℝ)) ^ (q * s)) := by
            have hK : K₀ ^ s * (K₁ ^ lam) ^ s * (A ^ n) ^ s *
                (Real.exp (A * (n : ℝ) * (6 * (S : ℝ) * w) ^ 2)) ^ s * ((K₀ ^ 2) ^ d) ^ s =
                K_tot ^ s := by
              dsimp [K_tot]
              simp only [mul_pow]
            have hS_pow : (s : ℝ) ^ s * (s : ℝ) ^ s * (s : ℝ) ^ (p * s) * (s : ℝ) ^ (2 * d * s) =
                (s : ℝ) ^ ((1 + 1 + p + 2 * d) * s) := by
              rw [← pow_add, ← pow_add, ← pow_add]
              congr 1
              ring
            rw [hK, hS_pow]
  have hq_split : q * s = (1 + 1 + p + 2 * d) * s + s := by
    dsimp [q, p]
    ring
  have hpow_collapse :
      (s : ℝ) ^ ((1 + 1 + p + 2 * d) * s) * (1 / (s : ℝ)) ^ (q * s) = (1 / (s : ℝ)) ^ s := by
    rw [hq_split, pow_add, ← mul_assoc, ← mul_pow, mul_one_div_cancel hs_ne, one_pow, one_mul]
  have hK_lt_s : K_tot < (s : ℝ) := by
    have h1 : K_tot < (M₀ : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM₀_gt
    have h2 : (M₀ : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
    linarith
  have hfin : K_tot ^ s * (1 / (s : ℝ)) ^ s < 1 := by
    rw [← mul_pow, mul_one_div]
    exact pow_lt_one₀ (div_nonneg hK_tot_pos.le hs_pos.le)
      ((div_lt_one hs_pos).mpr hK_lt_s) hs_ne_zero
  calc (s.factorial : ℝ) * jetE0 C n S M₀ (lam * M₀) * (1 + R) ^ (lam * M₀) * A ^ n *
        Real.exp (A * (n : ℝ) * R ^ 2) * (3 * (2 * (S : ℝ)) * w / R) ^ (s * (S - 1)) *
        jetE1 C n S M₀ (lam * M₀) s ^ d
      ≤ K_tot ^ s * ((s : ℝ) ^ ((1 + 1 + p + 2 * d) * s) * (1 / (s : ℝ)) ^ (q * s)) := hprod_le
    _ = K_tot ^ s * (1 / (s : ℝ)) ^ s := by rw [hpow_collapse]
    _ < 1 := hfin

private lemma a2_step (L : PeriodPair) (d : ℕ) (C A : ℝ) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hext : ∀ (n S M k₀ t₀ : ℕ) (P : MvPolynomial (Fin 2) ℂ),
      P.degreeOf 1 ≤ n →
      (∀ k < S, ∀ t < M,
        iteratedDeriv t (fun w => MvPolynomial.eval
          (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
          (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0) →
      (∀ t < t₀,
        iteratedDeriv t (fun w => MvPolynomial.eval
          (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
          (L.ω₁ / 2 + (k₀ : ℂ) * L.ω₁) = 0) →
      ∀ R : ℝ, 2 ≤ R →
        4 * ((S : ℝ) + (k₀ : ℝ) + 1) * ‖L.ω₁‖ ≤ R →
        ‖iteratedDeriv t₀ (fun w => MvPolynomial.eval
          (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
          (L.ω₁ / 2 + (k₀ : ℂ) * L.ω₁)‖ ≤
            (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) *
              (1 + R) ^ (P.degreeOf 0) * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) *
              (3 * ((S : ℝ) + (k₀ : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (M * (S - 1)))
    (n S lam M₀ : ℕ) (P : MvPolynomial (Fin 2) ℂ)
    (hdeg0 : P.degreeOf 0 < lam * M₀) (hdeg1 : P.degreeOf 1 ≤ n)
    (hnormP : (∑ a ∈ P.support, ‖P.coeff a‖) ≤ jetE0 C n S M₀ (lam * M₀))
    (hliou : ∀ k < S, ∀ t : ℕ,
      iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0 ∨
      1 ≤ ‖iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ * jetE1 C n S M₀ (lam * M₀) t ^ d)
    (s : ℕ)
    (hvan : ∀ k < S, ∀ t < s,
      iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0)
    (R : ℝ) (hR2 : 2 ≤ R) (hR4 : 4 * (2 * (S : ℝ)) * ‖L.ω₁‖ ≤ R)
    (hsched :
      (s.factorial : ℝ) * jetE0 C n S M₀ (lam * M₀) * (1 + R) ^ (lam * M₀) * A ^ n *
        Real.exp (A * (n : ℝ) * R ^ 2) * (3 * (2 * (S : ℝ)) * ‖L.ω₁‖ / R) ^ (s * (S - 1)) *
        jetE1 C n S M₀ (lam * M₀) s ^ d < 1) :
    ∀ k < S,
      iteratedDeriv s (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0 := by
  intro k hk
  rcases hliou k hk s with hzero | hlow
  · exact hzero
  · exfalso
    have hk_le : (S : ℝ) + (k : ℝ) + 1 ≤ 2 * (S : ℝ) := by
      have hk_lt : (k : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hk
      linarith
    have hR4' : 4 * ((S : ℝ) + (k : ℝ) + 1) * ‖L.ω₁‖ ≤ R := by
      have hω : 0 ≤ ‖L.ω₁‖ := norm_nonneg _
      have h1 : 4 * ((S : ℝ) + (k : ℝ) + 1) * ‖L.ω₁‖ ≤ 4 * (2 * (S : ℝ)) * ‖L.ω₁‖ := by gcongr
      linarith
    have hbd := hext n S s k s P hdeg1 hvan (hvan k hk) R hR2 hR4'
    have hdeg0_le : (1 + R) ^ P.degreeOf 0 ≤ (1 + R) ^ (lam * M₀) :=
      pow_le_pow_right₀ (by linarith) hdeg0.le
    have hratio : (3 * ((S : ℝ) + (k : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (s * (S - 1)) ≤
        (3 * (2 * (S : ℝ)) * ‖L.ω₁‖ / R) ^ (s * (S - 1)) := by
      have hR_pos : 0 < R := by linarith
      have hω : 0 ≤ ‖L.ω₁‖ := norm_nonneg _
      have hS_nn : (0 : ℝ) ≤ (S : ℝ) + (k : ℝ) + 1 := by positivity
      gcongr
    have hA_nn : 0 ≤ A ^ n := pow_nonneg (by linarith) n
    have hR1_nn : 0 ≤ (1 + R) ^ P.degreeOf 0 := pow_nonneg (by linarith) _
    have hexp_nn : 0 ≤ Real.exp (A * (n : ℝ) * R ^ 2) := (Real.exp_pos _).le
    have hj0_nn : 0 ≤ jetE0 C n S M₀ (lam * M₀) := jetE0_nonneg (by linarith) _ _ _ _
    have hrat_nn : 0 ≤ (3 * ((S : ℝ) + (k : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (s * (S - 1)) := by
      have hR_pos : 0 < R := by linarith
      positivity
    have hbd' :
        ‖iteratedDeriv s (fun w => MvPolynomial.eval
          (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
          (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ ≤
          (s.factorial : ℝ) * jetE0 C n S M₀ (lam * M₀) * (1 + R) ^ (lam * M₀) * A ^ n *
            Real.exp (A * (n : ℝ) * R ^ 2) *
            (3 * (2 * (S : ℝ)) * ‖L.ω₁‖ / R) ^ (s * (S - 1)) := by
      calc ‖iteratedDeriv s (fun w => MvPolynomial.eval
            (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
            (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖
          ≤ (s.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) *
              (1 + R) ^ (P.degreeOf 0) * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) *
              (3 * ((S : ℝ) + (k : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (s * (S - 1)) := hbd
        _ ≤ (s.factorial : ℝ) * jetE0 C n S M₀ (lam * M₀) *
              (1 + R) ^ (lam * M₀) * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) *
              (3 * (2 * (S : ℝ)) * ‖L.ω₁‖ / R) ^ (s * (S - 1)) := by
            have hsum_nn : 0 ≤ ∑ a ∈ P.support, ‖P.coeff a‖ :=
              Finset.sum_nonneg fun _ _ => norm_nonneg _
            gcongr
    have hj1_pow_nn : 0 ≤ jetE1 C n S M₀ (lam * M₀) s ^ d :=
      pow_nonneg (jetE1_nonneg (by linarith) _ _ _ _ _) d
    have hprod := mul_le_mul_of_nonneg_right hbd' hj1_pow_nn
    linarith

private lemma a2_endgame (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0)
    (hzero_half : ∀ t : ℕ,
      iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2) = 0) : False := by
  let F : ℂ → ℂ := fun w =>
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P
  have han : AnalyticOnNhd ℂ F (L.lattice : Set ℂ)ᶜ :=
    fun z hz => analyticAt_eval_weierstrassP L P hz
  have hev : ∀ᶠ z in 𝓝 (L.ω₁ / 2), F z = 0 :=
    eventually_eq_zero_of_iteratedDeriv_eq_zero F (L.ω₁ / 2)
      (han (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice) hzero_half
  have hzero : Set.EqOn F 0 (L.lattice : Set ℂ)ᶜ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_compl_lattice L) L.ω₁_div_two_notMem_lattice hev
  obtain ⟨z, hz, hne⟩ := weierstrassP_alg_indep L P hP
  exact hne (hzero hz)

/-- Schneider's 1937 period theorem for `L.ω₁`, derived from `SchneiderJetArithmetic`. -/
theorem schneider_omega1_of_jet_arithmetic :
    SchneiderJetArithmetic → SchneiderPeriodOmega1 := by
  intro hjet L hg₂ hg₃ hω₁
  obtain ⟨d, C, hd, hC, haux⟩ := hjet L hg₂ hg₃ hω₁
  obtain ⟨A, hA, hext⟩ := elliptic_extrapolation_bound L
  have hw : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (omega1_ne_zero L)
  obtain ⟨n, S, lam, M₀, hS1, hM₀1, hparam, hsched⟩ :=
    schneider_schedule_gate d C A ‖L.ω₁‖ hd hC hA hw
  have hparam' : 2 * (S * M₀) ≤ (n + 1) * (lam * M₀) := by
    calc 2 * (S * M₀) = 2 * S * M₀ := by ring
      _ ≤ (n + 1) * lam * M₀ := Nat.mul_le_mul_right M₀ hparam
      _ = (n + 1) * (lam * M₀) := by ring
  obtain ⟨P, hP_ne, hdeg0, hdeg1, hnormP, hvan0, hliou⟩ :=
    haux n S M₀ (lam * M₀) hS1 hM₀1 hparam'
  have hall_van : ∀ t : ℕ, ∀ k < S,
      iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ s ih =>
      by_cases hs : s < M₀
      · intro k hk
        exact hvan0 k hk s hs
      · have hMs : M₀ ≤ s := Nat.le_of_not_lt hs
        obtain ⟨R, hR2, hR4, hgate⟩ := hsched s hMs
        have hprev : ∀ k < S, ∀ t < s,
            iteratedDeriv t (fun w => MvPolynomial.eval
              (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
              (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0 := fun k hk t ht => ih t ht k hk
        exact a2_step L d C A hC hA hext n S lam M₀ P hdeg0 hdeg1 hnormP hliou
          s hprev R hR2 hR4 hgate
  have hzero_half : ∀ t : ℕ,
      iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2) = 0 := by
    intro t
    have h0 := hall_van t 0 (by omega)
    simpa using h0
  exact a2_endgame L P hP_ne hzero_half

/-- O3 necessity control: the schedule gate inequality fails for all `R ≥ 2` when `S = 1`. -/
theorem o3_schedule_gate_fails_at_S_eq_one
    (d n S lam M₀ s : ℕ) (C A w R : ℝ)
    (hS : S = 1) (_hd : 1 ≤ d) (hC : 1 ≤ C) (hA : 1 ≤ A) (_hw : 0 < w)
    (hM₀ : 1 ≤ M₀) (_hlam : 1 ≤ lam) (hs : 1 ≤ s) (hR : 2 ≤ R) :
    1 ≤ (s.factorial : ℝ) * jetE0 C n S M₀ (lam * M₀) * (1 + R) ^ (lam * M₀) * A ^ n *
      Real.exp (A * (n : ℝ) * R ^ 2) * (3 * (2 * (S : ℝ)) * w / R) ^ (s * (S - 1)) *
      jetE1 C n S M₀ (lam * M₀) s ^ d := by
  subst hS
  simp only [Nat.sub_self, mul_zero, pow_zero, mul_one]
  have hf1 : (1 : ℝ) ≤ (s.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have hj0 : 1 ≤ jetE0 C n 1 M₀ (lam * M₀) := one_le_jetE0 hC hM₀
  have hR1 : 1 ≤ (1 + R) ^ (lam * M₀) := one_le_pow₀ (by linarith)
  have hAn : 1 ≤ A ^ n := one_le_pow₀ hA
  have hexp : 1 ≤ Real.exp (A * (n : ℝ) * R ^ 2) := Real.one_le_exp (by positivity)
  have hj1 : 1 ≤ jetE1 C n 1 M₀ (lam * M₀) s ^ d := one_le_pow₀ (one_le_jetE1 hC hM₀ hs)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hf1 hj0) hR1) hAn) hexp) hj1

/-- O3 hypothesis-necessity control: there exists a `PeriodPair` with algebraic `L.ω₁`. -/
theorem o3_exists_periodPair_isAlgebraic_omega1 :
    ∃ L : PeriodPair, IsAlgebraic ℚ L.ω₁ := by
  refine ⟨⟨1, Complex.I, ?_⟩, isAlgebraic_one⟩
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [Complex.real_smul] at hre him
  exact ⟨hre, him⟩

end

end PiTower.Staging.W19A2SchneiderOmega1OfJet
