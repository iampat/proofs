import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import PiTower.Verified.Round8SiegelBesselKernelAndOrder
import PiTower.Verified.Round8BesselRatioIrrationalityExponent
import PiTower.Verified.SiegelAndSubharmonicBounds

/-
Siegel 1929 Linear Independence of `1, J_0(r), J_1(r)` at Nonzero Rationals

Formalizes the Shidlovskii-Siegel nonzero determinant gate at nonzero rational points,
the real power-series evaluation bridge for `besselJ0PS` and its derivative, the full
Siegel-type linear independence of `1`, `J_0(r)`, and `J_1(r)` over `ℚ` in `ℂ` and `ℝ`,
irrationality of `J_0(r)` and `J_1(r)` for nonzero rational `r`, and true-negative controls.
-/

noncomputable section

namespace PiTower.Staging.W17A1SiegelBesselLinearIndependence

open PiTower.Round8SiegelBesselKernelAndOrder
open PiTower.Round8BesselRatioIrrationalityExponent
open PiTower.SiegelAndSubharmonicBounds

/- ## Part 1: Differential Operator `besselStep` and Nonzero Determinant Gate -/

def besselStep (v : Fin 3 → Polynomial ℚ) : Fin 3 → Polynomial ℚ :=
  fun j => if j = 0 then stepA (v 0) else if j = 1 then stepB (v 1) (v 2) else stepC (v 1) (v 2)

private def det3 (u₀ u₁ u₂ : Fin 3 → Polynomial ℚ) : Polynomial ℚ :=
  Matrix.det (Matrix.of ![u₀, u₁, u₂])

private def T_op (p : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.X * p.derivative - p

private lemma T_op_add (p q : Polynomial ℚ) : T_op (p + q) = T_op p + T_op q := by
  unfold T_op; rw [Polynomial.derivative_add]; ring

private lemma iterate_T_op_add (t : ℕ) (p q : Polynomial ℚ) :
    T_op^[t] (p + q) = T_op^[t] p + T_op^[t] q := by
  induction t generalizing p q with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, T_op_add, ih, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply]

private lemma besselStep_0 (u : Fin 3 → Polynomial ℚ) :
    besselStep u 0 = Polynomial.X * (u 0).derivative := by simp [besselStep, stepA]

private lemma besselStep_1 (u : Fin 3 → Polynomial ℚ) :
    besselStep u 1 = Polynomial.X * (u 1).derivative - Polynomial.X * (u 2) := by simp [besselStep, stepB]

private lemma besselStep_2 (u : Fin 3 → Polynomial ℚ) :
    besselStep u 2 = Polynomial.X * (u 2).derivative + Polynomial.X * (u 1) - u 2 := by simp [besselStep, stepC]

private lemma det3_eq (u₀ u₁ u₂ : Fin 3 → Polynomial ℚ) :
    det3 u₀ u₁ u₂ =
      u₀ 0 * u₁ 1 * u₂ 2 - u₀ 0 * u₁ 2 * u₂ 1 - u₀ 1 * u₁ 0 * u₂ 2 +
        u₀ 1 * u₁ 2 * u₂ 0 + u₀ 2 * u₁ 0 * u₂ 1 - u₀ 2 * u₁ 1 * u₂ 0 := by
  unfold det3; rw [Matrix.det_fin_three]; rfl

private lemma T_op_det3 (u₀ u₁ u₂ : Fin 3 → Polynomial ℚ) :
    T_op (det3 u₀ u₁ u₂) =
      det3 (besselStep u₀) u₁ u₂ + det3 u₀ (besselStep u₁) u₂ + det3 u₀ u₁ (besselStep u₂) := by
  simp only [T_op, det3_eq, besselStep_0, besselStep_1, besselStep_2,
    Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul]
  ring

private lemma exists_det3_eval_ne_zero_of_iterate_T (v : Fin 3 → Polynomial ℚ) (r : ℚ) :
    ∀ (t : ℕ) (k : Fin 3 → ℕ),
      (T_op^[t] (det3 (besselStep^[k 0] v) (besselStep^[k 1] v) (besselStep^[k 2] v))).eval r ≠ 0 →
      ∃ k' : Fin 3 → ℕ, (∀ i, k' i ≤ k i + t) ∧
        (det3 (besselStep^[k' 0] v) (besselStep^[k' 1] v) (besselStep^[k' 2] v)).eval r ≠ 0 := by
  intro t
  induction t with
  | zero => intro k hk; exact ⟨k, fun i => le_rfl, hk⟩
  | succ t ih =>
    intro k hk
    rw [Function.iterate_succ_apply, T_op_det3, iterate_T_op_add, iterate_T_op_add,
      Polynomial.eval_add, Polynomial.eval_add] at hk
    have hsplit :
        (T_op^[t] (det3 (besselStep^[k 0 + 1] v) (besselStep^[k 1] v) (besselStep^[k 2] v))).eval r ≠ 0 ∨
        (T_op^[t] (det3 (besselStep^[k 0] v) (besselStep^[k 1 + 1] v) (besselStep^[k 2] v))).eval r ≠ 0 ∨
        (T_op^[t] (det3 (besselStep^[k 0] v) (besselStep^[k 1] v) (besselStep^[k 2 + 1] v))).eval r ≠ 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      by_contra hnone; push Not at hnone
      exact hk (by rw [hnone.1, hnone.2.1, hnone.2.2, zero_add, zero_add])
    rcases hsplit with h0 | h1 | h2
    · obtain ⟨k', hk'le, hk'nz⟩ := ih ![k 0 + 1, k 1, k 2] h0
      exact ⟨k', fun i => by have hi := hk'le i; fin_cases i <;> dsimp at hi ⊢ <;> omega, hk'nz⟩
    · obtain ⟨k', hk'le, hk'nz⟩ := ih ![k 0, k 1 + 1, k 2] h1
      exact ⟨k', fun i => by have hi := hk'le i; fin_cases i <;> dsimp at hi ⊢ <;> omega, hk'nz⟩
    · obtain ⟨k', hk'le, hk'nz⟩ := ih ![k 0, k 1, k 2 + 1] h2
      exact ⟨k', fun i => by have hi := hk'le i; fin_cases i <;> dsimp at hi ⊢ <;> omega, hk'nz⟩

private lemma pow_X_sub_C_dvd_of_iterate_T_eval_eq_zero {r : ℚ} (hr : r ≠ 0) :
    ∀ (m : ℕ) (p : Polynomial ℚ),
      (∀ t < m, (T_op^[t] p).eval r = 0) → (Polynomial.X - Polynomial.C r) ^ m ∣ p := by
  intro m
  induction m with
  | zero => intro p _; simp
  | succ m ih =>
    intro p hp
    cases m with
    | zero => rw [pow_one, Polynomial.dvd_iff_isRoot]; exact hp 0 (by omega)
    | succ m' =>
      have hp_div : (Polynomial.X - Polynomial.C r) ^ (m' + 1) ∣ p := ih p fun t ht => hp t (by omega)
      have hTp_div : (Polynomial.X - Polynomial.C r) ^ (m' + 1) ∣ T_op p :=
        ih (T_op p) fun t ht => by rw [← Function.iterate_succ_apply]; exact hp (t + 1) (by omega)
      have hXp_div : (Polynomial.X - Polynomial.C r) ^ (m' + 1) ∣ Polynomial.X * p.derivative := by
        rw [show Polynomial.X * p.derivative = T_op p + p by unfold T_op; ring]
        exact dvd_add hTp_div hp_div
      obtain ⟨g, hg⟩ := hp_div
      have hderiv : Polynomial.X * p.derivative =
          (Polynomial.X - Polynomial.C r) ^ m' * (Polynomial.C ((m' + 1 : ℕ) : ℚ) * Polynomial.X * g) +
          (Polynomial.X - Polynomial.C r) ^ (m' + 1) * (Polynomial.X * g.derivative) := by
        rw [hg, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
          mul_one, show m' + 1 - 1 = m' by omega]; ring
      have hdiv_rem : (Polynomial.X - Polynomial.C r) ^ (m' + 1) ∣
          (Polynomial.X - Polynomial.C r) ^ m' * (Polynomial.C ((m' + 1 : ℕ) : ℚ) * Polynomial.X * g) := by
        rw [hderiv] at hXp_div; exact (dvd_add_left (dvd_mul_right _ _)).mp hXp_div
      have hdiv_lin : Polynomial.X - Polynomial.C r ∣
          Polynomial.C ((m' + 1 : ℕ) : ℚ) * Polynomial.X * g := by
        rw [pow_succ] at hdiv_rem
        exact (mul_dvd_mul_iff_left (pow_ne_zero m' (Polynomial.X_sub_C_ne_zero r))).mp hdiv_rem
      have heval_zero : (Polynomial.C ((m' + 1 : ℕ) : ℚ) * Polynomial.X * g).eval r = 0 :=
        (Polynomial.dvd_iff_isRoot.mp hdiv_lin).eq_zero
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at heval_zero
      have hg_root : Polynomial.X - Polynomial.C r ∣ g := by
        rw [Polynomial.dvd_iff_isRoot]
        exact (mul_eq_zero.mp heval_zero).resolve_left
          (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')) hr)
      obtain ⟨h, hh⟩ := hg_root
      exact ⟨h, by rw [hg, hh, pow_succ]; ring⟩

private lemma pow_X_sub_C_dvd_of_dvd_X_pow_mul {r : ℚ} (hr : r ≠ 0) (N : ℕ) :
    ∀ (m : ℕ) (Q : Polynomial ℚ),
      (Polynomial.X - Polynomial.C r) ^ m ∣ Polynomial.X ^ N * Q →
      (Polynomial.X - Polynomial.C r) ^ m ∣ Q := by
  intro m
  induction m with
  | zero => intro Q _; simp
  | succ m ih =>
    intro Q hdiv
    have hdiv1 : Polynomial.X - Polynomial.C r ∣ Polynomial.X ^ N * Q :=
      dvd_trans ⟨(Polynomial.X - Polynomial.C r) ^ m, by rw [pow_succ']⟩ hdiv
    have heval : (Polynomial.X ^ N * Q).eval r = 0 := (Polynomial.dvd_iff_isRoot.mp hdiv1).eq_zero
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at heval
    obtain ⟨Q', hQ'⟩ : Polynomial.X - Polynomial.C r ∣ Q := by
      rw [Polynomial.dvd_iff_isRoot]
      exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero N hr)
    have hdiv_sub : (Polynomial.X - Polynomial.C r) ^ m ∣ Polynomial.X ^ N * Q' := by
      rw [pow_succ', hQ', show Polynomial.X ^ N * ((Polynomial.X - Polynomial.C r) * Q') =
        (Polynomial.X - Polynomial.C r) * (Polynomial.X ^ N * Q') by ring] at hdiv
      exact (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero r)).mp hdiv
    obtain ⟨H, hH⟩ := ih Q' hdiv_sub
    exact ⟨H, by rw [hQ', hH, pow_succ']; ring⟩

theorem besselStep_exists_nonzero_det_at_rat :
    ∀ (n N : ℕ) (v : Fin 3 → Polynomial ℚ),
      (∀ j, (v j).natDegree ≤ n) →
      v 0 ≠ 0 →
      (v 1 ≠ 0 ∨ v 2 ≠ 0) →
      (N : ℕ∞) ≤ ((v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
        (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS).order →
      ∀ r : ℚ, r ≠ 0 →
        ∃ k : Fin 3 → ℕ, (∀ i, k i ≤ 3 * n + 5 - N) ∧
          Matrix.det (Matrix.of fun i j : Fin 3 =>
            Polynomial.eval r ((besselStep^[k i] v) j)) ≠ 0 := by
  intro n N v hv_deg hv0 hv12 hord r hr
  set a := v 0; set b := v 1; set c := v 2
  set a1 := stepA a; set b1 := stepB b c; set c1 := stepC b c
  set a2 := stepA a1; set b2 := stepB b1 c1; set c2 := stepC b1 c1
  have hbstep1 : besselStep v = ![a1, b1, c1] := by
    ext j; fin_cases j <;> simp [besselStep, a1, b1, c1, a, b, c]
  have hbstep2 : besselStep^[2] v = ![a2, b2, c2] := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hbstep1]
    ext j; fin_cases j <;> simp [besselStep, a2, b2, c2]
  set M0 := b1 * c2 - b2 * c1; set M1 := b2 * c - b * c2; set M2 := b * c1 - b1 * c
  set D3 := det3 v (besselStep v) (besselStep^[2] v)
  have hD3_expand : D3 = a * M0 + a1 * M1 + a2 * M2 := by
    change det3 v (besselStep v) (besselStep^[2] v) = a * M0 + a1 * M1 + a2 * M2
    rw [hbstep2, hbstep1, det3_eq]; dsimp [a, b, c, M0, M1, M2]; ring
  have hD3_ne : D3 ≠ 0 := hD3_expand ▸ det3_ne_zero hv0 hv12
  have ha_deg : a.natDegree ≤ n := hv_deg 0
  have hb_deg : b.natDegree ≤ n := hv_deg 1
  have hc_deg : c.natDegree ≤ n := hv_deg 2
  have ha1_deg : a1.natDegree ≤ n := (natDegree_stepA_le a).trans ha_deg
  have ha2_deg : a2.natDegree ≤ n := (natDegree_stepA_le a1).trans ha1_deg
  have hb1_deg : b1.natDegree ≤ n + 1 := natDegree_stepB_le hb_deg hc_deg
  have hc1_deg : c1.natDegree ≤ n + 1 := natDegree_stepC_le hb_deg hc_deg
  have hb2_deg : b2.natDegree ≤ n + 2 := natDegree_stepB_le hb1_deg hc1_deg
  have hc2_deg : c2.natDegree ≤ n + 2 := natDegree_stepC_le hb1_deg hc1_deg
  have hM0_deg : M0.natDegree ≤ 2 * n + 3 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_mul_le.trans (by omega)) (Polynomial.natDegree_mul_le.trans (by omega)))
  have hM1_deg : M1.natDegree ≤ 2 * n + 2 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_mul_le.trans (by omega)) (Polynomial.natDegree_mul_le.trans (by omega)))
  have hM2_deg : M2.natDegree ≤ 2 * n + 1 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_mul_le.trans (by omega)) (Polynomial.natDegree_mul_le.trans (by omega)))
  have hD3_deg : D3.natDegree ≤ 3 * n + 3 := by
    rw [hD3_expand]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by omega)) (Polynomial.natDegree_mul_le.trans (by omega))))
      (Polynomial.natDegree_mul_le.trans (by omega)))
  set R0 : PowerSeries ℚ :=
    (a : PowerSeries ℚ) + (b : PowerSeries ℚ) * besselJ0PS +
      (c : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS
  set R1 : PowerSeries ℚ := Dps R0
  set R2 : PowerSeries ℚ := Dps R1
  have hR1 : R1 = (a1 : PowerSeries ℚ) + (b1 : PowerSeries ℚ) * besselJ0PS +
      (c1 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS := Dps_linForm a b c
  have hR2 : R2 = (a2 : PowerSeries ℚ) + (b2 : PowerSeries ℚ) * besselJ0PS +
      (c2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS := by
    dsimp [R2]; rw [hR1]; exact Dps_linForm a1 b1 c1
  have hCramer : (D3 : PowerSeries ℚ) =
      (M0 : PowerSeries ℚ) * R0 + (M1 : PowerSeries ℚ) * R1 + (M2 : PowerSeries ℚ) * R2 := by
    rw [hD3_expand, hR1, hR2]; dsimp [R0, M0, M1, M2]; push_cast; ring
  have hD3_ord : (N : ℕ∞) ≤ (D3 : PowerSeries ℚ).order := by
    refine hord.trans ?_; rw [hCramer]
    have h0 : R0.order ≤ ((M0 : PowerSeries ℚ) * R0).order := le_trans le_add_self (PowerSeries.le_order_mul _ _)
    have h1 : R0.order ≤ ((M1 : PowerSeries ℚ) * R1).order :=
      le_trans (order_le_Dps R0) (le_trans le_add_self (PowerSeries.le_order_mul _ _))
    have h2 : R0.order ≤ ((M2 : PowerSeries ℚ) * R2).order :=
      le_trans ((order_le_Dps R0).trans (order_le_Dps R1)) (le_trans le_add_self (PowerSeries.le_order_mul _ _))
    exact (le_min ((le_min h0 h1).trans (PowerSeries.min_order_le_order_add _ _)) h2).trans
      (PowerSeries.min_order_le_order_add _ _)
  have hN_le : N ≤ 3 * n + 3 := (by exact_mod_cast hD3_ord.trans (order_coe_le_natDegree hD3_ne) :
    N ≤ D3.natDegree).trans hD3_deg
  obtain ⟨Q, hQ⟩ : Polynomial.X ^ N ∣ D3 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd; rw [← Polynomial.coeff_coe]
    exact PowerSeries.coeff_of_lt_order d (lt_of_lt_of_le (by exact_mod_cast hd) hD3_ord)
  have hQ_ne : Q ≠ 0 := fun hQz => hD3_ne (by rw [hQ, hQz, mul_zero])
  have hQ_deg : Q.natDegree ≤ 3 * n + 3 - N := by
    have hmul : D3.natDegree = N + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul (pow_ne_zero N Polynomial.X_ne_zero) hQ_ne, Polynomial.natDegree_X_pow]
    omega
  have hex_t : ∃ t ≤ Q.natDegree, (T_op^[t] D3).eval r ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hdiv_D3 := pow_X_sub_C_dvd_of_iterate_T_eval_eq_zero hr (Q.natDegree + 1) D3 fun t ht =>
      hnone t (by omega)
    have hdiv_Q := pow_X_sub_C_dvd_of_dvd_X_pow_mul hr N (Q.natDegree + 1) Q (hQ ▸ hdiv_D3)
    have hle_deg := Polynomial.natDegree_le_of_dvd hdiv_Q hQ_ne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle_deg; omega
  obtain ⟨t, ht_le, ht_nz⟩ := hex_t
  obtain ⟨k', hk'le, hk'nz⟩ := exists_det3_eval_ne_zero_of_iterate_T v r t ![0, 1, 2]
    (by simpa [D3] using ht_nz)
  refine ⟨k', fun i => by have hi := hk'le i; fin_cases i <;> dsimp at hi ⊢ <;> omega, ?_⟩
  have hmat : Matrix.det (Matrix.of fun i j : Fin 3 => Polynomial.eval r ((besselStep^[k' i] v) j)) =
      (det3 (besselStep^[k' 0] v) (besselStep^[k' 1] v) (besselStep^[k' 2] v)).eval r := by
    rw [Matrix.det_fin_three, det3_eq]
    simp only [Matrix.of_apply, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul]
  exact hmat.symm ▸ hk'nz

/- ## Part 2: Real Power Series Evaluation Bridge -/

private def J0Real (x : ℝ) : ℝ := u 0 ((x / 2) ^ 2)

private def J0DerivReal (x : ℝ) : ℝ := -(x / 2) * u 1 ((x / 2) ^ 2)

private lemma besselJ0_ofReal_eq (x : ℝ) :
    Complex.besselJ 0 (x : ℂ) = ((J0Real x : ℝ) : ℂ) := by
  simpa [J0Real] using besselJ_nat_real_eq 0 x

private lemma besselJ1_ofReal_eq (x : ℝ) :
    Complex.besselJ 1 (x : ℂ) = ((-J0DerivReal x : ℝ) : ℂ) := by
  have h := besselJ_nat_real_eq 1 x
  simp only [Nat.cast_one, pow_one] at h
  rw [h]; congr 1; simp [J0DerivReal]

private lemma besselJ0_rat_eq (r : ℚ) :
    Complex.besselJ 0 (r : ℂ) = ((J0Real (r : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_ratCast r]; exact besselJ0_ofReal_eq (r : ℝ)

private lemma besselJ1_rat_eq (r : ℚ) :
    Complex.besselJ 1 (r : ℂ) = ((-J0DerivReal (r : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_ratCast r]; exact besselJ1_ofReal_eq (r : ℝ)

private def evalPS (f : PowerSeries ℚ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((PowerSeries.coeff n f : ℚ) : ℝ) * x ^ n

private def AbsSummablePS (f : PowerSeries ℚ) (x : ℝ) : Prop :=
  Summable (fun n : ℕ => |((PowerSeries.coeff n f : ℚ) : ℝ) * x ^ n|)

private lemma two_mul_factorial_le (k : ℕ) : (2 * k).factorial ≤ 4 ^ k * k.factorial ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ]
    calc (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial)
        = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by ring
      _ ≤ (4 * (k + 1) ^ 2) * (4 ^ k * k.factorial ^ 2) := Nat.mul_le_mul (by nlinarith) ih
      _ = 4 ^ k * 4 * ((k + 1) * k.factorial) ^ 2 := by ring

private lemma absSummablePS_besselJ0PS (x : ℝ) : AbsSummablePS besselJ0PS x := by
  refine (Real.summable_pow_div_factorial |x|).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  by_cases hn : Even n
  · rcases hn with ⟨k, hk⟩
    have hn_even : Even n := ⟨k, hk⟩
    simp only [besselJ0PS, PowerSeries.coeff_mk, hn_even, ↓reduceIte, show n / 2 = k by omega]
    push_cast
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2),
      div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : ((n.factorial : ℕ) : ℝ) ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := by
      exact_mod_cast (show n = 2 * k by omega) ▸ two_mul_factorial_le k
    exact mul_le_mul_of_nonneg_left hfac (pow_nonneg (abs_nonneg x) n)
  · simp only [besselJ0PS, PowerSeries.coeff_mk, hn, ↓reduceIte, Rat.cast_zero, zero_mul, abs_zero]
    positivity

private lemma absSummablePS_deriv_besselJ0PS (x : ℝ) :
    AbsSummablePS (PowerSeries.derivative besselJ0PS) x := by
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else |x| * (|x| ^ (n - 1) / ((n - 1).factorial : ℝ))
  have hg_summ : Summable g := by
    rw [← summable_nat_add_iff 1]
    simpa [g] using (Real.summable_pow_div_factorial |x|).mul_left |x|
  refine hg_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rw [PowerSeries.coeff_derivative]
  by_cases hn1 : Even (n + 1)
  · rcases hn1 with ⟨k, hk⟩
    have hn1_even : Even (n + 1) := ⟨k, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hn_eq : n = 2 * m + 1 := by omega
    simp only [besselJ0PS, PowerSeries.coeff_mk, hn1_even, ↓reduceIte, show (n + 1) / 2 = m + 1 by omega]
    have hcoeff_eq : ((((-1 : ℚ) ^ (m + 1) / (4 ^ (m + 1) * ((m + 1).factorial : ℚ) ^ 2)) *
        ((n : ℚ) + 1) : ℚ) : ℝ) =
        (-1 : ℝ) ^ (m + 1) / (2 * (4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
      have hn_cast : (n : ℝ) + 1 = 2 * ((m : ℝ) + 1) := by exact_mod_cast (by omega : n + 1 = 2 * (m + 1))
      have hfac_cast : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      push_cast; rw [hn_cast, pow_succ (4 : ℝ) m]
      calc ((-1 : ℝ) ^ (m + 1) / (4 ^ m * 4 * ((m + 1).factorial : ℝ) ^ 2)) * (2 * ((m : ℝ) + 1))
          = ((-1 : ℝ) ^ (m + 1) * (2 * ((m : ℝ) + 1))) /
              (4 ^ m * 4 * (((m : ℝ) + 1) * (m.factorial : ℝ)) * ((m + 1).factorial : ℝ)) := by rw [hfac_cast]; ring
        _ = (-1 : ℝ) ^ (m + 1) / (2 * (4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [hcoeff_eq, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)),
      abs_pow, show g n = |x| * (|x| ^ (2 * m) / ((2 * m).factorial : ℝ)) by simp [g, hn_eq],
      hn_eq, pow_succ' |x| (2 * m)]
    have hfac : ((2 * m).factorial : ℝ) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 := by
      exact_mod_cast two_mul_factorial_le m
    have hm_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hden : ((2 * m).factorial : ℝ) ≤ 2 * (4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by
      calc ((2 * m).factorial : ℝ) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 := hfac
        _ ≤ (4 : ℝ) ^ m * ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by rw [sq]; gcongr
        _ ≤ 2 * ((4 : ℝ) ^ m * ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))) := by linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ m * ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) by positivity]
        _ = 2 * (4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by ring
    have hinv := one_div_le_one_div_of_le (by exact_mod_cast Nat.factorial_pos (2 * m)) hden
    have hmul : (1 / (2 * (4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) * (|x| * |x| ^ (2 * m)) ≤
        (1 / ((2 * m).factorial : ℝ)) * (|x| * |x| ^ (2 * m)) := by gcongr
    linarith [show (1 / ((2 * m).factorial : ℝ)) * (|x| * |x| ^ (2 * m)) = |x| * (|x| ^ (2 * m) / ((2 * m).factorial : ℝ)) by ring]
  · simp only [besselJ0PS, PowerSeries.coeff_mk, hn1, ↓reduceIte, zero_mul, Rat.cast_zero, abs_zero]
    dsimp [g]; split_ifs <;> positivity

private lemma evalPS_besselJ0PS (x : ℝ) : evalPS besselJ0PS x = J0Real x := by
  unfold evalPS J0Real u
  have hsupp : Function.support (fun n : ℕ => ((PowerSeries.coeff n besselJ0PS : ℚ) : ℝ) * x ^ n) ⊆
      Set.range (fun k : ℕ => 2 * k) := fun n hn => by
    by_contra hnot
    exact hn (by simp [besselJ0PS, show ¬ Even n by rintro ⟨k, hk⟩; exact hnot ⟨k, (by dsimp; omega)⟩])
  rw [← (Function.Injective.tsum_eq (fun a b (h : 2 * a = 2 * b) => by omega) hsupp)]
  refine tsum_congr fun k => ?_
  have hev : Even (2 * k) := ⟨k, by omega⟩
  simp only [besselJ0PS, PowerSeries.coeff_mk, hev, ↓reduceIte, show (2 * k) / 2 = k by omega, Nat.zero_add]
  push_cast; rw [show -((x / 2) ^ 2) = (-1 : ℝ) * (x ^ 2) / 4 by ring, mul_div_assoc, mul_pow, div_pow, pow_mul x 2 k]; ring

private lemma evalPS_deriv_besselJ0PS (x : ℝ) :
    evalPS (PowerSeries.derivative besselJ0PS) x = J0DerivReal x := by
  unfold evalPS J0DerivReal u
  have hsupp : Function.support (fun n : ℕ =>
      ((PowerSeries.coeff n (PowerSeries.derivative besselJ0PS) : ℚ) : ℝ) * x ^ n) ⊆
      Set.range (fun k : ℕ => 2 * k + 1) := fun n hn => by
    by_contra hnot
    exact hn (by simp [PowerSeries.coeff_derivative, besselJ0PS,
      show ¬ Even (n + 1) by rintro ⟨k, hk⟩; exact hnot ⟨k - 1, (by dsimp; omega)⟩])
  rw [← (Function.Injective.tsum_eq (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega) hsupp), ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
  rw [PowerSeries.coeff_derivative]
  simp only [besselJ0PS, PowerSeries.coeff_mk, hev, ↓reduceIte, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have hfac_cast : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h4 : ((4 : ℝ) ^ k) ≠ 0 := by positivity
  push_cast
  rw [show (2 * (k : ℝ) + 1 + 1) = 2 * ((k : ℝ) + 1) by ring,
    show -((x / 2) ^ 2) = (-1 : ℝ) * (x ^ 2) / 4 by ring, mul_div_assoc, mul_pow, div_pow,
    pow_succ (-1 : ℝ) k, pow_succ (4 : ℝ) k, pow_succ' x (2 * k), pow_mul x 2 k,
    show (1 + k : ℕ) = k + 1 by omega, hfac_cast]
  field_simp [hk_ne, hkf_ne, h4]; ring

private lemma absSummablePS_one (x : ℝ) : AbsSummablePS 1 x :=
  summable_of_ne_finset_zero (s := {0}) fun n hn => by
    simp [PowerSeries.coeff_one, show n ≠ 0 by simpa using hn]

private lemma evalPS_one (x : ℝ) : evalPS 1 x = 1 :=
  (evalPS.eq_def 1 x ▸ tsum_eq_single 0 fun n hn => by simp [PowerSeries.coeff_one, hn]).trans
    (by simp [PowerSeries.coeff_one])

private lemma absSummablePS_add {f g : PowerSeries ℚ} {x : ℝ}
    (hf : AbsSummablePS f x) (hg : AbsSummablePS g x) : AbsSummablePS (f + g) x :=
  (hf.add hg).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
    rw [map_add, Rat.cast_add, add_mul]; exact abs_add_le _ _

private lemma evalPS_add {f g : PowerSeries ℚ} {x : ℝ}
    (hf : AbsSummablePS f x) (hg : AbsSummablePS g x) : evalPS (f + g) x = evalPS f x + evalPS g x := by
  unfold evalPS; rw [← (Summable.of_abs hf).tsum_add (Summable.of_abs hg)]
  exact tsum_congr fun n => by rw [map_add, Rat.cast_add, add_mul]

private lemma absSummablePS_C_mul (c : ℚ) {f : PowerSeries ℚ} {x : ℝ}
    (hf : AbsSummablePS f x) : AbsSummablePS (PowerSeries.C c * f) x := by
  have h : (fun n : ℕ => |((PowerSeries.coeff n (PowerSeries.C c * f) : ℚ) : ℝ) * x ^ n|) =
      (fun n : ℕ => |(c : ℝ)| * |((PowerSeries.coeff n f : ℚ) : ℝ) * x ^ n|) := by
    ext n; rw [PowerSeries.coeff_C_mul, Rat.cast_mul, mul_assoc, abs_mul]
  rw [AbsSummablePS, h]; exact hf.mul_left _

private lemma evalPS_C_mul (c : ℚ) (f : PowerSeries ℚ) (x : ℝ) :
    evalPS (PowerSeries.C c * f) x = (c : ℝ) * evalPS f x := by
  unfold evalPS
  have h : (fun n : ℕ => ((PowerSeries.coeff n (PowerSeries.C c * f) : ℚ) : ℝ) * x ^ n) =
      (fun n : ℕ => (c : ℝ) * (((PowerSeries.coeff n f : ℚ) : ℝ) * x ^ n)) := by
    ext n; rw [PowerSeries.coeff_C_mul, Rat.cast_mul, mul_assoc]
  rw [h, tsum_mul_left]

private lemma absSummablePS_X_mul {f : PowerSeries ℚ} {x : ℝ}
    (hf : AbsSummablePS f x) : AbsSummablePS (PowerSeries.X * f) x := by
  rw [AbsSummablePS, ← summable_nat_add_iff 1]
  have h : (fun n : ℕ => |((PowerSeries.coeff (n + 1) (PowerSeries.X * f) : ℚ) : ℝ) * x ^ (n + 1)|) =
      (fun n : ℕ => |x| * |((PowerSeries.coeff n f : ℚ) : ℝ) * x ^ n|) := by
    ext n; rw [PowerSeries.coeff_succ_X_mul, pow_succ', ← mul_assoc,
      mul_comm ((PowerSeries.coeff n f : ℚ) : ℝ) x, mul_assoc, abs_mul]
  rw [h]; exact hf.mul_left _

private lemma evalPS_X_mul {f : PowerSeries ℚ} {x : ℝ} (hf : AbsSummablePS f x) :
    evalPS (PowerSeries.X * f) x = x * evalPS f x := by
  have hsumm := Summable.of_abs (absSummablePS_X_mul hf)
  unfold evalPS
  rw [hsumm.tsum_eq_zero_add, PowerSeries.coeff_zero_X_mul, Rat.cast_zero, zero_mul, zero_add]
  have h : (fun n : ℕ => ((PowerSeries.coeff (n + 1) (PowerSeries.X * f) : ℚ) : ℝ) * x ^ (n + 1)) =
      (fun n : ℕ => x * (((PowerSeries.coeff n f : ℚ) : ℝ) * x ^ n)) := by
    ext n; rw [PowerSeries.coeff_succ_X_mul, pow_succ']; ring
  rw [h, tsum_mul_left]

private lemma absSummablePS_poly_mul (p : Polynomial ℚ) {f : PowerSeries ℚ} {x : ℝ}
    (hf : AbsSummablePS f x) : AbsSummablePS ((p : PowerSeries ℚ) * f) x := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C]; exact absSummablePS_C_mul a hf
  | add p q hp hq => rw [Polynomial.coe_add, add_mul]; exact absSummablePS_add hp hq
  | monomial n a ih =>
    rw [show ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℚ) : PowerSeries ℚ) * f =
      PowerSeries.X * (((Polynomial.C a * Polynomial.X ^ n : Polynomial ℚ) : PowerSeries ℚ) * f) by push_cast; ring]
    exact absSummablePS_X_mul ih

private lemma evalPS_poly_mul (p : Polynomial ℚ) (r : ℚ) {f : PowerSeries ℚ}
    (hf : AbsSummablePS f (r : ℝ)) :
    evalPS ((p : PowerSeries ℚ) * f) (r : ℝ) = ((Polynomial.eval r p : ℚ) : ℝ) * evalPS f (r : ℝ) := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C, evalPS_C_mul a f (r : ℝ), Polynomial.eval_C]
  | add p q hp hq =>
    rw [Polynomial.coe_add, add_mul, evalPS_add (absSummablePS_poly_mul p hf) (absSummablePS_poly_mul q hf),
      hp, hq, Polynomial.eval_add, Rat.cast_add, add_mul]
  | monomial n a ih =>
    rw [show ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℚ) : PowerSeries ℚ) * f =
      PowerSeries.X * (((Polynomial.C a * Polynomial.X ^ n : Polynomial ℚ) : PowerSeries ℚ) * f) by push_cast; ring,
      evalPS_X_mul (absSummablePS_poly_mul _ hf), ih]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Rat.cast_mul, Rat.cast_pow, pow_succ]; ring

private lemma coeff_iterate_Dps (f : PowerSeries ℚ) (k t : ℕ) :
    PowerSeries.coeff t (Dps^[k] f) = (t : ℚ) ^ k * PowerSeries.coeff t f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (Dps f)]
    cases t with
    | zero => simp [Dps, PowerSeries.coeff_zero_X_mul]
    | succ m => rw [Dps, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, pow_succ]; push_cast; ring

private lemma iterate_Dps_linForm (v : Fin 3 → Polynomial ℚ) (k : ℕ) :
    Dps^[k] ((v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
        (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS) =
      ((besselStep^[k] v) 0 : PowerSeries ℚ) + ((besselStep^[k] v) 1 : PowerSeries ℚ) * besselJ0PS +
        ((besselStep^[k] v) 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Dps_linForm, Function.iterate_succ_apply']; rfl

private lemma evalPS_iterate_Dps_linForm (v : Fin 3 → Polynomial ℚ) (k : ℕ) (r : ℚ) :
    let R0 : PowerSeries ℚ := (v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
      (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS
    AbsSummablePS (Dps^[k] R0) (r : ℝ) ∧
      evalPS (Dps^[k] R0) (r : ℝ) =
        ((Polynomial.eval r ((besselStep^[k] v) 0) : ℚ) : ℝ) +
          ((Polynomial.eval r ((besselStep^[k] v) 1) : ℚ) : ℝ) * J0Real (r : ℝ) +
          ((Polynomial.eval r ((besselStep^[k] v) 2) : ℚ) : ℝ) * J0DerivReal (r : ℝ) := by
  intro R0; rw [iterate_Dps_linForm v k]
  set p0 := (besselStep^[k] v) 0; set p1 := (besselStep^[k] v) 1; set p2 := (besselStep^[k] v) 2
  have hs0' : AbsSummablePS (p0 : PowerSeries ℚ) (r : ℝ) := by
    simpa only [mul_one] using absSummablePS_poly_mul p0 (absSummablePS_one (r : ℝ))
  have hs1 := absSummablePS_poly_mul p1 (absSummablePS_besselJ0PS (r : ℝ))
  have hs2 := absSummablePS_poly_mul p2 (absSummablePS_deriv_besselJ0PS (r : ℝ))
  refine ⟨absSummablePS_add (absSummablePS_add hs0' hs1) hs2, ?_⟩
  rw [evalPS_add (absSummablePS_add hs0' hs1) hs2, evalPS_add hs0' hs1]
  have he0 : evalPS (p0 : PowerSeries ℚ) (r : ℝ) = ((Polynomial.eval r p0 : ℚ) : ℝ) := by
    have h := evalPS_poly_mul p0 r (absSummablePS_one (r : ℝ)); rwa [mul_one, evalPS_one, mul_one] at h
  rw [he0, evalPS_poly_mul p1 r (absSummablePS_besselJ0PS (r : ℝ)), evalPS_besselJ0PS,
    evalPS_poly_mul p2 r (absSummablePS_deriv_besselJ0PS (r : ℝ)), evalPS_deriv_besselJ0PS]

/- ## Part 3: Integer Steps, Factorial-Divided Siegel Matrix, and Linear Independence -/

private def besselStepZ (v : Fin 3 → Polynomial ℤ) : Fin 3 → Polynomial ℤ :=
  fun j => if j = 0 then Polynomial.X * (v 0).derivative
    else if j = 1 then Polynomial.X * (v 1).derivative - Polynomial.X * (v 2)
    else Polynomial.X * (v 2).derivative + Polynomial.X * (v 1) - v 2

private lemma besselStepZ_0 (u : Fin 3 → Polynomial ℤ) : besselStepZ u 0 = Polynomial.X * (u 0).derivative := by simp [besselStepZ]
private lemma besselStepZ_1 (u : Fin 3 → Polynomial ℤ) : besselStepZ u 1 = Polynomial.X * (u 1).derivative - Polynomial.X * (u 2) := by simp [besselStepZ]
private lemma besselStepZ_2 (u : Fin 3 → Polynomial ℤ) : besselStepZ u 2 = Polynomial.X * (u 2).derivative + Polynomial.X * (u 1) - u 2 := by simp [besselStepZ]

private lemma besselStepZ_map_rat (u : Fin 3 → Polynomial ℤ) (k : ℕ) (j : Fin 3) :
    ((besselStepZ^[k] u) j).map (Int.castRingHom ℚ) =
      (besselStep^[k] (fun i => (u i).map (Int.castRingHom ℚ))) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h0 := ih 0; have h1 := ih 1; have h2 := ih 2
    fin_cases j
    · change (besselStepZ (besselStepZ^[k] u) 0).map _ = besselStep _ 0
      rw [besselStepZ_0, besselStep_0, Polynomial.map_mul, Polynomial.map_X,
        ← Polynomial.derivative_map, h0]
    · change (besselStepZ (besselStepZ^[k] u) 1).map _ = besselStep _ 1
      rw [besselStepZ_1, besselStep_1, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_X, ← Polynomial.derivative_map, h1, h2]
    · change (besselStepZ (besselStepZ^[k] u) 2).map _ = besselStep _ 2
      rw [besselStepZ_2, besselStep_2, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_X, ← Polynomial.derivative_map, h1, h2]

private lemma natDegree_X_mul_deriv_le (p : Polynomial ℤ) :
    (Polynomial.X * p.derivative).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  cases k with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma abs_coeff_X_mul_deriv_le {p : Polynomial ℤ} {d : ℕ} {U : ℤ}
    (hdeg : p.natDegree ≤ d) (hU : 0 ≤ U) (hcoeff : ∀ l, |p.coeff l| ≤ U) (l : ℕ) :
    |(Polynomial.X * p.derivative).coeff l| ≤ (d : ℤ) * U := by
  cases l with
  | zero => rw [Polynomial.coeff_X_mul_zero, abs_zero]; exact mul_nonneg (Int.natCast_nonneg d) hU
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    by_cases hm : d < m + 1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hm), zero_mul, abs_zero]
      exact mul_nonneg (Int.natCast_nonneg d) hU
    · rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (m : ℤ) + 1)]
      calc |p.coeff (m + 1)| * ((m : ℤ) + 1) ≤ U * (d : ℤ) :=
            mul_le_mul (hcoeff (m + 1)) (by exact_mod_cast (by omega : m + 1 ≤ d)) (by omega) hU
        _ = (d : ℤ) * U := mul_comm _ _

private lemma besselStepZ_deg_and_coeff_bound (u : Fin 3 → Polynomial ℤ) (d : ℕ) (U : ℤ)
    (hU : 0 ≤ U) (hdeg : ∀ j, (u j).natDegree ≤ d) (hcoeff : ∀ j l, |(u j).coeff l| ≤ U) :
    ∀ k : ℕ, (∀ j, ((besselStepZ^[k] u) j).natDegree ≤ d + k) ∧
      (∀ j l, |((besselStepZ^[k] u) j).coeff l| ≤ ((d + k + 2 : ℕ) : ℤ) ^ k * U) := by
  intro k
  induction k with
  | zero => simpa using ⟨hdeg, hcoeff⟩
  | succ k ih =>
    obtain ⟨ih_deg, ih_coeff⟩ := ih
    let Uk : ℤ := ((d + k + 2 : ℕ) : ℤ) ^ k * U
    have hUk : 0 ≤ Uk := mul_nonneg (pow_nonneg (Int.natCast_nonneg _) k) hU
    have hdeg_X : (Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := Polynomial.natDegree_X_le
    refine ⟨fun j => ?_, fun j l => ?_⟩
    · rw [Function.iterate_succ_apply']
      fin_cases j
      · change (besselStepZ (besselStepZ^[k] u) 0).natDegree ≤ d + (k + 1)
        rw [besselStepZ_0]; exact (natDegree_X_mul_deriv_le _).trans (by have := ih_deg 0; omega)
      · change (besselStepZ (besselStepZ^[k] u) 1).natDegree ≤ d + (k + 1)
        rw [besselStepZ_1]; refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_X_mul_deriv_le _).trans (by have := ih_deg 1; omega)
        · have := ih_deg 2; exact Polynomial.natDegree_mul_le.trans (by omega)
      · change (besselStepZ (besselStepZ^[k] u) 2).natDegree ≤ d + (k + 1)
        rw [besselStepZ_2]; refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by have := ih_deg 2; omega))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_X_mul_deriv_le _).trans (by have := ih_deg 2; omega)
        · have := ih_deg 1; exact Polynomial.natDegree_mul_le.trans (by omega)
    · rw [Function.iterate_succ_apply']
      have hpow_le : Uk ≤ ((d + (k + 1) + 2 : ℕ) : ℤ) ^ k * U :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Int.natCast_nonneg _)
          (by exact_mod_cast (by omega : d + k + 2 ≤ d + (k + 1) + 2)) k) hU
      have hmul_Uk : ∀ m : ℕ, m ≤ d + k + 3 →
          (m : ℤ) * Uk ≤ ((d + (k + 1) + 2 : ℕ) : ℤ) ^ (k + 1) * U := fun m hm =>
        calc (m : ℤ) * Uk ≤ ((d + (k + 1) + 2 : ℕ) : ℤ) * Uk :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ d + (k + 1) + 2)) hUk
          _ ≤ ((d + (k + 1) + 2 : ℕ) : ℤ) * (((d + (k + 1) + 2 : ℕ) : ℤ) ^ k * U) :=
              mul_le_mul_of_nonneg_left hpow_le (Int.natCast_nonneg _)
          _ = ((d + (k + 1) + 2 : ℕ) : ℤ) ^ (k + 1) * U := by rw [pow_succ']; ring
      have hX_le : ∀ (q : Polynomial ℤ), (∀ l', |q.coeff l'| ≤ Uk) → |(Polynomial.X * q).coeff l| ≤ Uk :=
        fun q hq => by cases l with | zero => simp [hUk] | succ m' => rw [Polynomial.coeff_X_mul]; exact hq m'
      fin_cases j
      · change |(besselStepZ (besselStepZ^[k] u) 0).coeff l| ≤ _
        rw [besselStepZ_0]; exact (abs_coeff_X_mul_deriv_le (ih_deg 0) hUk (ih_coeff 0) l).trans (hmul_Uk (d + k) (by omega))
      · change |(besselStepZ (besselStepZ^[k] u) 1).coeff l| ≤ _
        rw [besselStepZ_1, Polynomial.coeff_sub]
        set a := (Polynomial.X * (besselStepZ^[k] u 1).derivative).coeff l
        set b := (Polynomial.X * besselStepZ^[k] u 2).coeff l
        have hbd : |a| + |b| ≤ ((d + k + 1 : ℕ) : ℤ) * Uk :=
          (add_le_add (abs_coeff_X_mul_deriv_le (ih_deg 1) hUk (ih_coeff 1) l)
            (hX_le _ (ih_coeff 2))).trans_eq (by push_cast; ring)
        exact (abs_sub a b).trans (hbd.trans (hmul_Uk (d + k + 1) (by omega)))
      · change |(besselStepZ (besselStepZ^[k] u) 2).coeff l| ≤ _
        rw [besselStepZ_2, Polynomial.coeff_sub, Polynomial.coeff_add]
        set a := (Polynomial.X * (besselStepZ^[k] u 2).derivative).coeff l
        set b := (Polynomial.X * besselStepZ^[k] u 1).coeff l
        set c := (besselStepZ^[k] u 2).coeff l
        have hc : |c| ≤ Uk := ih_coeff 2 l
        have hbd : |a| + |b| + |c| ≤ ((d + k + 2 : ℕ) : ℤ) * Uk :=
          (add_le_add (add_le_add (abs_coeff_X_mul_deriv_le (ih_deg 2) hUk (ih_coeff 2) l)
            (hX_le _ (ih_coeff 1))) hc).trans_eq (by push_cast; ring)
        exact ((abs_sub (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)).trans
          (hbd.trans (hmul_Uk (d + k + 2) (by omega)))

private lemma rat_den_pow_mul_eval_int (P : Polynomial ℤ) (r : ℚ) (D : ℕ) (hdeg : P.natDegree ≤ D) :
    ∃ z : ℤ, (r.den : ℚ) ^ D * Polynomial.eval r (P.map (Int.castRingHom ℚ)) = (z : ℚ) := by
  have hlt : (P.map (Int.castRingHom ℚ)).natDegree < D + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hdeg) (Nat.lt_succ_self D)
  rw [Polynomial.eval_eq_sum_range' hlt, Finset.mul_sum]
  refine ⟨∑ l ∈ Finset.range (D + 1), P.coeff l * r.num ^ l * (r.den : ℤ) ^ (D - l), ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl_le : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hnum_eq : (r.den : ℚ) * r = (r.num : ℚ) := by
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have := (Rat.num_div_den r).symm
    field_simp [hden_ne] at this ⊢; linarith [this]
  have hpow : (r.den : ℚ) ^ D = (r.den : ℚ) ^ (D - l) * (r.den : ℚ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl_le]
  rw [Polynomial.coeff_map, eq_intCast, hpow]
  calc ((r.den : ℚ) ^ (D - l) * (r.den : ℚ) ^ l) * ((P.coeff l : ℚ) * r ^ l)
      = (P.coeff l : ℚ) * ((r.den : ℚ) * r) ^ l * (r.den : ℚ) ^ (D - l) := by rw [mul_pow]; ring
    _ = (P.coeff l : ℚ) * (r.num : ℚ) ^ l * (r.den : ℚ) ^ (D - l) := by rw [hnum_eq]

private lemma abs_eval_map_le (P : Polynomial ℤ) (r : ℚ) (D : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hdeg : P.natDegree ≤ D) (hcoeff : ∀ l, |(P.coeff l : ℝ)| ≤ M) :
    |((Polynomial.eval r (P.map (Int.castRingHom ℚ)) : ℚ) : ℝ)| ≤
      ((D : ℝ) + 1) * (max 1 |(r : ℝ)|) ^ D * M := by
  have hlt : (P.map (Int.castRingHom ℚ)).natDegree < D + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hdeg) (Nat.lt_succ_self D)
  rw [Polynomial.eval_eq_sum_range' hlt]; push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l ∈ Finset.range (D + 1), |(((P.map (Int.castRingHom ℚ)).coeff l : ℚ) : ℝ) * (r : ℝ) ^ l|
      ≤ ∑ _l ∈ Finset.range (D + 1), (max 1 |(r : ℝ)|) ^ D * M := Finset.sum_le_sum fun l hl => by
        have hl_le : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [Polynomial.coeff_map, eq_intCast, Rat.cast_intCast, abs_mul, abs_pow]
        have hpow : |(r : ℝ)| ^ l ≤ (max 1 |(r : ℝ)|) ^ D :=
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) l).trans (pow_le_pow_right₀ (le_max_left _ _) hl_le)
        exact (mul_le_mul (hcoeff l) hpow (by positivity) hM).trans_eq (mul_comm _ _)
    _ = ((D : ℝ) + 1) * (max 1 |(r : ℝ)|) ^ D * M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private def siegelEntry (t : ℕ) (i : Fin 3) (j : ℕ) : ℤ :=
  if j ≤ t then
    if i = 0 then if j = t then (2 : ℤ) ^ t else 0
    else if i = 1 then
      if Even (t - j) then
        (-1 : ℤ) ^ ((t - j) / 2) * (2 : ℤ) ^ j * (Nat.choose t j : ℤ) * (Nat.choose (t - j) ((t - j) / 2) : ℤ)
      else 0
    else if Odd (t - j) then
      -((-1 : ℤ) ^ ((t - j) / 2)) * (2 : ℤ) ^ j * (Nat.choose t j : ℤ) * (Nat.choose (t - j) ((t - j) / 2) : ℤ)
    else 0
  else 0

private lemma abs_siegelEntry_le (t : ℕ) (i : Fin 3) (j : ℕ) :
    |siegelEntry t i j| ≤ ((4 ^ t : ℕ) : ℤ) := by
  have hnat_bd : ∀ j ≤ t, 2 ^ j * t.choose j * (t - j).choose ((t - j) / 2) ≤ 4 ^ t := fun j hj =>
    calc 2 ^ j * t.choose j * (t - j).choose ((t - j) / 2)
        ≤ 2 ^ j * 2 ^ t * 2 ^ (t - j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow t j)) (Nat.choose_le_two_pow (t - j) ((t - j) / 2))
      _ = 2 ^ (j + t + (t - j)) := by rw [pow_add, pow_add]
      _ = 4 ^ t := by rw [show j + t + (t - j) = 2 * t by omega, pow_mul]; norm_num
  dsimp [siegelEntry]
  split_ifs with hj h0 hjt hev hodd
  · rw [abs_pow, show |(2 : ℤ)| = 2 by decide]; exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 4) t
  · simp
  · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, show |(2 : ℤ)| = 2 by decide, Int.abs_natCast, Int.abs_natCast]
    exact_mod_cast hnat_bd j hj
  · simp
  · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, show |(2 : ℤ)| = 2 by decide, Int.abs_natCast, Int.abs_natCast]
    exact_mod_cast hnat_bd j hj
  · simp
  · simp

private noncomputable def besselFPS (i : Fin 3) : PowerSeries ℚ :=
  if i = 0 then 1 else if i = 1 then besselJ0PS else PowerSeries.derivative besselJ0PS

private lemma siegelEntry_mul_coeff (t : ℕ) (i : Fin 3) {j : ℕ} (hj : j ≤ t) :
    (2 : ℚ) ^ t * (t.factorial : ℚ) * ((1 / (j.factorial : ℚ)) * PowerSeries.coeff (t - j) (besselFPS i)) =
      (siegelEntry t i j : ℚ) := by
  have hjf_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hbinom : (t.factorial : ℚ) = (t.choose j : ℚ) * (j.factorial : ℚ) * ((t - j).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm
  fin_cases i
  · dsimp [besselFPS, siegelEntry]; simp only [hj, ↓reduceIte]
    by_cases hjt : j = t
    · subst hjt; simp [PowerSeries.coeff_one, hjf_ne]
    · simp [hjt, show t - j ≠ 0 by omega, PowerSeries.coeff_one]
  · dsimp [besselFPS, siegelEntry]; simp only [hj, ↓reduceIte]
    by_cases hev : Even (t - j)
    · rcases hev with ⟨m, hm⟩
      have hev' : Even (t - j) := ⟨m, hm⟩
      have hdiv : (t - j) / 2 = m := by omega
      have hbinom2 : ((t - j).factorial : ℚ) = ((t - j).choose m : ℚ) * (m.factorial : ℚ) ^ 2 := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ t - j)
        rw [show t - j - m = m by omega] at h
        exact_mod_cast (show (t - j).factorial = (t - j).choose m * m.factorial ^ 2 by rw [← h, sq]; ring)
      have hpow2 : (2 : ℚ) ^ t = (2 : ℚ) ^ j * (4 : ℚ) ^ m := by
        rw [show t = j + 2 * m by omega, pow_add,
          show (4 : ℚ) ^ m = (2 : ℚ) ^ (2 * m) by rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]]
      have hmf_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h4m_ne : (4 : ℚ) ^ m ≠ 0 := by positivity
      simp only [hev', ↓reduceIte, hdiv]
      change (2 : ℚ) ^ t * (t.factorial : ℚ) * ((1 / (j.factorial : ℚ)) * PowerSeries.coeff (t - j) besselJ0PS) = _
      simp only [besselJ0PS, PowerSeries.coeff_mk, hev', ↓reduceIte, hdiv]
      rw [hbinom, hbinom2, hpow2]; push_cast; field_simp [hjf_ne, hmf_ne, h4m_ne]
    · simp [besselJ0PS, hev]
  · dsimp [besselFPS, siegelEntry]; simp only [hj, ↓reduceIte]
    change (2 : ℚ) ^ t * (t.factorial : ℚ) *
        ((1 / (j.factorial : ℚ)) * PowerSeries.coeff (t - j) (PowerSeries.derivative besselJ0PS)) = _
    rw [PowerSeries.coeff_derivative]
    by_cases hodd : Odd (t - j)
    · obtain ⟨m, hm⟩ := hodd
      have hodd' : Odd (t - j) := ⟨m, hm⟩
      have hev1 : Even (t - j + 1) := ⟨m + 1, by omega⟩
      have hdiv0 : (t - j) / 2 = m := by omega
      have hbinom2 : ((t - j).factorial : ℚ) = ((t - j).choose m : ℚ) * (m.factorial : ℚ) * ((m + 1).factorial : ℚ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ t - j)
        rw [show t - j - m = m + 1 by omega] at h; exact_mod_cast h.symm
      have hpow2 : (2 : ℚ) ^ t = (2 : ℚ) ^ j * 2 * (4 : ℚ) ^ m := by
        rw [show t = j + (2 * m + 1) by omega, pow_add, pow_succ',
          show (4 : ℚ) ^ m = (2 : ℚ) ^ (2 * m) by rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]]; ring
      have hfac_succ : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hk_cast : ((t - j : ℕ) : ℚ) + 1 = 2 * ((m : ℚ) + 1) := by exact_mod_cast (by omega : t - j + 1 = 2 * (m + 1))
      have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hmf_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h4m_ne : (4 : ℚ) ^ m ≠ 0 := by positivity
      simp only [besselJ0PS, PowerSeries.coeff_mk, hev1, ↓reduceIte, show (t - j + 1) / 2 = m + 1 by omega, hodd', hdiv0]
      rw [hbinom, hbinom2, hpow2, hk_cast, hfac_succ, pow_succ (4 : ℚ) m]
      push_cast; field_simp [hjf_ne, hm1_ne, hmf_ne, h4m_ne]; ring
    · have hnot_even : ¬ Even (t - j + 1) := fun hev => hodd (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev))
      simp [besselJ0PS, hodd, hnot_even]

private lemma coeff_R0_eq (n : ℕ) (x : Fin 3 × Fin (n + 1) → ℤ) (t : ℕ) :
    let cx : Fin 3 → ℕ → ℤ := fun i l => if h : l < n + 1 then x (i, ⟨l, h⟩) else 0
    let vZ : Fin 3 → Polynomial ℤ := fun i =>
      ∑ l ∈ Finset.range (n + 1), Polynomial.C (((n.factorial / l.factorial : ℕ) : ℤ) * cx i l) * Polynomial.X ^ l
    let v : Fin 3 → Polynomial ℚ := fun i => (vZ i).map (Int.castRingHom ℚ)
    let R0 : PowerSeries ℚ := (v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
      (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS
    PowerSeries.coeff t R0 = ((n.factorial : ℚ) / ((2 : ℚ) ^ t * (t.factorial : ℚ))) *
        (∑ p : Fin 3 × Fin (n + 1), (siegelEntry t p.1 p.2.val : ℚ) * (x p : ℚ)) := by
  intro cx vZ v R0
  have hvZ_coeff : ∀ i l, (vZ i).coeff l =
      if l < n + 1 then ((n.factorial / l.factorial : ℕ) : ℤ) * cx i l else 0 := fun i l => by
    simp only [vZ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]; simp [Finset.mem_range]
  have hR0_sum : PowerSeries.coeff t R0 =
      ∑ i : Fin 3, PowerSeries.coeff t ((v i : PowerSeries ℚ) * besselFPS i) := by
    simp only [R0, Fin.sum_univ_three, besselFPS, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, map_add]
  rw [hR0_sum, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ((v i : PowerSeries ℚ)).coeff a * PowerSeries.coeff b (besselFPS i)), Finset.mul_sum]
  let g : ℕ → ℚ := fun l => if l ≤ t then ((v i : PowerSeries ℚ)).coeff l * PowerSeries.coeff (t - l) (besselFPS i) else 0
  have hL : ∑ l ∈ Finset.range (t + 1),
      ((v i : PowerSeries ℚ)).coeff l * PowerSeries.coeff (t - l) (besselFPS i) = ∑ l ∈ Finset.range (n + t + 2), g l := by
    rw [show ∑ l ∈ Finset.range (t + 1), ((v i : PowerSeries ℚ)).coeff l * PowerSeries.coeff (t - l) (besselFPS i) =
      ∑ l ∈ Finset.range (t + 1), g l from Finset.sum_congr rfl fun l hl => by simp [g, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)]]
    exact Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun l _ hl => by
      have hnot : ¬ l ≤ t := by have := Finset.mem_range.not.mp hl; omega
      simp [g, hnot]
  have hR : (∑ l : Fin (n + 1), ((n.factorial : ℚ) / ((2 : ℚ) ^ t * (t.factorial : ℚ))) *
        ((siegelEntry t i l.val : ℚ) * (x (i, l) : ℚ))) = ∑ l ∈ Finset.range (n + t + 2), g l := by
    have hfin : (∑ l : Fin (n + 1), ((n.factorial : ℚ) / ((2 : ℚ) ^ t * (t.factorial : ℚ))) *
        ((siegelEntry t i l.val : ℚ) * (x (i, l) : ℚ))) = ∑ l ∈ Finset.range (n + 1), g l := by
      rw [← Fin.sum_univ_eq_sum_range g (n + 1)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hln : l.val ≤ n := Nat.lt_succ_iff.mp l.isLt
      have hl_lt : l.val < n + 1 := l.isLt
      by_cases hlt : l.val ≤ t
      · simp only [g, hlt, ↓reduceIte, v, Polynomial.coeff_coe, Polynomial.coeff_map, eq_intCast,
          hvZ_coeff, hl_lt, cx, ↓reduceDIte, Int.cast_mul, Int.cast_natCast]
        have hdiv_eq : (((n.factorial / (l.val).factorial : ℕ) : ℚ)) = (n.factorial : ℚ) / ((l.val).factorial : ℚ) :=
          eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l.val))
            (by exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hln))
        have h2t_ne : (2 : ℚ) ^ t * (t.factorial : ℚ) ≠ 0 := by positivity
        rw [hdiv_eq, ← siegelEntry_mul_coeff t i hlt]; field_simp [h2t_ne]
      · simp [g, hlt, siegelEntry]
    rw [hfin]
    exact Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun l _ hl => by
      have hnot : ¬ l < n + 1 := by have := Finset.mem_range.not.mp hl; omega
      dsimp [g, v]; split_ifs
      · rw [Polynomial.coeff_coe, Polynomial.coeff_map, eq_intCast, hvZ_coeff, ite_eq_right_iff.mpr (fun h => absurd h hnot), Int.cast_zero, zero_mul]
      · rfl
  exact hL.trans hR.symm

private lemma pow_mul_sub_factorial_le (t k : ℕ) (ht : 2 * k ≤ t) :
    t ^ k * (t - k).factorial ≤ 2 ^ k * t.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hfac : (t - k).factorial = (t - k) * (t - (k + 1)).factorial := by
      rw [show t - k = (t - (k + 1)) + 1 by omega, Nat.factorial_succ]
    calc t ^ (k + 1) * (t - (k + 1)).factorial
        = t * (t ^ k * (t - (k + 1)).factorial) := by rw [pow_succ']; ring
      _ ≤ (2 * (t - k)) * (t ^ k * (t - (k + 1)).factorial) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (t ^ k * ((t - k) * (t - (k + 1)).factorial)) := by ring
      _ = 2 * (t ^ k * (t - k).factorial) := by rw [← hfac]
      _ ≤ 2 * (2 ^ k * t.factorial) := Nat.mul_le_mul_left 2 ih'
      _ = 2 ^ (k + 1) * t.factorial := by rw [pow_succ']; ring

private lemma factorial_mul_pow_le (M k : ℕ) : M.factorial * M ^ k ≤ (M + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, show M + (k + 1) = (M + k) + 1 by omega, Nat.factorial_succ,
      mul_comm (M.factorial * M ^ k) M]
    exact Nat.mul_le_mul (by omega) ih

private lemma exists_two_rows_det_ne_zero (M : Matrix (Fin 3) (Fin 3) ℚ) (hM : M.det ≠ 0)
    (w : Fin 3 → ℚ) (hw : ∃ j, w j ≠ 0) :
    ∃ i₁ i₂ : Fin 3, Matrix.det (Matrix.of ![w, M i₁, M i₂]) ≠ 0 := by
  let D : Fin 3 → ℚ := fun i =>
    if i = 0 then Matrix.det (Matrix.of ![w, M 1, M 2])
    else if i = 1 then Matrix.det (Matrix.of ![M 0, w, M 2])
    else Matrix.det (Matrix.of ![M 0, M 1, w])
  have hcramer_pt : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 →
      D 0 * M 0 j + D 1 * M 1 j + D 2 * M 2 j = w j * M.det := by
    rintro j (rfl | rfl | rfl) <;>
      · simp only [D, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hcramer : ∀ j : Fin 3, D 0 * M 0 j + D 1 * M 1 j + D 2 * M 2 j = w j * M.det :=
    fun j => hcramer_pt j (by fin_cases j <;> simp)
  obtain ⟨j, hj⟩ := hw
  have hnz : D 0 ≠ 0 ∨ D 1 ≠ 0 ∨ D 2 ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h := hcramer j
    rw [hnone.1, hnone.2.1, hnone.2.2, zero_mul, zero_mul, zero_mul, zero_add, zero_add] at h
    exact mul_ne_zero hj hM h.symm
  rcases hnz with h0 | h1 | h2
  · exact ⟨1, 2, h0⟩
  · refine ⟨0, 2, fun hz => h1 ?_⟩
    dsimp [D]; rw [Matrix.det_fin_three] at hz ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz ⊢; linear_combination -hz
  · refine ⟨0, 1, fun hz => h2 ?_⟩
    dsimp [D]; rw [Matrix.det_fin_three] at hz ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz ⊢; linear_combination hz

private lemma det_col_op_expand {w0 w1 w2 p10 p11 p12 p20 p21 p22 J0 J0p : ℝ}
    (hw : w0 + w1 * J0 + w2 * J0p = 0) :
    Matrix.det (Matrix.of ![![w0, w1, w2], ![p10, p11, p12], ![p20, p21, p22]]) =
      -(p10 + p11 * J0 + p12 * J0p) * (w1 * p22 - w2 * p21) +
        (p20 + p21 * J0 + p22 * J0p) * (w1 * p12 - w2 * p11) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  linear_combination (p11 * p22 - p12 * p21) * hw

private lemma sixteen_mul_le_pow (s : ℕ) (hs : 1 ≤ s) : 16 * s ≤ 16 ^ s := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ']; nlinarith [ih (by omega), Nat.one_le_pow (m + 1) 16 (by decide)]

private lemma thirty_mul_add_three_le_pow (s : ℕ) (hs : 1 ≤ s) : 30 * s + 3 ≤ 4 ^ (3 * s) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  induction m with
  | zero => norm_num
  | succ m ih => rw [show 3 * (m + 1 + 1) = 3 * (m + 1) + 3 by omega, pow_add]; nlinarith [ih (by omega)]

private lemma exists_siegel_Hbase :
    ∃ B0 : ℕ, 1 ≤ B0 ∧ ∀ s : ℕ, 1 ≤ s →
      let n := 10 * s
      let N := 29 * s
      let K_unk := 3 * (n + 1)
      let d_diff := K_unk - N
      (K_unk * 4 ^ N) ^ ((N + d_diff - 1) / d_diff) ≤ B0 ^ s := by
  refine ⟨(4 ^ 32) ^ 29, Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide)), fun s hs => ?_⟩
  intro n N K_unk d_diff
  have hd_pos : 0 < d_diff := by dsimp [d_diff, K_unk, n, N]; omega
  have he_le : (N + d_diff - 1) / d_diff ≤ 29 := by
    have hlt : N + d_diff - 1 < 30 * d_diff := by dsimp [N, d_diff, K_unk, n]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr hlt)
  have hK_le : K_unk ≤ 4 ^ (3 * s) := by
    rw [show K_unk = 30 * s + 3 by dsimp [K_unk, n]; omega]
    exact thirty_mul_add_three_le_pow s hs
  have hKB_le : K_unk * 4 ^ N ≤ 4 ^ (32 * s) :=
    calc K_unk * 4 ^ N ≤ 4 ^ (3 * s) * 4 ^ (29 * s) := Nat.mul_le_mul_right _ hK_le
      _ = 4 ^ (32 * s) := by rw [← pow_add]; congr 1; omega
  calc (K_unk * 4 ^ N) ^ ((N + d_diff - 1) / d_diff)
      ≤ (4 ^ (32 * s)) ^ ((N + d_diff - 1) / d_diff) := Nat.pow_le_pow_left hKB_le _
    _ ≤ (4 ^ (32 * s)) ^ 29 := Nat.pow_le_pow_right (Nat.one_le_pow (32 * s) 4 (by decide)) he_le
    _ = ((4 ^ 32) ^ 29) ^ s := by rw [pow_mul, pow_right_comm]

private lemma siegel_poly_of_step (B0 s : ℕ) (hs5 : 5 ≤ s)
    (hB0_bound : (3 * (10 * s + 1) * 4 ^ (29 * s)) ^
      ((29 * s + (3 * (10 * s + 1) - 29 * s) - 1) / (3 * (10 * s + 1) - 29 * s)) ≤ B0 ^ s) :
    let n := 10 * s; let N := 29 * s
    ∃ (x : Fin 3 × Fin (n + 1) → ℤ) (vZ : Fin 3 → Polynomial ℤ) (v : Fin 3 → Polynomial ℚ),
      (∀ j, |x j| ≤ (B0 ^ s : ℤ)) ∧ (∀ j, (vZ j).natDegree ≤ n) ∧
      (∀ j l, |(vZ j).coeff l| ≤ (n.factorial : ℤ) * (B0 ^ s : ℤ)) ∧
      (∀ j, v j = (vZ j).map (Int.castRingHom ℚ)) ∧ (∀ j, (v j).natDegree ≤ n) ∧
      v 0 ≠ 0 ∧ (v 1 ≠ 0 ∨ v 2 ≠ 0) ∧
      (∀ t, let R0 := (v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
          (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS
        PowerSeries.coeff t R0 = ((n.factorial : ℚ) / ((2 : ℚ) ^ t * (t.factorial : ℚ))) *
          (∑ p : Fin 3 × Fin (n + 1), (siegelEntry t p.1 p.2.val : ℚ) * (x p : ℚ))) ∧
      (N : ℕ∞) ≤ ((v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
        (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS).order := by
  intro n N
  let K_unk := 3 * (n + 1); let B := 4 ^ N; let d_diff := K_unk - N; let H := (K_unk * B) ^ ((N + d_diff - 1) / d_diff)
  have hcard : (Fintype.card (Fin 3 × Fin (n + 1)) * B * H + 1) ^ Fintype.card (Fin N) <
      (H + 1) ^ Fintype.card (Fin 3 × Fin (n + 1)) := by
    simpa [Fintype.card_prod, Fintype.card_fin, K_unk, d_diff, B, H] using
      siegel_sharp_height_ok (by dsimp [N, K_unk, n]; omega) (Nat.one_le_pow N 4 (by decide))
  let A : Fin N → (Fin 3 × Fin (n + 1)) → ℤ := fun t p => siegelEntry t.val p.1 p.2.val
  have hA : ∀ (t : Fin N) (p : Fin 3 × Fin (n + 1)), |A t p| ≤ (B : ℤ) := fun t p =>
    (abs_siegelEntry_le t.val p.1 p.2.val).trans
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.le_of_lt t.isLt))
  obtain ⟨x, hx_nz, hx_bd, hx_eq⟩ := siegel_pigeonhole_int A B H hA hcard
  have hH_le : (H : ℤ) ≤ (B0 ^ s : ℤ) := by exact_mod_cast hB0_bound
  let cx : Fin 3 → ℕ → ℤ := fun i l => if h : l < n + 1 then x (i, ⟨l, h⟩) else 0
  let vZ : Fin 3 → Polynomial ℤ := fun i =>
    ∑ l ∈ Finset.range (n + 1), Polynomial.C (((n.factorial / l.factorial : ℕ) : ℤ) * cx i l) * Polynomial.X ^ l
  let v : Fin 3 → Polynomial ℚ := fun i => (vZ i).map (Int.castRingHom ℚ)
  let R0 : PowerSeries ℚ := (v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
    (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS
  have hvZ_coeff : ∀ i l, (vZ i).coeff l =
      if l < n + 1 then ((n.factorial / l.factorial : ℕ) : ℤ) * cx i l else 0 := fun i l => by
    simp only [vZ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]; simp [Finset.mem_range]
  have hvZ_deg : ∀ j, (vZ j).natDegree ≤ n := fun j =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      rw [hvZ_coeff, ite_eq_right_iff.mpr (fun h => by omega)]
  have hv_deg : ∀ j, (v j).natDegree ≤ n := fun j => Polynomial.natDegree_map_le.trans (hvZ_deg j)
  have hv_nz : ∃ j, v j ≠ 0 := by
    obtain ⟨⟨j, l⟩, hjl⟩ := hx_nz
    refine ⟨j, fun hv0 => hjl ?_⟩
    have hc : (v j).coeff l.val = 0 := by rw [hv0, Polynomial.coeff_zero]
    dsimp [v] at hc
    rw [Polynomial.coeff_map, eq_intCast, Int.cast_eq_zero, hvZ_coeff,
      ite_eq_left_iff.mpr (fun h => absurd l.isLt h)] at hc
    have hfac_pos : 0 < n.factorial / (l.val).factorial :=
      Nat.div_pos (Nat.factorial_le (Nat.lt_succ_iff.mp l.isLt)) (Nat.factorial_pos l.val)
    have hc0 : cx j l.val = 0 := (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hfac_pos.ne')
    dsimp [cx] at hc0; rwa [ite_eq_left_iff.mpr (fun h => absurd l.isLt h)] at hc0
  have hord : (N : ℕ∞) ≤ R0.order := by
    refine PowerSeries.le_order R0 N fun t ht => ?_
    have hsum_zero : ∑ p : Fin 3 × Fin (n + 1), (siegelEntry t p.1 p.2.val : ℚ) * (x p : ℚ) = 0 := by
      have hz := congrArg (fun z : ℤ => (z : ℚ)) (hx_eq ⟨t, by exact_mod_cast ht⟩)
      push_cast at hz; exact hz
    change PowerSeries.coeff t R0 = 0
    rw [coeff_R0_eq n x t, hsum_zero, mul_zero]
  have hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hv0_nz : v 0 ≠ 0 := by
      rcases hv_nz with ⟨j, hj⟩
      fin_cases j
      · exact hj
      · exact False.elim (hj hnone.1)
      · exact False.elim (hj hnone.2)
    have hR0_eq : R0 = (v 0 : PowerSeries ℚ) := by simp [R0, hnone.1, hnone.2]
    have hN_le : N ≤ (v 0).natDegree := by exact_mod_cast hord.trans (hR0_eq ▸ order_coe_le_natDegree hv0_nz)
    have := hv_deg 0; dsimp [N, n] at hN_le; omega
  have hv0 : v 0 ≠ 0 := by
    intro hv0z
    have hDps := Dps_linForm (0 : Polynomial ℚ) (v 1) (v 2)
    have hstepA0 : stepA (0 : Polynomial ℚ) = 0 := by simp [stepA]
    rw [hstepA0, Polynomial.coe_zero, zero_add, zero_add] at hDps
    have hR1 : Dps R0 = (stepB (v 1) (v 2) : PowerSeries ℚ) * besselJ0PS +
        (stepC (v 1) (v 2) : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS := by
      rw [← hDps]; dsimp [R0]; rw [hv0z, Polynomial.coe_zero, zero_add]
    set W := v 1 * stepC (v 1) (v 2) - stepB (v 1) (v 2) * v 2
    have hW_deg : W.natDegree ≤ 2 * n + 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans ((add_le_add (hv_deg 1) (natDegree_stepC_le (hv_deg 1) (hv_deg 2))).trans (by omega)))
      (Polynomial.natDegree_mul_le.trans ((add_le_add (natDegree_stepB_le (hv_deg 1) (hv_deg 2)) (hv_deg 2)).trans (by omega))))
    have hW_rel : (W : PowerSeries ℚ) * besselJ0PS =
        (stepC (v 1) (v 2) : PowerSeries ℚ) * R0 - (v 2 : PowerSeries ℚ) * Dps R0 := by
      dsimp [W]; rw [hR1]; dsimp [R0]; rw [hv0z, Polynomial.coe_zero, zero_add]; push_cast; ring
    have hord_R : R0.order ≤ ((W : PowerSeries ℚ) * besselJ0PS).order := by
      rw [hW_rel, sub_eq_add_neg]
      refine le_trans (le_min ?_ ?_) (PowerSeries.min_order_le_order_add _ _)
      · exact le_trans le_add_self (PowerSeries.le_order_mul _ _)
      · rw [PowerSeries.order_neg]
        exact le_trans (order_le_Dps R0) (le_trans le_add_self (PowerSeries.le_order_mul _ _))
    have hord_W : ((W : PowerSeries ℚ) * besselJ0PS).order ≤ ((2 * n + 1 : ℕ) : ℕ∞) := by
      rw [PowerSeries.order_mul, besselJ0PS_order, add_zero]
      exact (order_coe_le_natDegree (wronskian2_ne_zero hv12)).trans (by exact_mod_cast hW_deg)
    have hN_le : N ≤ 2 * n + 1 := by exact_mod_cast (hord.trans (hord_R.trans hord_W))
    dsimp [N, n] at hN_le; omega
  refine ⟨x, vZ, v, fun p => (hx_bd p).trans hH_le, hvZ_deg, fun j l => ?_, fun _ => rfl,
    hv_deg, hv0, hv12, fun t => coeff_R0_eq n x t, hord⟩
  rw [hvZ_coeff]
  split_ifs with hl
  · rw [abs_mul, Int.abs_natCast]
    have h1 : (n.factorial / l.factorial : ℤ) ≤ (n.factorial : ℤ) := by exact_mod_cast Nat.div_le_self n.factorial l.factorial
    have h2 : |cx j l| ≤ (B0 ^ s : ℤ) := by
      dsimp [cx]; rw [dite_eq_left_of_eq_true (eq_true hl)]; exact (hx_bd _).trans hH_le
    exact mul_le_mul h1 h2 (abs_nonneg _) (Int.natCast_nonneg _)
  · simp; positivity

private lemma siegel_eval_P_bound (B0 : ℕ) (hB0 : 1 ≤ B0) (r : ℚ) (s : ℕ) (hs1 : 1 ≤ s) (hs5 : 5 ≤ s)
    (vZ : Fin 3 → Polynomial ℤ) (v : Fin 3 → Polynomial ℚ)
    (hv_map : ∀ j, v j = (vZ j).map (Int.castRingHom ℚ))
    (hvZ_deg : ∀ j, (vZ j).natDegree ≤ 10 * s)
    (hvZ_abs : ∀ j l, |(vZ j).coeff l| ≤ ((10 * s).factorial : ℤ) * (B0 ^ s : ℤ))
    (m : ℕ) (hm : m ≤ s + 5) (j : Fin 3) :
    let R := max 1 |(r : ℝ)|; let Hbase : ℝ := (B0 : ℝ)
    |((Polynomial.eval r ((besselStep^[m] v) j) : ℚ) : ℝ)| ≤
      (16 * R ^ 12 * Hbase) ^ s * ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) := by
  intro R Hbase
  have hR1 : 1 ≤ R := le_max_left _ _
  have hHbase1 : 1 ≤ Hbase := by dsimp [Hbase]; exact_mod_cast hB0
  have hb := besselStepZ_deg_and_coeff_bound vZ (10 * s) (((10 * s).factorial : ℤ) * (B0 ^ s : ℤ))
    (by positivity) hvZ_deg hvZ_abs m
  have hdeg_m : ((besselStepZ^[m] vZ) j).natDegree ≤ 11 * s + 5 := (hb.1 j).trans (by omega)
  have hcoeff_m : ∀ l, |(((besselStepZ^[m] vZ) j).coeff l : ℝ)| ≤
      ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) * Hbase ^ s := fun l => by
    have h1 : |(((besselStepZ^[m] vZ) j).coeff l : ℝ)| ≤
        ((10 * s + m + 2 : ℕ) : ℝ) ^ m * ((((10 * s).factorial : ℕ) : ℝ) * Hbase ^ s) := by
      have h0 : ((|((besselStepZ^[m] vZ) j).coeff l| : ℤ) : ℝ) ≤
          ((((10 * s + m + 2 : ℕ) : ℤ) ^ m * (((10 * s).factorial : ℤ) * (B0 ^ s : ℤ)) : ℤ) : ℝ) :=
        Int.cast_le.mpr (hb.2 j l)
      dsimp [Hbase]; push_cast at h0 ⊢; exact h0
    have h2 : ((10 * s + m + 2 : ℕ) : ℝ) ^ m ≤ ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 10 * s + m + 2 ≤ 11 * s + 7)) m).trans
        (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 11 * s + 7)) hm)
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))
  have heval := abs_eval_map_le ((besselStepZ^[m] vZ) j) r (11 * s + 5)
    (((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) * Hbase ^ s)
    (by positivity) hdeg_m hcoeff_m
  have heq_map : (besselStep^[m] v) j = ((besselStepZ^[m] vZ) j).map (Int.castRingHom ℚ) := by
    rw [show v = fun i => (vZ i).map (Int.castRingHom ℚ) from funext hv_map, ← besselStepZ_map_rat vZ m j]
  rw [heq_map]
  have hD1_le : (((11 * s + 5 : ℕ) : ℝ) + 1) ≤ (16 : ℝ) ^ s := by
    rw [show ((11 * s + 5 : ℕ) : ℝ) + 1 = ((11 * s + 6 : ℕ) : ℝ) by push_cast; ring]
    exact_mod_cast (by omega : 11 * s + 6 ≤ 16 * s).trans (sixteen_mul_le_pow s hs1)
  have hR_le : R ^ (11 * s + 5) ≤ (R ^ 12) ^ s := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hR1 (by omega)
  calc |((Polynomial.eval r (((besselStepZ^[m] vZ) j).map (Int.castRingHom ℚ)) : ℚ) : ℝ)|
      ≤ (((11 * s + 5 : ℕ) : ℝ) + 1) * R ^ (11 * s + 5) *
          (((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) * Hbase ^ s) := heval
    _ ≤ (16 : ℝ) ^ s * (R ^ 12) ^ s *
          (((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) * Hbase ^ s) := by gcongr
    _ = (16 * R ^ 12 * Hbase) ^ s * ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) := by
        rw [mul_pow, mul_pow]; ring

private lemma siegel_tail_L_bound (B0 : ℕ) (hB0 : 1 ≤ B0) (r : ℚ) (s : ℕ) (hs1 : 1 ≤ s) (hs5 : 5 ≤ s)
    (x : Fin 3 × Fin (10 * s + 1) → ℤ) (hx_bd : ∀ j, |x j| ≤ (B0 ^ s : ℤ))
    (v : Fin 3 → Polynomial ℚ)
    (hcoeff_R0 : ∀ t,
      PowerSeries.coeff t ((v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
        (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS) =
      (((10 * s).factorial : ℚ) / ((2 : ℚ) ^ t * (t.factorial : ℚ))) *
        (∑ p : Fin 3 × Fin (10 * s + 1), (siegelEntry t p.1 p.2.val : ℚ) * (x p : ℚ)))
    (hord : (29 * s : ℕ∞) ≤ ((v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
      (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS).order)
    (m : ℕ) (hm : m ≤ s + 5) :
    let X := 2 * max 1 |(r : ℝ)|; let Hbase : ℝ := (B0 : ℝ)
    |((Polynomial.eval r ((besselStep^[m] v) 0) : ℚ) : ℝ) +
      ((Polynomial.eval r ((besselStep^[m] v) 1) : ℚ) : ℝ) * J0Real (r : ℝ) +
      ((Polynomial.eval r ((besselStep^[m] v) 2) : ℚ) : ℝ) * J0DerivReal (r : ℝ)| ≤
      (256 * X ^ 29 * Real.exp X * Hbase) ^ s * (((10 * s).factorial : ℕ) : ℝ) / ((28 * s - 5).factorial : ℝ) := by
  intro X Hbase
  let R := max 1 |(r : ℝ)|; let n := 10 * s; let N := 29 * s
  let R0 : PowerSeries ℚ := (v 0 : PowerSeries ℚ) + (v 1 : PowerSeries ℚ) * besselJ0PS +
    (v 2 : PowerSeries ℚ) * PowerSeries.derivative besselJ0PS
  have hHbase1 : 1 ≤ Hbase := by dsimp [Hbase]; exact_mod_cast hB0
  have hH_pow : ∀ p, |(x p : ℝ)| ≤ Hbase ^ s := fun p => by dsimp [Hbase]; exact_mod_cast hx_bd p
  obtain ⟨hsumm, heval⟩ := evalPS_iterate_Dps_linForm v m r
  have hsumm_R0 : AbsSummablePS (Dps^[m] R0) (r : ℝ) := hsumm
  rw [← heval]
  let a_seq : ℕ → ℝ := fun t => ((PowerSeries.coeff t (Dps^[m] R0) : ℚ) : ℝ) * (r : ℝ) ^ t
  have hsplit := (Summable.of_abs hsumm_R0).sum_add_tsum_nat_add N
  have hhead_zero : ∑ t ∈ Finset.range N, a_seq t = 0 := Finset.sum_eq_zero fun t ht => by
    have hc0 : PowerSeries.coeff t R0 = 0 :=
      PowerSeries.coeff_of_lt_order t (lt_of_lt_of_le (by exact_mod_cast Finset.mem_range.mp ht) hord)
    simp only [a_seq, coeff_iterate_Dps, hc0]; simp
  rw [hhead_zero, zero_add] at hsplit
  rw [evalPS, ← hsplit]
  have hsumm_abs_shift : Summable (fun t' : ℕ => |a_seq (t' + N)|) := (summable_nat_add_iff N).mpr hsumm_R0
  have hsumm_shift : Summable (fun t' : ℕ => ‖a_seq (t' + N)‖) := by
    simpa only [Real.norm_eq_abs] using hsumm_abs_shift
  let B_tail : ℝ := (256 * X ^ 29 * Hbase) ^ s * (n.factorial : ℝ) / ((28 * s - 5).factorial : ℝ)
  have hB_tail_pos : 0 ≤ B_tail := by have : 0 ≤ ((28 * s - 5).factorial : ℝ) := Nat.cast_nonneg _; dsimp [B_tail]; positivity
  have hterm_le : ∀ t' : ℕ, |a_seq (t' + N)| ≤ B_tail * (X ^ t' / (t'.factorial : ℝ)) := by
    intro t'; set t := t' + N
    have hcoeff_t : PowerSeries.coeff t (Dps^[m] R0) =
        (t : ℚ) ^ m * ((n.factorial : ℚ) / ((2 : ℚ) ^ t * (t.factorial : ℚ))) *
          (∑ p : Fin 3 × Fin (n + 1), (siegelEntry t p.1 p.2.val : ℚ) * (x p : ℚ)) := by
      rw [coeff_iterate_Dps, hcoeff_R0 t, mul_assoc]
    have hsum_abs : |∑ p : Fin 3 × Fin (n + 1), (siegelEntry t p.1 p.2.val : ℝ) * (x p : ℝ)| ≤
        (4 : ℝ) ^ (3 * s) * (4 : ℝ) ^ t * Hbase ^ s := by
      have hcard_le : Fintype.card (Fin 3 × Fin (n + 1)) ≤ 4 ^ (3 * s) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, show 3 * (n + 1) = 30 * s + 3 by dsimp [n]; omega]
        exact thirty_mul_add_three_le_pow s hs1
      calc |∑ p : Fin 3 × Fin (n + 1), (siegelEntry t p.1 p.2.val : ℝ) * (x p : ℝ)|
          ≤ ∑ p : Fin 3 × Fin (n + 1), |(siegelEntry t p.1 p.2.val : ℝ) * (x p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin 3 × Fin (n + 1), (4 : ℝ) ^ t * Hbase ^ s := Finset.sum_le_sum fun p _ => by
            rw [abs_mul]; exact mul_le_mul (by exact_mod_cast abs_siegelEntry_le t p.1 p.2.val) (hH_pow p) (abs_nonneg _) (by positivity)
        _ = ((Fintype.card (Fin 3 × Fin (n + 1)) : ℕ) : ℝ) * ((4 : ℝ) ^ t * Hbase ^ s) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (4 : ℝ) ^ (3 * s) * ((4 : ℝ) ^ t * Hbase ^ s) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = (4 : ℝ) ^ (3 * s) * (4 : ℝ) ^ t * Hbase ^ s := by ring
    have htk_fac : (t : ℝ) ^ m / (t.factorial : ℝ) ≤ (2 : ℝ) ^ m / ((t - m).factorial : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos t) (by exact_mod_cast Nat.factorial_pos (t - m))]
      exact_mod_cast pow_mul_sub_factorial_le t m (by dsimp [t, N]; omega)
    have hfac_split : (t'.factorial : ℝ) * ((28 * s - 5).factorial : ℝ) ≤ ((t - m).factorial : ℝ) := by
      have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add t' (N - m)
      have hle1 : t'.factorial * (N - m).factorial ≤ (t - m).factorial := by
        rw [show t - m = t' + (N - m) by dsimp [t, N]; omega]; exact Nat.le_of_dvd (Nat.factorial_pos _) hdvd
      exact_mod_cast (Nat.mul_le_mul_left t'.factorial (Nat.factorial_le (by dsimp [N]; omega))).trans hle1
    have hinv_fac : 1 / ((t - m).factorial : ℝ) ≤ 1 / ((t'.factorial : ℝ) * ((28 * s - 5).factorial : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos (by exact_mod_cast Nat.factorial_pos t') (by exact_mod_cast Nat.factorial_pos (28 * s - 5))) hfac_split
    have h2m_le : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ s :=
      (pow_le_pow_right₀ (by norm_num) (by omega : m ≤ 2 * s)).trans (by rw [pow_mul]; norm_num)
    have hr_pow : |(r : ℝ) ^ t| ≤ R ^ N * R ^ t' := by
      rw [abs_pow, show t = N + t' by dsimp [t]; omega, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) N)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) t') (by positivity) (by positivity)
    have h42_pow : (4 : ℝ) ^ t / (2 : ℝ) ^ t ≤ (2 : ℝ) ^ N * (2 : ℝ) ^ t' := le_of_eq <| by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_div_cancel_right₀ _ (by positivity),
        show t = N + t' by dsimp [t]; omega, pow_add]
    have ha_eq : |a_seq t| = ((t : ℝ) ^ m / (t.factorial : ℝ)) * (n.factorial : ℝ) *
        (|∑ p : Fin 3 × Fin (n + 1), (siegelEntry t p.1 p.2.val : ℝ) * (x p : ℝ)| / (2 : ℝ) ^ t) * |(r : ℝ) ^ t| := by
      dsimp [a_seq]; rw [hcoeff_t]; push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ m),
        abs_of_pos (by exact_mod_cast Nat.factorial_pos n), abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ t),
        abs_of_pos (by exact_mod_cast Nat.factorial_pos t)]; ring
    rw [ha_eq]
    calc ((t : ℝ) ^ m / (t.factorial : ℝ)) * (n.factorial : ℝ) *
          (|∑ p : Fin 3 × Fin (n + 1), (siegelEntry t p.1 p.2.val : ℝ) * (x p : ℝ)| / (2 : ℝ) ^ t) * |(r : ℝ) ^ t|
        ≤ ((2 : ℝ) ^ m / ((t - m).factorial : ℝ)) * (n.factorial : ℝ) *
            (((4 : ℝ) ^ (3 * s) * (4 : ℝ) ^ t * Hbase ^ s) / (2 : ℝ) ^ t) * (R ^ N * R ^ t') := by gcongr
      _ = (2 : ℝ) ^ m * (1 / ((t - m).factorial : ℝ)) * (n.factorial : ℝ) *
            ((4 : ℝ) ^ (3 * s) * Hbase ^ s * ((4 : ℝ) ^ t / (2 : ℝ) ^ t)) * (R ^ N * R ^ t') := by ring
      _ ≤ (4 : ℝ) ^ s * (1 / ((t'.factorial : ℝ) * ((28 * s - 5).factorial : ℝ))) * (n.factorial : ℝ) *
            ((4 : ℝ) ^ (3 * s) * Hbase ^ s * ((2 : ℝ) ^ N * (2 : ℝ) ^ t')) * (R ^ N * R ^ t') := by gcongr
      _ = ((4 : ℝ) ^ s * (4 : ℝ) ^ (3 * s) * ((2 : ℝ) ^ N * R ^ N) * Hbase ^ s) *
            (n.factorial : ℝ) / ((28 * s - 5).factorial : ℝ) * (((2 * R) ^ t') / (t'.factorial : ℝ)) := by rw [mul_pow]; ring
      _ = B_tail * (X ^ t' / (t'.factorial : ℝ)) := by
          have h256 : (4 : ℝ) ^ s * (4 : ℝ) ^ (3 * s) * ((2 : ℝ) ^ N * R ^ N) * Hbase ^ s = (256 * X ^ 29 * Hbase) ^ s := by
            dsimp [N, X, R]
            rw [show (2 : ℝ) ^ (29 * s) * (max 1 |(r : ℝ)|) ^ (29 * s) = ((2 * max 1 |(r : ℝ)|) ^ 29) ^ s by rw [← mul_pow, pow_mul],
              show (4 : ℝ) ^ (3 * s) = (64 : ℝ) ^ s by rw [pow_mul]; norm_num, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
          rw [h256]
  have htsum_rhs : ∑' t' : ℕ, |a_seq (t' + N)| ≤ B_tail * Real.exp X := by
    have hexp_eq : Real.exp X = ∑' n : ℕ, X ^ n / (n.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have h1 := Summable.tsum_le_tsum hterm_le hsumm_abs_shift ((Real.summable_pow_div_factorial X).mul_left B_tail)
    rwa [tsum_mul_left, ← hexp_eq] at h1
  have hexp_pow : Real.exp X ≤ (Real.exp X) ^ s := le_self_pow₀ (Real.one_le_exp (by dsimp [X, R]; positivity)) (by omega)
  calc |∑' t' : ℕ, a_seq (t' + N)|
      ≤ ∑' t' : ℕ, |a_seq (t' + N)| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_shift
    _ ≤ B_tail * Real.exp X := htsum_rhs
    _ ≤ B_tail * (Real.exp X) ^ s := by gcongr
    _ = (256 * X ^ 29 * Real.exp X * Hbase) ^ s * (n.factorial : ℝ) / ((28 * s - 5).factorial : ℝ) := by
        dsimp [B_tail]; rw [div_mul_eq_mul_div, mul_right_comm ((256 * X ^ 29 * Hbase) ^ s), ← mul_pow]
        congr 2; ring

private lemma no_int_relation_one_J0_J0Deriv (r : ℚ) (hr : r ≠ 0) (lam : Fin 3 → ℤ)
    (hlam_ne : ∃ j, lam j ≠ 0)
    (hrel : (lam 0 : ℝ) + (lam 1 : ℝ) * J0Real (r : ℝ) + (lam 2 : ℝ) * J0DerivReal (r : ℝ) = 0) :
    False := by
  obtain ⟨B0, hB0_pos, hB0_bound⟩ := exists_siegel_Hbase
  let q : ℕ := r.den; have hq1 : 1 ≤ q := r.pos
  let R : ℝ := max 1 |(r : ℝ)|; let X : ℝ := 2 * R; let Hbase : ℝ := (B0 : ℝ)
  have hHbase_pos : 0 < Hbase := by dsimp [Hbase]; exact_mod_cast hB0_pos
  let Lam1 : ℝ := max 1 (2 * (|(lam 1 : ℝ)| + |(lam 2 : ℝ)|)); have hLam1 : 1 ≤ Lam1 := le_max_left _ _
  let C_big : ℝ := (q : ℝ) ^ 24 * Lam1 * (16 * R ^ 12 * Hbase) * (256 * X ^ 29 * Real.exp X * Hbase)
  have hC_pos : 0 ≤ C_big := by
    have : 0 ≤ Real.exp X := (Real.exp_pos X).le
    dsimp [C_big]; positivity
  let s : ℕ := max 5 (⌈C_big⌉₊ + 1); have hs5 : 5 ≤ s := le_max_left _ _; have hs1 : 1 ≤ s := by omega
  have hC_lt_s : C_big < (s : ℝ) := by
    have h1 : C_big < ((⌈C_big⌉₊ + 1 : ℕ) : ℝ) := by have := Nat.le_ceil C_big; push_cast; linarith
    exact lt_of_lt_of_le h1 (by exact_mod_cast le_max_right 5 (⌈C_big⌉₊ + 1))
  obtain ⟨x, vZ, v, hx_bd, hvZ_deg, hvZ_abs, hv_map, hv_deg, hv0, hv12, hcoeff_R0, hord⟩ :=
    siegel_poly_of_step B0 s hs5 (hB0_bound s hs1)
  obtain ⟨k, hk_le, hk_det⟩ := besselStep_exists_nonzero_det_at_rat (10 * s) (29 * s) v hv_deg hv0 hv12 hord r hr
  have hk_le' : ∀ i, k i ≤ s + 5 := fun i => by have := hk_le i; omega
  let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j => Polynomial.eval r ((besselStep^[k i] v) j)
  let w : Fin 3 → ℚ := fun j => (lam j : ℚ)
  obtain ⟨i₁, i₂, hdet_ne⟩ := exists_two_rows_det_ne_zero M hk_det w
    (let ⟨j, hj⟩ := hlam_ne; ⟨j, Int.cast_ne_zero.mpr hj⟩)
  let D_deg : ℕ := 11 * s + 5; let M' : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![w, M i₁, M i₂]
  have hrow_int : ∀ (i : Fin 3) (hi : k i ≤ s + 5) (j : Fin 3), ∃ z : ℤ, (q : ℚ) ^ D_deg * M i j = (z : ℚ) := by
    intro i hi j
    have hdeg_ij : ((besselStepZ^[k i] vZ) j).natDegree ≤ D_deg :=
      ((besselStepZ_deg_and_coeff_bound vZ (10 * s) (((10 * s).factorial : ℤ) * (B0 ^ s : ℤ))
        (by positivity) hvZ_deg hvZ_abs (k i)).1 j).trans (by dsimp [D_deg]; omega)
    have hmap_eq : M i j = Polynomial.eval r (((besselStepZ^[k i] vZ) j).map (Int.castRingHom ℚ)) := by
      simp only [M, Matrix.of_apply]; rw [show v = fun a => (vZ a).map (Int.castRingHom ℚ) from funext hv_map, ← besselStepZ_map_rat]
    rw [hmap_eq]; exact rat_den_pow_mul_eval_int ((besselStepZ^[k i] vZ) j) r D_deg hdeg_ij
  obtain ⟨z10, hz10⟩ := hrow_int i₁ (hk_le' i₁) 0; obtain ⟨z11, hz11⟩ := hrow_int i₁ (hk_le' i₁) 1; obtain ⟨z12, hz12⟩ := hrow_int i₁ (hk_le' i₁) 2
  obtain ⟨z20, hz20⟩ := hrow_int i₂ (hk_le' i₂) 0; obtain ⟨z21, hz21⟩ := hrow_int i₂ (hk_le' i₂) 1; obtain ⟨z22, hz22⟩ := hrow_int i₂ (hk_le' i₂) 2
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, (q : ℚ) ^ (2 * D_deg) * M'.det = (Z : ℚ) := by
    refine ⟨lam 0 * (z11 * z22 - z12 * z21) - lam 1 * (z10 * z22 - z12 * z20) + lam 2 * (z10 * z21 - z11 * z20), ?_⟩
    have hdet_exp : M'.det = w 0 * (M i₁ 1 * M i₂ 2 - M i₁ 2 * M i₂ 1) -
        w 1 * (M i₁ 0 * M i₂ 2 - M i₁ 2 * M i₂ 0) + w 2 * (M i₁ 0 * M i₂ 1 - M i₁ 1 * M i₂ 0) := by
      dsimp [M']; rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring
    rw [hdet_exp]; push_cast; rw [← hz10, ← hz11, ← hz12, ← hz20, ← hz21, ← hz22]
    dsimp [w]; rw [show (2 * D_deg) = D_deg + D_deg by omega, pow_add]; ring
  have hZ_ne : Z ≠ 0 := fun hZz => by
    rw [hZz, Int.cast_zero] at hZ
    exact hdet_ne ((mul_eq_zero.mp hZ).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))
  have hlower : (1 : ℝ) ≤ (q : ℝ) ^ (2 * D_deg) * |(M'.det : ℝ)| := by
    have hZ_real : ((q : ℝ) ^ (2 * D_deg) * |(M'.det : ℝ)|) = |(Z : ℝ)| := by
      have hZ' : ((q : ℝ) ^ (2 * D_deg) * (M'.det : ℝ)) = (Z : ℝ) := by exact_mod_cast hZ
      have hpos_q : (0 : ℝ) < (q : ℝ) ^ (2 * D_deg) := by positivity
      rw [← hZ', abs_mul, abs_of_pos hpos_q]
    rw [hZ_real, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast Int.natAbs_pos.mpr hZ_ne
  set B_P : ℝ := (16 * R ^ 12 * Hbase) ^ s * ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ)
  set B_L : ℝ := (256 * X ^ 29 * Real.exp X * Hbase) ^ s * (((10 * s).factorial : ℕ) : ℝ) / ((28 * s - 5).factorial : ℝ)
  have hB_P_nonneg : 0 ≤ B_P := by positivity
  have hB_L_nonneg : 0 ≤ B_L := by positivity
  have hP := fun m hm j => siegel_eval_P_bound B0 hB0_pos r s hs1 hs5 vZ v hv_map hvZ_deg hvZ_abs m hm j
  have hL := fun m hm => siegel_tail_L_bound B0 hB0_pos r s hs1 hs5 x hx_bd v hcoeff_R0 hord m hm
  have hM'_upper : |(M'.det : ℝ)| ≤ Lam1 ^ s * B_P * B_L := by
    have hM'_eq : (M'.det : ℝ) = Matrix.det (Matrix.of ![
        ![(w 0 : ℝ), (w 1 : ℝ), (w 2 : ℝ)],
        ![(M i₁ 0 : ℝ), (M i₁ 1 : ℝ), (M i₁ 2 : ℝ)],
        ![(M i₂ 0 : ℝ), (M i₂ 1 : ℝ), (M i₂ 2 : ℝ)]]) := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [M', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; push_cast; ring
    set L1 : ℝ := (M i₁ 0 : ℝ) + (M i₁ 1 : ℝ) * J0Real (r : ℝ) + (M i₁ 2 : ℝ) * J0DerivReal (r : ℝ)
    set L2 : ℝ := (M i₂ 0 : ℝ) + (M i₂ 1 : ℝ) * J0Real (r : ℝ) + (M i₂ 2 : ℝ) * J0DerivReal (r : ℝ)
    have hL1_le : |L1| ≤ B_L := by simpa [L1, M, B_L, X, R, Hbase] using hL (k i₁) (hk_le' i₁)
    have hL2_le : |L2| ≤ B_L := by simpa [L2, M, B_L, X, R, Hbase] using hL (k i₂) (hk_le' i₂)
    have hdet_row : ∀ i (hi : k i ≤ s + 5), |(w 1 : ℝ) * (M i 2 : ℝ) - (w 2 : ℝ) * (M i 1 : ℝ)| ≤
        (|(lam 1 : ℝ)| + |(lam 2 : ℝ)|) * B_P := fun i hi => by
      have hp1 : |(M i 1 : ℝ)| ≤ B_P := by simpa [M, B_P, R, Hbase] using hP (k i) hi 1
      have hp2 : |(M i 2 : ℝ)| ≤ B_P := by simpa [M, B_P, R, Hbase] using hP (k i) hi 2
      have htri : |(w 1 : ℝ) * (M i 2 : ℝ) - (w 2 : ℝ) * (M i 1 : ℝ)| ≤
          |(lam 1 : ℝ)| * |(M i 2 : ℝ)| + |(lam 2 : ℝ)| * |(M i 1 : ℝ)| := by
        simpa [w, abs_mul] using abs_sub ((w 1 : ℝ) * (M i 2 : ℝ)) ((w 2 : ℝ) * (M i 1 : ℝ))
      exact htri.trans (by nlinarith [abs_nonneg (lam 1 : ℝ), abs_nonneg (lam 2 : ℝ)])
    have hdet1 := hdet_row i₂ (hk_le' i₂); have hdet2 := hdet_row i₁ (hk_le' i₁)
    have hLam_pow : 2 * (|(lam 1 : ℝ)| + |(lam 2 : ℝ)|) ≤ Lam1 ^ s := (le_max_right 1 _).trans (le_self_pow₀ hLam1 (by omega))
    have hw_eq : (w 0 : ℝ) + (w 1 : ℝ) * J0Real (r : ℝ) + (w 2 : ℝ) * J0DerivReal (r : ℝ) = 0 := by simpa [w] using hrel
    rw [hM'_eq, det_col_op_expand hw_eq]
    change |-L1 * ((w 1 : ℝ) * (M i₂ 2 : ℝ) - (w 2 : ℝ) * (M i₂ 1 : ℝ)) +
          L2 * ((w 1 : ℝ) * (M i₁ 2 : ℝ) - (w 2 : ℝ) * (M i₁ 1 : ℝ))| ≤ Lam1 ^ s * B_P * B_L
    calc |-L1 * ((w 1 : ℝ) * (M i₂ 2 : ℝ) - (w 2 : ℝ) * (M i₂ 1 : ℝ)) +
          L2 * ((w 1 : ℝ) * (M i₁ 2 : ℝ) - (w 2 : ℝ) * (M i₁ 1 : ℝ))|
        ≤ |L1| * |(w 1 : ℝ) * (M i₂ 2 : ℝ) - (w 2 : ℝ) * (M i₂ 1 : ℝ)| +
            |L2| * |(w 1 : ℝ) * (M i₁ 2 : ℝ) - (w 2 : ℝ) * (M i₁ 1 : ℝ)| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_neg, abs_mul])
      _ ≤ B_L * ((|(lam 1 : ℝ)| + |(lam 2 : ℝ)|) * B_P) + B_L * ((|(lam 1 : ℝ)| + |(lam 2 : ℝ)|) * B_P) := by gcongr
      _ = 2 * (|(lam 1 : ℝ)| + |(lam 2 : ℝ)|) * B_P * B_L := by ring
      _ ≤ Lam1 ^ s * B_P * B_L := by gcongr
  have hq_pow_le : (q : ℝ) ^ (2 * D_deg) ≤ ((q : ℝ) ^ 24) ^ s := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by exact_mod_cast hq1) (by dsimp [D_deg]; omega)
  have hupper : (q : ℝ) ^ (2 * D_deg) * |(M'.det : ℝ)| < 1 := by
    have hprod_eq : ((q : ℝ) ^ 24) ^ s * (Lam1 ^ s * B_P * B_L) =
        C_big ^ s * ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) ^ 2 /
          ((28 * s - 5).factorial : ℝ) := by
      have hC_eq : C_big ^ s = ((q : ℝ) ^ 24) ^ s * Lam1 ^ s *
          (16 * R ^ 12 * Hbase) ^ s * (256 * X ^ 29 * Real.exp X * Hbase) ^ s := by
        dsimp [C_big]; simp only [mul_pow]
      rw [hC_eq]; dsimp [B_P, B_L]; ring
    have hC_pow_lt : C_big ^ s < (20 * (s : ℝ)) ^ s :=
      pow_lt_pow_left₀ (lt_of_lt_of_le hC_lt_s (by linarith)) hC_pos (by omega)
    have h11_pow_le : ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) ≤ (20 * (s : ℝ)) ^ (2 * s) :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 11 * s + 7 ≤ 20 * s)) (s + 5)).trans
        (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 20 * s)) (by omega : s + 5 ≤ 2 * s))
    have hfac_sq_le : (((10 * s).factorial : ℕ) : ℝ) ^ 2 ≤ ((20 * s).factorial : ℝ) := by
      have hle := Nat.le_of_dvd (Nat.factorial_pos (10 * s + 10 * s))
        (Nat.factorial_mul_factorial_dvd_factorial_add (10 * s) (10 * s))
      rw [show 10 * s + 10 * s = 20 * s by omega, ← sq] at hle; exact_mod_cast hle
    have hfac_23_le : (20 * (s : ℝ)) ^ (3 * s) * ((20 * s).factorial : ℝ) ≤ ((28 * s - 5).factorial : ℝ) := by
      exact_mod_cast (show (20 * s) ^ (3 * s) * (20 * s).factorial ≤ (28 * s - 5).factorial by
        rw [mul_comm]; exact (factorial_mul_pow_le (20 * s) (3 * s)).trans (Nat.factorial_le (by omega)))
    have hnum_lt : C_big ^ s * ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) ^ 2 <
        ((28 * s - 5).factorial : ℝ) :=
      calc C_big ^ s * ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) ^ 2
          < (20 * (s : ℝ)) ^ s * (((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) ^ 2) := by
            rw [mul_assoc]; exact mul_lt_mul_of_pos_right hC_pow_lt (by positivity)
        _ ≤ (20 * (s : ℝ)) ^ s * ((20 * (s : ℝ)) ^ (2 * s) * ((20 * s).factorial : ℝ)) := by gcongr
        _ = (20 * (s : ℝ)) ^ (3 * s) * ((20 * s).factorial : ℝ) := by rw [← mul_assoc, ← pow_add, show s + 2 * s = 3 * s by omega]
        _ ≤ ((28 * s - 5).factorial : ℝ) := hfac_23_le
    calc (q : ℝ) ^ (2 * D_deg) * |(M'.det : ℝ)|
        ≤ ((q : ℝ) ^ 24) ^ s * (Lam1 ^ s * B_P * B_L) := by gcongr
      _ = C_big ^ s * ((11 * s + 7 : ℕ) : ℝ) ^ (s + 5) * (((10 * s).factorial : ℕ) : ℝ) ^ 2 / ((28 * s - 5).factorial : ℝ) := hprod_eq
      _ < ((28 * s - 5).factorial : ℝ) / ((28 * s - 5).factorial : ℝ) :=
          div_lt_div_of_pos_right hnum_lt (by exact_mod_cast Nat.factorial_pos (28 * s - 5))
      _ = 1 := div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (28 * s - 5)))
  linarith

/- ## Part 4: Linear Independence, Irrationality, and True-Negative Controls -/

theorem linearIndependent_one_besselJ0_besselJ1_complex :
    ∀ r : ℚ, r ≠ 0 →
      LinearIndependent ℚ (fun i : Fin 3 =>
        if i = 0 then (1 : ℂ) else if i = 1 then Complex.besselJ 0 (r : ℂ) else Complex.besselJ 1 (r : ℂ)) := by
  intro r hr; rw [Fintype.linearIndependent_iff]; intro g hg
  let D : ℤ := ((g 0).den * (g 1).den * (g 2).den : ℕ)
  have hD_pos : 0 < D := by dsimp [D]; exact_mod_cast mul_pos (mul_pos (g 0).pos (g 1).pos) (g 2).pos
  have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
  have hclear : ∀ (a : ℚ) (m : ℕ), D = ((a.den * m : ℕ) : ℤ) → (D : ℚ) * a = ((a.num * m : ℤ) : ℚ) := fun a m hDm => by
    have hd : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    have hmul : (a.den : ℚ) * a = (a.num : ℚ) := by
      simpa only [mul_comm, Rat.num_div_den] using div_mul_cancel₀ (a.num : ℚ) hd
    calc (D : ℚ) * a = (m : ℚ) * ((a.den : ℚ) * a) := by rw [hDm]; push_cast; ring
      _ = ((a.num * m : ℤ) : ℚ) := by rw [hmul]; push_cast; ring
  let z0 : ℤ := (g 0).num * ((g 1).den * (g 2).den : ℕ); let z1 : ℤ := (g 1).num * ((g 0).den * (g 2).den : ℕ)
  let z2 : ℤ := (g 2).num * ((g 0).den * (g 1).den : ℕ)
  have hz0 : (D : ℚ) * g 0 = (z0 : ℚ) := hclear (g 0) ((g 1).den * (g 2).den) (by dsimp [D]; ring)
  have hz1 : (D : ℚ) * g 1 = (z1 : ℚ) := hclear (g 1) ((g 0).den * (g 2).den) (by dsimp [D]; ring)
  have hz2 : (D : ℚ) * g 2 = (z2 : ℚ) := hclear (g 2) ((g 0).den * (g 1).den) (by dsimp [D]; ring)
  have hg_real : (z0 : ℝ) + (z1 : ℝ) * J0Real (r : ℝ) + (-z2 : ℝ) * J0DerivReal (r : ℝ) = 0 := by
    have hg' := congrArg (fun c : ℂ => (D : ℂ) * c) hg
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, Rat.smul_def, mul_zero] at hg'
    rw [besselJ0_rat_eq r, besselJ1_rat_eq r] at hg'
    have hz0' : (D : ℂ) * (g 0 : ℂ) = (z0 : ℂ) := by exact_mod_cast hz0
    have hz1' : (D : ℂ) * (g 1 : ℂ) = (z1 : ℂ) := by exact_mod_cast hz1
    have hz2' : (D : ℂ) * (g 2 : ℂ) = (z2 : ℂ) := by exact_mod_cast hz2
    refine Complex.ofReal_inj.mp ?_; push_cast at hg' ⊢
    linear_combination hg' - hz0' - (J0Real (r : ℝ) : ℂ) * hz1' + (J0DerivReal (r : ℝ) : ℂ) * hz2'
  have hzero : z0 = 0 ∧ z1 = 0 ∧ z2 = 0 := by
    by_contra hnot; let lam : Fin 3 → ℤ := ![z0, z1, -z2]
    have hlam_ne : ∃ j, lam j ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hnot
      exact ⟨by simpa [lam] using hnone 0, by simpa [lam] using hnone 1,
        by have := hnone 2; dsimp [lam] at this; omega⟩
    exact no_int_relation_one_J0_J0Deriv r hr lam hlam_ne (by simpa [lam] using hg_real)
  intro i; fin_cases i
  · exact (mul_eq_zero.mp (by rw [hz0, hzero.1, Int.cast_zero] : (D : ℚ) * g 0 = 0)).resolve_left hD_ne
  · exact (mul_eq_zero.mp (by rw [hz1, hzero.2.1, Int.cast_zero] : (D : ℚ) * g 1 = 0)).resolve_left hD_ne
  · exact (mul_eq_zero.mp (by rw [hz2, hzero.2.2, Int.cast_zero] : (D : ℚ) * g 2 = 0)).resolve_left hD_ne

theorem linearIndependent_one_besselJ0_besselJ1_real :
    ∀ r : ℚ, r ≠ 0 →
      LinearIndependent ℚ (fun i : Fin 3 =>
        if i = 0 then (1 : ℝ) else if i = 1 then (Complex.besselJ 0 (r : ℂ)).re else (Complex.besselJ 1 (r : ℂ)).re) := by
  intro r hr
  have hC := Fintype.linearIndependent_iff.mp (linearIndependent_one_besselJ0_besselJ1_complex r hr)
  rw [Fintype.linearIndependent_iff]; intro g hg; refine hC g ?_
  have hg' := congrArg (fun x : ℝ => (x : ℂ)) hg
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, Rat.smul_def] at hg' ⊢
  rw [besselJ0_rat_eq r, besselJ1_rat_eq r] at hg' ⊢
  simp only [Complex.ofReal_re] at hg'; push_cast at hg' ⊢; exact hg'

theorem irrational_besselJ0_and_besselJ1_rat :
    ∀ r : ℚ, r ≠ 0 →
      Irrational (Complex.besselJ 0 (r : ℂ)).re ∧ Irrational (Complex.besselJ 1 (r : ℂ)).re := by
  intro r hr
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_one_besselJ0_besselJ1_real r hr)
  refine ⟨?_, ?_⟩
  · intro ⟨q, hq⟩
    have h := hli ![-q, 1, 0] (by simp [Fin.sum_univ_three, Rat.smul_def, hq]) 1; simp at h
  · intro ⟨q, hq⟩
    have h := hli ![-q, 0, 1] (by simp [Fin.sum_univ_three, Rat.smul_def, hq]) 2; simp at h

theorem o3_linearIndependent_one_besselJ0_besselJ1_at_zero_false :
    ¬ LinearIndependent ℚ (fun i : Fin 3 =>
      if i = 0 then (1 : ℂ) else if i = 1 then Complex.besselJ 0 0 else Complex.besselJ 1 0) := by
  intro h
  have hsum : (∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℚ) i •
      (if i = 0 then (1 : ℂ) else if i = 1 then Complex.besselJ 0 0 else Complex.besselJ 1 0)) = 0 := by
    simp [Fin.sum_univ_three, Complex.besselJ_zero]
  have h1 := Fintype.linearIndependent_iff.mp h ![0, 0, 1] hsum 2; simp at h1

theorem o3_besselStep_det_eq_zero_of_v0_eq_zero :
    ∀ (v : Fin 3 → Polynomial ℚ), v 0 = 0 →
      ∀ (k : Fin 3 → ℕ) (r : ℚ),
        Matrix.det (Matrix.of fun i j : Fin 3 =>
          Polynomial.eval r ((besselStep^[k i] v) j)) = 0 := by
  intro v hv0 k r
  have hv0_iter : ∀ m : ℕ, (besselStep^[m] v) 0 = 0 := fun m => by
    induction m with
    | zero => exact hv0
    | succ m ih => rw [Function.iterate_succ_apply', besselStep_0, ih, Polynomial.derivative_zero, mul_zero]
  rw [Matrix.det_fin_three]; simp [hv0_iter (k 0), hv0_iter (k 1), hv0_iter (k 2)]

end PiTower.Staging.W17A1SiegelBesselLinearIndependence

end