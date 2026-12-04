import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8RothWronskianStructure

/-
# Multivariate Roth Lemma

This module proves the `m`-variable Roth lemma `RothLemmaMVar` from the
multivariate Wronskian structure theorem `roth_wronskian_structure` by
induction on the number of variables, combining the bivariate base case
`roth_lemma_bivariate`, the inductive step on `V`, and the univariate
Gauss bound `gauss_leadingCoeff_lower_bound` on `U`, together with O3
necessity controls at `m = 0`.
-/

namespace PiTower.Round8RothLemmaMVar

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate
open PiTower.Round8RothWronskianStructure (roth_wronskian_structure)

private def RothWronskianStructure : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, 1 ≤ K ∧
    ∀ (P : MvPolynomial (Fin (m + 2)) ℤ) (r : Fin (m + 2) → ℕ),
      P ≠ 0 →
      (∀ h, 1 ≤ r h) →
      (∀ h, r h ≤ r 0) →
      (∀ h, P.degreeOf h ≤ r h) →
      ∃ (k : ℕ) (V : MvPolynomial (Fin (m + 1)) ℤ) (U : Polynomial ℤ),
        1 ≤ k ∧
        k ≤ r (Fin.last (m + 1)) + 1 ∧
        V ≠ 0 ∧
        U ≠ 0 ∧
        (∀ h : Fin (m + 1), V.degreeOf h ≤ k * r h.castSucc) ∧
        (∀ M : ℝ, (∀ a, (|P.coeff a| : ℝ) ≤ M) →
          (∀ a, (|V.coeff a| : ℝ) ≤ ((K : ℝ) ^ (r 0) * M) ^ k) ∧
          (|U.leadingCoeff| : ℝ) ≤ ((K : ℝ) ^ (r 0) * M) ^ k) ∧
        ∀ (x : Fin (m + 2) → ℝ) (θ ω : ℝ),
          0 < θ - ω →
          θ - ω ≤ 1 →
          (∀ h : Fin (m + 1), (r (Fin.last (m + 1)) : ℝ) ≤ ω * (r h.castSucc : ℝ)) →
          RothIndexGE P x r θ →
          ∀ (i : Fin (m + 1) →₀ ℕ) (s : ℕ),
            (rothShift V (fun h => x h.castSucc)).coeff i ≠ 0 →
            (Polynomial.taylor (x (Fin.last (m + 1))) (U.map (Int.castRingHom ℝ))).coeff s ≠ 0 →
            (k : ℝ) * (θ - ω) ^ 2 / 4 ≤
              (∑ h : Fin (m + 1), (i h : ℝ) / (r h.castSucc : ℝ)) +
              (s : ℝ) / (r (Fin.last (m + 1)) : ℝ)

def RothLemmaMVar : Prop :=
  ∀ (m : ℕ) (η : ℝ), 0 < η → η ≤ 1 →
    ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1 ∧
      ∀ (r : Fin (m + 2) → ℕ) (p : Fin (m + 2) → ℤ) (q : Fin (m + 2) → ℕ)
        (P : MvPolynomial (Fin (m + 2)) ℤ),
        (∀ h, 1 ≤ r h) →
        (∀ h : Fin (m + 1), (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ)) →
        (∀ h, IsCoprime (p h) (q h : ℤ)) →
        (∀ h, C ≤ (q h : ℝ) ^ ω) →
        (∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h)) →
        P ≠ 0 →
        (∀ h, P.degreeOf h ≤ r h) →
        (∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ))) →
        ¬ RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r η

private lemma antitone_of_succ_le {n : ℕ} {r : Fin (n + 1) → ℕ}
    (hstep : ∀ j : Fin n, r j.succ ≤ r j.castSucc) :
    ∀ {a b : Fin (n + 1)}, a ≤ b → r b ≤ r a := by
  intro a b hab
  have hrec : ∀ d : ℕ, ∀ {x y : Fin (n + 1)}, x ≤ y → y.val - x.val = d → r y ≤ r x := by
    intro d
    induction d with
    | zero =>
      intro x y hxy hd
      have hval : x.val = y.val := by
        have : x.val ≤ y.val := hxy
        omega
      have heq : x = y := Fin.ext hval
      subst heq
      exact le_rfl
    | succ d ih =>
      intro x y hxy hd
      have hxy_lt : x.val < y.val := by
        have : x.val ≤ y.val := hxy
        omega
      let j : Fin n := ⟨y.val - 1, by omega⟩
      have hj_succ : j.succ = y := by
        ext
        dsimp [j]
        omega
      have hj_cast_ge : x ≤ j.castSucc := by
        change x.val ≤ j.val
        dsimp [j]
        omega
      have hj_diff : j.castSucc.val - x.val = d := by
        change j.val - x.val = d
        dsimp [j]
        omega
      exact le_trans (by rw [← hj_succ]; exact hstep j) (ih hj_cast_ge hj_diff)
  exact hrec (b.val - a.val) hab rfl

private lemma two_le_of_two_le_rpow {q : ℕ} {ω : ℝ} (hω : 0 < ω) (hq : (2 : ℝ) ≤ (q : ℝ) ^ ω) :
    2 ≤ q := by
  by_contra hlt
  have hq_le1 : q ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le1 with h0 | h1
  · rw [h0, Nat.cast_zero, Real.zero_rpow hω.ne'] at hq
    linarith
  · rw [h1, Nat.cast_one, Real.one_rpow] at hq
    linarith

private lemma roth_lemma_m_var_base (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1 ∧
      ∀ (r : Fin 2 → ℕ) (p : Fin 2 → ℤ) (q : Fin 2 → ℕ)
        (P : MvPolynomial (Fin 2) ℤ),
        (∀ h, 1 ≤ r h) →
        (∀ h : Fin 1, (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ)) →
        (∀ h, IsCoprime (p h) (q h : ℤ)) →
        (∀ h, C ≤ (q h : ℝ) ^ ω) →
        (∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h)) →
        P ≠ 0 →
        (∀ h, P.degreeOf h ≤ r h) →
        (∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ))) →
        ¬ RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r η := by
  obtain ⟨ω, hω0, hω1, hroth⟩ := roth_lemma_bivariate η hη0 hη1
  refine ⟨ω, 64, hω0, hω1, fun r p q P hr hr_ratio hcop hqC hqq hP hdeg hcoeff => ?_⟩
  exact hroth r p q P (hr 1) (hr_ratio 0) hcop (hqC 0) (hqq 1) hP hdeg hcoeff

private lemma roth_lemma_m_var_step (hS : RothWronskianStructure) (m : ℕ)
    (ih : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1 ∧
        ∀ (r : Fin (m + 2) → ℕ) (p : Fin (m + 2) → ℤ) (q : Fin (m + 2) → ℕ)
          (P : MvPolynomial (Fin (m + 2)) ℤ),
          (∀ h, 1 ≤ r h) →
          (∀ h : Fin (m + 1), (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ)) →
          (∀ h, IsCoprime (p h) (q h : ℤ)) →
          (∀ h, C ≤ (q h : ℝ) ^ ω) →
          (∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h)) →
          P ≠ 0 →
          (∀ h, P.degreeOf h ≤ r h) →
          (∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ))) →
          ¬ RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r η) :
    ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1 ∧
        ∀ (r : Fin (m + 3) → ℕ) (p : Fin (m + 3) → ℤ) (q : Fin (m + 3) → ℕ)
          (P : MvPolynomial (Fin (m + 3)) ℤ),
          (∀ h, 1 ≤ r h) →
          (∀ h : Fin (m + 2), (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ)) →
          (∀ h, IsCoprime (p h) (q h : ℤ)) →
          (∀ h, C ≤ (q h : ℝ) ^ ω) →
          (∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h)) →
          P ≠ 0 →
          (∀ h, P.degreeOf h ≤ r h) →
          (∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ))) →
          ¬ RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r η := by
  intro η hη0 hη1
  let η' : ℝ := η ^ 2 / 64
  have hη'0 : 0 < η' := by dsimp [η']; positivity
  have hη'1 : η' ≤ 1 := by dsimp [η']; nlinarith
  obtain ⟨ω', C', hω'0, hω'1, h_ih⟩ := ih η' hη'0 hη'1
  obtain ⟨K, hK1, hS_inst⟩ := hS (m + 1)
  let ω : ℝ := min (ω' / 2) (η ^ 2 / 64)
  let C : ℝ := max (max C' (K : ℝ)) 2
  have hω0 : 0 < ω := lt_min (by positivity) (by positivity)
  have hω_le_half : ω ≤ ω' / 2 := min_le_left _ _
  have hω_le_eta2 : ω ≤ η ^ 2 / 64 := min_le_right _ _
  have hω_le_eta : ω ≤ η / 64 := le_trans hω_le_eta2 (by nlinarith)
  have hω1 : ω ≤ 1 := le_trans hω_le_eta2 (by nlinarith)
  have hω_le_ω' : ω ≤ ω' := by linarith
  have hC'_le : C' ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK_le : (K : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2_le : (2 : ℝ) ≤ C := le_max_right _ _
  refine ⟨ω, C, hω0, hω1, fun r p q P hr1 hr_ratio hcop hqC hqq hP hdeg hcoeff hidx => ?_⟩
  let x : Fin (m + 3) → ℝ := fun h => (p h : ℝ) / (q h : ℝ)
  have hr_succ_le : ∀ j : Fin (m + 2), r j.succ ≤ r j.castSucc := by
    intro j
    exact Nat.cast_le.mp (le_trans (hr_ratio j) (mul_le_of_le_one_left (Nat.cast_nonneg _) hω1))
  have hr_antitone : ∀ {a b : Fin (m + 3)}, a ≤ b → r b ≤ r a := antitone_of_succ_le hr_succ_le
  have hr_le0 : ∀ h : Fin (m + 3), r h ≤ r 0 := fun h => hr_antitone (Fin.zero_le h)
  have hq_ge2 : ∀ h : Fin (m + 3), 2 ≤ q h := fun h =>
    two_le_of_two_le_rpow hω0 (le_trans h2_le (hqC h))
  have hq_gt1 : ∀ h : Fin (m + 3), (1 : ℝ) < (q h : ℝ) := fun h => by
    have : (2 : ℝ) ≤ (q h : ℝ) := by exact_mod_cast hq_ge2 h
    linarith
  have hq_pos : ∀ h : Fin (m + 3), (0 : ℝ) < (q h : ℝ) := fun h => by
    linarith [hq_gt1 h]
  have hq_ge1 : ∀ h : Fin (m + 3), 1 ≤ q h := fun h => le_trans (by omega : 1 ≤ 2) (hq_ge2 h)
  obtain ⟨k, V, U, hk1, _hk_last, hV, hU, hV_deg, hVU_coeff, h_idx_ineq⟩ :=
    hS_inst P r hP hr1 hr_le0 hdeg
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let M : ℝ := (q 0 : ℝ) ^ (ω * (r 0 : ℝ))
  have hM0 : 0 ≤ M := by positivity
  have hVU := hVU_coeff M hcoeff
  have hK_pow_le : (K : ℝ) ^ (r 0) ≤ M := by
    have hK_le_q0 : (K : ℝ) ≤ (q 0 : ℝ) ^ ω := le_trans hK_le (hqC 0)
    calc (K : ℝ) ^ (r 0) ≤ ((q 0 : ℝ) ^ ω) ^ (r 0) := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le_q0 (r 0)
      _ = M := by dsimp [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hq_pos 0).le]
  have hKM_le : ((K : ℝ) ^ (r 0) * M) ^ k ≤ (q 0 : ℝ) ^ (2 * ω * (k : ℝ) * (r 0 : ℝ)) := by
    have hprod : (K : ℝ) ^ (r 0) * M ≤ (q 0 : ℝ) ^ (2 * ω * (r 0 : ℝ)) := by
      calc (K : ℝ) ^ (r 0) * M ≤ M * M := mul_le_mul_of_nonneg_right hK_pow_le hM0
        _ = (q 0 : ℝ) ^ (2 * ω * (r 0 : ℝ)) := by
          dsimp [M]
          rw [← Real.rpow_add (hq_pos 0)]
          ring_nf
    calc ((K : ℝ) ^ (r 0) * M) ^ k
        ≤ ((q 0 : ℝ) ^ (2 * ω * (r 0 : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hprod k
      _ = (q 0 : ℝ) ^ (2 * ω * (k : ℝ) * (r 0 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hq_pos 0).le]
        ring_nf
  -- Step A: apply the induction hypothesis to V with scaled degrees r' h = k * r h.castSucc.
  let r' : Fin (m + 2) → ℕ := fun h => k * r h.castSucc
  let p' : Fin (m + 2) → ℤ := fun h => p h.castSucc
  let q' : Fin (m + 2) → ℕ := fun h => q h.castSucc
  have hr'1 : ∀ h, 1 ≤ r' h := fun h => Nat.mul_pos hk1 (hr1 h.castSucc)
  have hr'_ratio : ∀ h : Fin (m + 1), (r' h.succ : ℝ) ≤ ω' * (r' h.castSucc : ℝ) := by
    intro h
    have hcast : h.succ.castSucc = h.castSucc.succ := by ext; simp
    have hstep : (r h.succ.castSucc : ℝ) ≤ ω' * (r h.castSucc.castSucc : ℝ) := by
      rw [hcast]
      exact le_trans (hr_ratio h.castSucc)
        (mul_le_mul_of_nonneg_right hω_le_ω' (Nat.cast_nonneg _))
    dsimp [r']
    rw [Nat.cast_mul, Nat.cast_mul]
    calc (k : ℝ) * (r h.succ.castSucc : ℝ)
        ≤ (k : ℝ) * (ω' * (r h.castSucc.castSucc : ℝ)) := mul_le_mul_of_nonneg_left hstep hk_pos.le
      _ = ω' * ((k : ℝ) * (r h.castSucc.castSucc : ℝ)) := by ring
  have hcop' : ∀ h, IsCoprime (p' h) (q' h : ℤ) := fun h => hcop h.castSucc
  have hqC' : ∀ h, C' ≤ (q' h : ℝ) ^ ω' := fun h => by
    have hpow_le : (q h.castSucc : ℝ) ^ ω ≤ (q h.castSucc : ℝ) ^ ω' :=
      Real.rpow_le_rpow_of_exponent_le (hq_gt1 h.castSucc).le hω_le_ω'
    exact le_trans hC'_le (le_trans (hqC h.castSucc) hpow_le)
  have hqq' : ∀ h, (q' 0 : ℝ) ^ (r' 0) ≤ (q' h : ℝ) ^ (r' h) := by
    intro h
    dsimp [q', r']
    rw [mul_comm k (r 0), mul_comm k (r h.castSucc), pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hqq h.castSucc) k
  have hcoeff' : ∀ j, (|V.coeff j| : ℝ) ≤ (q' 0 : ℝ) ^ (ω' * (r' 0 : ℝ)) := by
    intro j
    have hV_le := le_trans (hVU.1 j) hKM_le
    have h0 : (0 : Fin (m + 2)).castSucc = 0 := rfl
    have hexp_le : 2 * ω * (k : ℝ) * (r 0 : ℝ) ≤ ω' * (r' 0 : ℝ) := by
      calc 2 * ω * (k : ℝ) * (r 0 : ℝ)
          = (2 * ω) * ((k : ℝ) * (r 0 : ℝ)) := by ring
        _ ≤ ω' * ((k : ℝ) * (r 0 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ω' * (r' 0 : ℝ) := by
            simp only [r', h0, Nat.cast_mul]
    have hpow_le : (q 0 : ℝ) ^ (2 * ω * (k : ℝ) * (r 0 : ℝ)) ≤ (q 0 : ℝ) ^ (ω' * (r' 0 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (hq_gt1 0).le hexp_le
    refine le_trans hV_le ?_
    simpa [q', h0] using hpow_le
  have hV_not_idx : ¬ RothIndexGE V (fun h => (p' h : ℝ) / (q' h : ℝ)) r' η' :=
    h_ih r' p' q' V hr'1 hr'_ratio hcop' hqC' hqq' hV hV_deg hcoeff'
  have hV_ex : ∃ i : Fin (m + 2) →₀ ℕ,
      (∑ h : Fin (m + 2), (i h : ℝ) / (r' h : ℝ)) < η' ∧
      (rothShift V (fun h => x h.castSucc)).coeff i ≠ 0 := by
    unfold RothIndexGE at hV_not_idx
    push Not at hV_not_idx
    rcases hV_not_idx with ⟨i, hi_lt, hi_ne⟩
    exact ⟨i, hi_lt, hi_ne⟩
  rcases hV_ex with ⟨i, hi_lt, hi_ne⟩
  have hi_sum_lt : (∑ h : Fin (m + 2), (i h : ℝ) / (r h.castSucc : ℝ)) < (k : ℝ) * η' := by
    have hmul : (k : ℝ) * (∑ h : Fin (m + 2), (i h : ℝ) / (r' h : ℝ)) < (k : ℝ) * η' :=
      mul_lt_mul_of_pos_left hi_lt hk_pos
    have hmul_eq : (k : ℝ) * (∑ h : Fin (m + 2), (i h : ℝ) / (r' h : ℝ)) =
        ∑ h : Fin (m + 2), (i h : ℝ) / (r h.castSucc : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp [r']
      rw [Nat.cast_mul]
      field_simp [hk_pos.ne']
    rwa [hmul_eq] at hmul
  -- Step B: apply the univariate Gauss bound to U at the last coordinate.
  let lastIdx : Fin (m + 3) := Fin.last (m + 2)
  have hgauss := gauss_leadingCoeff_lower_bound U hU (p lastIdx) (q lastIdx) (hq_ge1 lastIdx) (hcop lastIdx)
  rcases hgauss with ⟨s, hs_ne, hq_last_s⟩
  have hU_le : (|U.leadingCoeff| : ℝ) ≤ (q lastIdx : ℝ) ^ (2 * ω * (k : ℝ) * (r lastIdx : ℝ)) := by
    have hbase := le_trans hVU.2 hKM_le
    have hq_last_pow : (q 0 : ℝ) ^ (2 * ω * (k : ℝ) * (r 0 : ℝ)) ≤
        (q lastIdx : ℝ) ^ (2 * ω * (k : ℝ) * (r lastIdx : ℝ)) := by
      calc (q 0 : ℝ) ^ (2 * ω * (k : ℝ) * (r 0 : ℝ))
          = ((q 0 : ℝ) ^ (r 0)) ^ (2 * ω * (k : ℝ)) := by
            rw [← Real.rpow_natCast (q 0 : ℝ) (r 0), ← Real.rpow_mul (hq_pos 0).le]
            ring_nf
        _ ≤ ((q lastIdx : ℝ) ^ (r lastIdx)) ^ (2 * ω * (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (hqq lastIdx) (by positivity)
        _ = (q lastIdx : ℝ) ^ (2 * ω * (k : ℝ) * (r lastIdx : ℝ)) := by
            rw [← Real.rpow_natCast (q lastIdx : ℝ) (r lastIdx), ← Real.rpow_mul (hq_pos lastIdx).le]
            ring_nf
    exact le_trans hbase hq_last_pow
  have hs_le : (s : ℝ) ≤ 2 * ω * (k : ℝ) * (r lastIdx : ℝ) := by
    have hpow_le : (q lastIdx : ℝ) ^ (s : ℝ) ≤ (q lastIdx : ℝ) ^ (2 * ω * (k : ℝ) * (r lastIdx : ℝ)) := by
      rw [Real.rpow_natCast]
      exact le_trans hq_last_s hU_le
    exact (Real.rpow_le_rpow_left_iff (hq_gt1 lastIdx)).mp hpow_le
  have hr_last_pos : (0 : ℝ) < (r lastIdx : ℝ) := Nat.cast_pos.mpr (hr1 lastIdx)
  have hs_div_le : (s : ℝ) / (r lastIdx : ℝ) ≤ 2 * (k : ℝ) * ω := by
    rw [div_le_iff₀ hr_last_pos]
    nlinarith
  -- Step C: combine the Wronskian index inequality with Steps A and B for a contradiction.
  have h_diff_pos : 0 < η - ω := by linarith
  have h_diff_le1 : η - ω ≤ 1 := by linarith
  have hr_last_ratio : ∀ h : Fin (m + 2), (r lastIdx : ℝ) ≤ ω * (r h.castSucc : ℝ) := by
    intro h
    have hstep_last : (r lastIdx : ℝ) ≤ ω * (r (Fin.last (m + 1)).castSucc : ℝ) := by
      simpa [lastIdx] using hr_ratio (Fin.last (m + 1))
    have hcast_le : h.castSucc ≤ (Fin.last (m + 1)).castSucc := by
      change h.val ≤ (Fin.last (m + 1)).val
      exact Fin.is_le h
    have hr_le : (r (Fin.last (m + 1)).castSucc : ℝ) ≤ (r h.castSucc : ℝ) :=
      Nat.cast_le.mpr (hr_antitone hcast_le)
    exact le_trans hstep_last (mul_le_mul_of_nonneg_left hr_le hω0.le)
  have h_wronskian_lb :=
    h_idx_ineq x η ω h_diff_pos h_diff_le1 hr_last_ratio hidx i s hi_ne hs_ne
  have hsum_ub : (k : ℝ) * ((η - ω) ^ 2 / 4) < (k : ℝ) * (η' + 2 * ω) := by
    calc (k : ℝ) * ((η - ω) ^ 2 / 4)
        = (k : ℝ) * (η - ω) ^ 2 / 4 := by ring
      _ ≤ (∑ h : Fin (m + 2), (i h : ℝ) / (r h.castSucc : ℝ)) + (s : ℝ) / (r lastIdx : ℝ) :=
          h_wronskian_lb
      _ < (k : ℝ) * η' + 2 * (k : ℝ) * ω := add_lt_add_of_lt_of_le hi_sum_lt hs_div_le
      _ = (k : ℝ) * (η' + 2 * ω) := by ring
  have h_cancel : (η - ω) ^ 2 / 4 < η' + 2 * ω :=
    lt_of_mul_lt_mul_left hsum_ub hk_pos.le
  have h_upper : (η - ω) ^ 2 < 3 / 16 * η ^ 2 := by
    dsimp [η'] at h_cancel
    nlinarith
  have h_lower : (63 / 64 * η) ^ 2 ≤ (η - ω) ^ 2 := by
    have h1 : 63 / 64 * η ≤ η - ω := by linarith
    have h2 : 0 ≤ 63 / 64 * η := by linarith
    nlinarith
  nlinarith [sq_pos_of_pos hη0]

/-- Roth's lemma in `m + 2` variables. -/
theorem roth_lemma_m_var : RothLemmaMVar := by
  intro m
  induction m with
  | zero => exact roth_lemma_m_var_base
  | succ m ih => exact roth_lemma_m_var_step roth_wronskian_structure m ih

/- O3 Hypothesis-Necessity Controls at `m = 0` (`Fin 2`) -/

private lemma mvL1Norm_pow_le {m : ℕ} (A : MvPolynomial (Fin m) ℤ) (d : ℕ) :
    mvL1Norm (A ^ d) ≤ (mvL1Norm A) ^ d := by
  induction d with
  | zero =>
    have h1 : mvL1Norm (1 : MvPolynomial (Fin m) ℤ) ≤ 1 := by
      unfold mvL1Norm
      rw [MvPolynomial.support_one]
      simp
    simpa using h1
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (mvL1Norm_mul_le (A ^ d) A)
      (mul_le_mul_of_nonneg_right ih (mvL1Norm_nonneg A))

/-- O3 ratio control: dropping the degree-ratio hypothesis allows `RothIndexGE ... 1` for any `ω, C`. -/
theorem o3_ratio_hypothesis_control_m_var (ω C : ℝ) (hω : 0 < ω) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (r : Fin 2 → ℕ) (p : Fin 2 → ℤ) (q : Fin 2 → ℕ) (P : MvPolynomial (Fin 2) ℤ),
      (∀ h, 1 ≤ r h) ∧
      (∀ h, IsCoprime (p h) (q h : ℤ)) ∧
      (∀ h, C ≤ (q h : ℝ) ^ ω) ∧
      (∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h)) ∧
      P ≠ 0 ∧
      (∀ h, P.degreeOf h ≤ r h) ∧
      (∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ))) ∧
      RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r 1 := by
  let B : ℝ := max C 2
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  obtain ⟨q0, hq0_gt⟩ := exists_nat_gt (B ^ (1 / ω))
  have hq0_pow : B ≤ (q0 : ℝ) ^ ω := by
    have hle : B ^ (1 / ω) ≤ (q0 : ℝ) := hq0_gt.le
    calc B = (B ^ (1 / ω)) ^ ω := by
          rw [← Real.rpow_mul hB0.le, one_div_mul_cancel hω.ne', Real.rpow_one]
      _ ≤ (q0 : ℝ) ^ ω := Real.rpow_le_rpow (by positivity) hle hω.le
  have hC_le : C ≤ (q0 : ℝ) ^ ω := le_trans (le_max_left C 2) hq0_pow
  have h2_le : (2 : ℝ) ≤ (q0 : ℝ) ^ ω := le_trans (le_max_right C 2) hq0_pow
  have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by
    have : 2 ≤ q0 := two_le_of_two_le_rpow hω h2_le
    positivity
  let r : Fin 2 → ℕ := ![d, d]
  let p : Fin 2 → ℤ := ![1, 1]
  let q : Fin 2 → ℕ := ![q0, q0]
  let P : MvPolynomial (Fin 2) ℤ := (MvPolynomial.X 0 - MvPolynomial.X 1) ^ d
  have hctrl := o3_ratio_hypothesis_control d hd ((1 : ℝ) / (q0 : ℝ))
  refine ⟨r, p, q, P, ?_, ?_, ?_, ?_, hctrl.1, hctrl.2.1, ?_, ?_⟩
  · intro h; fin_cases h <;> simpa [r] using hd
  · intro h; fin_cases h <;> simp [p, isCoprime_one_left]
  · intro h; fin_cases h <;> simpa [q] using hC_le
  · intro h; fin_cases h <;> simp [r, q]
  · intro j
    have hlin : mvL1Norm (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≤ 2 := by
      rw [sub_eq_add_neg]
      have hX0 : mvL1Norm (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
        unfold mvL1Norm
        rw [MvPolynomial.X, MvPolynomial.support_monomial]
        simp
      have hX1 : mvL1Norm (-MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
        have hneg : mvL1Norm (-MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
            mvL1Norm (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) := by
          unfold mvL1Norm
          simp
        rw [hneg]
        unfold mvL1Norm
        rw [MvPolynomial.X, MvPolynomial.support_monomial]
        simp
      linarith [mvL1Norm_add_le (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (-MvPolynomial.X 1)]
    have hP_norm : (|P.coeff j| : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (|P.coeff j| : ℝ) ≤ mvL1Norm P := abs_coeff_le_mvL1Norm P j
        _ ≤ (mvL1Norm (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)) ^ d :=
            mvL1Norm_pow_le _ d
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (mvL1Norm_nonneg _) hlin d
    calc (|P.coeff j| : ℝ) ≤ (2 : ℝ) ^ d := hP_norm
      _ ≤ ((q0 : ℝ) ^ ω) ^ d := pow_le_pow_left₀ (by norm_num) h2_le d
      _ = (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by
        dsimp [q, r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0_pos.le]
  · have hx_eq : (fun h : Fin 2 => (p h : ℝ) / (q h : ℝ)) = fun _ => (1 : ℝ) / (q0 : ℝ) := by
      ext h
      fin_cases h <;> simp [p, q]
    rw [hx_eq]
    exact hctrl.2.2

/-- O3 height control: dropping the coefficient height bound allows `RothIndexGE ... 1` for any `ω, C`. -/
theorem o3_height_hypothesis_control_m_var (ω C : ℝ) (hω : 0 < ω) (hω1 : ω ≤ 1) :
    ∃ (r : Fin 2 → ℕ) (p : Fin 2 → ℤ) (q : Fin 2 → ℕ) (P : MvPolynomial (Fin 2) ℤ),
      (∀ h, 1 ≤ r h) ∧
      (∀ h : Fin 1, (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ)) ∧
      (∀ h, IsCoprime (p h) (q h : ℤ)) ∧
      (∀ h, C ≤ (q h : ℝ) ^ ω) ∧
      (∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h)) ∧
      P ≠ 0 ∧
      (∀ h, P.degreeOf h ≤ r h) ∧
      RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r 1 := by
  obtain ⟨r0, hr0_gt⟩ := exists_nat_gt (1 / ω)
  have hr0_ge1 : 1 ≤ r0 := by
    have : (1 : ℝ) ≤ 1 / ω := (one_le_div hω).mpr hω1
    exact_mod_cast (lt_of_le_of_lt this hr0_gt).le
  have hr0_ratio : (1 : ℝ) ≤ ω * (r0 : ℝ) := by
    have : 1 / ω ≤ (r0 : ℝ) := hr0_gt.le
    calc (1 : ℝ) = ω * (1 / ω) := by field_simp [hω.ne']
      _ ≤ ω * (r0 : ℝ) := mul_le_mul_of_nonneg_left this hω.le
  let B : ℝ := max C 2
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  obtain ⟨q0, hq0_gt⟩ := exists_nat_gt (B ^ (1 / ω))
  have hq0_pow : B ≤ (q0 : ℝ) ^ ω := by
    have hle : B ^ (1 / ω) ≤ (q0 : ℝ) := hq0_gt.le
    calc B = (B ^ (1 / ω)) ^ ω := by
          rw [← Real.rpow_mul hB0.le, one_div_mul_cancel hω.ne', Real.rpow_one]
      _ ≤ (q0 : ℝ) ^ ω := Real.rpow_le_rpow (by positivity) hle hω.le
  have hC_le : C ≤ (q0 : ℝ) ^ ω := le_trans (le_max_left C 2) hq0_pow
  have h2_le : (2 : ℝ) ≤ (q0 : ℝ) ^ ω := le_trans (le_max_right C 2) hq0_pow
  have hq0_ge2 : 2 ≤ q0 := two_le_of_two_le_rpow hω h2_le
  have hq0_ge1 : 1 ≤ q0 := le_trans (by omega) hq0_ge2
  let r : Fin 2 → ℕ := ![r0, 1]
  let p : Fin 2 → ℤ := ![1, 1]
  let q : Fin 2 → ℕ := ![q0, q0 ^ r0]
  have hctrl := o3_height_hypothesis_control r p q (by simpa [r] using hr0_ge1) (by simpa [q] using hq0_ge1)
  refine ⟨r, p, q, _, ?_, ?_, ?_, ?_, ?_, hctrl.1, hctrl.2.1, hctrl.2.2⟩
  · intro h; fin_cases h <;> simp [r, hr0_ge1]
  · intro h; fin_cases h; simpa [r] using hr0_ratio
  · intro h; fin_cases h <;> simp [p, isCoprime_one_left]
  · intro h; fin_cases h
    · simpa [q] using hC_le
    · have hq0_le_pow : (q0 : ℝ) ≤ ((q0 ^ r0 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_self_pow (by omega : r0 ≠ 0) q0
      have hpow_le : (q0 : ℝ) ^ ω ≤ ((q0 ^ r0 : ℕ) : ℝ) ^ ω :=
        Real.rpow_le_rpow (by positivity) hq0_le_pow hω.le
      simpa [q] using le_trans hC_le hpow_le
  · intro h; fin_cases h <;> simp [r, q]

end

end PiTower.Round8RothLemmaMVar
