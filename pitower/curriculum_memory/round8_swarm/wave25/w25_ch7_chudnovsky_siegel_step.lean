import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.SiegelAndSubharmonicBounds

/-
# Chudnovsky strike, Siegel step over `ℤ[θ]`

`siegel_step_of_rep`: the function-field Siegel step of `PiTowerTrdegTwo.siegel_step`, for
arbitrary finite index types. Conditions are indexed by `ι`, unknowns by `Λ`. If every number
`a r lam` has a multiplication table over `ℤ[X]` (`PiTowerTrdegTwo.Rep`) of degree at most `d`
and length at most `B`, and `2 |ι| D² (2 d + 1) ≤ |Λ| (d + 1)`, then there are polynomials
`p lam ∈ ℤ[X]`, not all zero, of degree at most `d` and controlled length, such that
`∑ lam, p lam (θ) * a r lam` is annihilated by every `β j`, for every condition `r`.

Chudnovsky index set. Unknowns `(i, j)` with `i < L₁`, `j < L₂`; conditions `(t, k)` with
`t < T`, `k < K`. The numbers are a family `jet i j t k` with the weight-graded tables of Node 3b:
exponent `2 i + j + t`, degree `δ (2 i + j + t)`, length `(c (t+1) (k+1) (h+1)) ^ (2 i + j + t + 1)`.
* `rep_jet_uniform`: padding with powers of the common denominator gives one exponent
  `2 L₁ + L₂ + T`, degree `chudnovskyJetDeg` and length `chudnovskyJetLen` on the whole index set.
  Padding adds `b.natDegree` to the degree for each unit of exponent.
* `chudnovsky_siegel_step`: the Siegel step under the count `4 T K D² ≤ L₁ L₂`.
* `chudnovsky_siegel_step_exact`: the combinations vanish exactly when `b(θ) ≠ 0` and some
  `β j ≠ 0`.
* `rep_aux_jet`: a multiplication table for `∑ lam, p lam (θ) * jet lam.1 lam.2 t k` at any
  `(t, k)` in a range, for the norm step.

O3. `o3_siegel_step_count_needed`: with one condition, one unknown and degree zero the count
fails and no nonzero solution exists.
-/

namespace PiTower.Staging.W25CH7ChudnovskySiegelStep

open Polynomial
open PiTower.PiTowerTrdegTwo
  (Rep polyLen polyLen_sum_le polyLen_C_mul_X_pow natAbs_coeff_le_polyLen rep_sum)

/-- **Function-field Siegel step, general index types.** -/
theorem siegel_step_of_rep {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {ι Λ : Type*} [Fintype ι]
    [Fintype Λ] {a : ι → Λ → ℂ} {T d B : ℕ} (hrep : ∀ r lam, Rep θ β b T d B (a r lam))
    (hι : 1 ≤ Fintype.card ι) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (Fintype.card ι * D ^ 2 * (2 * d + 1)) ≤ Fintype.card Λ * (d + 1)) :
    ∃ p : Λ → ℤ[X], (∃ lam, p lam ≠ 0) ∧ (∀ lam, (p lam).natDegree ≤ d) ∧
      (∀ lam, polyLen (p lam) ≤ (d + 1) * (Fintype.card Λ * (d + 1) * B)) ∧
      ∀ (r : ι) (j : Fin D),
        (aeval θ b) ^ T * (∑ lam, aeval θ (p lam) * a r lam) * β j = 0 := by
  classical
  choose Q hQd hQl hQ using hrep
  -- the integer linear system
  let A : (ι × Fin D × Fin D × Fin (2 * d + 1)) → (Λ × Fin (d + 1)) → ℤ := fun r c =>
    if (c.2 : ℕ) ≤ (r.2.2.2 : ℕ) then
      (Q r.1 c.1 r.2.1 r.2.2.1).coeff ((r.2.2.2 : ℕ) - (c.2 : ℕ))
    else 0
  have hcardι : Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1)) =
      Fintype.card ι * D ^ 2 * (2 * d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have hcardκ : Fintype.card (Λ × Fin (d + 1)) = Fintype.card Λ * (d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hpos : 0 < Fintype.card ι * D ^ 2 * (2 * d + 1) :=
    Nat.mul_pos (Nat.mul_pos hι (pow_pos hD 2)) (by omega)
  have hA : ∀ r c, |A r c| ≤ (B : ℤ) := by
    intro r c
    simp only [A]
    split_ifs with hle
    · have h1 := natAbs_coeff_le_polyLen (Q r.1 c.1 r.2.1 r.2.2.1) ((r.2.2.2 : ℕ) - (c.2 : ℕ))
      have h2 := hQl r.1 c.1 r.2.1 r.2.2.1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    · simp
  have hK1 : 1 ≤ Fintype.card (Λ × Fin (d + 1)) * B := by
    rw [hcardκ]
    exact Nat.mul_pos (by omega) hB
  have hM0 : Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]
    omega
  have hMN2 : 2 * Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1)) ≤
      Fintype.card (Λ × Fin (d + 1)) := by
    rw [hcardι, hcardκ]
    exact hcount
  have hcard :
      (Fintype.card (Λ × Fin (d + 1)) * B * (Fintype.card (Λ × Fin (d + 1)) * B) + 1) ^
        Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1)) <
      (Fintype.card (Λ × Fin (d + 1)) * B + 1) ^ Fintype.card (Λ × Fin (d + 1)) := by
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1
      (by linarith [hMN2]) ?_
    calc (Fintype.card (Λ × Fin (d + 1)) * B) ^
          Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1))
        < (Fintype.card (Λ × Fin (d + 1)) * B + 1) ^
          Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1)) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0
      _ ≤ (Fintype.card (Λ × Fin (d + 1)) * B + 1) ^
          (Fintype.card (Λ × Fin (d + 1)) -
            Fintype.card (ι × Fin D × Fin D × Fin (2 * d + 1))) :=
          Nat.pow_le_pow_right (Nat.succ_pos _)
            (Nat.le_sub_of_add_le (by linarith [hMN2]))
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  -- the coefficient polynomials
  let p : Λ → ℤ[X] := fun lam => ∑ k : Fin (d + 1), C (c (lam, k)) * X ^ (k : ℕ)
  have hpcoeff : ∀ lam (k : Fin (d + 1)), (p lam).coeff (k : ℕ) = c (lam, k) := by
    intro lam k
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : ¬ ((k : ℕ) = (k' : ℕ)) := fun hkk => hk' (Fin.ext hkk.symm)
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  refine ⟨p, ⟨c0.1, ?_⟩, ?_, ?_, ?_⟩
  · intro h0
    have h1 := hpcoeff c0.1 c0.2
    rw [h0, Polynomial.coeff_zero] at h1
    exact hc0 h1.symm
  · intro lam
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
  · intro lam
    refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin (d + 1), polyLen (C (c (lam, k)) * X ^ (k : ℕ))
        ≤ ∑ _k : Fin (d + 1), Fintype.card Λ * (d + 1) * B := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [polyLen_C_mul_X_pow]
          have h1 := hcH (lam, k)
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
      _ = (d + 1) * (Fintype.card Λ * (d + 1) * B) := by simp
  · intro r j
    -- polynomial identity: every entry of `∑ lam, p lam * Q r lam` vanishes
    have hpoly : ∀ i : Fin D, ∑ lam : Λ, p lam * Q r lam i j = 0 := by
      intro i
      ext n
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      have hterm : ∀ lam : Λ, (p lam * Q r lam i j).coeff n =
          ∑ k : Fin (d + 1), c (lam, k) *
            (if (k : ℕ) ≤ n then (Q r lam i j).coeff (n - (k : ℕ)) else 0) := by
        intro lam
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp only [hterm]
      by_cases hn : n < 2 * d + 1
      · have h1 := hcz (r, i, j, ⟨n, hn⟩)
        rw [Fintype.sum_prod_type] at h1
        refine Eq.trans
          (Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun k _ => ?_) h1
        show c (lam, k) * _ =
          (if (k : ℕ) ≤ n then (Q r lam i j).coeff (n - (k : ℕ)) else 0) * c (lam, k)
        exact mul_comm _ _
      · refine Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun k _ => ?_
        have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hdeg : (Q r lam i j).natDegree < n - (k : ℕ) :=
          lt_of_le_of_lt (hQd r lam i j) (by omega)
        have hle : (k : ℕ) ≤ n := by omega
        simp only [hle, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    calc (aeval θ b) ^ T * (∑ lam, aeval θ (p lam) * a r lam) * β j
        = ∑ lam : Λ, aeval θ (p lam) * ((aeval θ b) ^ T * a r lam * β j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun lam _ => by ring
      _ = ∑ lam : Λ, aeval θ (p lam) * ∑ i, aeval θ (Q r lam i j) * β i := by
          exact Finset.sum_congr rfl fun lam _ => by rw [hQ r lam j]
      _ = ∑ i, aeval θ (∑ lam : Λ, p lam * Q r lam i j) * β i := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun lam _ => by ring
      _ = 0 := by
          simp [hpoly]

/-- Uniform degree of the padded jet tables: `(2 L₁ + L₂ + T) (deg b + δ)`. -/
def chudnovskyJetDeg (b : ℤ[X]) (δ L₁ L₂ T : ℕ) : ℕ :=
  (2 * L₁ + L₂ + T) * (b.natDegree + δ)

/-- Uniform length of the padded jet tables. -/
def chudnovskyJetLen (b : ℤ[X]) (c h L₁ L₂ T K : ℕ) : ℕ :=
  (polyLen b + 1) ^ (2 * L₁ + L₂ + T) * (c * T * K * (h + 1) + 1) ^ (2 * L₁ + L₂ + T + 1)

/-- The uniform length is positive. -/
lemma one_le_chudnovskyJetLen (b : ℤ[X]) (c h L₁ L₂ T K : ℕ) :
    1 ≤ chudnovskyJetLen b c h L₁ L₂ T K :=
  Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (pow_pos (Nat.succ_pos _) _)

/-- **Padding to a uniform table.** Weight-graded tables for `jet i j t k` (the interface of
Node 3b) give, for `i < L₁`, `j < L₂`, `t < T`, `k < K`, tables with the one exponent
`2 L₁ + L₂ + T`. Each unit of padding adds `b.natDegree` to the degree. -/
theorem rep_jet_uniform {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h c : ℕ}
    {jet : ℕ → ℕ → ℕ → ℕ → ℂ}
    (hjet : ∀ i j t k : ℕ, Rep θ β b (2 * i + j + t) (δ * (2 * i + j + t))
      ((c * (t + 1) * (k + 1) * (h + 1)) ^ (2 * i + j + t + 1)) (jet i j t k))
    {L₁ L₂ T K i j t k : ℕ} (hi : i < L₁) (hj : j < L₂) (ht : t < T) (hk : k < K) :
    Rep θ β b (2 * L₁ + L₂ + T) (chudnovskyJetDeg b δ L₁ L₂ T)
      (chudnovskyJetLen b c h L₁ L₂ T K) (jet i j t k) := by
  have hw : 2 * i + j + t ≤ 2 * L₁ + L₂ + T := by omega
  have hpad := (hjet i j t k).pad (2 * L₁ + L₂ + T - (2 * i + j + t))
  have hexp : 2 * i + j + t + (2 * L₁ + L₂ + T - (2 * i + j + t)) = 2 * L₁ + L₂ + T := by omega
  rw [hexp] at hpad
  refine hpad.mono ?_ ?_
  · unfold chudnovskyJetDeg
    calc (2 * L₁ + L₂ + T - (2 * i + j + t)) * b.natDegree + δ * (2 * i + j + t)
        ≤ (2 * L₁ + L₂ + T) * b.natDegree + (2 * L₁ + L₂ + T) * δ := by
          refine Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) ?_
          rw [mul_comm δ]
          exact Nat.mul_le_mul_right _ hw
      _ = (2 * L₁ + L₂ + T) * (b.natDegree + δ) := by ring
  · unfold chudnovskyJetLen
    refine Nat.mul_le_mul ?_ ?_
    · exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _))
    · have hbase : c * (t + 1) * (k + 1) * (h + 1) ≤ c * T * K * (h + 1) + 1 := by
        have h1 : c * (t + 1) * (k + 1) ≤ c * T * K :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hk
        exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_succ _)
      exact (Nat.pow_le_pow_left hbase _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

/-- **Siegel step for the Chudnovsky index set.** Under the count `4 T K D² ≤ L₁ L₂` there are
polynomials `p (i, j) ∈ ℤ[X]`, `i < L₁`, `j < L₂`, not all zero, of degree at most
`chudnovskyJetDeg` and controlled length, such that for every `t < T` and `k < K` the combination
`∑ p (i, j) (θ) * jet i j t k` is annihilated by every `β j`. -/
theorem chudnovsky_siegel_step {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h c : ℕ}
    {jet : ℕ → ℕ → ℕ → ℕ → ℂ}
    (hjet : ∀ i j t k : ℕ, Rep θ β b (2 * i + j + t) (δ * (2 * i + j + t))
      ((c * (t + 1) * (k + 1) * (h + 1)) ^ (2 * i + j + t + 1)) (jet i j t k))
    (hD : 1 ≤ D) {L₁ L₂ T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hcount : 4 * (T * K) * D ^ 2 ≤ L₁ * L₂) :
    ∃ p : Fin L₁ × Fin L₂ → ℤ[X], (∃ lam, p lam ≠ 0) ∧
      (∀ lam, (p lam).natDegree ≤ chudnovskyJetDeg b δ L₁ L₂ T) ∧
      (∀ lam, polyLen (p lam) ≤ (chudnovskyJetDeg b δ L₁ L₂ T + 1) *
        (L₁ * L₂ * (chudnovskyJetDeg b δ L₁ L₂ T + 1) * chudnovskyJetLen b c h L₁ L₂ T K)) ∧
      ∀ t < T, ∀ k < K, ∀ j : Fin D,
        (aeval θ b) ^ (2 * L₁ + L₂ + T) *
          (∑ lam : Fin L₁ × Fin L₂, aeval θ (p lam) * jet lam.1 lam.2 t k) * β j = 0 := by
  have hrep : ∀ (r : Fin T × Fin K) (lam : Fin L₁ × Fin L₂),
      Rep θ β b (2 * L₁ + L₂ + T) (chudnovskyJetDeg b δ L₁ L₂ T)
        (chudnovskyJetLen b c h L₁ L₂ T K) (jet lam.1 lam.2 r.1 r.2) := fun r lam =>
    rep_jet_uniform hjet lam.1.isLt lam.2.isLt r.1.isLt r.2.isLt
  have hcardι : Fintype.card (Fin T × Fin K) = T * K := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hcardΛ : Fintype.card (Fin L₁ × Fin L₂) = L₁ * L₂ := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hcount' : 2 * (Fintype.card (Fin T × Fin K) * D ^ 2 *
      (2 * chudnovskyJetDeg b δ L₁ L₂ T + 1)) ≤
      Fintype.card (Fin L₁ × Fin L₂) * (chudnovskyJetDeg b δ L₁ L₂ T + 1) := by
    rw [hcardι, hcardΛ]
    calc 2 * (T * K * D ^ 2 * (2 * chudnovskyJetDeg b δ L₁ L₂ T + 1))
        ≤ 2 * (T * K * D ^ 2 * (2 * (chudnovskyJetDeg b δ L₁ L₂ T + 1))) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
          omega
      _ = 4 * (T * K) * D ^ 2 * (chudnovskyJetDeg b δ L₁ L₂ T + 1) := by ring
      _ ≤ L₁ * L₂ * (chudnovskyJetDeg b δ L₁ L₂ T + 1) := Nat.mul_le_mul_right _ hcount
  obtain ⟨p, hp0, hpd, hpl, hpz⟩ := siegel_step_of_rep hrep
    (by rw [hcardι]; exact Nat.mul_pos hT hK) hD (one_le_chudnovskyJetLen b c h L₁ L₂ T K) hcount'
  rw [hcardΛ] at hpl
  exact ⟨p, hp0, hpd, hpl, fun t ht k hk j => hpz (⟨t, ht⟩, ⟨k, hk⟩) j⟩

/-- **Siegel step, exact zeros.** If moreover `b(θ) ≠ 0` and some `β j ≠ 0`, the combinations
`∑ p (i, j) (θ) * jet i j t k` vanish for every `t < T` and `k < K`. -/
theorem chudnovsky_siegel_step_exact {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h c : ℕ}
    {jet : ℕ → ℕ → ℕ → ℕ → ℂ}
    (hjet : ∀ i j t k : ℕ, Rep θ β b (2 * i + j + t) (δ * (2 * i + j + t))
      ((c * (t + 1) * (k + 1) * (h + 1)) ^ (2 * i + j + t + 1)) (jet i j t k))
    (hb : aeval θ b ≠ 0) (hβ : ∃ j, β j ≠ 0) {L₁ L₂ T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hcount : 4 * (T * K) * D ^ 2 ≤ L₁ * L₂) :
    ∃ p : Fin L₁ × Fin L₂ → ℤ[X], (∃ lam, p lam ≠ 0) ∧
      (∀ lam, (p lam).natDegree ≤ chudnovskyJetDeg b δ L₁ L₂ T) ∧
      (∀ lam, polyLen (p lam) ≤ (chudnovskyJetDeg b δ L₁ L₂ T + 1) *
        (L₁ * L₂ * (chudnovskyJetDeg b δ L₁ L₂ T + 1) * chudnovskyJetLen b c h L₁ L₂ T K)) ∧
      ∀ t < T, ∀ k < K,
        ∑ lam : Fin L₁ × Fin L₂, aeval θ (p lam) * jet lam.1 lam.2 t k = 0 := by
  obtain ⟨j₀, hj₀⟩ := hβ
  have hD : 1 ≤ D := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact j₀.elim0
  obtain ⟨p, hp0, hpd, hpl, hpz⟩ := chudnovsky_siegel_step hjet hD hT hK hcount
  refine ⟨p, hp0, hpd, hpl, fun t ht k hk => ?_⟩
  have h1 := hpz t ht k hk j₀
  rcases mul_eq_zero.mp h1 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h3) hb
    · exact h3
  · exact absurd h2 hj₀

/-- **A table for the auxiliary jets.** For polynomials `p (i, j)` of degree at most `dp` and
length at most `hp`, the combination `∑ p (i, j) (θ) * jet i j t k` with `t < T`, `k < K` has a
multiplication table with exponent `2 L₁ + L₂ + T`, degree `dp + chudnovskyJetDeg` and length
`L₁ L₂ hp chudnovskyJetLen`. -/
theorem rep_aux_jet {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h c : ℕ}
    {jet : ℕ → ℕ → ℕ → ℕ → ℂ}
    (hjet : ∀ i j t k : ℕ, Rep θ β b (2 * i + j + t) (δ * (2 * i + j + t))
      ((c * (t + 1) * (k + 1) * (h + 1)) ^ (2 * i + j + t + 1)) (jet i j t k))
    {L₁ L₂ : ℕ} (p : Fin L₁ × Fin L₂ → ℤ[X]) {dp hp : ℕ} (hpd : ∀ lam, (p lam).natDegree ≤ dp)
    (hpl : ∀ lam, polyLen (p lam) ≤ hp) {T K t k : ℕ} (ht : t < T) (hk : k < K) :
    Rep θ β b (2 * L₁ + L₂ + T) (dp + chudnovskyJetDeg b δ L₁ L₂ T)
      (L₁ * L₂ * (hp * chudnovskyJetLen b c h L₁ L₂ T K))
      (∑ lam : Fin L₁ × Fin L₂, aeval θ (p lam) * jet lam.1 lam.2 t k) := by
  have hterm : ∀ lam ∈ (Finset.univ : Finset (Fin L₁ × Fin L₂)),
      Rep θ β b (2 * L₁ + L₂ + T) (dp + chudnovskyJetDeg b δ L₁ L₂ T)
        (hp * chudnovskyJetLen b c h L₁ L₂ T K) (aeval θ (p lam) * jet lam.1 lam.2 t k) :=
    fun lam _ =>
      ((rep_jet_uniform hjet lam.1.isLt lam.2.isLt ht hk).poly_mul (p lam)).mono
        (Nat.add_le_add_right (hpd lam) _) (Nat.mul_le_mul_right _ (hpl lam))
  have hsum := rep_sum Finset.univ
    (fun lam : Fin L₁ × Fin L₂ => aeval θ (p lam) * jet lam.1 lam.2 t k) hterm
  have hcard : (Finset.univ : Finset (Fin L₁ × Fin L₂)).card = L₁ * L₂ := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at hsum
  exact hsum

/-- **O3 (the count is needed).** With one condition, one unknown, `D = 1`, degree `d = 0` and
the number `1` (whose table is the identity), the count `2 ≤ 1` fails, and no nonzero polynomial
of degree zero satisfies the conclusion of the Siegel step. -/
theorem o3_siegel_step_count_needed (θ : ℂ) :
    ¬ ∃ p : Unit → ℤ[X], (∃ lam, p lam ≠ 0) ∧ (∀ lam, (p lam).natDegree ≤ 0) ∧
      ∀ (_r : Unit) (j : Fin 1),
        (aeval θ (1 : ℤ[X])) ^ 0 * (∑ lam : Unit, aeval θ (p lam) * (1 : ℂ)) *
          (fun _ : Fin 1 => (1 : ℂ)) j = 0 := by
  rintro ⟨p, ⟨lam, hne⟩, hdeg, hz⟩
  have h1 := hz () 0
  simp only [pow_zero, one_mul, mul_one, Finset.univ_unique, Finset.sum_singleton] at h1
  have hC : p () = C ((p ()).coeff 0) := Polynomial.eq_C_of_natDegree_le_zero (hdeg ())
  rw [hC, aeval_C] at h1
  have h2 : ((p ()).coeff 0 : ℤ) = 0 := by
    have h3 : (((p ()).coeff 0 : ℤ) : ℂ) = 0 := by simpa using h1
    exact_mod_cast h3
  apply hne
  cases lam
  rw [hC, h2, C_0]

end PiTower.Staging.W25CH7ChudnovskySiegelStep
