import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.CoupledComplexTowerRank4
import PiTower.Verified.GeometricGridGelfondQuartic
import PiTower.Verified.MoonshotGaloisEquivariantBarrier
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.Round8GaGm4ThreeFourAndEuler
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.SixExponentials
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.TijdemanZeroEstimate

/-
# Gel'fond 1949 Cubic Algebraic Independence (`3 × 3` Boundary Engine)

Unconditional formalization of the derivative-free `3 × 3` (`G_a × G_m^3`, boundary
equality `3 * 3 = 3 + 2 * 3`) Gel'fond method via asymmetric degree/size growth and
variable-radius Schwarz interpolation (`R = (2 * m + 3) * r`), yielding Gel'fond's 1949
theorem on algebraic independence of `exp(β * lam)` and `exp(β ^ 2 * lam)` when
`(minpoly ℚ β).natDegree = 3`.
-/

namespace PiTower.Staging.W15A2GelfondCubicBoundaryEngine

open scoped Cardinal Polynomial
open Filter IntermediateField Polynomial
open PiTower.PiTowerTrdegTwo
open PiTower.Round8GaGm4ThreeFourAndEuler
open PiTower.SylvesterResultantAndGelfond
open PiTower.AsymmetricGelfondAndBarrierLw

/- ## Section 1: `3 × 3` Generator Monomials and Multiplication Tables -/

/-- Generator monomial `(∑ s_i x_i) ^ l * ∏_{q : Fin 3 × Fin 3} E_{q.1, q.2}^{s_{q.1} μ_{q.2}}`. -/
def word33 (x : Fin 3 → ℂ) (E : Fin 3 → Fin 3 → ℂ) (s : Fin 3 → ℕ) (l : ℕ) (μ : Fin 3 → ℕ) : ℂ :=
  gridPt3 x s ^ l * ∏ q : Fin 3 × Fin 3, E q.1 q.2 ^ (s q.1 * μ q.2)

/-- Common denominator exponent on `[0, S]^3 × [0, L0] × [0, L1]^3` (`3 * 3 = 9`). -/
def paramT33 (S L0 L1 : ℕ) : ℕ := L0 + 9 * S * L1

/-- Uniform `ℓ¹`-length bound for multiplication tables of `word33`. -/
def wordLen33 (D h S L0 L1 : ℕ) : ℕ :=
  D ^ 10 * (3 * D * S * h) ^ L0 * (D * h) ^ paramT33 S L0 L1

/-- Bound for the number of integer unknowns of the `3 × 3` Siegel system. -/
def paramN33 (δ S L0 L1 : ℕ) : ℕ := (L0 + 1) * (L1 + 1) ^ 3 * (δ * paramT33 S L0 L1 + 1)

/-- Multiplication tables of the `3 × 3` generator monomials, uniform on the grid. -/
theorem rep_word33 {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h : ℕ}
    {x : Fin 3 → ℂ} {E : Fin 3 → Fin 3 → ℂ}
    (hgx : ∀ i, Rep θ β b 1 δ h (x i)) (hgE : ∀ i j, Rep θ β b 1 δ h (E i j))
    (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hD : 1 ≤ D) (hh : 1 ≤ h)
    {S L0 L1 : ℕ} (hS : 1 ≤ S) (s : Fin 3 → ℕ) (l : ℕ) (μ : Fin 3 → ℕ)
    (hs : ∀ i, s i ≤ S) (hl : l ≤ L0) (hμ : ∀ j, μ j ≤ L1) :
    Rep θ β b (paramT33 S L0 L1) (δ * paramT33 S L0 L1) (wordLen33 D h S L0 L1)
      (word33 x E s l μ) := by
  have hz : Rep θ β b 1 δ (3 * (S * h)) (gridPt3 x s) := by
    have h1 := rep_sum (θ := θ) (β := β) (b := b) (Finset.univ : Finset (Fin 3))
      (fun i => (s i : ℂ) * x i) (T := 1) (d := δ) (h := S * h)
      (fun i _ => ((hgx i).natCast_mul (s i)).mono le_rfl (Nat.mul_le_mul_right h (hs i)))
    simpa [gridPt3] using h1
  have hzl : Rep θ β b l (l * δ) ((3 * D * S * h) ^ l) (gridPt3 x s ^ l) := by
    have h1 := hz.pow l
    have e : D * (3 * (S * h)) = 3 * D * S * h := by ring
    rwa [e, mul_one] at h1
  have hE : ∀ q ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
      Rep θ β b (s q.1 * μ q.2) (s q.1 * μ q.2 * δ) ((D * h) ^ (s q.1 * μ q.2))
        (E q.1 q.2 ^ (s q.1 * μ q.2)) := fun q _ => by
    have h1 := (hgE q.1 q.2).pow (s q.1 * μ q.2)
    rwa [mul_one] at h1
  have hprod := rep_prod (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun q => E q.1 q.2 ^ (s q.1 * μ q.2)) (fun q => s q.1 * μ q.2) hE
  rw [show (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 by simp] at hprod
  have he_le : ∑ q : Fin 3 × Fin 3, s q.1 * μ q.2 ≤ 9 * S * L1 :=
    (Finset.sum_le_sum fun q _ => Nat.mul_le_mul (hs q.1) (hμ q.2)).trans
      (by simp [mul_assoc])
  obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le (Nat.add_le_add hl he_le)
  have hpad := (hzl.mul hprod).pad k
  have hD0 : 0 < D * h := Nat.mul_pos hD hh
  have hbase : 0 < 3 * D * S * h := by positivity
  unfold wordLen33 paramT33 word33
  rw [hk']
  refine hpad.mono ?_ ?_
  · calc k * b.natDegree + (l * δ + (∑ q : Fin 3 × Fin 3, s q.1 * μ q.2) * δ)
        ≤ k * δ + (l * δ + (∑ q : Fin 3 × Fin 3, s q.1 * μ q.2) * δ) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left k hbδ) _
      _ = δ * (l + ∑ q : Fin 3 × Fin 3, s q.1 * μ q.2 + k) := by ring
  · have h1 : polyLen b ^ k ≤ (D * h) ^ k :=
      Nat.pow_le_pow_left (hbh.trans (Nat.le_mul_of_pos_left h hD)) k
    have h2 : (3 * D * S * h) ^ l ≤ (3 * D * S * h) ^ L0 := Nat.pow_le_pow_right hbase hl
    have h3 : (D * h) ^ (k + ∑ q : Fin 3 × Fin 3, s q.1 * μ q.2) ≤
        (D * h) ^ (l + ∑ q : Fin 3 × Fin 3, s q.1 * μ q.2 + k) :=
      Nat.pow_le_pow_right hD0 (by omega)
    calc polyLen b ^ k * (D * ((3 * D * S * h) ^ l *
          (D ^ 9 * (D * h) ^ ∑ q : Fin 3 × Fin 3, s q.1 * μ q.2)))
        ≤ (D * h) ^ k * (D * ((3 * D * S * h) ^ L0 *
          (D ^ 9 * (D * h) ^ ∑ q : Fin 3 × Fin 3, s q.1 * μ q.2))) := by gcongr
      _ = D ^ 10 * (3 * D * S * h) ^ L0 *
          (D * h) ^ (k + ∑ q : Fin 3 × Fin 3, s q.1 * μ q.2) := by ring
      _ ≤ D ^ 10 * (3 * D * S * h) ^ L0 *
          (D * h) ^ (l + ∑ q : Fin 3 × Fin 3, s q.1 * μ q.2 + k) := Nat.mul_le_mul_left _ h3

private theorem auxFun_gridPt3 (θ : ℂ) (x y : Fin 3 → ℂ) {L0 L1 : ℕ}
    (p : Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)) → ℤ[X]) (s : Fin 3 → ℕ) :
    auxFun θ y p (gridPt3 x s) = ∑ lam, aeval θ (p lam) *
      word33 x (fun i j => Complex.exp (x i * y j)) s lam.1 (fun j => (lam.2 j : ℕ)) := by
  have hexp : ∀ μ : Fin 3 → ℕ, Complex.exp (freq y μ * gridPt3 x s) =
      ∏ q : Fin 3 × Fin 3, Complex.exp (x q.1 * y q.2) ^ (s q.1 * μ q.2) := by
    intro μ
    have hsum : freq y μ * gridPt3 x s =
        ∑ q : Fin 3 × Fin 3, ((s q.1 * μ q.2 : ℕ) : ℂ) * (x q.1 * y q.2) := by
      unfold freq gridPt3
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hsum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun q _ => Complex.exp_nat_mul _ _
  unfold auxFun
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [eval_auxCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold word33
  rw [hexp]; ring

private theorem norm_gridPt3_le_three (x : Fin 3 → ℂ) (s : Fin 3 → ℕ) {S : ℕ}
    (hs : ∀ i, s i ≤ S) {X : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) : ‖gridPt3 x s‖ ≤ S * X := by
  unfold gridPt3
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(s i : ℂ) * x i‖ ≤ ∑ i, (S : ℝ) * ‖x i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (norm_nonneg _)
    _ = S * ∑ i, ‖x i‖ := by rw [Finset.mul_sum]
    _ ≤ S * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)

private theorem gridPt3_injective_three {x : Fin 3 → ℂ} (hx : LinearIndependent ℚ x) :
    Function.Injective (gridPt3 x) := by
  intro s s' hEq
  rw [Fintype.linearIndependent_iff] at hx
  have hg := hx (fun i => (s i : ℚ) - (s' i : ℚ)) (by
    simp only [gridPt3, Rat.smul_def] at hEq ⊢
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.mp (hg i)

private theorem card_image_gridPt3 {x : Fin 3 → ℂ} (hx : LinearIndependent ℚ x) (S : ℕ) :
    (Finset.univ.image (fun s : Fin 3 → Fin S => gridPt3 x (fun i => (s i : ℕ)))).card = S ^ 3 := by
  have hinj : Function.Injective (fun s : Fin 3 → Fin S => gridPt3 x (fun i => (s i : ℕ))) := by
    intro s s' hss; funext i; exact Fin.ext (congrFun (gridPt3_injective_three hx hss) i)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/- ## Section 2: Siegel Step for the `3 × 3` Boundary Grid -/

/-- Siegel's lemma over `ℤ[θ]` for the `3 × 3` grid. -/
theorem siegel_step_three_three {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]}
    {x : Fin 3 → ℂ} {E : Fin 3 → Fin 3 → ℂ} {S L0 L1 T d B : ℕ}
    (hw : ∀ (s : Fin 3 → Fin S) (l : Fin (L0 + 1)) (μ : Fin 3 → Fin (L1 + 1)),
      Rep θ β b T d B (word33 x E (fun i => (s i : ℕ)) l (fun j => (μ j : ℕ))))
    (hS : 1 ≤ S) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (S ^ 3 * D ^ 2 * (2 * d + 1)) ≤ (L0 + 1) * (L1 + 1) ^ 3 * (d + 1)) :
    ∃ p : Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)) → ℤ[X],
      (∃ lam, p lam ≠ 0) ∧ (∀ lam, (p lam).natDegree ≤ d) ∧
      (∀ lam, polyLen (p lam) ≤ (d + 1) * ((L0 + 1) * (L1 + 1) ^ 3 * (d + 1) * B)) ∧
      ∀ (s : Fin 3 → Fin S) (j : Fin D),
        (aeval θ b) ^ T * (∑ lam, aeval θ (p lam) *
          word33 x E (fun i => (s i : ℕ)) lam.1 (fun k => (lam.2 k : ℕ))) * β j = 0 := by
  classical
  choose Q hQd hQl hQ using hw
  let A : ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) →
      ((Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1))) × Fin (d + 1)) → ℤ := fun r c =>
    if (c.2 : ℕ) ≤ (r.2.2.2 : ℕ) then
      (Q r.1 c.1.1 c.1.2 r.2.1 r.2.2.1).coeff ((r.2.2.2 : ℕ) - (c.2 : ℕ))
    else 0
  have hcardι : Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) =
      S ^ 3 * D ^ 2 * (2 * d + 1) := by simp [Fintype.card_fin]; ring
  have hcardκ : Fintype.card ((Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1))) × Fin (d + 1)) =
      (L0 + 1) * (L1 + 1) ^ 3 * (d + 1) := by simp [Fintype.card_fin]
  have hA : ∀ r c, |A r c| ≤ (B : ℤ) := fun r c => by
    simp only [A]
    split_ifs with hle
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (natAbs_coeff_le_polyLen _ _).trans (hQl r.1 c.1.1 c.1.2 r.2.1 r.2.2.1)
    · simp
  have hK1 : 1 ≤ Fintype.card ((Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1))) × Fin (d + 1)) * B := by
    rw [hcardκ]; exact Nat.mul_pos (by positivity) hB
  have hM0 : Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]
    exact ne_of_gt (by positivity)
  have hMN2 : 2 * Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≤
      Fintype.card ((Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1))) × Fin (d + 1)) := by
    rw [hcardι, hcardκ]; exact hcount
  have hcard :
      (Fintype.card ((Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1))) × Fin (d + 1)) * B *
          (Fintype.card ((Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1))) × Fin (d + 1)) * B) + 1) ^
        Fintype.card ((Fin 3 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) <
      (Fintype.card ((Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1))) × Fin (d + 1)) * B + 1) ^
        Fintype.card ((Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1))) × Fin (d + 1)) := by
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega) ?_
    exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0).trans_le
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)) → ℤ[X] := fun lam =>
    ∑ k : Fin (d + 1), C (c (lam, k)) * X ^ (k : ℕ)
  have hpcoeff : ∀ lam (k : Fin (d + 1)), (p lam).coeff (k : ℕ) = c (lam, k) := fun lam k => by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [show ¬ ((k : ℕ) = (k' : ℕ)) from fun h => hk' (Fin.ext h.symm)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  refine ⟨p, ⟨c0.1, fun h0 => ?_⟩, fun lam => ?_, fun lam => ?_, fun s j => ?_⟩
  · have h1 := hpcoeff c0.1 c0.2; rw [h0, Polynomial.coeff_zero] at h1; exact hc0 h1.symm
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
  · refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin (d + 1), polyLen (C (c (lam, k)) * X ^ (k : ℕ))
        ≤ ∑ _k : Fin (d + 1), (L0 + 1) * (L1 + 1) ^ 3 * (d + 1) * B :=
          Finset.sum_le_sum fun k _ => by
            rw [polyLen_C_mul_X_pow]
            exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hcH (lam, k))
      _ = (d + 1) * ((L0 + 1) * (L1 + 1) ^ 3 * (d + 1) * B) := by simp
  · have hpoly : ∀ i : Fin D, ∑ lam : Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)),
        p lam * Q s lam.1 lam.2 i j = 0 := fun i => by
      ext n; rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      simp_rw [show ∀ lam, (p lam * Q s lam.1 lam.2 i j).coeff n = ∑ k : Fin (d + 1), c (lam, k) *
          (if (k : ℕ) ≤ n then (Q s lam.1 lam.2 i j).coeff (n - (k : ℕ)) else 0) from fun lam => by
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']]
      by_cases hn : n < 2 * d + 1
      · have h1 := hcz (s, i, j, ⟨n, hn⟩); rw [Fintype.sum_prod_type] at h1
        exact Eq.trans (Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun k _ =>
          mul_comm _ _) h1
      · refine Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun k _ => ?_
        have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hdeg : (Q s lam.1 lam.2 i j).natDegree < n - (k : ℕ) :=
          lt_of_le_of_lt (hQd s lam.1 lam.2 i j) (by omega)
        simp only [show (k : ℕ) ≤ n by omega, ↓reduceIte,
          Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    calc (aeval θ b) ^ T * (∑ lam, aeval θ (p lam) *
          word33 x E (fun i => (s i : ℕ)) lam.1 (fun k => (lam.2 k : ℕ))) * β j
        = ∑ lam : Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)), aeval θ (p lam) *
            ((aeval θ b) ^ T * word33 x E (fun i => (s i : ℕ)) lam.1 (fun k => (lam.2 k : ℕ)) *
              β j) := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ lam : Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)), aeval θ (p lam) *
            ∑ i, aeval θ (Q s lam.1 lam.2 i j) * β i :=
          Finset.sum_congr rfl fun lam _ => by rw [hQ s lam.1 lam.2 j]
      _ = ∑ i, aeval θ (∑ lam : Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)),
            p lam * Q s lam.1 lam.2 i j) * β i := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [hpoly]

/- ## Section 3: Zero Estimate, Variable-Radius Schwarz Bound, and One Step -/

/-- Tijdeman zero estimate on `[0, S1)^3` for the `3 × 3` auxiliary function. -/
theorem exists_grid_ne_zero_three_three {θ : ℂ} (hθ : Transcendental ℚ θ) {x y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ lam, p lam ≠ 0)
    {S1 : ℕ} {X Y : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) (hY : ∑ j, ‖y j‖ ≤ Y)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 3 * (L0 + 1) : ℕ) : ℝ) + 9 * (S1 * X) * (L1 * Y) <
      (S1 : ℝ) ^ 3) :
    ∃ s : Fin 3 → Fin S1, auxFun θ y p (gridPt3 x (fun i => (s i : ℕ))) ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  have hX0 : 0 ≤ X := (Finset.sum_nonneg fun i _ => norm_nonneg (x i)).trans hX
  have hY0 : 0 ≤ Y := (Finset.sum_nonneg fun j _ => norm_nonneg (y j)).trans hY
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 3 → Fin S1 => gridPt3 x (fun i => (s i : ℕ)))
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_simple_zero_count_bound
    (auxCoeff θ p) (fun μ : Fin 3 → Fin (L1 + 1) => freq y (fun j => (μ j : ℕ)))
    (fun _ => L0) (fun μ => natDegree_auxCoeff_le θ p μ) (auxFun_ne_zero hθ hy hp)
    (mul_nonneg (Nat.cast_nonneg _) hX0)
    (fun μ => norm_freq_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY) Z
    (fun c hc => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc; exact norm_gridPt3_le_three x _ (fun i => (s i).isLt.le) hX)
    (fun c hc => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc; exact hall s)
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound
    (mul_nonneg (Nat.cast_nonneg _) hX0) (mul_nonneg (Nat.cast_nonneg _) hY0) hbound
  rw [show (∑ _μ : Fin 3 → Fin (L1 + 1), (L0 + 1)) = (L1 + 1) ^ 3 * (L0 + 1) by simp [Fintype.card_fin],
    card_image_gridPt3 hx S1] at hrat
  push_cast at hrat htij; linarith

/-- Variable-radius Schwarz interpolation bound on `[0, S0)^3 ⊆ [0, S1)^3` with circle radius
`R = (2 * m + 3) * (S1 * X)` giving gain `((m : ℝ) + 1) ^ (S0 ^ 3)`. -/
theorem schwarz_grid_bound_three_three {θ : ℂ} {x y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) {L0 L1 : ℕ}
    {p : Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)) → ℤ[X]}
    {S0 S1 : ℕ} (hS : S0 ≤ S1) (hS1 : 1 ≤ S1) {X : ℝ} (hX0 : 0 < X) (hX : ∑ i, ‖x i‖ ≤ X)
    (hzero : ∀ s : Fin 3 → Fin S0, auxFun θ y p (gridPt3 x (fun i => (s i : ℕ))) = 0)
    (m : ℕ) {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hcirc : ∀ w : ℂ, ‖w‖ = (2 * (m : ℝ) + 3) * ((S1 : ℝ) * X) → ‖auxFun θ y p w‖ ≤ Bc)
    (s : Fin 3 → Fin S1) :
    ‖auxFun θ y p (gridPt3 x (fun i => (s i : ℕ)))‖ * ((m : ℝ) + 1) ^ (S0 ^ 3) ≤ Bc := by
  classical
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 3 → Fin S0 => gridPt3 x (fun i => (s i : ℕ)))
  have hr0 : (0 : ℝ) < (S1 : ℝ) * X := mul_pos (by exact_mod_cast hS1) hX0
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsch := PiTower.SchneiderEngine.schwarz_interpolation_bound
    (differentiable_auxFun θ y p) Z
    (fun c hc => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc; exact hzero t)
    hr0.le (by nlinarith : (S1 : ℝ) * X < (2 * (m : ℝ) + 3) * ((S1 : ℝ) * X)) hBc
    (fun c hc => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
                    exact norm_gridPt3_le_three x _ (fun i => ((t i).isLt.le).trans hS) hX)
    (norm_gridPt3_le_three x _ (fun i => (s i).isLt.le) hX) hcirc
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hratio : (2 * ((S1 : ℝ) * X)) / ((2 * (m : ℝ) + 3) * ((S1 : ℝ) * X) - (S1 : ℝ) * X) =
      1 / ((m : ℝ) + 1) := by
    rw [show (2 * (m : ℝ) + 3) * ((S1 : ℝ) * X) - (S1 : ℝ) * X =
      2 * ((m : ℝ) + 1) * ((S1 : ℝ) * X) by ring]
    field_simp [hr0.ne', hmpos.ne']
  rw [hratio, card_image_gridPt3 hx S0] at hsch
  calc ‖auxFun θ y p (gridPt3 x (fun i => (s i : ℕ)))‖ * ((m : ℝ) + 1) ^ (S0 ^ 3)
      ≤ Bc * (1 / ((m : ℝ) + 1)) ^ (S0 ^ 3) * ((m : ℝ) + 1) ^ (S0 ^ 3) :=
        mul_le_mul_of_nonneg_right hsch (by positivity)
    _ = Bc := by rw [mul_assoc, ← mul_pow, show (1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = 1 by
        field_simp, one_pow, mul_one]

/-- Explicit natural-number bound for `‖P(θ)‖ * (m + 1) ^ (S0 ^ 3)` produced by one step. -/
def finalNat33 (D δ h Θn Xn Yn ρn S L0 L1 m : ℕ) : ℕ :=
  (h * Θn ^ δ) ^ paramT33 S L0 L1 *
    (paramN33 δ S L0 L1 ^ 2 * wordLen33 D h S L0 L1 * Θn ^ (δ * paramT33 S L0 L1) *
      ((2 * m + 3) * S * Xn) ^ L0 * 3 ^ ((2 * m + 3) * S * Xn * L1 * Yn)) *
    (D.factorial * (paramN33 δ S L0 L1 ^ 2 * wordLen33 D h S L0 L1 ^ 2) ^ D *
      Θn ^ (2 * D * δ * paramT33 S L0 L1) * ρn)

private theorem paramT33_mono {S0 S1 : ℕ} (hS : S0 ≤ S1) (L0 L1 : ℕ) :
    paramT33 S0 L0 L1 ≤ paramT33 S1 L0 L1 :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)) _

private theorem paramN33_mono (δ : ℕ) {S0 S1 : ℕ} (hS : S0 ≤ S1) (L0 L1 : ℕ) :
    paramN33 δ S0 L0 L1 ≤ paramN33 δ S1 L0 L1 :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (paramT33_mono hS L0 L1)) _)

private theorem wordLen33_mono {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) {S0 S1 : ℕ} (hS : S0 ≤ S1)
    (L0 L1 : ℕ) : wordLen33 D h S0 L0 L1 ≤ wordLen33 D h S1 L0 L1 := by
  unfold wordLen33
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    (Nat.pow_le_pow_right (Nat.mul_pos hD hh) (paramT33_mono hS L0 L1))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)

/-- One step of Gel'fond's `3 × 3` boundary method with Schwarz radius `(2 * m + 3) * S1 * Xn`. -/
theorem core_step_three_three {θ : ℂ} (hθ : Transcendental ℚ θ) {x y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hh : 1 ≤ h)
    (hgx : ∀ i, Rep θ β b 1 δ h (x i))
    (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j)))
    {Θn Xn Yn ρn : ℕ} (hΘ1 : 1 ≤ Θn) (hΘ : ‖θ‖ ≤ Θn) (hX1 : 1 ≤ Xn)
    (hX : ∑ i, ‖x i‖ ≤ Xn) (hY : ∑ j, ‖y j‖ ≤ Yn) (k0 : Fin D)
    (hρ : ∑ j, ‖β j‖ ≤ ρn * ‖β k0‖)
    {S0 S1 L0 L1 m : ℕ} (hS0 : 1 ≤ S0) (hS01 : S0 ≤ S1)
    (hcount : 2 * (S0 ^ 3 * D ^ 2 * (2 * (δ * paramT33 S0 L0 L1) + 1)) ≤
      (L0 + 1) * (L1 + 1) ^ 3 * (δ * paramT33 S0 L0 L1 + 1))
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 3 * (L0 + 1) : ℕ) : ℝ) + 9 * (S1 * Xn) * (L1 * Yn) <
      (S1 : ℝ) ^ 3) :
    ∃ P : ℤ[X], P ≠ 0 ∧
      P.natDegree ≤ 2 * D * δ * paramT33 S1 L0 L1 ∧
      polyLen P ≤ D.factorial * (paramN33 δ S1 L0 L1 ^ 2 * wordLen33 D h S1 L0 L1 ^ 2) ^ D ∧
      ‖aeval θ P‖ * ((m : ℝ) + 1) ^ (S0 ^ 3) ≤
        (finalNat33 D δ h Θn Xn Yn ρn S1 L0 L1 m : ℝ) := by
  classical
  have hS1 : 1 ≤ S1 := hS0.trans hS01
  have hT01 := paramT33_mono hS01 L0 L1
  have hN01 := paramN33_mono δ hS01 L0 L1
  have hB01 := wordLen33_mono hD hh hS01 L0 L1
  have hB0 : 1 ≤ wordLen33 D h S0 L0 L1 := by unfold wordLen33; exact Nat.succ_le_of_lt (by positivity)
  have hB1 : 1 ≤ wordLen33 D h S1 L0 L1 := by unfold wordLen33; exact Nat.succ_le_of_lt (by positivity)
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  have hbθ : aeval θ b ≠ 0 := aeval_ne_zero_of_transcendental hθ hb
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  have hw0 : ∀ (s : Fin 3 → Fin S0) (l : Fin (L0 + 1)) (μ : Fin 3 → Fin (L1 + 1)),
      Rep θ β b (paramT33 S0 L0 L1) (δ * paramT33 S0 L0 L1) (wordLen33 D h S0 L0 L1)
        (word33 x (fun i j => Complex.exp (x i * y j)) (fun i => (s i : ℕ)) l
          (fun j => (μ j : ℕ))) :=
    fun s l μ => rep_word33 hgx hgE hbδ hbh hD hh hS0 _ _ _ (fun i => (s i).isLt.le)
      (Nat.lt_succ_iff.mp l.isLt) (fun j => Nat.lt_succ_iff.mp (μ j).isLt)
  obtain ⟨p, hpne, hpdeg, hplen, hpzero⟩ := siegel_step_three_three hw0 hS0 hD hB0 hcount
  have hzero : ∀ s : Fin 3 → Fin S0, auxFun θ y p (gridPt3 x (fun i => (s i : ℕ))) = 0 := fun s => by
    rw [auxFun_gridPt3]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (hpzero s k0)).resolve_right hβk)).resolve_left
      (pow_ne_zero _ hbθ)
  obtain ⟨s1, hs1⟩ := exists_grid_ne_zero_three_three hθ hx hy hpne (S1 := S1) hX hY htij
  set Lp : ℕ := (δ * paramT33 S0 L0 L1 + 1) *
    ((L0 + 1) * (L1 + 1) ^ 3 * (δ * paramT33 S0 L0 L1 + 1) * wordLen33 D h S0 L0 L1)
  have hpnorm : ∀ lam, ‖aeval θ (p lam)‖ ≤ (Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT33 S0 L0 L1) := fun lam =>
    (norm_aeval_le_polyLen θ (p lam) hΘ1' hΘ (hpdeg lam)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hplen lam) (by positivity))
  have hS1' : (1 : ℝ) ≤ (S1 : ℝ) := by exact_mod_cast hS1
  have hX1' : (1 : ℝ) ≤ (Xn : ℝ) := by exact_mod_cast hX1
  have hSX : (1 : ℝ) ≤ (S1 : ℝ) * (Xn : ℝ) := one_le_mul_of_one_le_of_one_le hS1' hX1'
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hRm : (1 : ℝ) ≤ (2 * (m : ℝ) + 3) * ((S1 : ℝ) * (Xn : ℝ)) := by nlinarith
  have hXpos : (0 : ℝ) < (Xn : ℝ) := by linarith
  set Bc : ℝ := (((L0 + 1) * (L1 + 1) ^ 3 : ℕ) : ℝ) *
    ((Lp : ℝ) * (Θn : ℝ) ^ (δ * paramT33 S0 L0 L1)) *
    ((2 * (m : ℝ) + 3) * ((S1 : ℝ) * (Xn : ℝ))) ^ L0 *
    Real.exp ((L1 : ℝ) * (Yn : ℝ) * ((2 * (m : ℝ) + 3) * ((S1 : ℝ) * (Xn : ℝ))))
  have hBc0 : 0 ≤ Bc := by dsimp [Bc]; positivity
  have hsch := schwarz_grid_bound_three_three hx hS01 hS1 hXpos hX hzero m hBc0
    (fun w hw => norm_auxFun_le hpnorm hRm hY (le_of_eq hw)) s1
  set ξ : ℂ := auxFun θ y p (gridPt3 x (fun i => (s1 i : ℕ)))
  have hξrep : Rep θ β b (paramT33 S1 L0 L1) (δ * paramT33 S0 L0 L1 + δ * paramT33 S1 L0 L1)
      ((L0 + 1) * (L1 + 1) ^ 3 * (Lp * wordLen33 D h S1 L0 L1)) ξ := by
    dsimp [ξ]; rw [auxFun_gridPt3]
    have h1 := rep_sum (θ := θ) (β := β) (b := b)
      (Finset.univ : Finset (Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1))))
      (fun lam => aeval θ (p lam) * word33 x (fun i j => Complex.exp (x i * y j))
        (fun i => (s1 i : ℕ)) lam.1 (fun j => (lam.2 j : ℕ)))
      (T := paramT33 S1 L0 L1) (d := δ * paramT33 S0 L0 L1 + δ * paramT33 S1 L0 L1)
      (h := Lp * wordLen33 D h S1 L0 L1)
      (fun lam _ => ((rep_word33 hgx hgE hbδ hbh hD hh hS1 _ _ _ (fun i => (s1 i).isLt.le)
          (Nat.lt_succ_iff.mp lam.1.isLt)
          (fun j => Nat.lt_succ_iff.mp (lam.2 j).isLt)).poly_mul (p lam)).mono
          (Nat.add_le_add_right (hpdeg lam) _) (Nat.mul_le_mul_right _ (hplen lam)))
    rwa [show (Finset.univ : Finset (Fin (L0 + 1) × (Fin 3 → Fin (L1 + 1)))).card =
      (L0 + 1) * (L1 + 1) ^ 3 by simp [Fintype.card_fin]] at h1
  have hLp1 : 1 ≤ Lp := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L0 + 1) * (L1 + 1) ^ 3 * (Lp * wordLen33 D h S1 L0 L1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := norm_step hθ hb hβ hhF hs1 hξrep hΘ1' hΘ k0
  have hF_le : (L0 + 1) * (L1 + 1) ^ 3 * (Lp * wordLen33 D h S1 L0 L1) ≤
      paramN33 δ S1 L0 L1 ^ 2 * wordLen33 D h S1 L0 L1 ^ 2 := by
    rw [show (L0 + 1) * (L1 + 1) ^ 3 * (Lp * wordLen33 D h S1 L0 L1) =
        paramN33 δ S0 L0 L1 ^ 2 * (wordLen33 D h S0 L0 L1 * wordLen33 D h S1 L0 L1) by
      dsimp [Lp]; unfold paramN33; ring]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) (Nat.mul_le_mul_right _ hB01)).trans
      (le_of_eq (by ring))
  have hdM_le : D * (δ * paramT33 S0 L0 L1 + δ * paramT33 S1 L0 L1) ≤
      2 * D * δ * paramT33 S1 L0 L1 :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT01) _)).trans
      (le_of_eq (by ring))
  refine ⟨P, hPne, hPdeg.trans hdM_le,
    hPlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D)), ?_⟩
  have hβpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
  set G : ℕ := D.factorial * ((L0 + 1) * (L1 + 1) ^ 3 * (Lp * wordLen33 D h S1 L0 L1)) ^ D
  have h2 : ‖aeval θ P‖ ≤ ‖aeval θ b‖ ^ paramT33 S1 L0 L1 * ‖ξ‖ * ((G : ℝ) *
      (Θn : ℝ) ^ (D * (δ * paramT33 S0 L0 L1 + δ * paramT33 S1 L0 L1)) * (ρn : ℝ)) :=
    le_of_mul_le_mul_right (hPnorm.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hρ (by positivity)) (by positivity)) (by ring))) hβpos
  have hbnorm : ‖aeval θ b‖ ≤ ((h * Θn ^ δ : ℕ) : ℝ) := (norm_aeval_le_polyLen θ b hΘ1' hΘ hbδ).trans
    (by push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbh) (by positivity))
  have hexp : Real.exp ((L1 : ℝ) * (Yn : ℝ) * ((2 * (m : ℝ) + 3) * ((S1 : ℝ) * (Xn : ℝ)))) ≤
      ((3 ^ ((2 * m + 3) * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [show (L1 : ℝ) * (Yn : ℝ) * ((2 * (m : ℝ) + 3) * ((S1 : ℝ) * (Xn : ℝ))) =
      (((2 * m + 3) * S1 * Xn * L1 * Yn : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
    push_cast; exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have hBc_le : Bc ≤ ((paramN33 δ S1 L0 L1 ^ 2 * wordLen33 D h S1 L0 L1 *
      Θn ^ (δ * paramT33 S1 L0 L1) * ((2 * m + 3) * S1 * Xn) ^ L0 *
      3 ^ ((2 * m + 3) * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have hnat : (L0 + 1) * (L1 + 1) ^ 3 * Lp * Θn ^ (δ * paramT33 S0 L0 L1) *
        ((2 * m + 3) * S1 * Xn) ^ L0 ≤ paramN33 δ S1 L0 L1 ^ 2 * wordLen33 D h S1 L0 L1 *
          Θn ^ (δ * paramT33 S1 L0 L1) * ((2 * m + 3) * S1 * Xn) ^ L0 := by
      rw [show (L0 + 1) * (L1 + 1) ^ 3 * Lp = paramN33 δ S0 L0 L1 ^ 2 * wordLen33 D h S0 L0 L1 by
        dsimp [Lp]; unfold paramN33; ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) hB01)
        (Nat.pow_le_pow_right hΘ1 (Nat.mul_le_mul_left _ hT01)))
    rw [show Bc = (((L0 + 1) * (L1 + 1) ^ 3 * Lp * Θn ^ (δ * paramT33 S0 L0 L1) *
        ((2 * m + 3) * S1 * Xn) ^ L0 : ℕ) : ℝ) *
        Real.exp ((L1 : ℝ) * (Yn : ℝ) * ((2 * (m : ℝ) + 3) * ((S1 : ℝ) * (Xn : ℝ)))) by
      dsimp [Bc]; push_cast; ring]
    exact (mul_le_mul (by exact_mod_cast hnat) hexp (Real.exp_pos _).le (Nat.cast_nonneg _)).trans
      (le_of_eq (by push_cast; ring))
  have hG_le : (G : ℝ) * (Θn : ℝ) ^ (D * (δ * paramT33 S0 L0 L1 + δ * paramT33 S1 L0 L1)) *
      (ρn : ℝ) ≤ ((D.factorial * (paramN33 δ S1 L0 L1 ^ 2 * wordLen33 D h S1 L0 L1 ^ 2) ^ D *
        Θn ^ (2 * D * δ * paramT33 S1 L0 L1) * ρn : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right ρn (Nat.mul_le_mul
      (Nat.mul_le_mul_left D.factorial (Nat.pow_le_pow_left hF_le D))
      (Nat.pow_le_pow_right hΘ1 hdM_le))
  calc ‖aeval θ P‖ * ((m : ℝ) + 1) ^ (S0 ^ 3)
      ≤ ‖aeval θ b‖ ^ paramT33 S1 L0 L1 * (‖ξ‖ * ((m : ℝ) + 1) ^ (S0 ^ 3)) * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * paramT33 S0 L0 L1 + δ * paramT33 S1 L0 L1)) * (ρn : ℝ)) := by
        linarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ((m : ℝ) + 1) ^ (S0 ^ 3))]
    _ ≤ ((h * Θn ^ δ : ℕ) : ℝ) ^ paramT33 S1 L0 L1 *
          ((paramN33 δ S1 L0 L1 ^ 2 * wordLen33 D h S1 L0 L1 *
            Θn ^ (δ * paramT33 S1 L0 L1) * ((2 * m + 3) * S1 * Xn) ^ L0 *
            3 ^ ((2 * m + 3) * S1 * Xn * L1 * Yn) : ℕ) : ℝ) *
          ((D.factorial * (paramN33 δ S1 L0 L1 ^ 2 * wordLen33 D h S1 L0 L1 ^ 2) ^ D *
            Θn ^ (2 * D * δ * paramT33 S1 L0 L1) * ρn : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbnorm _)
          (hsch.trans hBc_le) (by positivity) (by positivity)) hG_le (by positivity) (by positivity)
    _ = (finalNat33 D δ h Θn Xn Yn ρn S1 L0 L1 m : ℝ) := by unfold finalNat33; push_cast; ring

/- ## Section 4: Boundary Schedule `L0 = 4 D^2 m^3`, `L1 = c1 m`, `S0 = c1 m^2` -/

private def EBNp (p : ℕ) (f : ℕ → ℕ) : Prop := ∃ W : ℕ, ∀ m : ℕ, 1 ≤ m → f m ≤ W ^ (m ^ p)

private theorem ebnp_const {p : ℕ} (c : ℕ) : EBNp p (fun _ => c) :=
  ⟨c + 1, fun m _ => (Nat.le_succ c).trans (Nat.le_self_pow (by positivity) (c + 1))⟩

private theorem ebnp_mul {p : ℕ} {f g : ℕ → ℕ} (hf : EBNp p f) (hg : EBNp p g) :
    EBNp p (fun m => f m * g m) := by
  obtain ⟨W, hW⟩ := hf; obtain ⟨V, hV⟩ := hg
  exact ⟨W * V, fun m hm => by rw [mul_pow]; exact Nat.mul_le_mul (hW m hm) (hV m hm)⟩

private theorem ebnp_pow {p : ℕ} {f : ℕ → ℕ} (hf : EBNp p f) (k : ℕ) :
    EBNp p (fun m => f m ^ k) := by
  obtain ⟨W, hW⟩ := hf
  exact ⟨W ^ k, fun m hm => by rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (hW m hm) k⟩

private theorem ebnp_const_pow {p : ℕ} (c : ℕ) {e : ℕ → ℕ} (k : ℕ)
    (he : ∀ m, 1 ≤ m → e m ≤ k * m ^ p) : EBNp p (fun m => c ^ e m) :=
  ⟨(c + 1) ^ k, fun m hm => by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_succ c) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos c) (he m hm))⟩

private theorem ebnp_poly {p : ℕ} (hp : 1 ≤ p) {f : ℕ → ℕ} (c k : ℕ)
    (hf : ∀ m, 1 ≤ m → f m ≤ c * m ^ k) : EBNp p f :=
  ⟨(c + 1) * 2 ^ k, fun m hm => by
    rw [mul_pow]
    have hmp : m ≤ m ^ p := Nat.le_self_pow (by omega) m
    have h1 : m ^ k ≤ (2 ^ k) ^ (m ^ p) := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left
        ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) hmp)) k
    exact (hf m hm).trans (Nat.mul_le_mul
      ((Nat.le_succ c).trans (Nat.le_self_pow (by positivity) (c + 1))) h1)⟩

private theorem ebn4_poly_pow {f e : ℕ → ℕ} (c k a : ℕ) (hf : ∀ m, 1 ≤ m → f m ≤ c * m ^ k)
    (he : ∀ m, 1 ≤ m → e m ≤ a * m ^ 3) : EBNp 4 (fun m => f m ^ e m) :=
  ⟨(c + 1) ^ a * 2 ^ (k * a), fun m hm => by
    have hbase : f m ≤ (c + 1) * m ^ k := (hf m hm).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have hm34 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm (by norm_num)
    calc f m ^ e m ≤ ((c + 1) * m ^ k) ^ e m := Nat.pow_le_pow_left hbase _
      _ ≤ ((c + 1) * m ^ k) ^ (a * m ^ 3) := Nat.pow_le_pow_right (by positivity) (he m hm)
      _ = (c + 1) ^ (a * m ^ 3) * m ^ (k * (a * m ^ 3)) := by rw [mul_pow, ← pow_mul]
      _ ≤ (c + 1) ^ (a * m ^ 4) * (2 ^ m) ^ (k * (a * m ^ 3)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos c) (Nat.mul_le_mul_left _ hm34))
            (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
      _ = ((c + 1) ^ a * 2 ^ (k * a)) ^ (m ^ 4) := by
          rw [mul_pow, pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring⟩

private theorem count_ok_three_three (D c1 m t : ℕ) :
    2 * ((c1 * m ^ 2) ^ 3 * D ^ 2 * (2 * t + 1)) ≤
      (4 * D ^ 2 * m ^ 3 + 1) * (c1 * m + 1) ^ 3 * (t + 1) := by
  have h1 : 2 * ((c1 * m ^ 2) ^ 3 * D ^ 2 * (2 * t + 1)) + 2 * ((c1 * m ^ 2) ^ 3 * D ^ 2) =
      4 * D ^ 2 * m ^ 3 * (c1 * m) ^ 3 * (t + 1) := by ring
  calc 2 * ((c1 * m ^ 2) ^ 3 * D ^ 2 * (2 * t + 1))
      ≤ 4 * D ^ 2 * m ^ 3 * (c1 * m) ^ 3 * (t + 1) := Nat.le.intro h1
    _ ≤ (4 * D ^ 2 * m ^ 3 + 1) * (c1 * m + 1) ^ 3 * (t + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _)
          (Nat.pow_le_pow_left (Nat.le_succ _) 3))

private theorem tijdeman_ok_three_three (D Xn Yn c1 : ℕ) (hc1 : 1 ≤ c1) {m : ℕ} (hm : 1 ≤ m) :
    (5 / 2 : ℝ) * (((c1 * m + 1) ^ 3 * (4 * D ^ 2 * m ^ 3 + 1) : ℕ) : ℝ) +
        9 * (((20 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2) * (c1 * m ^ 2) : ℕ) * (Xn : ℝ)) *
          (((c1 * m : ℕ) * (Yn : ℝ))) <
      (((20 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2) * (c1 * m ^ 2) : ℕ) : ℝ) ^ 3 := by
  set M0 : ℕ := 20 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2
  have hM1 : 1 ≤ M0 := by omega
  have hconst : 40 * (4 * D ^ 2 + 1) + 18 * M0 * Xn * Yn < 2 * M0 ^ 3 := by
    have h2 : M0 ^ 2 ≤ M0 ^ 3 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h3 : 20 * (4 * D ^ 2 + 1) ≤ M0 * (20 * (4 * D ^ 2 + 1)) := Nat.le_mul_of_pos_left _ hM1
    have h4 : M0 ^ 2 = M0 * (20 * (4 * D ^ 2 + 1)) + M0 * (9 * Xn * Yn) + 2 * M0 := by
      dsimp [M0]; ring
    have h5 : 18 * M0 * Xn * Yn = 2 * (M0 * (9 * Xn * Yn)) := by ring
    omega
  have hc1m : 1 ≤ c1 * m := Nat.mul_pos hc1 hm
  have hc1_23 : c1 ^ 2 ≤ c1 ^ 3 := Nat.pow_le_pow_right hc1 (by norm_num)
  have hm_36 : m ^ 3 ≤ m ^ 6 := Nat.pow_le_pow_right hm (by norm_num)
  have a1 : 4 * D ^ 2 * m ^ 3 + 1 ≤ (4 * D ^ 2 + 1) * m ^ 3 := by
    have : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm; nlinarith
  have a2 : (c1 * m + 1) ^ 3 ≤ 8 * c1 ^ 3 * m ^ 3 :=
    (Nat.pow_le_pow_left (by nlinarith : c1 * m + 1 ≤ 2 * (c1 * m)) 3).trans (le_of_eq (by ring))
  have hnat : 5 * ((c1 * m + 1) ^ 3 * (4 * D ^ 2 * m ^ 3 + 1)) +
      18 * (M0 * (c1 * m ^ 2) * Xn) * ((c1 * m) * Yn) < 2 * (M0 * (c1 * m ^ 2)) ^ 3 := by
    rw [show 18 * (M0 * (c1 * m ^ 2) * Xn) * ((c1 * m) * Yn) =
      18 * M0 * Xn * Yn * (c1 ^ 2 * m ^ 3) by ring]
    calc 5 * ((c1 * m + 1) ^ 3 * (4 * D ^ 2 * m ^ 3 + 1)) +
          18 * M0 * Xn * Yn * (c1 ^ 2 * m ^ 3)
        ≤ 5 * (8 * c1 ^ 3 * m ^ 3 * ((4 * D ^ 2 + 1) * m ^ 3)) +
            18 * M0 * Xn * Yn * (c1 ^ 3 * m ^ 6) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul a2 a1))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc1_23 hm_36))
      _ = (40 * (4 * D ^ 2 + 1) + 18 * M0 * Xn * Yn) * (c1 ^ 3 * m ^ 6) := by ring
      _ < 2 * M0 ^ 3 * (c1 ^ 3 * m ^ 6) := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 * (M0 * (c1 * m ^ 2)) ^ 3 := by ring
  have hreal : (5 : ℝ) * (((c1 * m + 1) ^ 3 * (4 * D ^ 2 * m ^ 3 + 1) : ℕ) : ℝ) +
      18 * (((M0 * (c1 * m ^ 2) : ℕ) : ℝ) * (Xn : ℝ)) * (((c1 * m : ℕ) : ℝ) * (Yn : ℝ)) <
      2 * (((M0 * (c1 * m ^ 2) : ℕ) : ℝ)) ^ 3 := by exact_mod_cast hnat
  linarith

private theorem paramT33_sched (D M0 c1 m : ℕ) :
    paramT33 (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) =
      (4 * D ^ 2 + 9 * M0 * c1 ^ 2) * m ^ 3 := by
  unfold paramT33; ring

private theorem paramN33_sched_le (D δ M0 c1 : ℕ) (hc1 : 1 ≤ c1) {m : ℕ} (hm : 1 ≤ m) :
    paramN33 δ (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ≤
      (8 * (4 * D ^ 2 + 1) * c1 ^ 3 * (δ * (4 * D ^ 2 + 9 * M0 * c1 ^ 2) + 1)) * m ^ 9 := by
  unfold paramN33
  have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
  have hc1m : 1 ≤ c1 * m := Nat.mul_pos hc1 hm
  have a1 : 4 * D ^ 2 * m ^ 3 + 1 ≤ (4 * D ^ 2 + 1) * m ^ 3 := by nlinarith
  have a2 : (c1 * m + 1) ^ 3 ≤ 8 * c1 ^ 3 * m ^ 3 :=
    (Nat.pow_le_pow_left (by nlinarith : c1 * m + 1 ≤ 2 * (c1 * m)) 3).trans (le_of_eq (by ring))
  have a3 : δ * paramT33 (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) + 1 ≤
      (δ * (4 * D ^ 2 + 9 * M0 * c1 ^ 2) + 1) * m ^ 3 := by
    rw [paramT33_sched]; nlinarith
  calc (4 * D ^ 2 * m ^ 3 + 1) * (c1 * m + 1) ^ 3 *
        (δ * paramT33 (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) + 1)
      ≤ ((4 * D ^ 2 + 1) * m ^ 3) * (8 * c1 ^ 3 * m ^ 3) *
          ((δ * (4 * D ^ 2 + 9 * M0 * c1 ^ 2) + 1) * m ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
    _ = (8 * (4 * D ^ 2 + 1) * c1 ^ 3 * (δ * (4 * D ^ 2 + 9 * M0 * c1 ^ 2) + 1)) * m ^ 9 := by
        ring

private theorem wordLen33_sched_le (D h M0 c1 : ℕ) :
    ∃ W : ℕ, ∀ m : ℕ, 1 ≤ m →
      wordLen33 D h (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ≤
        (m + 1) ^ (8 * D ^ 2 * m ^ 3) * W ^ (m ^ 3) := by
  let W0 : ℕ := (D ^ 10 + 1) * (3 * D * M0 * c1 * h) ^ (4 * D ^ 2) *
    (D * h) ^ (4 * D ^ 2 + 9 * M0 * c1 ^ 2)
  refine ⟨W0, fun m _ => ?_⟩
  have h3 : m ^ 3 ≠ 0 := by positivity
  have hm2_sq : (m ^ 2) ^ (4 * D ^ 2 * m ^ 3) ≤ (m + 1) ^ (8 * D ^ 2 * m ^ 3) := by
    calc (m ^ 2) ^ (4 * D ^ 2 * m ^ 3)
        ≤ ((m + 1) ^ 2) ^ (4 * D ^ 2 * m ^ 3) :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ m) 2) _
      _ = (m + 1) ^ (8 * D ^ 2 * m ^ 3) := by
          rw [← pow_mul, show 2 * (4 * D ^ 2 * m ^ 3) = 8 * D ^ 2 * m ^ 3 by ring]
  have hD10 : D ^ 10 ≤ (D ^ 10 + 1) ^ (m ^ 3) :=
    (Nat.le_succ _).trans (Nat.le_self_pow h3 _)
  unfold wordLen33
  rw [show 3 * D * (M0 * (c1 * m ^ 2)) * h = (3 * D * M0 * c1 * h) * m ^ 2 by ring,
    mul_pow, paramT33_sched]
  rw [show (3 * D * M0 * c1 * h) ^ (4 * D ^ 2 * m ^ 3) =
      ((3 * D * M0 * c1 * h) ^ (4 * D ^ 2)) ^ (m ^ 3) by rw [← pow_mul, mul_assoc]]
  rw [show (D * h) ^ ((4 * D ^ 2 + 9 * M0 * c1 ^ 2) * m ^ 3) =
      ((D * h) ^ (4 * D ^ 2 + 9 * M0 * c1 ^ 2)) ^ (m ^ 3) by rw [← pow_mul]]
  calc D ^ 10 * (((3 * D * M0 * c1 * h) ^ (4 * D ^ 2)) ^ (m ^ 3) * (m ^ 2) ^ (4 * D ^ 2 * m ^ 3)) *
        ((D * h) ^ (4 * D ^ 2 + 9 * M0 * c1 ^ 2)) ^ (m ^ 3)
      = (m ^ 2) ^ (4 * D ^ 2 * m ^ 3) * (D ^ 10 *
          ((3 * D * M0 * c1 * h) ^ (4 * D ^ 2)) ^ (m ^ 3) *
          ((D * h) ^ (4 * D ^ 2 + 9 * M0 * c1 ^ 2)) ^ (m ^ 3)) := by ring
    _ ≤ (m + 1) ^ (8 * D ^ 2 * m ^ 3) * ((D ^ 10 + 1) ^ (m ^ 3) *
          ((3 * D * M0 * c1 * h) ^ (4 * D ^ 2)) ^ (m ^ 3) *
          ((D * h) ^ (4 * D ^ 2 + 9 * M0 * c1 ^ 2)) ^ (m ^ 3)) :=
        Nat.mul_le_mul hm2_sq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD10))
    _ = (m + 1) ^ (8 * D ^ 2 * m ^ 3) * W0 ^ (m ^ 3) := by simp only [W0, mul_pow]

private theorem lenBound_sched_le (D δ h M0 c1 : ℕ) (hc1 : 1 ≤ c1) :
    ∃ W_len : ℕ, ∀ m : ℕ, 1 ≤ m →
      D.factorial * (paramN33 δ (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2 *
          wordLen33 D h (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2) ^ D ≤
        (m + 1) ^ (16 * D ^ 3 * m ^ 3) * W_len ^ (m ^ 3) := by
  obtain ⟨W_n, hW_n⟩ := ebnp_poly (p := 3) (by norm_num) _ 9
    fun m hm => paramN33_sched_le D δ M0 c1 hc1 hm
  obtain ⟨W_w, hW_w⟩ := wordLen33_sched_le D h M0 c1
  refine ⟨(D.factorial + 1) * (W_n ^ 2 * W_w ^ 2) ^ D, fun m hm => ?_⟩
  have h3 : m ^ 3 ≠ 0 := by positivity
  have hfac : D.factorial ≤ (D.factorial + 1) ^ (m ^ 3) :=
    (Nat.le_succ _).trans (Nat.le_self_pow h3 _)
  have hw2 : wordLen33 D h (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2 ≤
      (m + 1) ^ (16 * D ^ 2 * m ^ 3) * (W_w ^ 2) ^ (m ^ 3) := by
    calc wordLen33 D h (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2
        ≤ ((m + 1) ^ (8 * D ^ 2 * m ^ 3) * W_w ^ (m ^ 3)) ^ 2 :=
          Nat.pow_le_pow_left (hW_w m hm) 2
      _ = (m + 1) ^ (16 * D ^ 2 * m ^ 3) * (W_w ^ 2) ^ (m ^ 3) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          rw [show 8 * D ^ 2 * m ^ 3 * 2 = 16 * D ^ 2 * m ^ 3 by ring,
            show m ^ 3 * 2 = 2 * m ^ 3 by ring]
  have hn2 : paramN33 δ (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2 ≤
      (W_n ^ 2) ^ (m ^ 3) := by
    calc paramN33 δ (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2
        ≤ (W_n ^ (m ^ 3)) ^ 2 := Nat.pow_le_pow_left (hW_n m hm) 2
      _ = (W_n ^ 2) ^ (m ^ 3) := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hinner : (paramN33 δ (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2 *
      wordLen33 D h (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2) ^ D ≤
      (m + 1) ^ (16 * D ^ 3 * m ^ 3) * ((W_n ^ 2 * W_w ^ 2) ^ D) ^ (m ^ 3) := by
    calc (paramN33 δ (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2 *
          wordLen33 D h (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2) ^ D
        ≤ ((W_n ^ 2) ^ (m ^ 3) * ((m + 1) ^ (16 * D ^ 2 * m ^ 3) * (W_w ^ 2) ^ (m ^ 3))) ^ D :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hn2 hw2) D
      _ = (m + 1) ^ (16 * D ^ 3 * m ^ 3) * ((W_n ^ 2 * W_w ^ 2) ^ D) ^ (m ^ 3) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          rw [show 16 * D ^ 2 * m ^ 3 * D = 16 * D ^ 3 * m ^ 3 by ring,
            show m ^ 3 * D = D * m ^ 3 by ring]
          ring
  calc D.factorial * (paramN33 δ (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2 *
          wordLen33 D h (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ^ 2) ^ D
      ≤ (D.factorial + 1) ^ (m ^ 3) *
          ((m + 1) ^ (16 * D ^ 3 * m ^ 3) * ((W_n ^ 2 * W_w ^ 2) ^ D) ^ (m ^ 3)) :=
        Nat.mul_le_mul hfac hinner
    _ = (m + 1) ^ (16 * D ^ 3 * m ^ 3) *
          ((D.factorial + 1) ^ (m ^ 3) * ((W_n ^ 2 * W_w ^ 2) ^ D) ^ (m ^ 3)) := by ring
    _ = (m + 1) ^ (16 * D ^ 3 * m ^ 3) *
          ((D.factorial + 1) * (W_n ^ 2 * W_w ^ 2) ^ D) ^ (m ^ 3) := by rw [← mul_pow]

private theorem ebn4_finalNat33 (D δ h Θn Xn Yn ρn M0 c1 : ℕ) (hc1 : 1 ≤ c1) :
    EBNp 4 (fun m => finalNat33 D δ h Θn Xn Yn ρn (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) m) := by
  unfold finalNat33
  have hT4 : ∀ m, 1 ≤ m → paramT33 (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) ≤
      (4 * D ^ 2 + 9 * M0 * c1 ^ 2) * m ^ 4 := fun m hm => by
    rw [paramT33_sched]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by norm_num))
  have hN : EBNp 4 (fun m => paramN33 δ (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m)) :=
    ebnp_poly (p := 4) (by norm_num) _ 9 fun m hm => paramN33_sched_le D δ M0 c1 hc1 hm
  have hW : EBNp 4 (fun m => wordLen33 D h (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m)) := by
    unfold wordLen33
    refine ebnp_mul (ebnp_mul (ebnp_const (D ^ 10)) ?_) ?_
    · exact ebn4_poly_pow (3 * D * M0 * c1 * h) 2 (4 * D ^ 2)
        (fun m _ => le_of_eq (by ring)) (fun _ _ => le_rfl)
    · exact ebnp_const_pow (D * h) (4 * D ^ 2 + 9 * M0 * c1 ^ 2) hT4
  have hTheta : ∀ k : ℕ,
      EBNp 4 (fun m => Θn ^ (k * paramT33 (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m))) :=
    fun k => ebnp_const_pow Θn (k * (4 * D ^ 2 + 9 * M0 * c1 ^ 2)) fun m hm =>
      (Nat.mul_le_mul_left _ (hT4 m hm)).trans (le_of_eq (by ring))
  refine ebnp_mul (ebnp_mul ?_ ?_) ?_
  · exact ebnp_const_pow (h * Θn ^ δ) (4 * D ^ 2 + 9 * M0 * c1 ^ 2) hT4
  · refine ebnp_mul (ebnp_mul (ebnp_mul (ebnp_mul (ebnp_pow hN 2) hW) (hTheta δ)) ?_) ?_
    · refine ebn4_poly_pow (5 * M0 * c1 * Xn) 3 (4 * D ^ 2) (fun m hm => ?_) (fun _ _ => le_rfl)
      have h2m3 : 2 * m + 3 ≤ 5 * m := by omega
      calc (2 * m + 3) * (M0 * (c1 * m ^ 2)) * Xn
          ≤ (5 * m) * (M0 * (c1 * m ^ 2)) * Xn := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2m3)
        _ = (5 * M0 * c1 * Xn) * m ^ 3 := by ring
    · refine ebnp_const_pow 3 (5 * M0 * c1 ^ 2 * Xn * Yn) fun m hm => ?_
      have h2m3 : 2 * m + 3 ≤ 5 * m := by omega
      calc (2 * m + 3) * (M0 * (c1 * m ^ 2)) * Xn * (c1 * m) * Yn
          ≤ (5 * m) * (M0 * (c1 * m ^ 2)) * Xn * (c1 * m) * Yn := by gcongr
        _ = (5 * M0 * c1 ^ 2 * Xn * Yn) * m ^ 4 := by ring
  · exact ebnp_mul (ebnp_mul (ebnp_mul (ebnp_const _)
      (ebnp_pow (ebnp_mul (ebnp_pow hN 2) (ebnp_pow hW 2)) D))
      (hTheta (2 * D * δ))) (ebnp_const ρn)

/-- Sequence of small polynomial values at `θ` produced by the `3 × 3` boundary schedule,
uniform over all scaling parameters `c1 ≥ 1` with `c1`-free `m ^ 3 * log m` coefficient `a_log`. -/
theorem core_seq_three_three {θ : ℂ} (hθ : Transcendental ℚ θ) {x y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ}
    (hgx : ∀ i, Rep θ β b 1 δ h (x i))
    (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j))) :
    ∃ a0 a2 a_log : ℕ, 1 ≤ a0 ∧ 1 ≤ a_log ∧ ∀ c1 : ℕ, 1 ≤ c1 →
      ∃ W_len W' : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ P : ℤ[X], P ≠ 0 ∧
        P.natDegree ≤ (a0 + a2 * c1 ^ 2) * m ^ 3 ∧
        polyLen P ≤ (m + 1) ^ (a_log * m ^ 3) * W_len ^ (m ^ 3) ∧
        ‖aeval θ P‖ * ((m : ℝ) + 1) ^ (c1 ^ 3 * m ^ 6) ≤ (W' : ℝ) ^ (m ^ 4) := by
  set δ' : ℕ := max (max δ b.natDegree) 1
  set h' : ℕ := max (max h (polyLen b)) 1
  have hbδ : b.natDegree ≤ δ' := (le_max_right _ _).trans (le_max_left _ _)
  have hδ1 : 1 ≤ δ' := le_max_right _ _
  have hbh : polyLen b ≤ h' := (le_max_right _ _).trans (le_max_left _ _)
  have hh1 : 1 ≤ h' := le_max_right _ _
  have hgx' : ∀ i, Rep θ β b 1 δ' h' (x i) :=
    fun i => (hgx i).mono ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))
  have hgE' : ∀ i j, Rep θ β b 1 δ' h' (Complex.exp (x i * y j)) :=
    fun i j => (hgE i j).mono ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨k0, -⟩ : ∃ k0 : Fin D, True := ⟨⟨0, hD⟩, trivial⟩
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  set Θn : ℕ := ⌈‖θ‖⌉₊ + 1
  set Xn : ℕ := ⌈∑ i, ‖x i‖⌉₊ + 1
  set Yn : ℕ := ⌈∑ j, ‖y j‖⌉₊
  set ρn : ℕ := ⌈(∑ j, ‖β j‖) / ‖β k0‖⌉₊
  have hΘ1 : 1 ≤ Θn := by omega
  have hΘ : ‖θ‖ ≤ (Θn : ℝ) := by dsimp [Θn]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hX1 : 1 ≤ Xn := by omega
  have hX : ∑ i, ‖x i‖ ≤ (Xn : ℝ) := by dsimp [Xn]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hY : ∑ j, ‖y j‖ ≤ (Yn : ℝ) := Nat.le_ceil _
  have hρ : ∑ j, ‖β j‖ ≤ (ρn : ℝ) * ‖β k0‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr hβk)).mp (Nat.le_ceil _)
  set M0 : ℕ := 20 * (4 * D ^ 2 + 1) + 9 * Xn * Yn + 2
  have hM1 : 1 ≤ M0 := by omega
  have hD3 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD
  refine ⟨8 * D ^ 3 * δ', 18 * D * δ' * M0, 16 * D ^ 3, by nlinarith, by nlinarith, fun c1 hc1 => ?_⟩
  obtain ⟨W_len, hW_len⟩ := lenBound_sched_le D δ' h' M0 c1 hc1
  obtain ⟨W', hW'⟩ := ebn4_finalNat33 D δ' h' Θn Xn Yn ρn M0 c1 hc1
  refine ⟨W_len, W', fun m hm => ?_⟩
  have hS0 : 1 ≤ c1 * m ^ 2 := by nlinarith
  have hS01 : c1 * m ^ 2 ≤ M0 * (c1 * m ^ 2) := Nat.le_mul_of_pos_left _ hM1
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := core_step_three_three hθ hx hy hD hb hβ hbδ hbh hh1
    hgx' hgE' hΘ1 hΘ hX1 hX hY k0 hρ hS0 hS01 (count_ok_three_three D c1 m _)
    (tijdeman_ok_three_three D Xn Yn c1 hc1 hm)
  refine ⟨P, hPne, ?_, hPlen.trans (hW_len m hm), ?_⟩
  · calc P.natDegree
        ≤ 2 * D * δ' * paramT33 (M0 * (c1 * m ^ 2)) (4 * D ^ 2 * m ^ 3) (c1 * m) := hPdeg
      _ = (8 * D ^ 3 * δ' + 18 * D * δ' * M0 * c1 ^ 2) * m ^ 3 := by
          rw [paramT33_sched]; ring
  · rw [show (c1 * m ^ 2) ^ 3 = c1 ^ 3 * m ^ 6 by ring] at hPnorm
    exact hPnorm.trans (by exact_mod_cast hW' m hm)

/- ## Section 5: Asymmetric Gel'fond Closure and the `3 × 3` Transcendence Engine -/

private theorem polySizeInt_le_three_halves_deg_add_log_polyLen {P : ℤ[X]} (hP : P ≠ 0) :
    polySizeInt P ≤ (3 / 2 : ℝ) * (P.natDegree : ℝ) + Real.log (polyLen P : ℝ) := by
  have hdeg : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hM : polyMahlerInt P ≤ Real.sqrt ((P.natDegree : ℝ) + 1) * polySupNormInt P := by
    have h := (P.map (Int.castRingHom ℂ)).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
    rwa [hdeg] at h
  have hsup1 : 1 ≤ polySupNormInt P := one_le_polySupNormInt_of_ne_zero hP
  have hlen_ge1 : (1 : ℝ) ≤ (polyLen P : ℝ) := hsup1.trans (polySupNormInt_le_polyLen P)
  have hlog_le : Real.log (polyMahlerInt P) ≤
      Real.log (Real.sqrt ((P.natDegree : ℝ) + 1) * (polyLen P : ℝ)) :=
    Real.log_le_log (polyMahlerInt_pos_of_ne_zero hP)
      (hM.trans (mul_le_mul_of_nonneg_left (polySupNormInt_le_polyLen P) (Real.sqrt_nonneg _)))
  rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by linarith),
    Real.log_sqrt (by positivity)] at hlog_le
  have hlog_deg : Real.log ((P.natDegree : ℝ) + 1) ≤ (P.natDegree : ℝ) :=
    (Real.log_le_log (by positivity) (Real.add_one_le_exp _)).trans (le_of_eq (Real.log_exp _))
  unfold polySizeInt; linarith

/-- Asymmetric Gel'fond criterion closure of the `3 × 3` boundary sequence via
`AsymmetricGelfondAndBarrierLw.gelfond_criterion_asymmetric_eventually`. -/
theorem gelfond_contradiction_boundary {θ : ℂ} (hθ : Transcendental ℚ θ)
    {a0 a2 a_log : ℕ} (ha0 : 1 ≤ a0) (ha_log : 1 ≤ a_log)
    (h : ∀ c1 : ℕ, 1 ≤ c1 →
      ∃ W_len W' : ℕ, ∀ m : ℕ, 1 ≤ m →
        ∃ P : ℤ[X], P ≠ 0 ∧
          P.natDegree ≤ (a0 + a2 * c1 ^ 2) * m ^ 3 ∧
          polyLen P ≤ (m + 1) ^ (a_log * m ^ 3) * W_len ^ (m ^ 3) ∧
          ‖aeval θ P‖ * ((m : ℝ) + 1) ^ (c1 ^ 3 * m ^ 6) ≤ (W' : ℝ) ^ (m ^ 4)) : False := by
  set K : ℝ := 32 * gelfondConst θ + 1
  have hα : 0 < gelfondConst θ := gelfondConst_pos θ
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have ha0R : (1 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast ha0
  have ha_logR : (1 : ℝ) ≤ (a_log : ℝ) := by exact_mod_cast ha_log
  set c1 : ℕ := ⌈K * ((a0 : ℝ) + (a2 : ℝ)) * (a_log : ℝ)⌉₊ + 2
  have hc1 : 1 ≤ c1 := by omega
  have hc1R : (1 : ℝ) ≤ (c1 : ℝ) := by exact_mod_cast hc1
  have hc1_gt : K * ((a0 : ℝ) + (a2 : ℝ)) * (a_log : ℝ) + 1 ≤ (c1 : ℝ) := by
    dsimp [c1]
    push_cast
    linarith [Nat.le_ceil (K * ((a0 : ℝ) + (a2 : ℝ)) * (a_log : ℝ))]
  obtain ⟨W_len, W', hseq⟩ := h c1 hc1
  set A_deg : ℝ := (a0 : ℝ) + (a2 : ℝ) * (c1 : ℝ) ^ 2
  set A_log : ℝ := (a_log : ℝ)
  set B2 : ℝ := (3 / 2 : ℝ) * A_deg + Real.log ((W_len : ℝ) + 1) + 1
  have hA_deg : 1 ≤ A_deg := by
    have hnonneg : 0 ≤ (a2 : ℝ) * (c1 : ℝ) ^ 2 := by positivity
    dsimp [A_deg]; linarith
  have hA_log : 1 ≤ A_log := ha_logR
  have hlogW : 0 ≤ Real.log ((W_len : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg W_len : (0 : ℝ) ≤ W_len)])
  have hB2_pos : 1 ≤ B2 := by dsimp [B2]; linarith
  have hc1_beat : K * A_deg * A_log + 1 ≤ (c1 : ℝ) ^ 3 := by
    have ha0c : (a0 : ℝ) ≤ (a0 : ℝ) * (c1 : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by linarith) (by nlinarith)
    have hdeg_le : A_deg ≤ ((a0 : ℝ) + (a2 : ℝ)) * (c1 : ℝ) ^ 2 := by dsimp [A_deg]; linarith
    have hc1_sq : (1 : ℝ) ≤ (c1 : ℝ) ^ 2 := by nlinarith
    calc K * A_deg * A_log + 1
        ≤ K * (((a0 : ℝ) + (a2 : ℝ)) * (c1 : ℝ) ^ 2) * (a_log : ℝ) + (c1 : ℝ) ^ 2 := by gcongr
      _ = (K * ((a0 : ℝ) + (a2 : ℝ)) * (a_log : ℝ) + 1) * (c1 : ℝ) ^ 2 := by ring
      _ ≤ (c1 : ℝ) * (c1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hc1_gt (by positivity)
      _ = (c1 : ℝ) ^ 3 := by ring
  let P_seq : ℕ → ℤ[X] := fun N => if hN : 1 ≤ N then (hseq N hN).choose else 1
  have hP_spec : ∀ N (hN : 1 ≤ N), P_seq N ≠ 0 ∧
      (P_seq N).natDegree ≤ (a0 + a2 * c1 ^ 2) * N ^ 3 ∧
      polyLen (P_seq N) ≤ (N + 1) ^ (a_log * N ^ 3) * W_len ^ (N ^ 3) ∧
      ‖aeval θ (P_seq N)‖ * ((N : ℝ) + 1) ^ (c1 ^ 3 * N ^ 6) ≤ (W' : ℝ) ^ (N ^ 4) := fun N hN => by
    simpa [P_seq, hN] using (hseq N hN).choose_spec
  let δ : ℕ → ℝ := fun N => A_deg * (N : ℝ) ^ 3
  let τ : ℕ → ℝ := fun N => A_log * (N : ℝ) ^ 3 * Real.log ((N : ℝ) + 1) + B2 * (N : ℝ) ^ 3
  set E0 : ℝ := Real.log ((W' : ℝ) + 1) + K * A_deg * B2
  set N0 : ℕ := ⌈Real.exp E0⌉₊ + 2
  have hN0_ge1 : 1 ≤ N0 := by omega
  have hC1 : (1 : ℝ) ≤ 16 := by norm_num
  have hKlt : 2 * gelfondConst θ * 16 < K := by dsimp [K]; linarith
  have hδ_pos : ∀ N ≥ N0, 0 < δ N := fun N hN => by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN0_ge1.trans hN)
    dsimp [δ]; positivity
  have hτ_pos : ∀ N ≥ N0, 0 < τ N := fun N hN => by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN0_ge1.trans hN)
    have hlogN : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    dsimp [τ]; positivity
  have hδ_mono : ∀ N ≥ N0, δ N ≤ δ (N + 1) := fun N _ => by
    have : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    dsimp [δ]; gcongr
  have hτ_mono : ∀ N ≥ N0, τ N ≤ τ (N + 1) := fun N _ => by
    have hle1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hle2 : Real.log ((N : ℝ) + 1) ≤ Real.log (((N + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by push_cast; linarith)
    have hlogN : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have hlogN1 : 0 ≤ Real.log (((N + 1 : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    dsimp [τ]; gcongr
  have hδ_step : ∀ N ≥ N0, δ (N + 1) ≤ 16 * δ N := fun N hN => by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN0_ge1.trans hN)
    have hle : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hnn : 0 ≤ A_deg * (N : ℝ) ^ 3 := by positivity
    dsimp [δ]
    calc A_deg * ((N + 1 : ℕ) : ℝ) ^ 3 ≤ A_deg * (2 * (N : ℝ)) ^ 3 := by gcongr
      _ ≤ 16 * (A_deg * (N : ℝ) ^ 3) := by linarith
  have hτ_step : ∀ N ≥ N0, τ (N + 1) ≤ 16 * τ N := fun N hN => by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN0_ge1.trans hN)
    have hle : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hpow3 : ((N + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * (N : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) hle 3).trans (le_of_eq (by ring))
    have hlogN1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hlogN1_nn : 0 ≤ Real.log (((N + 1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by push_cast; linarith)
    have hlog_step : Real.log (((N + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.log ((N : ℝ) + 1) := by
      have hsq : ((N + 1 : ℕ) : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by push_cast; nlinarith
      exact (Real.log_le_log (by push_cast; linarith) hsq).trans
        (by rw [Real.log_pow]; norm_num)
    dsimp [τ]
    have h1 : A_log * ((N + 1 : ℕ) : ℝ) ^ 3 * Real.log (((N + 1 : ℕ) : ℝ) + 1) ≤
        16 * (A_log * (N : ℝ) ^ 3 * Real.log ((N : ℝ) + 1)) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hpow3 (by positivity)) hlog_step
        hlogN1_nn (by positivity)).trans (le_of_eq (by ring))
    have h2 : B2 * ((N + 1 : ℕ) : ℝ) ^ 3 ≤ 16 * (B2 * (N : ℝ) ^ 3) := by
      have : 0 ≤ B2 * (N : ℝ) ^ 3 := by positivity
      calc B2 * ((N + 1 : ℕ) : ℝ) ^ 3 ≤ B2 * (8 * (N : ℝ) ^ 3) := by gcongr
        _ ≤ 16 * (B2 * (N : ℝ) ^ 3) := by linarith
    linarith
  have hτ_top : Tendsto τ atTop atTop :=
    tendsto_atTop_mono (fun N : ℕ => by
      by_cases hN0 : N = 0
      · subst hN0; simp [τ]
      · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
        have hlogN : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
        have h1 : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ hN1 (by norm_num)
        have h2 : (N : ℝ) ^ 3 ≤ B2 * (N : ℝ) ^ 3 := le_mul_of_one_le_left (by positivity) hB2_pos
        have h3 : 0 ≤ A_log * (N : ℝ) ^ 3 * Real.log ((N : ℝ) + 1) := by positivity
        dsimp [τ]; linarith) tendsto_natCast_atTop_atTop
  have hP_ne : ∀ N ≥ N0, P_seq N ≠ 0 := fun N hN => (hP_spec N (hN0_ge1.trans hN)).1
  have hP_deg : ∀ N ≥ N0, ((P_seq N).natDegree : ℝ) ≤ δ N := fun N hN => by
    have hcast : ((P_seq N).natDegree : ℝ) ≤ (((a0 + a2 * c1 ^ 2) * N ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast (hP_spec N (hN0_ge1.trans hN)).2.1
    push_cast at hcast; exact hcast
  have hP_size : ∀ N ≥ N0, polySizeInt (P_seq N) ≤ τ N := fun N hN => by
    obtain ⟨hPne, hPdegN, hPlenN, -⟩ := hP_spec N (hN0_ge1.trans hN)
    have hsz := polySizeInt_le_three_halves_deg_add_log_polyLen hPne
    have hdegR : ((P_seq N).natDegree : ℝ) ≤ A_deg * (N : ℝ) ^ 3 := by
      have hcast : ((P_seq N).natDegree : ℝ) ≤ (((a0 + a2 * c1 ^ 2) * N ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hPdegN
      push_cast at hcast; exact hcast
    have hlenR : (polyLen (P_seq N) : ℝ) ≤
        ((N : ℝ) + 1) ^ (a_log * N ^ 3) * ((W_len : ℝ) + 1) ^ (N ^ 3) := by
      have hcast : (polyLen (P_seq N) : ℝ) ≤
          (((N + 1) ^ (a_log * N ^ 3) * W_len ^ (N ^ 3) : ℕ) : ℝ) := by exact_mod_cast hPlenN
      push_cast at hcast
      exact hcast.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _) (by positivity))
    have hlen_pos : 0 < (polyLen (P_seq N) : ℝ) := by
      have := (one_le_polySupNormInt_of_ne_zero hPne).trans (polySupNormInt_le_polyLen _)
      linarith
    have hlog_len : Real.log (polyLen (P_seq N) : ℝ) ≤
        A_log * (N : ℝ) ^ 3 * Real.log ((N : ℝ) + 1) + (N : ℝ) ^ 3 * Real.log ((W_len : ℝ) + 1) := by
      refine (Real.log_le_log hlen_pos hlenR).trans (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; rfl
    have hN3_pos : 0 ≤ (N : ℝ) ^ 3 := by positivity
    dsimp [τ, B2] at *; linarith
  have hP_eval : ∀ N ≥ N0, ‖aeval θ (P_seq N)‖ ≤ Real.exp (-K * δ N * τ N) := fun N hN => by
    have h1N : 1 ≤ N := hN0_ge1.trans hN
    obtain ⟨-, -, -, hnorm⟩ := hP_spec N h1N
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1N
    have hN_ge_exp : Real.exp E0 ≤ (N : ℝ) + 1 := by
      have h1 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h2 : Real.exp E0 ≤ ⌈Real.exp E0⌉₊ := Nat.le_ceil _
      dsimp [N0] at h1; push_cast at h1; linarith
    have hlogN : E0 ≤ Real.log ((N : ℝ) + 1) :=
      (Real.log_exp E0).symm.le.trans (Real.log_le_log (Real.exp_pos _) hN_ge_exp)
    have hlogN_pos : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hW'_pos : 0 < (W' : ℝ) + 1 := by linarith [(Nat.cast_nonneg W' : (0 : ℝ) ≤ W')]
    have hN1_pos : 0 < (N : ℝ) + 1 := by linarith
    have hdiv : ‖aeval θ (P_seq N)‖ ≤ ((W' : ℝ) + 1) ^ (N ^ 4) / ((N : ℝ) + 1) ^ (c1 ^ 3 * N ^ 6) :=
      (le_div_iff₀ (by positivity)).mpr
        (hnorm.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _))
    have hexp_eq : ((W' : ℝ) + 1) ^ (N ^ 4) / ((N : ℝ) + 1) ^ (c1 ^ 3 * N ^ 6) =
        Real.exp ((N : ℝ) ^ 4 * Real.log ((W' : ℝ) + 1) -
          (c1 : ℝ) ^ 3 * (N : ℝ) ^ 6 * Real.log ((N : ℝ) + 1)) := by
      conv_lhs => rw [← Real.exp_log hW'_pos, ← Real.exp_log hN1_pos,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
      push_cast; rfl
    have hN46 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hN1 (by norm_num)
    have hW'_nn : 0 ≤ Real.log ((W' : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hN6_nn : 0 ≤ (N : ℝ) ^ 6 := by positivity
    have h1 : (N : ℝ) ^ 4 * Real.log ((W' : ℝ) + 1) ≤ (N : ℝ) ^ 6 * Real.log ((W' : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hN46 hW'_nn
    have h2 : (N : ℝ) ^ 6 * E0 ≤ (N : ℝ) ^ 6 * Real.log ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlogN hN6_nn
    have h3 : (K * A_deg * A_log + 1) * (N : ℝ) ^ 6 * Real.log ((N : ℝ) + 1) ≤
        (c1 : ℝ) ^ 3 * (N : ℝ) ^ 6 * Real.log ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1_beat hN6_nn) hlogN_pos
    have hfinal : (N : ℝ) ^ 4 * Real.log ((W' : ℝ) + 1) -
        (c1 : ℝ) ^ 3 * (N : ℝ) ^ 6 * Real.log ((N : ℝ) + 1) ≤ -K * δ N * τ N := by
      dsimp [δ, τ, E0] at *; linarith
    exact (hdiv.trans (le_of_eq hexp_eq)).trans (Real.exp_le_exp.mpr hfinal)
  exact hθ (gelfond_criterion_asymmetric_eventually hC1 hKlt hδ_pos hτ_pos hδ_mono hτ_mono
    hδ_step hτ_step hτ_top hP_ne hP_deg hP_size hP_eval).2

/-- Transcendental-base `3 × 3` (`G_a × G_m^3`) engine. -/
theorem ga_gm3_trdeg_two_three_three_of_transcendental {x y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {θ : ℂ}
    (hθ : Transcendental ℚ θ) :
    ¬ ((∀ i : Fin 3, IsAlgebraic ℚ⟮θ⟯ (x i)) ∧
      ∀ (i j : Fin 3), IsAlgebraic ℚ⟮θ⟯ (Complex.exp (x i * y j))) := by
  rintro ⟨hxa, hEa⟩
  obtain ⟨D, β, b, δ, h, hD, hb, hβ, hrep⟩ :=
    exists_package hθ (Sum.elim x (fun q : Fin 3 × Fin 3 => Complex.exp (x q.1 * y q.2)))
      (by rintro (i | q); exact hxa i; exact hEa q.1 q.2)
  obtain ⟨a0, a2, a_log, ha0, ha_log, hseq⟩ :=
    core_seq_three_three hθ hx hy hD hb hβ (fun i => hrep (Sum.inl i)) (fun i j => hrep (Sum.inr (i, j)))
  exact gelfond_contradiction_boundary hθ ha0 ha_log hseq

/-- Core `3 × 3` (`G_a × G_m^3`, boundary equality `3 * 3 = 3 + 2 * 3`) engine:
if `x, y : Fin 3 → ℂ` are each `ℚ`-linearly independent, then for no `θ : ℂ` can all `x i`
and all `Complex.exp (x i * y j)` be algebraic over `ℚ⟮θ⟯`. -/
theorem ga_gm3_trdeg_two_three_three {x y : Fin 3 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) (θ : ℂ) :
    ¬ ((∀ i : Fin 3, IsAlgebraic ℚ⟮θ⟯ (x i)) ∧
      ∀ (i j : Fin 3), IsAlgebraic ℚ⟮θ⟯ (Complex.exp (x i * y j))) := by
  by_cases hθ : Transcendental ℚ θ
  · exact ga_gm3_trdeg_two_three_three_of_transcendental hx hy hθ
  · rintro ⟨-, hEa⟩
    have _ : Algebra.IsAlgebraic ℚ ℚ⟮θ⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple (not_not.mp hθ).isIntegral
    have hx2 : LinearIndependent ℚ (fun i : Fin 2 => x (Fin.castLE (by decide) i)) :=
      hx.comp _ (Fin.castLE_injective _)
    obtain ⟨i, j, hij⟩ := PiTower.SixExponentials.t1_4a _ y hx2 hy
    exact hij ((hEa _ j).restrictScalars ℚ)

/- ## Section 6: Gel'fond's 1949 Cubic Algebraic Independence Theorem -/

private noncomputable def cubicX (β : ℂ) : Fin 3 → ℂ := fun i => β ^ (i : ℕ)
private noncomputable def cubicY (lam β : ℂ) : Fin 3 → ℂ := fun j => β ^ (j : ℕ) * lam

private theorem isIntegral_of_natDegree_minpoly_eq_three {β : ℂ}
    (hdeg : (minpoly ℚ β).natDegree = 3) : IsIntegral ℚ β := by
  by_contra hni; rw [minpoly.eq_zero hni] at hdeg; simp at hdeg

private theorem linearIndependent_cubicX {β : ℂ} (hdeg : (minpoly ℚ β).natDegree = 3) :
    LinearIndependent ℚ (cubicX β) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let q : ℚ[X] := ∑ k : Fin 3, C (c k) * X ^ (k : ℕ)
  have hqeval : aeval β q = 0 := by
    rw [map_sum, ← hc]
    exact Finset.sum_congr rfl fun k _ => by simp [cubicX, Algebra.smul_def]
  have hdvd : minpoly ℚ β ∣ q := minpoly.dvd ℚ β hqeval
  have hq0 : q = 0 := by
    by_contra hne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hne
    have hq_deg : q.natDegree ≤ 2 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    omega
  have hcoeff := congrArg (fun p : ℚ[X] => p.coeff (i : ℕ)) hq0
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro k _ hk; simp [show ¬ ((i : ℕ) = (k : ℕ)) from fun h => hk (Fin.ext h.symm)]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem linearIndependent_cubicY {lam β : ℂ} (hlam : lam ≠ 0)
    (hdeg : (minpoly ℚ β).natDegree = 3) : LinearIndependent ℚ (cubicY lam β) := by
  have hX := linearIndependent_cubicX hdeg
  rw [Fintype.linearIndependent_iff] at hX ⊢
  intro c hc
  apply hX c
  have h0 : (∑ j : Fin 3, c j • cubicX β j) * lam = 0 := by
    rw [Finset.sum_mul, ← hc]
    exact Finset.sum_congr rfl fun j _ => by simp [cubicX, cubicY, Rat.smul_def, mul_assoc]
  exact (mul_eq_zero.mp h0).resolve_right hlam

private theorem isAlgebraic_cubic_exp_grid {lam β θ : ℂ}
    (hlam_alg : IsAlgebraic ℚ (Complex.exp lam)) (hdeg : (minpoly ℚ β).natDegree = 3)
    (h1 : IsAlgebraic ℚ⟮θ⟯ (Complex.exp (β * lam)))
    (h2 : IsAlgebraic ℚ⟮θ⟯ (Complex.exp (β ^ 2 * lam))) :
    ∀ i j : Fin 3, IsAlgebraic ℚ⟮θ⟯ (Complex.exp (cubicX β i * cubicY lam β j)) := by
  have hint := isIntegral_of_natDegree_minpoly_eq_three hdeg
  have haeval := minpoly.aeval ℚ β
  rw [(minpoly.monic hint).as_sum, hdeg] at haeval
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at haeval
  set q0 : ℚ := -((minpoly ℚ β).coeff 0)
  set q1 : ℚ := -((minpoly ℚ β).coeff 1)
  set q2 : ℚ := -((minpoly ℚ β).coeff 2)
  have hβ3 : β ^ 3 = (q0 : ℂ) + (q1 : ℂ) * β + (q2 : ℂ) * β ^ 2 := by
    have hsum3 : ∑ i ∈ Finset.range 3, (algebraMap ℚ ℂ) ((minpoly ℚ β).coeff i) * β ^ i =
        ((minpoly ℚ β).coeff 0 : ℂ) + ((minpoly ℚ β).coeff 1 : ℂ) * β +
          ((minpoly ℚ β).coeff 2 : ℂ) * β ^ 2 := by
      simp [Finset.sum_range_succ, pow_zero, pow_one]
    rw [hsum3] at haeval
    dsimp [q0, q1, q2]; push_cast; linear_combination haeval
  let V := PiTower.GeometricGridGelfondQuartic.expAlgebraicSubmodule ℚ⟮θ⟯
  have hm0 : lam ∈ V := IsAlgebraic.tower_top ℚ⟮θ⟯ hlam_alg
  have hm1 : β * lam ∈ V := h1
  have hm2 : β ^ 2 * lam ∈ V := h2
  have hm3 : β ^ 3 * lam ∈ V := by
    rw [show β ^ 3 * lam = q0 • lam + q1 • (β * lam) + q2 • (β ^ 2 * lam) by
      rw [hβ3]; simp only [Rat.smul_def]; ring]
    exact V.add_mem (V.add_mem (V.smul_mem q0 hm0) (V.smul_mem q1 hm1)) (V.smul_mem q2 hm2)
  have hm4 : β ^ 4 * lam ∈ V := by
    have hβ4 : β ^ 4 = (q0 : ℂ) * β + (q1 : ℂ) * β ^ 2 + (q2 : ℂ) * β ^ 3 := by
      calc β ^ 4 = β * β ^ 3 := by ring
        _ = β * ((q0 : ℂ) + (q1 : ℂ) * β + (q2 : ℂ) * β ^ 2) := by rw [hβ3]
        _ = (q0 : ℂ) * β + (q1 : ℂ) * β ^ 2 + (q2 : ℂ) * β ^ 3 := by ring
    rw [show β ^ 4 * lam = q0 • (β * lam) + q1 • (β ^ 2 * lam) + q2 • (β ^ 3 * lam) by
      rw [hβ4]; simp only [Rat.smul_def]; ring]
    exact V.add_mem (V.add_mem (V.smul_mem q0 hm1) (V.smul_mem q1 hm2)) (V.smul_mem q2 hm3)
  have hall : ∀ k : ℕ, k ≤ 4 → β ^ k * lam ∈ V := fun k hk => by
    interval_cases k
    · simpa using hm0
    · simpa using hm1
    · exact hm2
    · exact hm3
    · exact hm4
  intro i j
  rw [show cubicX β i * cubicY lam β j = β ^ ((i : ℕ) + (j : ℕ)) * lam by
    simp [cubicX, cubicY, pow_add]; ring]
  exact hall ((i : ℕ) + (j : ℕ)) (by omega)

private theorem not_both_isAlgebraic_cubic_exp {lam β : ℂ} (hlam : lam ≠ 0)
    (hlam_alg : IsAlgebraic ℚ (Complex.exp lam)) (hdeg : (minpoly ℚ β).natDegree = 3) (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (Complex.exp (β * lam)) ∧ IsAlgebraic ℚ⟮θ⟯ (Complex.exp (β ^ 2 * lam))) := by
  rintro ⟨h1, h2⟩
  have hβθ : IsAlgebraic ℚ⟮θ⟯ β :=
    IsAlgebraic.tower_top ℚ⟮θ⟯ (isIntegral_of_natDegree_minpoly_eq_three hdeg).isAlgebraic
  exact ga_gm3_trdeg_two_three_three (linearIndependent_cubicX hdeg)
    (linearIndependent_cubicY hlam hdeg) θ
    ⟨fun i => hβθ.pow (i : ℕ), isAlgebraic_cubic_exp_grid hlam_alg hdeg h1 h2⟩

/-- Gel'fond's 1949 theorem in algebraic-independence form: for `lam ≠ 0` with `exp lam`
algebraic over `ℚ` and `β` algebraic of degree `3` over `ℚ`, the two numbers `exp(β * lam)`
and `exp(β ^ 2 * lam)` are algebraically independent over `ℚ`. -/
theorem gelfond_1949_cubic_algIndep (lam β : ℂ) (hlam : lam ≠ 0)
    (hlam_alg : IsAlgebraic ℚ (Complex.exp lam)) (hdeg : (minpoly ℚ β).natDegree = 3) :
    AlgebraicIndependent ℚ ![Complex.exp (β * lam), Complex.exp (β ^ 2 * lam)] := by
  have he1 : Transcendental ℚ (Complex.exp (β * lam)) := fun ⟨p, hp, hpeval⟩ =>
    not_both_isAlgebraic_cubic_exp hlam hlam_alg hdeg (Complex.exp (β ^ 2 * lam))
      ⟨⟨p.map (algebraMap ℚ _), Polynomial.map_ne_zero hp,
          by rw [Polynomial.aeval_map_algebraMap]; exact hpeval⟩,
        PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen _⟩
  have he2 : Transcendental ℚ⟮Complex.exp (β * lam)⟯ (Complex.exp (β ^ 2 * lam)) := fun h2 =>
    not_both_isAlgebraic_cubic_exp hlam hlam_alg hdeg (Complex.exp (β * lam))
      ⟨PiTower.GeometricGridGelfondQuartic.isAlgebraic_adjoin_simple_gen _, h2⟩
  exact algebraicIndependent_pair_of_transcendental he1 he2

/-- **Gel'fond's 1949 Cubic Algebraic Independence Theorem:**
if `lam ≠ 0`, `exp lam` is algebraic over `ℚ`, and `(minpoly ℚ β).natDegree = 3`, then
`trdeg_ℚ ℚ(exp(β * lam), exp(β ^ 2 * lam)) ≥ 2`. -/
theorem gelfond_1949_cubic_trdeg_two :
    ∀ lam β : ℂ, lam ≠ 0 → IsAlgebraic ℚ (Complex.exp lam) →
      (minpoly ℚ β).natDegree = 3 →
      ((2 : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ ({Complex.exp (β * lam), Complex.exp (β ^ 2 * lam)} : Set ℂ)) :=
  fun lam β hlam hlam_alg hdeg =>
    two_le_trdeg_field_adjoin_of_pair (by simp) (by simp)
      (gelfond_1949_cubic_algIndep lam β hlam hlam_alg hdeg)

/-- Named corollary: `2 ^ (2 ^ (1/3))` and `2 ^ (2 ^ (2/3))` generate a field of transcendence
degree at least `2` over `ℚ`. -/
theorem gelfond_1949_two_pow_cbrt_two_trdeg_two :
    ((2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ({(((2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ),
            (((2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) / 3)) : ℝ) : ℂ)} : Set ℂ)) := by
  let βr : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  let β : ℂ := (βr : ℂ)
  let lam : ℂ := ((Real.log 2 : ℝ) : ℂ)
  have hlam : lam ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hlam_alg : IsAlgebraic ℚ (Complex.exp lam) := by
    change IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ))
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) 2
  have hβr3 : βr ^ 3 = (2 : ℝ) := by
    dsimp [βr]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hβ3 : β ^ 3 = (2 : ℂ) := by dsimp [β]; exact_mod_cast hβr3
  have hdeg : (minpoly ℚ β).natDegree = 3 := by
    let fZ : ℤ[X] := X ^ 3 - C (2 : ℤ)
    have hmoZ : fZ.Monic := monic_X_pow_sub_C 2 (by decide)
    have hdegZ : fZ.degree = (3 : ℕ) := degree_X_pow_sub_C (by decide) 2
    let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
    have hP : P.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr (by decide)
    have hfl : fZ.leadingCoeff ∉ P := by rw [hmoZ.leadingCoeff, Ideal.mem_span_singleton]; decide
    have hfP : ∀ n : ℕ, (n : WithBot ℕ) < fZ.degree → fZ.coeff n ∈ P := fun n hn => by
      have hn3 : n < 3 := by rw [hdegZ] at hn; exact_mod_cast hn
      dsimp only [fZ]
      rw [coeff_sub, coeff_X_pow, ite_eq_right hn3.ne, coeff_C, zero_sub]
      split_ifs with hn0
      · rw [neg_mem_iff, Ideal.mem_span_singleton]
      · rw [neg_zero]; exact P.zero_mem
    have h0 : fZ.coeff 0 ∉ P ^ 2 := by
      dsimp only [fZ]
      rw [coeff_sub, coeff_X_pow, ite_eq_right (by decide), coeff_C, ite_eq_left rfl, zero_sub,
        Ideal.span_singleton_pow, neg_mem_iff, Ideal.mem_span_singleton]
      decide
    have hirrZ := irreducible_of_eisenstein_criterion hP hfl hfP (by rw [hdegZ]; decide) h0 hmoZ.isPrimitive
    have hirrQ : Irreducible (X ^ 3 - C (2 : ℚ) : ℚ[X]) := by
      have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmoZ.isPrimitive).mp hirrZ
      have hm : fZ.map (Int.castRingHom ℚ) = (X ^ 3 - C (2 : ℚ) : ℚ[X]) := by
        dsimp [fZ]; rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]; rfl
      rwa [hm] at h
    have hmoQ : (X ^ 3 - C (2 : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C (2 : ℚ) (by decide)
    have hev : aeval β (X ^ 3 - C (2 : ℚ)) = 0 := by simp [hβ3]
    rw [(minpoly.eq_of_irreducible_of_monic hirrQ hev hmoQ).symm]
    exact natDegree_X_pow_sub_C (2 : ℚ)
  have he1 : Complex.exp (β * lam) = (((2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) := by
    have hr : Real.exp (βr * Real.log 2) = (2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [show β * lam = ((βr * Real.log 2 : ℝ) : ℂ) by dsimp [β, lam]; push_cast; rfl,
      ← Complex.ofReal_exp, hr]
  have he2 : Complex.exp (β ^ 2 * lam) = (((2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) / 3)) : ℝ) : ℂ) := by
    have hβr2 : βr ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [βr]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hr : Real.exp (βr ^ 2 * Real.log 2) = (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [Real.rpow_def_of_pos (by norm_num), ← hβr2, mul_comm]
    rw [show β ^ 2 * lam = ((βr ^ 2 * Real.log 2 : ℝ) : ℂ) by dsimp [β, lam]; push_cast; rfl,
      ← Complex.ofReal_exp, hr]
  rw [← he1, ← he2]
  exact gelfond_1949_cubic_trdeg_two lam β hlam hlam_alg hdeg

/- ## Section 7: O3 Hypothesis-Necessity Control (`deg β = 2`) -/

/-- O3 witness: the conclusion fails when `(minpoly ℚ β).natDegree = 2`. For `lam = log 2`
and `β = √2`, `Complex.exp (β ^ 2 * lam) = 4` is algebraic over `ℚ`, so the generated field
has transcendence degree at most `1 < 2`. -/
theorem o3_gelfond_cubic_fails_at_degree_two :
    ∃ lam β : ℂ, lam ≠ 0 ∧ IsAlgebraic ℚ (Complex.exp lam) ∧
      (minpoly ℚ β).natDegree = 2 ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ({Complex.exp (β * lam), Complex.exp (β ^ 2 * lam)} : Set ℂ)) ≤ (1 : Cardinal) ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ({Complex.exp (β * lam), Complex.exp (β ^ 2 * lam)} : Set ℂ)) <
        ((2 : ℕ) : Cardinal) := by
  let lam : ℂ := ((Real.log 2 : ℝ) : ℂ)
  let β : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hlam : lam ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hlam_alg : IsAlgebraic ℚ (Complex.exp lam) := by
    change IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ))
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) 2
  have hβ2 : β ^ 2 = (2 : ℂ) := by dsimp [β]; exact_mod_cast Real.sq_sqrt (by norm_num)
  have hdeg : (minpoly ℚ β).natDegree = 2 := by
    have hirr : Irreducible (X ^ 2 - C (2 : ℚ) : ℚ[X]) := by
      simpa using PiTower.MoonshotGaloisEquivariantBarrier.irreducible_X_pow_sub_C_eisenstein_rat
        (p := 2) (a := 1) Nat.prime_two (Nat.coprime_one_left 2)
    have hmo : (X ^ 2 - C (2 : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C (2 : ℚ) (by decide)
    have hev : aeval β (X ^ 2 - C (2 : ℚ)) = 0 := by simp [hβ2]
    rw [(minpoly.eq_of_irreducible_of_monic hirr hev hmo).symm]
    exact natDegree_X_pow_sub_C (2 : ℚ)
  have he2_alg : IsAlgebraic ℚ (Complex.exp (β ^ 2 * lam)) := by
    rw [hβ2, show (2 : ℂ) * lam = ((2 * Real.log 2 : ℝ) : ℂ) by dsimp [lam]; push_cast; rfl,
      ← Complex.ofReal_exp, show (2 * Real.log 2 : ℝ) = (2 : ℕ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num), show ((2 : ℝ) ^ (2 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num]
    simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) 4
  have hset : ({Complex.exp (β * lam), Complex.exp (β ^ 2 * lam)} : Set ℂ) =
      insert (Complex.exp (β ^ 2 * lam))
        (Set.range (fun _ : Fin 1 => Complex.exp (β * lam))) := by
    ext z; simp [or_comm]
  have hle1 : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ({Complex.exp (β * lam), Complex.exp (β ^ 2 * lam)} : Set ℂ)) ≤ (1 : Cardinal) := by
    rw [hset]
    exact (PiTower.CoupledComplexTowerRank4.trdeg_adjoin_insert_isAlgebraic_rat_le _ he2_alg).trans
      (by simpa using PiTower.trdeg_adjoin_range_le (fun _ : Fin 1 => Complex.exp (β * lam)))
  refine ⟨lam, β, hlam, hlam_alg, hdeg, hle1, hle1.trans_lt (by norm_num)⟩

end PiTower.Staging.W15A2GelfondCubicBoundaryEngine
