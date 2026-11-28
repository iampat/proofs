import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider

/-!
# Rung 8 (Track V): Nesterenko–Modular Transcendence & Decoupling Obstruction

This module formalizes the Track V modular/elliptic transcendence results and
formal obstruction theorems linking Nesterenko's theorem at the CM modular nome
`q = e ^ (-2 * π)` to the fourth tetration `^4 π`:

1. **Unconditional Modular Nome Transcendence:**
   * `transcendental_exp_two_pi`: `Real.exp (2 * Real.pi)` is transcendental over `ℚ`.
   * `transcendental_modular_nome_q`: `q = Real.exp (-2 * Real.pi)` is transcendental
     over `ℚ` (proved unconditionally from `PiTower.transcendental_exp_pi`).
   * `modular_nome_mem_nesterenkoField`: `q = e ^ (-2 * π) ∈ ℚ(π, e ^ π, Γ(1/4))`.
2. **Orthogonal Nesterenko–Modular Reductions:**
   * `NesterenkoTheoremProp`: `AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)]`.
   * `NesterenkoModularTowerLift`:
     `AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4]`.
   * `nesterenko_modular_lift_implies_nesterenko`,
     `nesterenko_modular_lift_implies_transcendental_tet4`, and
     `nesterenko_modular_lift_implies_not_int_tet4`.
   * `relative_transcendental_nesterenko_implies_transcendental_tet4`,
     `relative_transcendental_nesterenko_implies_not_int_tet4`, and
     `nesterenko_modular_lift_implies_relative_transcendental`.
3. **Formal Modular Decoupling Obstruction Theorem (Unconditional):**
   * `trdeg_nesterenkoField_le_three` and `trdeg_nesterenkoField_eq_three_of_nesterenko`:
     `Algebra.trdeg ℚ ℚ(π, e ^ π, Γ(1/4)) ≤ 3`, with exact equality `= 3` under
     `NesterenkoTheoremProp` (zero rank excess).
   * `nesterenko_field_unchanged_of_tet4_int` (and `..._of_tet4_rat`):
     if `tetration Real.pi 4 = N` (`N : ℤ`), then adjoining `^4 π` leaves the
     Nesterenko field `ℚ(π, e ^ π, Γ(1/4))` completely unchanged and keeps
     `Algebra.trdeg ℚ ≤ 3 < 4` (`nesterenko_modular_decoupling_obstruction`),
     machine-checking why Nesterenko's 3-variable modular theorem at `q = e ^ (-2 * π)`
     has zero rank excess on `^4 π` without an orthogonal bridge through `log π`.
-/

open scoped Cardinal Polynomial

namespace PiTower

/-! ## Section 1: Unconditional Modular Nome Transcendence -/

/-- `Real.exp (2 * Real.pi)` is transcendental over `ℚ`, proved unconditionally
from Gelfond's constant `PiTower.transcendental_exp_pi`. -/
theorem transcendental_exp_two_pi : Transcendental ℚ (Real.exp (2 * Real.pi)) := by
  intro halg
  apply transcendental_exp_pi
  rcases halg with ⟨p, hp_ne, hp_eval⟩
  let q : ℚ[X] := p.comp (Polynomial.X ^ 2)
  have hq_ne : q ≠ 0 := by
    intro h0
    by_cases hdeg : p.natDegree = 0
    · have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hc_ne : p.coeff 0 ≠ 0 := by
        intro hc0
        apply hp_ne
        rw [hp_eq, hc0, map_zero]
      have hq_eq : q = Polynomial.C (p.coeff 0) := by
        dsimp only [q]
        conv_lhs => rw [hp_eq]
        exact Polynomial.C_comp
      rw [hq_eq] at h0
      exact hc_ne (Polynomial.C_eq_zero.mp h0)
    · have hq_deg : q.natDegree = p.natDegree * 2 := by
        dsimp only [q]
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      have hq_pos : q.natDegree ≠ 0 := by omega
      rw [h0, Polynomial.natDegree_zero] at hq_pos
      exact hq_pos rfl
  refine ⟨q, hq_ne, ?_⟩
  dsimp only [q]
  rw [Polynomial.aeval_comp]
  have hsq : Polynomial.aeval (Real.exp Real.pi) (Polynomial.X ^ 2 : ℚ[X]) =
      Real.exp (2 * Real.pi) := by
    simp [← Real.exp_nat_mul]
  rw [hsq, hp_eval]

/-- **Unconditional Modular Nome Transcendence:**
the CM modular nome `q = e ^ (-2 * π)` (where `τ = i`) is transcendental over `ℚ`. -/
theorem transcendental_modular_nome_q : Transcendental ℚ (Real.exp (-2 * Real.pi)) := by
  intro halg
  apply transcendental_exp_two_pi
  have hinv : Real.exp (2 * Real.pi) = (Real.exp (-2 * Real.pi))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hinv]
  exact halg.inv

/-! ## Section 2: Nesterenko Field & Orthogonal Modular Reductions -/

/-- Explicit statement of Nesterenko's 1996 modular transcendence theorem:
`π`, `e ^ π`, and `Γ(1 / 4)` are algebraically independent over `ℚ`. -/
def NesterenkoTheoremProp : Prop :=
  AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)]

/-- Explicit Track V modular-tower lift hypothesis:
`π`, `e ^ π`, `Γ(1 / 4)`, and `^4 π` are algebraically independent over `ℚ`. -/
def NesterenkoModularTowerLift : Prop :=
  AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4]

/-- The CM modular nome `q = e ^ (-2 * π)` already lies inside `ℚ(π, e ^ π, Γ(1 / 4))`. -/
theorem modular_nome_mem_nesterenkoField :
    Real.exp (-2 * Real.pi) ∈
      IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) := by
  let K := IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)
  have hexp_mem : Real.exp Real.pi ∈ K :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  have hsq : (Real.exp Real.pi) ^ 2 ∈ K := K.pow_mem hexp_mem 2
  have hinv : ((Real.exp Real.pi) ^ 2)⁻¹ ∈ K := K.inv_mem hsq
  have hrew : Real.exp (-2 * Real.pi) = ((Real.exp Real.pi) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  rwa [hrew]

/-- `NesterenkoModularTowerLift` strictly refines `NesterenkoTheoremProp`. -/
theorem nesterenko_modular_lift_implies_nesterenko (h : NesterenkoModularTowerLift) :
    NesterenkoTheoremProp := by
  unfold NesterenkoTheoremProp
  have hcomp := h.comp (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc_injective 3)
  have heq : (![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4] ∘
      (Fin.castSucc : Fin 3 → Fin 4)) =
      ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at hcomp

/-- `NesterenkoModularTowerLift` implies `tetration Real.pi 4` is transcendental over `ℚ`. -/
theorem nesterenko_modular_lift_implies_transcendental_tet4
    (h : NesterenkoModularTowerLift) :
    Transcendental ℚ (tetration Real.pi 4) := by
  simpa using h.transcendental (3 : Fin 4)

/-- `NesterenkoModularTowerLift` implies `tetration Real.pi 4` is not an integer. -/
theorem nesterenko_modular_lift_implies_not_int_tet4
    (h : NesterenkoModularTowerLift) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  have htrans := nesterenko_modular_lift_implies_transcendental_tet4 h
  rw [hN] at htrans
  have halgN : IsAlgebraic ℚ (N : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  exact htrans halgN

/-- Relative transcendence of `^4 π` over the Nesterenko field `ℚ(π, e ^ π, Γ(1 / 4))`
implies transcendence of `^4 π` over `ℚ`. -/
theorem relative_transcendental_nesterenko_implies_transcendental_tet4
    (h : Transcendental
      (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ))
      (tetration Real.pi 4)) :
    Transcendental ℚ (tetration Real.pi 4) := by
  intro halg
  apply h
  let K := IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)
  rcases halg with ⟨p, hp_ne, hp_eval⟩
  refine ⟨p.map (algebraMap ℚ K), ?_, ?_⟩
  · intro hmap0
    apply hp_ne
    exact Polynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective (by simpa using hmap0)
  · have hcomp : Polynomial.aeval (tetration Real.pi 4) (p.map (algebraMap ℚ K)) =
        Polynomial.aeval (tetration Real.pi 4) p := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [hcomp, hp_eval]

/-- Relative transcendence of `^4 π` over `ℚ(π, e ^ π, Γ(1 / 4))` excludes `^4 π ∈ ℤ`. -/
theorem relative_transcendental_nesterenko_implies_not_int_tet4
    (h : Transcendental
      (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ))
      (tetration Real.pi 4)) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  have htrans := relative_transcendental_nesterenko_implies_transcendental_tet4 h
  rw [hN] at htrans
  have halgN : IsAlgebraic ℚ (N : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  exact htrans halgN

private lemma aeval_subalgebra_val {m : ℕ} {K : IntermediateField ℚ ℝ}
    (g : Fin m → K) (Q : MvPolynomial (Fin m) ℚ) :
    K.val (MvPolynomial.aeval g Q) = MvPolynomial.aeval (fun i => (g i : ℝ)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q _ _ => simp
  | mul_X p i _ => simp

private lemma aeval_rename_castSucc (v : Fin 4 → ℝ) (Q : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.aeval v (MvPolynomial.rename Fin.castSucc Q) =
      MvPolynomial.aeval (v ∘ Fin.castSucc) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma coeff_rename_castSucc_mul_X3_pow (m : Fin 3 →₀ ℕ) (i₀ i : ℕ)
    (Q : MvPolynomial (Fin 3) ℚ) :
    (MvPolynomial.rename Fin.castSucc Q * MvPolynomial.X (3 : Fin 4) ^ i).coeff
        (Finsupp.mapDomain Fin.castSucc m + Finsupp.single (3 : Fin 4) i₀) =
      if i = i₀ then Q.coeff m else 0 := by
  induction Q using MvPolynomial.induction_on' with
  | monomial s c =>
      have hXpow : (MvPolynomial.X (3 : Fin 4) ^ i : MvPolynomial (Fin 4) ℚ) =
          MvPolynomial.monomial (Finsupp.single (3 : Fin 4) i) (1 : ℚ) := by
        rw [MvPolynomial.X_pow_eq_monomial]
      rw [MvPolynomial.rename_monomial, hXpow, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff :
          (Finsupp.mapDomain Fin.castSucc s + Finsupp.single (3 : Fin 4) i =
            Finsupp.mapDomain Fin.castSucc m + Finsupp.single (3 : Fin 4) i₀) ↔
          (i = i₀ ∧ s = m) := by
        constructor
        · intro heq
          have h3 : (Finsupp.mapDomain Fin.castSucc s + Finsupp.single (3 : Fin 4) i) (3 : Fin 4) =
              (Finsupp.mapDomain Fin.castSucc m + Finsupp.single (3 : Fin 4) i₀) (3 : Fin 4) :=
            congrArg (fun d => d (3 : Fin 4)) heq
          have hmap3 : ∀ d : Fin 3 →₀ ℕ, Finsupp.mapDomain Fin.castSucc d (3 : Fin 4) = 0 := by
            intro d
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨j, hj⟩
            exact (Fin.castSucc_lt_last j).ne hj
          simp only [Finsupp.add_apply, hmap3, zero_add, Finsupp.single_eq_same] at h3
          refine ⟨h3, ?_⟩
          ext j
          have hj := congrArg (fun d => d (Fin.castSucc j)) heq
          have hne : Fin.castSucc j ≠ (3 : Fin 4) := (Fin.castSucc_lt_last j).ne
          have hsing : ∀ k : ℕ, Finsupp.single (3 : Fin 4) k (Fin.castSucc j) = 0 :=
            fun _ => Finsupp.single_eq_of_ne hne
          simp only [Finsupp.add_apply, hsing, add_zero,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3)] at hj
          exact hj
        · rintro ⟨rfl, rfl⟩
          rfl
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte]
        by_cases hsm : s = m
        · subst hsm; simp
        · have hne : Finsupp.mapDomain Fin.castSucc s + Finsupp.single (3 : Fin 4) i ≠
              Finsupp.mapDomain Fin.castSucc m + Finsupp.single (3 : Fin 4) i := by
            intro heq; exact hsm (hiff.mp heq).2
          simp [hsm, hne]
      · have hne : Finsupp.mapDomain Fin.castSucc s + Finsupp.single (3 : Fin 4) i ≠
            Finsupp.mapDomain Fin.castSucc m + Finsupp.single (3 : Fin 4) i₀ := by
          intro heq; exact hi (hiff.mp heq).1
        simp [hi, hne]
  | add p q hp hq =>
      rw [map_add (MvPolynomial.rename Fin.castSucc), add_mul, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add]
      simp only [Finsupp.add_apply, hp, hq]
      split_ifs <;> simp

/-- `NesterenkoModularTowerLift` implies `^4 π` is transcendental over the Nesterenko field
`ℚ(π, e ^ π, Γ(1 / 4))`. -/
theorem nesterenko_modular_lift_implies_relative_transcendental
    (h : NesterenkoModularTowerLift) :
    Transcendental
      (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ))
      (tetration Real.pi 4) := by
  classical
  intro halg
  let v : Fin 4 → ℝ := ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4]
  let f : Fin 3 → ℝ := ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)]
  have hv_comp : v ∘ (Fin.castSucc : Fin 3 → Fin 4) = f := by
    ext j; fin_cases j <;> rfl
  have hrange : Set.range f = ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp [f]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hmem_range : ∀ x ∈ Algebra.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ),
      ∃ Q : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval f Q = x := by
    intro x hx
    have hsub : Algebra.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) ≤
        (MvPolynomial.aeval f).range := by
      rw [← hrange, Algebra.adjoin_le_iff]
      rintro y ⟨j, rfl⟩
      exact ⟨MvPolynomial.X j, MvPolynomial.aeval_X f j⟩
    exact hsub hx
  rcases halg with ⟨p, hp_ne, hp_eval⟩
  have hcoeff_div : ∀ i : ℕ, ∃ A B : MvPolynomial (Fin 3) ℚ,
      (i ∈ p.support → MvPolynomial.aeval f B ≠ 0) ∧
      ((p.coeff i : ℝ) * MvPolynomial.aeval f B = MvPolynomial.aeval f A) := by
    intro i
    by_cases hi : i ∈ p.support
    · have hmem : (p.coeff i : ℝ) ∈
          IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) :=
        (p.coeff i).2
      rw [IntermediateField.mem_adjoin_iff_div] at hmem
      rcases hmem with ⟨a, ha, b, hb, hab⟩
      obtain ⟨A, hA⟩ := hmem_range a ha
      obtain ⟨B, hB⟩ := hmem_range b hb
      have hb_ne : b ≠ 0 := by
        intro hb0
        have hp0 : (p.coeff i : ℝ) = 0 := by rw [hab, hb0, div_zero]
        have : p.coeff i = 0 := Subtype.ext hp0
        exact (Polynomial.mem_support_iff.mp hi) this
      refine ⟨A, B, fun _ => by rwa [hB], ?_⟩
      rw [hab, hA, hB, div_mul_cancel₀ _ hb_ne]
    · refine ⟨0, 1, fun h => False.elim (hi h), ?_⟩
      have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [h0]
  choose A B hB_ne hAB using hcoeff_div
  -- Clear denominators across `p.support` to obtain a nonzero multivariate polynomial in `Fin 4`.
  let Cpoly : ℕ → MvPolynomial (Fin 3) ℚ :=
    fun i => A i * ∏ j ∈ p.support.erase i, B j
  let F : MvPolynomial (Fin 4) ℚ :=
    ∑ i ∈ p.support, MvPolynomial.rename Fin.castSucc (Cpoly i) * MvPolynomial.X (3 : Fin 4) ^ i
  have hF_eval : MvPolynomial.aeval v F = 0 := by
    have hprod_eval : ∀ i ∈ p.support,
        MvPolynomial.aeval f (Cpoly i) =
          (∏ j ∈ p.support, MvPolynomial.aeval f (B j)) * (p.coeff i : ℝ) := by
      intro i hi
      dsimp only [Cpoly]
      rw [map_mul, map_prod, ← hAB i]
      have hmul_prod : MvPolynomial.aeval f (B i) *
            ∏ j ∈ p.support.erase i, MvPolynomial.aeval f (B j) =
          ∏ j ∈ p.support, MvPolynomial.aeval f (B j) :=
        Finset.mul_prod_erase p.support (fun j => MvPolynomial.aeval f (B j)) hi
      calc (p.coeff i : ℝ) * MvPolynomial.aeval f (B i) *
              ∏ j ∈ p.support.erase i, MvPolynomial.aeval f (B j)
          = (p.coeff i : ℝ) * (MvPolynomial.aeval f (B i) *
              ∏ j ∈ p.support.erase i, MvPolynomial.aeval f (B j)) := by ring
        _ = (p.coeff i : ℝ) * ∏ j ∈ p.support, MvPolynomial.aeval f (B j) := by rw [hmul_prod]
        _ = (∏ j ∈ p.support, MvPolynomial.aeval f (B j)) * (p.coeff i : ℝ) := mul_comm _ _
    have hp_sum : Polynomial.aeval (tetration Real.pi 4) p =
        ∑ i ∈ p.support, (p.coeff i : ℝ) * (tetration Real.pi 4) ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      rfl
    dsimp only [F]
    rw [map_sum]
    calc ∑ i ∈ p.support,
            MvPolynomial.aeval v (MvPolynomial.rename Fin.castSucc (Cpoly i) *
              MvPolynomial.X (3 : Fin 4) ^ i)
        = ∑ i ∈ p.support,
            ((∏ j ∈ p.support, MvPolynomial.aeval f (B j)) * (p.coeff i : ℝ)) *
              (tetration Real.pi 4) ^ i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [map_mul, map_pow, aeval_rename_castSucc, hv_comp, hprod_eval i hi,
            MvPolynomial.aeval_X]
          rfl
      _ = (∏ j ∈ p.support, MvPolynomial.aeval f (B j)) *
            ∑ i ∈ p.support, (p.coeff i : ℝ) * (tetration Real.pi 4) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∏ j ∈ p.support, MvPolynomial.aeval f (B j)) *
            Polynomial.aeval (tetration Real.pi 4) p := by
          rw [← hp_sum]
      _ = 0 := by rw [hp_eval, mul_zero]
  have hF_zero : F = 0 := (algebraicIndependent_iff.mp h) F hF_eval
  obtain ⟨i₀, hi₀⟩ : p.support.Nonempty := Polynomial.support_nonempty.mpr hp_ne
  have hC_ne : Cpoly i₀ ≠ 0 := by
    intro h0
    have hev : MvPolynomial.aeval f (Cpoly i₀) = 0 := by rw [h0, map_zero]
    have hA_ne : MvPolynomial.aeval f (A i₀) ≠ 0 := by
      rw [← hAB i₀]
      have hp_i₀ : (p.coeff i₀ : ℝ) ≠ 0 := by
        intro hc0
        exact (Polynomial.mem_support_iff.mp hi₀) (Subtype.ext hc0)
      exact mul_ne_zero hp_i₀ (hB_ne i₀ hi₀)
    have hprod_ne : (∏ j ∈ p.support.erase i₀, MvPolynomial.aeval f (B j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hB_ne j (Finset.mem_of_mem_erase hj)
    have hmul_ne : MvPolynomial.aeval f (Cpoly i₀) ≠ 0 := by
      dsimp only [Cpoly]
      rw [map_mul, map_prod]
      exact mul_ne_zero hA_ne hprod_ne
    exact hmul_ne hev
  obtain ⟨m, hm_ne⟩ : ∃ m : Fin 3 →₀ ℕ, (Cpoly i₀).coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hC_ne
    ext m
    simpa using hall m
  have hF_coeff : F.coeff
      (Finsupp.mapDomain Fin.castSucc m + Finsupp.single (3 : Fin 4) i₀) =
      (Cpoly i₀).coeff m := by
    dsimp only [F]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ i ∈ p.support,
        (MvPolynomial.rename Fin.castSucc (Cpoly i) * MvPolynomial.X (3 : Fin 4) ^ i).coeff
            (Finsupp.mapDomain Fin.castSucc m + Finsupp.single (3 : Fin 4) i₀) =
          if i = i₀ then (Cpoly i).coeff m else 0 :=
      fun i _ => coeff_rename_castSucc_mul_X3_pow m i₀ i (Cpoly i)
    rw [Finset.sum_congr rfl hterm]
    simp [hi₀]
  rw [hF_zero, AddMonoidAlgebra.coeff_zero] at hF_coeff
  exact hm_ne hF_coeff.symm

/-! ## Section 3: Formal Modular Decoupling Obstruction Theorem -/

/-- Upper bound on transcendence degree for finitely generated real intermediate fields:
`IntermediateField.adjoin ℚ (Set.range f)` for `f : Fin m → ℝ` has transcendence degree `≤ m`. -/
theorem trdeg_adjoin_range_real_le {m : ℕ} (f : Fin m → ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f)) ≤ (m : Cardinal) := by
  let K := IntermediateField.adjoin ℚ (Set.range f)
  let fK : Fin m → K := fun i => ⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hrange : (IntermediateField.adjoin ℚ (Set.range fK) : IntermediateField ℚ K) = ⊤ := by
    ext ⟨x, hx⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : K ≤ (IntermediateField.adjoin ℚ (Set.range fK)).map K.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      exact ⟨fK i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hsub hx
    have hxy : (⟨y, hy⟩ : K) = ⟨x, hx⟩ := Subtype.ext hy_eq
    rwa [← hxy]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) K := by
    constructor
    intro x
    have hx_mem : x ∈ IntermediateField.adjoin ℚ (Set.range fK) := by
      rw [hrange]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hx_mem
    rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
    by_cases hb0 : b = 0
    · simp [hb0, isAlgebraic_zero]
    · have ha_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) a :=
        isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range fK)) (A := K) ⟨a, ha⟩
      have hbinv_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) b⁻¹ := by
        refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin ℚ (Set.range fK)) => p.coeff 0) h0
          simp at h1
        · simp [hb0]
      simpa [div_eq_mul_inv] using ha_alg.mul hbinv_alg
  have hle : Algebra.trdeg ℚ K ≤ #(Set.range fK) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (Set.range fK)
  exact hle.trans (by simpa using Cardinal.mk_range_le (f := fK))

/-- The Nesterenko field `ℚ(π, e ^ π, Γ(1 / 4))` always has transcendence degree at most `3`. -/
theorem trdeg_nesterenkoField_le_three :
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) ≤
      ((3 : ℕ) : Cardinal) := by
  let f : Fin 3 → ℝ := ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)]
  have hrange : Set.range f = ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [f]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← hrange]
  exact trdeg_adjoin_range_real_le f

/-- Under `NesterenkoTheoremProp`, the Nesterenko field has exact transcendence degree `3`
(matching the upper bound with zero rank excess). -/
theorem trdeg_nesterenkoField_eq_three_of_nesterenko (hN : NesterenkoTheoremProp) :
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)) =
      ((3 : ℕ) : Cardinal) := by
  let K := IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ)
  let g : Fin 3 → K := fun i =>
    ⟨![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)] i, by
      fin_cases i <;> exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hg_indep : AlgebraicIndependent ℚ g := by
    rw [algebraicIndependent_iff]
    intro P hP_eval
    apply algebraicIndependent_iff.mp hN P
    have hval := congrArg K.val hP_eval
    rw [aeval_subalgebra_val, map_zero] at hval
    exact hval
  have hge : ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ K := by
    simpa using hg_indep.cardinalMk_le_trdeg
  exact le_antisymm trdeg_nesterenkoField_le_three hge

/-- If `tetration Real.pi 4 = q` for any rational `q : ℚ`, adjoining `^4 π` does not
change the Nesterenko field `ℚ(π, e ^ π, Γ(1 / 4))`. -/
theorem nesterenko_field_unchanged_of_tet4_rat {q : ℚ} (hq : tetration Real.pi 4 = (q : ℝ)) :
    IntermediateField.adjoin ℚ
        ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ) =
      IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl | rfl | rfl)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · rw [hq]
      exact (IntermediateField.adjoin ℚ _).algebraMap_mem q
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl | rfl)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)

/-- **Formal Modular Decoupling Obstruction (Field Collapse):**
if `tetration Real.pi 4 = N` (`N : ℤ`), then adjoining `^4 π` leaves the Nesterenko
field `ℚ(π, e ^ π, Γ(1 / 4))` strictly unchanged. -/
theorem nesterenko_field_unchanged_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) :
    IntermediateField.adjoin ℚ
        ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ) =
      IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) :=
  nesterenko_field_unchanged_of_tet4_rat (q := (N : ℚ)) (by simpa using hN)

/-- **Combined Formal Modular Decoupling Obstruction Theorem:**
if `tetration Real.pi 4 = N` (`N : ℤ`), then `ℚ(π, e ^ π, Γ(1 / 4), ^4 π) = ℚ(π, e ^ π, Γ(1 / 4))`
has transcendence degree `≤ 3` (and strictly `< 4`), proving unconditionally why Nesterenko's
3-variable modular theorem at `q = e ^ (-2 * π)` has zero rank excess on `^4 π` without
an independent bridge linking `log π`. -/
theorem nesterenko_modular_decoupling_obstruction {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) :
    IntermediateField.adjoin ℚ
        ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ) =
      IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) ∧
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ)) ≤
      ((3 : ℕ) : Cardinal) ∧
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ)) <
      ((4 : ℕ) : Cardinal) := by
  have heq := nesterenko_field_unchanged_of_tet4_int hN
  have hle : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ)) ≤
      ((3 : ℕ) : Cardinal) := by
    rw [heq]
    exact trdeg_nesterenkoField_le_three
  have hlt : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), tetration Real.pi 4} : Set ℝ)) <
      ((4 : ℕ) : Cardinal) :=
    lt_of_le_of_lt hle (by exact_mod_cast (show (3 : ℕ) < 4 by decide))
  exact ⟨heq, hle, hlt⟩

end PiTower
