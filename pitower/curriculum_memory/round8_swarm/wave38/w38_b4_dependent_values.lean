import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.PowerSeries.Basic
import PiTower.Verified.Round8NfEFunAlgebra

namespace PiTower.Staging.W38B4DependentValues

noncomputable section

open scoped Polynomial PowerSeries
open PiTower.Round8NfEFunAlgebra (IsEFunK evalK)

private lemma algebraMap_poly {K : Type*} [Field K] (p : K[X]) :
    algebraMap K[X] K⟦X⟧ p = (p : K⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

private lemma isEFunK_aeval {K : Type*} [Field K] [NumberField K] {r : ℕ} (u : Fin r → K⟦X⟧)
    (hE : ∀ j, IsEFunK (u j)) (Q : MvPolynomial (Fin r) K[X]) :
    IsEFunK (MvPolynomial.aeval u Q) := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.aeval_C, algebraMap_poly]
    exact PiTower.Round8NfEFunAlgebra.isEFunK_coe p
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hE j)

private lemma evalK_aeval {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {r : ℕ}
    (u : Fin r → K⟦X⟧) (hE : ∀ j, IsEFunK (u j)) (a : K) (Q : MvPolynomial (Fin r) K[X]) :
    evalK φ (MvPolynomial.aeval u Q) (φ a) =
      MvPolynomial.eval₂ φ (fun j => evalK φ (u j) (φ a))
        (MvPolynomial.map (Polynomial.evalRingHom a) Q) := by
  rw [MvPolynomial.eval₂_map]
  induction Q using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.aeval_C, algebraMap_poly, PiTower.Round8NfEFunAlgebra.evalK_coe, MvPolynomial.eval₂_C,
      Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  | add p q hp hq =>
    rw [map_add, PiTower.Round8NfEFunAlgebra.evalK_add φ (isEFunK_aeval u hE p)
      (isEFunK_aeval u hE q), hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X, PiTower.Round8NfEFunAlgebra.evalK_mul φ
      (isEFunK_aeval u hE p) (hE j), hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

private lemma exists_relation_map_ne_zero {K : Type*} [Field K] {r : ℕ} (u : Fin r → K⟦X⟧)
    (a : K) :
    ∀ (n : ℕ) (P : MvPolynomial (Fin r) K[X]) (m : Fin r →₀ ℕ), P.coeff m ≠ 0 →
      (P.coeff m).natDegree ≤ n → MvPolynomial.aeval u P = 0 →
      ∃ Q : MvPolynomial (Fin r) K[X], MvPolynomial.aeval u Q = 0 ∧
        MvPolynomial.map (Polynomial.evalRingHom a) Q ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro P m hm hdeg hP
    refine ⟨P, hP, fun h0 => ?_⟩
    have hc : (P.coeff m).eval a = 0 := by
      have := congrArg (fun Q => Q.coeff m) h0
      rwa [MvPolynomial.coeff_map, Polynomial.coe_evalRingHom] at this
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, Polynomial.eval_C] at hc
    exact hm (by rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, hc, map_zero])
  | succ n ih =>
    intro P m hm hdeg hP
    by_cases hmap : MvPolynomial.map (Polynomial.evalRingHom a) P = 0
    · have hdvd : MvPolynomial.C (Polynomial.X - Polynomial.C a) ∣ P :=
        (MvPolynomial.C_dvd_iff_map_hom_eq_zero (Polynomial.evalRingHom a) _
          (fun p => by rw [Polynomial.coe_evalRingHom, Polynomial.dvd_iff_isRoot]; rfl) P).2 hmap
      obtain ⟨P', rfl⟩ := hdvd
      have hXa : (Polynomial.X - Polynomial.C a : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero a
      rw [MvPolynomial.coeff_C_mul] at hm hdeg
      have hm' : P'.coeff m ≠ 0 := right_ne_zero_of_mul hm
      rw [Polynomial.natDegree_mul hXa hm', Polynomial.natDegree_X_sub_C] at hdeg
      refine ih P' m hm' (by omega) ?_
      rw [map_mul, MvPolynomial.aeval_C] at hP
      refine (mul_eq_zero.mp hP).resolve_left fun h => hXa ?_
      rw [algebraMap_poly] at h
      exact Polynomial.coe_eq_zero_iff.mp h
    · exact ⟨P, hP, hmap⟩

/-- A nontrivial polynomial relation over `K[X]` among strict `E`-functions over the number field
`K` specialises to a nontrivial relation over `ℚ` among their values at `φ a`. The relation is
divided by the largest power of `X - a` dividing all its coefficients and then evaluated at `a`;
the resulting relation over `φ(K)` gives one over `ℚ`, since `K` is algebraic over `ℚ`. -/
theorem not_algebraicIndependent_values_of_dependent {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) {r : ℕ} (u : Fin r → K⟦X⟧) (hE : ∀ j, IsEFunK (u j))
    (hdep : ¬ AlgebraicIndependent K[X] u) (a : K) :
    ¬ AlgebraicIndependent ℚ (fun j => evalK φ (u j) (φ a)) := by
  intro hind
  obtain ⟨P, hP, hP0⟩ : ∃ P : MvPolynomial (Fin r) K[X], MvPolynomial.aeval u P = 0 ∧ P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hdep ((injective_iff_map_eq_zero _).2 hcon)
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hP0
  obtain ⟨Q, hQ, hQ0⟩ := exists_relation_map_ne_zero u a _ P m hm le_rfl hP
  have hval := evalK_aeval φ u hE a Q
  rw [hQ] at hval
  let _ : Algebra K ℂ := φ.toAlgebra
  have _ : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ ℂ q = φ (algebraMap ℚ K q)
    simp
  have hK : AlgebraicIndependent K (fun j => evalK φ (u j) (φ a)) := hind.extendScalars K
  apply hQ0
  apply (injective_iff_map_eq_zero _).1 hK
  rw [MvPolynomial.aeval_def]
  exact hval.symm.trans (by unfold evalK; simp)

end

end PiTower.Staging.W38B4DependentValues
