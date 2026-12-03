import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
# Orbit Ideal Non-Vanishing and Base Change for Power-Diagonal Mahler Systems (Nodes N3a, N3b)

Staging module for Strike 6 (Wave 33a, leaf `W33-N3ab`):
- `shiftFn` and `shiftFn_algebraicIndependent`: invertible affine shifts preserve algebraic
  independence over `ℂ[z]`.
- `orbit_ideal_trivial` (Node N3a): algebraic half of orbit non-vanishing; for any non-zero
  `P(z; s, w)` there exists `s0 ≠ 0` such that `P(z; s0, θ - s0^e f(z)) ≠ 0`.
- `algebraicIndependent_map_complex` (Node N3b): base change of algebraic independence of formal
  power series from `ℚ[z]` to `ℂ[z]`.
-/

namespace PiTower.Round8MahlerOrbitIdealAndBaseChange

variable {r : ℕ}

/-- The shifted function `θ_i - s₀^{e_i} f_i`. -/
noncomputable def shiftFn (f : Fin r → PowerSeries ℂ) (θ : Fin r → ℂ) (e : Fin r → ℕ) (s0 : ℂ)
    (i : Fin r) : PowerSeries ℂ :=
  PowerSeries.C (θ i) - PowerSeries.C (s0 ^ e i) * f i

private theorem algebraMap_polyC (a : ℂ) :
    algebraMap (Polynomial ℂ) (PowerSeries ℂ) (Polynomial.C a) = PowerSeries.C a := by
  simp [PowerSeries.algebraMap_apply']

/-- An invertible affine change of the functions keeps algebraic independence over `ℂ[z]`. -/
theorem shiftFn_algebraicIndependent (f : Fin r → PowerSeries ℂ)
    (hf : AlgebraicIndependent (Polynomial ℂ) f) (θ : Fin r → ℂ) (e : Fin r → ℕ) (s0 : ℂ)
    (hs : s0 ≠ 0) : AlgebraicIndependent (Polynomial ℂ) (shiftFn f θ e s0) := by
  rw [algebraicIndependent_iff_injective_aeval] at hf ⊢
  have hlam : ∀ i, s0 ^ e i ≠ 0 := fun i => pow_ne_zero _ hs
  let τ : MvPolynomial (Fin r) (Polynomial ℂ) →ₐ[Polynomial ℂ] MvPolynomial (Fin r) (Polynomial ℂ) :=
    MvPolynomial.aeval fun i =>
      MvPolynomial.C (Polynomial.C (θ i)) - MvPolynomial.C (Polynomial.C (s0 ^ e i)) * MvPolynomial.X i
  let τ' : MvPolynomial (Fin r) (Polynomial ℂ) →ₐ[Polynomial ℂ] MvPolynomial (Fin r) (Polynomial ℂ) :=
    MvPolynomial.aeval fun i =>
      MvPolynomial.C (Polynomial.C (s0 ^ e i)⁻¹) * (MvPolynomial.C (Polynomial.C (θ i)) - MvPolynomial.X i)
  have h1 : τ'.comp τ = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have hone : MvPolynomial.C (Polynomial.C (s0 ^ e i)) * MvPolynomial.C (Polynomial.C (s0 ^ e i)⁻¹) =
        (1 : MvPolynomial (Fin r) (Polynomial ℂ)) := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ (hlam i), map_one, map_one]
    simp only [τ, τ', AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_mul, MvPolynomial.aeval_C,
      AlgHom.id_apply, MvPolynomial.algebraMap_eq]
    linear_combination (MvPolynomial.X i - MvPolynomial.C (Polynomial.C (θ i))) * hone
  have hτ : Function.Injective τ := fun a b hab => by
    have h := congrArg τ' hab
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, h1] at h
    exact h
  have h2 : MvPolynomial.aeval (shiftFn f θ e s0) = (MvPolynomial.aeval f).comp τ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [τ, shiftFn, algebraMap_polyC]
  rw [h2]
  exact hf.comp hτ

private noncomputable def swapHom (r : ℕ) :
    Polynomial (MvPolynomial (Fin r) ℂ) →+* MvPolynomial (Fin r) (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (MvPolynomial.map (Polynomial.C : ℂ →+* Polynomial ℂ))
    (MvPolynomial.C Polynomial.X)

private theorem swapHom_ne_zero (p : Polynomial (MvPolynomial (Fin r) ℂ)) (hp : p ≠ 0) :
    swapHom r p ≠ 0 := by
  classical
  intro hEp
  have hcoef : ∀ m : Fin r →₀ ℕ, (swapHom r p).coeff m =
      ∑ n ∈ Finset.range (p.natDegree + 1), Polynomial.C ((p.coeff n).coeff m) * Polynomial.X ^ n := by
    intro m
    simp only [swapHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_pow, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have h := congrArg (fun q : MvPolynomial (Fin r) (Polynomial ℂ) => (q.coeff m).coeff p.natDegree) hEp
  simp only [hcoef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h
  rw [Finset.sum_ite_eq (Finset.range (p.natDegree + 1)) p.natDegree] at h
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at h
  apply hm
  simpa using h

private theorem aeval_swapHom (g : Fin r → PowerSeries ℂ) (p : Polynomial (MvPolynomial (Fin r) ℂ)) :
    MvPolynomial.aeval (R := Polynomial ℂ) g (swapHom r p) =
      Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) g).toRingHom PowerSeries.X p := by
  have hc : ((MvPolynomial.aeval (R := Polynomial ℂ) g).toRingHom.comp
      (MvPolynomial.map (Polynomial.C : ℂ →+* Polynomial ℂ))) =
      (MvPolynomial.aeval (R := ℂ) g).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [algebraMap_polyC]
    · intro i; simp
  change (MvPolynomial.aeval (R := Polynomial ℂ) g).toRingHom (Polynomial.eval₂ _ _ p) = _
  rw [Polynomial.hom_eval₂, hc]
  congr 1
  simp [PowerSeries.algebraMap_apply']

/-- Algebraic half of non-vanishing on the orbit: if `f_1, …, f_r` are algebraically independent
over `ℂ[z]`, then for every non-zero `P(z; s, w)` there is `s0 ≠ 0` with
`P(z; s0, θ - s0^e f(z)) ≠ 0` as a power series. This does not show that `P` is non-zero at the
orbit points. -/
theorem orbit_ideal_trivial (f : Fin r → PowerSeries ℂ) (hf : AlgebraicIndependent (Polynomial ℂ) f)
    (θ : Fin r → ℂ) (e : Fin r → ℕ) (P : Polynomial (MvPolynomial (Option (Fin r)) ℂ)) (hP : P ≠ 0) :
    ∃ s0 : ℂ, s0 ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ)
        (fun o : Option (Fin r) => o.elim (PowerSeries.C s0) (shiftFn f θ e s0))).toRingHom
        PowerSeries.X P ≠ 0 := by
  classical
  have hq0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hqX : P.leadingCoeff * MvPolynomial.X none ≠ 0 := mul_ne_zero hq0 (MvPolynomial.X_ne_zero _)
  obtain ⟨pt, hpt⟩ : ∃ pt : Option (Fin r) → ℂ,
      MvPolynomial.eval pt (P.leadingCoeff * MvPolynomial.X none) ≠ 0 := by
    by_contra hcon
    apply hqX
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    by_contra h
    exact hcon ⟨x, h⟩
  rw [map_mul, MvPolynomial.eval_X] at hpt
  have hs0 : pt none ≠ 0 := right_ne_zero_of_mul hpt
  have hq1 : MvPolynomial.eval pt P.leadingCoeff ≠ 0 := left_ne_zero_of_mul hpt
  refine ⟨pt none, hs0, ?_⟩
  let τ : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    MvPolynomial.aeval fun o => o.elim (MvPolynomial.C (pt none)) MvPolynomial.X
  have hτeval : ∀ g, MvPolynomial.eval (fun i => pt (some i)) (τ g) = MvPolynomial.eval pt g := by
    intro g
    have hcomp : (MvPolynomial.eval (fun i => pt (some i))).comp τ.toRingHom = MvPolynomial.eval pt := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [τ]
      · intro o; cases o <;> simp [τ]
    exact RingHom.congr_fun hcomp g
  have hP1ne : P.map τ.toRingHom ≠ 0 := by
    intro h0
    have h := congrArg (fun p => MvPolynomial.eval (fun i => pt (some i)) (p.coeff P.natDegree)) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, map_zero] at h
    exact hq1 ((hτeval _).symm.trans h)
  have hAI := shiftFn_algebraicIndependent f hf θ e (pt none) hs0
  rw [algebraicIndependent_iff_injective_aeval] at hAI
  have hcomp : (MvPolynomial.aeval (R := ℂ)
      (fun o : Option (Fin r) => o.elim (PowerSeries.C (pt none)) (shiftFn f θ e (pt none)))).toRingHom =
      (MvPolynomial.aeval (R := ℂ) (shiftFn f θ e (pt none))).toRingHom.comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [τ]
    · intro o; cases o <;> simp [τ]
  rw [hcomp, ← Polynomial.eval₂_map, ← aeval_swapHom]
  intro hzero
  exact swapHom_ne_zero _ hP1ne (hAI (by rw [hzero, map_zero]))

private noncomputable def applyLinearPoly (φ : ℂ →ₗ[ℚ] ℚ) (p : Polynomial ℂ) : Polynomial ℚ :=
  ∑ d ∈ p.support, Polynomial.monomial d (φ (p.coeff d))

private lemma coeff_applyLinearPoly (φ : ℂ →ₗ[ℚ] ℚ) (p : Polynomial ℂ) (k : ℕ) :
    (applyLinearPoly φ p).coeff k = φ (p.coeff k) := by
  unfold applyLinearPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at hk
    rw [hk, map_zero]

private lemma linearMap_mul_algebraMap (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (q : ℚ) :
    φ (c * algebraMap ℚ ℂ q) = φ c * q := by
  rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private noncomputable def applyLinearMvPoly (φ : ℂ →ₗ[ℚ] ℚ)
    (Q : MvPolynomial (Fin r) (Polynomial ℂ)) : MvPolynomial (Fin r) (Polynomial ℚ) :=
  ∑ m ∈ Q.support, MvPolynomial.monomial m (applyLinearPoly φ (Q.coeff m))

private lemma coeff_applyLinearMvPoly (φ : ℂ →ₗ[ℚ] ℚ)
    (Q : MvPolynomial (Fin r) (Polynomial ℂ)) (m : Fin r →₀ ℕ) :
    (applyLinearMvPoly φ Q).coeff m = applyLinearPoly φ (Q.coeff m) := by
  unfold applyLinearMvPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    ext k
    simp [coeff_applyLinearPoly, hm]

private lemma coeff_algebraMap_poly {R : Type*} [CommSemiring R] (p : Polynomial R) (k : ℕ) :
    PowerSeries.coeff k (algebraMap (Polynomial R) (PowerSeries R) p) = p.coeff k := by
  rw [PowerSeries.algebraMap_apply']
  simp

private lemma coeff_aeval_applyLinearMvPoly (φ : ℂ →ₗ[ℚ] ℚ) (f : Fin r → PowerSeries ℚ)
    (Q : MvPolynomial (Fin r) (Polynomial ℂ)) (n : ℕ) :
    PowerSeries.coeff n (MvPolynomial.aeval f (applyLinearMvPoly φ Q)) =
      φ (PowerSeries.coeff n
        (MvPolynomial.aeval (fun i => PowerSeries.map (algebraMap ℚ ℂ) (f i)) Q)) := by
  conv_rhs => rw [Q.as_sum]
  unfold applyLinearMvPoly
  simp only [map_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (m.prod fun i k => (PowerSeries.map (algebraMap ℚ ℂ) (f i)) ^ k) =
      PowerSeries.map (algebraMap ℚ ℂ) (m.prod fun i k => f i ^ k) := by
    unfold Finsupp.prod
    simp only [map_prod, map_pow]
  rw [hprod, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [coeff_algebraMap_poly, coeff_algebraMap_poly, coeff_applyLinearPoly, PowerSeries.coeff_map,
    linearMap_mul_algebraMap]

/-- Algebraic independence over `ℚ[z]` of formal power series in `ℚ⟦z⟧` passes to algebraic
independence over `ℂ[z]` under coefficient base change along `algebraMap ℚ ℂ`. -/
theorem algebraicIndependent_map_complex {r : ℕ} (f : Fin r → PowerSeries ℚ)
    (h : AlgebraicIndependent (Polynomial ℚ) f) :
    AlgebraicIndependent (Polynomial ℂ) (fun i => PowerSeries.map (algebraMap ℚ ℂ) (f i)) := by
  rw [algebraicIndependent_iff] at h ⊢
  intro Q hQ
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  have hcoord : ∀ i m k, b.coord i ((Q.coeff m).coeff k) = 0 := by
    intro i m k
    have hQi : MvPolynomial.aeval f (applyLinearMvPoly (b.coord i) Q) = 0 := by
      ext n
      rw [coeff_aeval_applyLinearMvPoly, hQ, map_zero, map_zero, map_zero]
    have h0 : ((applyLinearMvPoly (b.coord i) Q).coeff m).coeff k = 0 := by
      rw [h _ hQi]
      simp
    rwa [coeff_applyLinearMvPoly, coeff_applyLinearPoly] at h0
  ext m k
  change (Q.coeff m).coeff k = 0
  exact (b.forall_coord_eq_zero_iff).mp fun i => hcoord i m k

end PiTower.Round8MahlerOrbitIdealAndBaseChange
