import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.Tactic.Linarith

/-
# Regular extensions: irreducibility after extension, and tensor products of domains

Staging module for Round 8 Strike 8, leaf W38-A2a (track A, stretch). Mode `Library`.

Main results (statements as pinned in the Strike 8 Gate 1 pins, node A2).
* `irreducible_map_of_algClosedIn`: if `k` is algebraically closed in a field `F`, an
  irreducible polynomial over `k` stays irreducible over `F`.
* `isDomain_tensorProduct_of_isAlgClosed`: over an algebraically closed field `k`, the tensor
  product `A ⊗[k] B` of two domains is a domain.
* Controls (hypothesis necessity, `ℝ ⊂ ℂ`): `o3_irreducible_map_needs_algClosedIn` (the
  hypothesis that `k` is algebraically closed in `F` cannot be dropped) and
  `o3_tensor_isDomain_needs_isAlgClosed` (`ℂ ⊗[ℝ] ℂ` is not a domain).

Not proved here: `isDomain_tensorProduct_of_algClosedIn` (the third A2 pin, leaf W38-A2b).

Proofs.
* Irreducibility. The monic case is Probe 3 of Gate 1: a monic factor over `F` of the image of a
  monic `g` has coefficients integral over `k`
  (`integralClosure.mem_lifts_of_monic_of_dvd_map`), hence in `k`, so it comes from a monic
  factor of `g` over `k`. The general case divides `g` by its leading coefficient.
* Tensor products. Fix a `k`-basis `b` of `B`. For every commutative `k`-algebra `M`,
  `Algebra.TensorProduct.basis M b` gives coordinates in `M` on `M ⊗[k] B`, and these coordinates
  commute with `f ⊗ id` for every `k`-algebra map `f` (`repr_map`). Let `x * y = 0` with `x` and
  `y` nonzero, and pick a nonzero coordinate of each. The finitely many coefficients of `x` and
  `y` are values of variables under `ψ : k[S] → A`, where `S` is the finite set of nonzero
  coefficients; `x`, `y` lift to `X`, `Y` over `k[S]`, and every coordinate of `X * Y` lies in the
  kernel `P` of `ψ`, which is prime because `A` is a domain. The product of the two chosen
  coefficients is not in `P`, so by the Nullstellensatz
  (`MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`) there is a point of `k^S` on the zero locus
  of `P` where it does not vanish. Specialising at that point maps `X * Y` to `0` in
  `k ⊗[k] B ≅ B`, a domain, while neither factor maps to `0`. No reduction to finitely generated
  subalgebras and no injectivity of tensor maps is needed.
-/

namespace PiTower.Staging.W38A2aIrreducibleAndTensor

noncomputable section

open scoped Polynomial TensorProduct

/- ## Irreducibility over a field in which the base field is algebraically closed -/

/- The monic case (Gate 1 Probe 3, ported). -/
private theorem irreducible_map_of_algClosedIn_of_monic {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hcl : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range) {g : k[X]}
    (hg : g.Monic) (hirr : Irreducible g) : Irreducible (g.map (algebraMap k F)) := by
  have hgm : (g.map (algebraMap k F)).Monic := hg.map _
  have hgm1 : g.map (algebraMap k F) ≠ 1 := by
    intro h
    apply hirr.ne_one
    exact Polynomial.map_injective _ (algebraMap k F).injective (by rw [h, Polynomial.map_one])
  rw [Polynomial.irreducible_of_monic hgm hgm1]
  intro p q hp _ hpq
  have hdvd : p ∣ g.map (algebraMap k F) := ⟨q, hpq.symm⟩
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map F hg hp hdvd
  have hp' : p ∈ Polynomial.lifts (algebraMap k F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hlift n
    have hint : IsIntegral k (p.coeff n) := by
      rw [← hc]
      exact c.2
    exact hcl _ hint.isAlgebraic
  obtain ⟨p₀, hp₀, -, hp₀m⟩ := Polynomial.lifts_and_degree_eq_and_monic hp' hp
  have hd0 : p₀ ∣ g := (Polynomial.map_dvd_map' (algebraMap k F)).mp (by rw [hp₀]; exact hdvd)
  obtain ⟨q₀, hq₀⟩ := hd0
  have hq₀m : q₀.Monic := hp₀m.of_mul_monic_left (hq₀ ▸ hg)
  rcases hirr.isUnit_or_isUnit hq₀ with h | h
  · left
    rw [← hp₀, hp₀m.eq_one_of_isUnit h, Polynomial.map_one]
  · right
    have h1 : q₀ = 1 := hq₀m.eq_one_of_isUnit h
    rw [h1, mul_one] at hq₀
    have hpe : p = g.map (algebraMap k F) := by rw [hq₀, hp₀]
    rw [← hpe] at hpq
    exact mul_left_cancel₀ hp.ne_zero (hpq.trans (mul_one p).symm)

/-- If `k` is algebraically closed in `F`, an irreducible polynomial over `k` stays irreducible
over `F` (`integralClosure.mem_lifts_of_monic_of_dvd_map`). The monic case is reached by dividing
by the leading coefficient, a unit of `k[X]`. -/
theorem irreducible_map_of_algClosedIn {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hcl : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range) {g : k[X]}
    (hirr : Irreducible g) : Irreducible (g.map (algebraMap k F)) := by
  have hg0 : g ≠ 0 := hirr.ne_zero
  have hu : IsUnit (Polynomial.C g.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)).isUnit
  have hm := irreducible_map_of_algClosedIn_of_monic hcl
    (Polynomial.monic_mul_leadingCoeff_inv hg0) ((irreducible_mul_isUnit hu).mpr hirr)
  rw [Polynomial.map_mul] at hm
  exact (irreducible_mul_isUnit (hu.map (Polynomial.mapRingHom (algebraMap k F)))).mp hm

/- ## Tensor products of domains over an algebraically closed field -/

section Tensor

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {ι : Type*}
  (b : Module.Basis ι k B)

/- Coordinates on `M ⊗[k] B` in the basis induced by `b` commute with `f ⊗ id`. -/
private theorem repr_map {M N : Type*} [CommRing M] [Algebra k M] [CommRing N] [Algebra k N]
    (f : M →ₐ[k] N) (z : M ⊗[k] B) (l : ι) :
    (Algebra.TensorProduct.basis N b).repr (Algebra.TensorProduct.map f (AlgHom.id k B) z) l =
      f ((Algebra.TensorProduct.basis M b).repr z l) := by
  induction z with
  | tmul m y =>
    simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.basis_repr_tmul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]

/- An element of `M ⊗[k] B` is zero if and only if all its coordinates are zero. -/
private theorem eq_zero_iff_repr {M : Type*} [CommRing M] [Algebra k M] (z : M ⊗[k] B) :
    z = 0 ↔ ∀ l, (Algebra.TensorProduct.basis M b).repr z l = 0 := by
  refine ⟨fun h l => by simp [h], fun h => ?_⟩
  apply (Algebra.TensorProduct.basis M b).repr.injective
  ext l
  simp [h]

include b in
/- The core: `A ⊗[k] B` has no zero divisors when `k` is algebraically closed and `A`, `B` are
domains. -/
private theorem mul_eq_zero_tensor [IsAlgClosed k] [IsDomain B] {A : Type*} [CommRing A]
    [IsDomain A] [Algebra k A] (x y : A ⊗[k] B) (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨hx, hy⟩ := hne
  rw [Ne, eq_zero_iff_repr b] at hx hy
  push Not at hx hy
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, hj₀⟩ := hy
  set cx := (Algebra.TensorProduct.basis A b).repr x
  set cy := (Algebra.TensorProduct.basis A b).repr y
  -- the finite set of nonzero coefficients, and a polynomial ring covering it
  let S : Finset A := cx.frange ∪ cy.frange
  have h0S : (0 : A) ∉ S := by simp [S, Finsupp.mem_frange]
  let ψ : MvPolynomial S k →ₐ[k] A := MvPolynomial.aeval (fun s => (s : A))
  let g : A → MvPolynomial S k := fun a => if h : a ∈ S then MvPolynomial.X ⟨a, h⟩ else 0
  have hg0 : g 0 = 0 := by simp [g, h0S]
  have hψg : ∀ a, (a = 0 ∨ a ∈ S) → ψ (g a) = a := by
    rintro a (rfl | h)
    · rw [hg0, map_zero]
    · simp [g, h, ψ]
  have hxS : ∀ l, cx l = 0 ∨ cx l ∈ S := by
    intro l
    by_cases h : cx l = 0
    · exact Or.inl h
    · exact Or.inr (Finset.mem_union_left _ (Finsupp.mem_frange.mpr ⟨h, l, rfl⟩))
  have hyS : ∀ l, cy l = 0 ∨ cy l ∈ S := by
    intro l
    by_cases h : cy l = 0
    · exact Or.inl h
    · exact Or.inr (Finset.mem_union_right _ (Finsupp.mem_frange.mpr ⟨h, l, rfl⟩))
  -- lifts of `x` and `y` over the polynomial ring
  let cX := Finsupp.mapRange g hg0 cx
  let cY := Finsupp.mapRange g hg0 cy
  let X' := (Algebra.TensorProduct.basis (MvPolynomial S k) b).repr.symm cX
  let Y' := (Algebra.TensorProduct.basis (MvPolynomial S k) b).repr.symm cY
  have hX' : Algebra.TensorProduct.map ψ (AlgHom.id k B) X' = x := by
    apply (Algebra.TensorProduct.basis A b).repr.injective
    ext l
    rw [repr_map b ψ X' l]
    simp only [X', LinearEquiv.apply_symm_apply, cX, Finsupp.mapRange_apply]
    exact hψg _ (hxS l)
  have hY' : Algebra.TensorProduct.map ψ (AlgHom.id k B) Y' = y := by
    apply (Algebra.TensorProduct.basis A b).repr.injective
    ext l
    rw [repr_map b ψ Y' l]
    simp only [Y', LinearEquiv.apply_symm_apply, cY, Finsupp.mapRange_apply]
    exact hψg _ (hyS l)
  -- the kernel of `ψ` is prime and contains every coordinate of `X' * Y'`
  let P : Ideal (MvPolynomial S k) := RingHom.ker ψ
  have hP : P.IsPrime := RingHom.ker_isPrime ψ
  have hcoord : ∀ l, (Algebra.TensorProduct.basis (MvPolynomial S k) b).repr (X' * Y') l ∈ P := by
    intro l
    rw [RingHom.mem_ker, ← repr_map b ψ, map_mul, hX', hY', hxy, map_zero, Finsupp.zero_apply]
  have hnot : cX i₀ * cY j₀ ∉ P := by
    rw [RingHom.mem_ker, map_mul]
    simp only [cX, cY, Finsupp.mapRange_apply]
    rw [hψg _ (hxS i₀), hψg _ (hyS j₀)]
    exact mul_ne_zero hi₀ hj₀
  -- Nullstellensatz: a point of the zero locus of `P` where the product does not vanish
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) P,
    MvPolynomial.mem_vanishingIdeal_iff] at hnot
  push Not at hnot
  obtain ⟨pt, hpt, hval⟩ := hnot
  -- specialise at that point
  let Φ := Algebra.TensorProduct.map (MvPolynomial.aeval pt : MvPolynomial S k →ₐ[k] k)
    (AlgHom.id k B)
  have hΦ : Φ X' * Φ Y' = 0 := by
    rw [← map_mul, eq_zero_iff_repr b]
    intro l
    rw [repr_map b]
    exact hpt _ (hcoord l)
  have hdom : IsDomain (k ⊗[k] B) := (Algebra.TensorProduct.lid k B).toMulEquiv.isDomain B
  rw [map_mul] at hval
  rcases mul_eq_zero.mp hΦ with h | h
  · rw [eq_zero_iff_repr b] at h
    have h' := h i₀
    rw [repr_map b] at h'
    simp only [X', LinearEquiv.apply_symm_apply] at h'
    exact hval (by rw [h', zero_mul])
  · rw [eq_zero_iff_repr b] at h
    have h' := h j₀
    rw [repr_map b] at h'
    simp only [Y', LinearEquiv.apply_symm_apply] at h'
    exact hval (by rw [h', mul_zero])

end Tensor

/-- Over an algebraically closed field the tensor product of two domains is a domain.
Proof: coordinates in a `k`-basis of `B`; the coefficients of two factors with product `0` are
covered by a polynomial ring in finitely many variables over `k`, and the Nullstellensatz
(`MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`) gives a `k`-point of the prime kernel at which
the product of two nonzero coefficients does not vanish; specialising there contradicts the fact
that `B` is a domain. -/
theorem isDomain_tensorProduct_of_isAlgClosed {k A B : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B] :
    IsDomain (TensorProduct k A B) := by
  have : Nontrivial (A ⊗[k] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k A B
      (algebraMap k A).injective (algebraMap k B).injective
  have : NoZeroDivisors (A ⊗[k] B) :=
    ⟨fun {x y} hxy => mul_eq_zero_tensor (Module.Basis.ofVectorSpace k B) x y hxy⟩
  exact NoZeroDivisors.to_isDomain _

/- ## Controls: the hypotheses on `k` cannot be dropped -/

/-- Control for `irreducible_map_of_algClosedIn`: the hypothesis that `k` is algebraically closed
in `F` cannot be dropped. For `ℝ ⊂ ℂ`, where `i` is algebraic over `ℝ` and not real, `X ^ 2 + 1`
is irreducible over `ℝ`, and its image over `ℂ` has the root `i` and degree `2`, so it is not
irreducible. -/
theorem o3_irreducible_map_needs_algClosedIn :
    Irreducible (Polynomial.X ^ 2 + 1 : ℝ[X]) ∧
      ¬ Irreducible ((Polynomial.X ^ 2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) := by
  have hdeg : (Polynomial.X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  constructor
  · apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; decide
    · intro x hx
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hx
      nlinarith [sq_nonneg x]
  · intro h
    apply h.not_isRoot_of_natDegree_ne_one (x := Complex.I)
    · rw [Polynomial.natDegree_map, hdeg]; decide
    · simp [Polynomial.IsRoot]

/-- Control for `isDomain_tensorProduct_of_isAlgClosed`: the hypothesis that `k` is algebraically
closed cannot be dropped. Over `ℝ`, the tensor product of the domains `ℂ` and `ℂ` is not a domain:
`(i ⊗ 1 - 1 ⊗ i) (i ⊗ 1 + 1 ⊗ i) = 0`, and both factors have first coordinate `i` in the
`ℂ`-basis induced by the `ℝ`-basis `1, i` of the right factor. -/
theorem o3_tensor_isDomain_needs_isAlgClosed : ¬ IsDomain (TensorProduct ℝ ℂ ℂ) := by
  intro hdom
  have hprod : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) *
      (Complex.I ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℝ] Complex.I) = 0 := by
    simp only [sub_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Complex.I_mul_I, mul_one,
      one_mul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel
  have hc : ∀ s : ℂ, (Algebra.TensorProduct.basis ℂ Complex.basisOneI).repr
      (Complex.I ⊗ₜ[ℝ] (1 : ℂ) + s • (1 : ℂ) ⊗ₜ[ℝ] Complex.I) 0 = Complex.I := by
    intro s
    simp [Algebra.TensorProduct.basis_repr_tmul, Complex.coe_basisOneI_repr]
  rcases mul_eq_zero.mp hprod with h | h
  · have := hc (-1)
    rw [neg_one_smul, ← sub_eq_add_neg, h] at this
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact Complex.I_ne_zero this.symm
  · have := hc 1
    rw [one_smul, h] at this
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact Complex.I_ne_zero this.symm

end

end PiTower.Staging.W38A2aIrreducibleAndTensor
