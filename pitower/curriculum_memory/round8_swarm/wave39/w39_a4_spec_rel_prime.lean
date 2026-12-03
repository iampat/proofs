import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8FormalLinearSystems
import PiTower.Verified.Round8HomogeneousMonomialSystem
import PiTower.Verified.Round8NfDependentRank
import PiTower.Verified.Round8NfEFunAlgebra
import PiTower.Verified.Round8NfEFunAnalyticBridges
import PiTower.Verified.Round8RegularExtensionTensor
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# Strike 8, track A: primality of the specialised relation ideal (leaf A4, Wave 39)

Scope. `E`-functions in the strict sense with coefficients in a number field `K` (`IsEFunK`),
solving a homogeneous linear system `T f' = A f` over `K[X]`, and a point `a` of `K` with
`T(a) ≠ 0`. The point `0` is allowed here.

Main statement. `specRel f a δ P` says that the polynomial `P` over `K` is the value at `X = a`
of a homogeneous polynomial relation of degree `δ` over `K[X]` among the `f_i`.
`specRel_mul_prime`: if `P₁`, `P₂` are homogeneous and `P₁ P₂` is a specialised relation, then
`P₁` or `P₂` is one. This is the statement called (A2) in arXiv:2611.02907 (attributed there to
André), in homogeneous form. It does not by itself give the lifting theorem.

Proof.
* The domain (`exists_disjoint_domain`). Let `𝔈` be the ring of strict `E`-functions, `Fr` its
  fraction field, `k` the fraction field of `K[X]`, and `L` the fraction field of `K⟦X⟧`, made a
  `k`-algebra through the Taylor shift `p ↦ p(a + X)`. By `efun_ratio_algebraic_rational`, `k` is
  algebraically closed in `Fr`; by `isDomain_tensorProduct_of_algClosedIn`, `L ⊗[k] Fr` is a
  domain `D`. It receives `K⟦X⟧` through `ιL` and the strict `E`-functions through `ιF`, and
  families of strict `E`-functions that are linearly independent over `K[X]` stay linearly
  independent over the image of `ιL`.
* Formal values. With a matrix `G` of power series, `G(0) = 1`, `G' = -G (shift A / shift T)`
  (`exists_fundamental_matrix`), put `ζ_i = ∑ ιL (G i l) * ιF (f l)`. Evaluation at `ζ` is a ring
  homomorphism from polynomials over `K` to `D`, so a product goes to `0` only if a factor does.
* Key equivalence (`eval₂_zeta_eq_zero_iff`). For `P` homogeneous of degree `δ`, `P(ζ) = 0` if and
  only if `P` is a specialised relation. The relation `Der n x y v` records that `x` in `D` is a
  combination `∑ ιL c * ιF u` with `u` of degree `n` in the functions, with formal derivative `y`
  and value `v` at the point. It satisfies the Leibniz rule across degrees, `ζ_i` has derivative
  `0` and value `f_i`, hence `P(ζ)` has derivative `0` and value `P(f)`. In a free basis `h` of the
  degree `δ` part (`homogeneous_monomial_system`, `exists_free_basis_same_T`) the coordinates `w`
  of `P(ζ)` solve `w' = -w (shift A_h / shift T)` and `w(0)` is the coordinate vector of `P(f)` at
  `a`. Uniqueness for formal linear systems (`ode_solution_unique_zero`) and linear disjointness
  give `P(ζ) = 0` if and only if these coordinates vanish at `a`, which is the specialised
  relation property.

The route through formal derivatives and uniqueness replaces the lemma on invariant ideals in the
appendix of arXiv:2611.02907; the Hilbert function is not used here.
-/

namespace PiTower.Staging.W39A4SpecRelPrime

noncomputable section

open scoped Polynomial PowerSeries TensorProduct
open PiTower.Round8ShidlovskiiLemma (Rform)
open PiTower.Round8NfEFunAlgebra (IsEFunK)

universe u

/- ### The Taylor shift -/

/-- The Taylor shift `p ↦ p(a + X)`, as a ring homomorphism into power series. -/
private def shiftHom {K : Type*} [Field K] (a : K) : K[X] →+* K⟦X⟧ :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorAlgHom a).toRingHom

private lemma shiftHom_apply {K : Type*} [Field K] (a : K) (p : K[X]) :
    shiftHom a p = ((Polynomial.taylor a p : K[X]) : K⟦X⟧) := rfl

private lemma shiftHom_injective {K : Type*} [Field K] (a : K) : Function.Injective (shiftHom a) :=
  fun _ _ h => Polynomial.taylor_injective a (Polynomial.coe_inj.mp h)

/- ### The domain -/

private theorem exists_disjoint_domain_aux {K : Type u} [Field K] [NumberField K]
    {E : Type u} [CommRing E] [IsDomain E] (ι : E →+* K⟦X⟧) (hι : Function.Injective ι)
    (hιE : ∀ x, IsEFunK (ι x)) (hsurj : ∀ u, IsEFunK u → ∃ x, ι x = u)
    (c : K[X] →+* E) (hc : ∀ p, ι (c p) = (p : K⟦X⟧))
    {L : Type u} [Field L] (j : K⟦X⟧ →+* L) (hj : Function.Injective j) (a : K) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (ιL : K⟦X⟧ →+* D) (ιF : K⟦X⟧ → D),
      (∀ u v, IsEFunK u → IsEFunK v → ιF (u + v) = ιF u + ιF v) ∧
      (∀ u v, IsEFunK u → IsEFunK v → ιF (u * v) = ιF u * ιF v) ∧
      (∀ p : K[X], ιF (p : K⟦X⟧) = ιL (shiftHom a p)) ∧
      (∀ (r : ℕ) (h : Fin r → K⟦X⟧), (∀ i, IsEFunK (h i)) →
        (∀ g : Fin r → K[X], Rform h g = 0 → g = 0) →
        ∀ d : Fin r → K⟦X⟧, ∑ i, ιL (d i) * ιF (h i) = 0 → d = 0) := by
  classical
  let k := FractionRing K[X]
  let Fr := FractionRing E
  have hcinj : Function.Injective c := fun p q h => by
    have h1 := congrArg ι h
    rw [hc, hc] at h1
    exact Polynomial.coe_inj.mp h1
  let gF : K[X] →+* Fr := (algebraMap E Fr).comp c
  have hgF : Function.Injective gF := (IsFractionRing.injective E Fr).comp hcinj
  let φF : k →+* Fr := IsFractionRing.lift hgF
  have hφF : ∀ p, φF (algebraMap K[X] k p) = gF p := IsFractionRing.lift_algebraMap hgF
  let gL : K[X] →+* L := j.comp (shiftHom a)
  have hgL : Function.Injective gL := hj.comp (shiftHom_injective a)
  let φL : k →+* L := IsFractionRing.lift hgL
  have hφL : ∀ p, φL (algebraMap K[X] k p) = gL p := IsFractionRing.lift_algebraMap hgL
  let _ : Algebra k Fr := φF.toAlgebra
  let _ : Algebra k L := φL.toAlgebra
  -- `k` is algebraically closed in `Fr`
  have hcl : ∀ x : Fr, IsAlgebraic k x → x ∈ (algebraMap k Fr).range := by
    intro x hx
    obtain ⟨p, hp0, hp⟩ := hx
    obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := E) x
    have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
    have haQ : algebraMap E Fr Q ≠ 0 := fun h =>
      hQ0 (IsFractionRing.injective E Fr (by rw [h, map_zero]))
    obtain ⟨q, hq⟩ : ∃ q, q = IsLocalization.integerNormalization (nonZeroDivisors K[X]) p :=
      ⟨_, rfl⟩
    have hq0 : q ≠ 0 := fun h =>
      hp0 (IsFractionRing.integerNormalization_eq_zero_iff.mp (hq ▸ h))
    have hqx : Polynomial.eval₂ gF (algebraMap E Fr P / algebraMap E Fr Q) q = 0 := by
      have h1 := IsLocalization.integerNormalization_eval₂_eq_zero (M := nonZeroDivisors K[X])
        φF p (x := algebraMap E Fr P / algebraMap E Fr Q) hp
      have h2 : φF.comp (algebraMap K[X] k) = gF := RingHom.ext hφF
      rwa [h2, ← hq] at h1
    have hsum : ∑ i ∈ Finset.range (q.natDegree + 1),
        c (q.coeff i) * P ^ i * Q ^ (q.natDegree - i) = 0 := by
      apply IsFractionRing.injective E Fr
      rw [map_zero, map_sum]
      rw [Polynomial.eval₂_eq_sum_range] at hqx
      have h3 : (∑ i ∈ Finset.range (q.natDegree + 1),
          gF (q.coeff i) * (algebraMap E Fr P / algebraMap E Fr Q) ^ i) *
            algebraMap E Fr Q ^ q.natDegree = 0 := by rw [hqx, zero_mul]
      rw [Finset.sum_mul] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have e1 : algebraMap E Fr Q ^ q.natDegree =
          algebraMap E Fr Q ^ i * algebraMap E Fr Q ^ (q.natDegree - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [map_mul, map_mul, map_pow, map_pow, e1, div_pow]
      change gF (q.coeff i) * _ * _ = _
      field_simp
    have hsum' : ∑ i ∈ Finset.range (q.natDegree + 1),
        ((q.coeff i : K[X]) : K⟦X⟧) * ι P ^ i * ι Q ^ (q.natDegree - i) = 0 := by
      have h4 := congrArg ι hsum
      rw [map_sum, map_zero] at h4
      rw [← h4]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, map_pow, map_pow, hc]
    obtain ⟨D, W, hD, hDW⟩ :=
      PiTower.Round8NfEFunAnalyticBridges.efun_ratio_algebraic_rational (ι P) (ι Q) (hιE P)
        (hιE Q) (fun h => hQ0 (hι (by rw [h, map_zero]))) q.natDegree (fun i => q.coeff i)
        (Polynomial.leadingCoeff_ne_zero.mpr hq0) hsum'
    have hE : c D * P = c W * Q := hι (by rw [map_mul, map_mul, hc, hc, hDW])
    have haD : gF D ≠ 0 := fun h => hD (hgF (by rw [h, map_zero]))
    refine ⟨algebraMap K[X] k W / algebraMap K[X] k D, ?_⟩
    change φF (algebraMap K[X] k W / algebraMap K[X] k D) = _
    rw [map_div₀, hφF, hφF, div_eq_div_iff haD haQ]
    have h5 := congrArg (algebraMap E Fr) hE
    rw [map_mul, map_mul] at h5
    change algebraMap E Fr (c W) * _ = _ * algebraMap E Fr (c D)
    rw [← h5]
    ring
  have hdom : IsDomain (Fr ⊗[k] L) :=
    PiTower.Round8RegularExtensionTensor.isDomain_tensorProduct_of_algClosedIn hcl
  have hdom' : IsDomain (L ⊗[k] Fr) :=
    (Algebra.TensorProduct.comm k L Fr).toMulEquiv.isDomain (Fr ⊗[k] L)
  -- the two maps
  let ιL : K⟦X⟧ →+* L ⊗[k] Fr :=
    (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] Fr).toRingHom.comp j
  have hιL : ∀ d, ιL d = j d ⊗ₜ[k] (1 : Fr) := fun d => rfl
  let ιF : K⟦X⟧ → L ⊗[k] Fr := fun u =>
    if h : IsEFunK u then (1 : L) ⊗ₜ[k] algebraMap E Fr (hsurj u h).choose else 0
  have hιF : ∀ x : E, ιF (ι x) = (1 : L) ⊗ₜ[k] algebraMap E Fr x := by
    intro x
    have h1 : ιF (ι x) = (1 : L) ⊗ₜ[k] algebraMap E Fr (hsurj (ι x) (hιE x)).choose := by
      simp only [ιF, hιE x, ↓reduceDIte]
    rw [h1, hι (hsurj (ι x) (hιE x)).choose_spec]
  refine ⟨L ⊗[k] Fr, inferInstance, hdom', ιL, ιF, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    obtain ⟨x, rfl⟩ := hsurj u hu
    obtain ⟨y, rfl⟩ := hsurj v hv
    rw [← map_add, hιF, hιF, hιF, map_add, TensorProduct.tmul_add]
  · intro u v hu hv
    obtain ⟨x, rfl⟩ := hsurj u hu
    obtain ⟨y, rfl⟩ := hsurj v hv
    rw [← map_mul, hιF, hιF, hιF, map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · intro p
    rw [← hc p, hιF, hιL]
    have h1 : j (shiftHom a p) = algebraMap K[X] k p • (1 : L) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (hφL p).symm
    have h2 : algebraMap E Fr (c p) = algebraMap K[X] k p • (1 : Fr) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (hφF p).symm
    rw [h1, h2, TensorProduct.smul_tmul]
  · intro r h hE hli d hsum
    choose x hx using fun i => hsurj (h i) (hE i)
    let _ : Algebra K[X] Fr := gF.toAlgebra
    have : IsScalarTower K[X] k Fr := IsScalarTower.of_algebraMap_eq fun p => (hφF p).symm
    have hR : LinearIndependent K[X] (fun i => algebraMap E Fr (x i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 : algebraMap E Fr (∑ i, c (g i) * x i) = 0 := by
        rw [map_sum, ← hg]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, Algebra.smul_def]
        rfl
      have h2 : ∑ i, c (g i) * x i = 0 :=
        IsFractionRing.injective E Fr (h1.trans (map_zero _).symm)
      have h3 : Rform h g = 0 := by
        have h4 := congrArg ι h2
        rw [map_sum, map_zero] at h4
        rw [← h4]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hc, hx]
      exact congrFun (hli g h3)
    have hk : LinearIndependent k (fun i => algebraMap E Fr (x i)) :=
      (LinearIndependent.iff_fractionRing K[X] k).mp hR
    have hL := Module.Flat.linearIndependent_one_tmul (S := L) hk
    have h5 := Fintype.linearIndependent_iff.mp hL (fun i => j (d i)) (by
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hιL, ← hx i, hιF, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one])
    funext i
    exact hj ((h5 i).trans (map_zero j).symm)

/-- The subring of strict `E`-functions. -/
private def efunSubring (K : Type*) [Field K] [NumberField K] : Subring K⟦X⟧ where
  carrier := {u | IsEFunK u}
  mul_mem' := fun hu hv => PiTower.Round8NfEFunAlgebra.IsEFunK.mul hu hv
  one_mem' := PiTower.Round8NfEFunAlgebra.isEFunK_one
  add_mem' := fun hu hv => PiTower.Round8NfEFunAlgebra.IsEFunK.add hu hv
  zero_mem' := by
    have h := PiTower.Round8NfEFunAlgebra.isEFunK_coe (0 : K[X])
    rwa [Polynomial.coe_zero] at h
  neg_mem' := fun {u} hu => by
    have h := (PiTower.Round8NfEFunAlgebra.isEFunK_coe (-1 : K[X])).mul hu
    rwa [Polynomial.coe_neg, Polynomial.coe_one, neg_one_mul] at h

/-- **The domain.** For a number field `K` and a point `a` there is a domain `D` receiving the
power series ring through `ιL` and the strict `E`-functions through `ιF`, such that polynomials
go to the same place through `ιF` and through the Taylor shift followed by `ιL`, and such that
strict `E`-functions that are linearly independent over `K[X]` stay linearly independent over
the image of `ιL`. -/
private theorem exists_disjoint_domain {K : Type u} [Field K] [NumberField K] (a : K) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (ιL : K⟦X⟧ →+* D) (ιF : K⟦X⟧ → D),
      (∀ u v, IsEFunK u → IsEFunK v → ιF (u + v) = ιF u + ιF v) ∧
      (∀ u v, IsEFunK u → IsEFunK v → ιF (u * v) = ιF u * ιF v) ∧
      (∀ p : K[X], ιF (p : K⟦X⟧) = ιL (shiftHom a p)) ∧
      (∀ (r : ℕ) (h : Fin r → K⟦X⟧), (∀ i, IsEFunK (h i)) →
        (∀ g : Fin r → K[X], Rform h g = 0 → g = 0) →
        ∀ d : Fin r → K⟦X⟧, ∑ i, ιL (d i) * ιF (h i) = 0 → d = 0) :=
  exists_disjoint_domain_aux (efunSubring K).subtype Subtype.val_injective (fun x => x.2)
    (fun u hu => ⟨⟨u, hu⟩, rfl⟩)
    (Polynomial.coeToPowerSeries.ringHom.codRestrict (efunSubring K)
      (fun p => PiTower.Round8NfEFunAlgebra.isEFunK_coe p))
    (fun _ => rfl) (algebraMap K⟦X⟧ (FractionRing K⟦X⟧))
    (IsFractionRing.injective K⟦X⟧ (FractionRing K⟦X⟧)) a

/- ### Taylor shift: value at `0` and derivative -/

private lemma constantCoeff_shiftHom {K : Type*} [Field K] (a : K) (p : K[X]) :
    PowerSeries.constantCoeff (shiftHom a p) = p.eval a := by
  rw [shiftHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.taylor_coeff_zero]

private lemma derivative_shiftHom {K : Type*} [Field K] (a : K) (p : K[X]) :
    PowerSeries.derivative (shiftHom a p) = shiftHom a (Polynomial.derivative p) := by
  rw [shiftHom_apply, PowerSeries.derivative_coe, shiftHom_apply]
  congr 1
  simp [Polynomial.taylor_apply, Polynomial.derivative_comp]

/- ### Strict `E`-functions: sums and polynomial expressions -/

private lemma algebraMap_poly {F : Type*} [Field F] (p : F[X]) :
    algebraMap F[X] F⟦X⟧ p = (p : F⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

private lemma isEFunK_zero {K : Type*} [Field K] [NumberField K] : IsEFunK (0 : K⟦X⟧) := by
  have h := PiTower.Round8NfEFunAlgebra.isEFunK_coe (0 : K[X])
  rwa [Polynomial.coe_zero] at h

private lemma isEFunK_sum {K : Type*} [Field K] [NumberField K] {ι : Type*} (s : Finset ι)
    (u : ι → K⟦X⟧) (hu : ∀ i ∈ s, IsEFunK (u i)) : IsEFunK (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isEFunK_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self i s)).add
      (ih fun k hk => hu k (Finset.mem_insert_of_mem hk))

private lemma isEFunK_aeval {K : Type*} [Field K] [NumberField K] {m : ℕ} (f : Fin m → K⟦X⟧)
    (hE : ∀ i, IsEFunK (f i)) (Q : MvPolynomial (Fin m) K[X]) :
    IsEFunK (MvPolynomial.aeval f Q) := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.aeval_C, algebraMap_poly]
    exact PiTower.Round8NfEFunAlgebra.isEFunK_coe p
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hE i)

/- ### Homogeneous polynomial expressions in the functions -/

/-- `u` is the value at `f` of a homogeneous polynomial of degree `n` over `K[X]`. -/
private def InLam {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (n : ℕ) (u : K⟦X⟧) : Prop :=
  ∃ Q : MvPolynomial (Fin m) K[X], Q.IsHomogeneous n ∧ MvPolynomial.aeval f Q = u

private lemma InLam.isEFunK {K : Type*} [Field K] [NumberField K] {m : ℕ} {f : Fin m → K⟦X⟧}
    (hE : ∀ i, IsEFunK (f i)) {n : ℕ} {u : K⟦X⟧} (hu : InLam f n u) : IsEFunK u := by
  obtain ⟨Q, -, rfl⟩ := hu
  exact isEFunK_aeval f hE Q

private lemma InLam.mul {K : Type*} [Field K] {m : ℕ} {f : Fin m → K⟦X⟧} {i j : ℕ} {u v : K⟦X⟧}
    (hu : InLam f i u) (hv : InLam f j v) : InLam f (i + j) (u * v) := by
  obtain ⟨Q, hQ, rfl⟩ := hu
  obtain ⟨Q', hQ', rfl⟩ := hv
  exact ⟨Q * Q', hQ.mul hQ', map_mul _ _ _⟩

private lemma InLam.zero {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (n : ℕ) : InLam f n 0 :=
  ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩

private lemma InLam.one {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) : InLam f 0 1 :=
  ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one _⟩

private lemma InLam.var {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (i : Fin m) :
    InLam f 1 (f i) :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ i, MvPolynomial.aeval_X f i⟩

/- ### The interface of the domain -/

/-- The properties of the two maps into the domain. -/
private structure Iface {K : Type*} [Field K] [NumberField K] (a : K) {D : Type*} [CommRing D]
    (ιL : K⟦X⟧ →+* D) (ιF : K⟦X⟧ → D) : Prop where
  add : ∀ u v, IsEFunK u → IsEFunK v → ιF (u + v) = ιF u + ιF v
  mul : ∀ u v, IsEFunK u → IsEFunK v → ιF (u * v) = ιF u * ιF v
  poly : ∀ p : K[X], ιF (p : K⟦X⟧) = ιL (shiftHom a p)
  ld : ∀ (r : ℕ) (h : Fin r → K⟦X⟧), (∀ i, IsEFunK (h i)) →
    (∀ g : Fin r → K[X], Rform h g = 0 → g = 0) →
    ∀ d : Fin r → K⟦X⟧, ∑ i, ιL (d i) * ιF (h i) = 0 → d = 0

section IfaceLemmas

variable {K : Type*} [Field K] [NumberField K] {a : K} {D : Type*} [CommRing D]
  {ιL : K⟦X⟧ →+* D} {ιF : K⟦X⟧ → D}

private lemma Iface.zero (I : Iface a ιL ιF) : ιF 0 = 0 := by
  have h := I.poly 0
  rwa [Polynomial.coe_zero, map_zero, map_zero] at h

private lemma Iface.one (I : Iface a ιL ιF) : ιF 1 = 1 := by
  have h := I.poly 1
  rwa [Polynomial.coe_one, map_one, map_one] at h

private lemma Iface.sum (I : Iface a ιL ιF) {ι : Type*} (s : Finset ι) (u : ι → K⟦X⟧)
    (hu : ∀ i ∈ s, IsEFunK (u i)) : ιF (∑ i ∈ s, u i) = ∑ i ∈ s, ιF (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, I.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      I.add _ _ (hu i (Finset.mem_insert_self i s))
        (isEFunK_sum s u fun k hk => hu k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hu k (Finset.mem_insert_of_mem hk)]

private lemma Iface.rform (I : Iface a ιL ιF) {r : ℕ} (h : Fin r → K⟦X⟧) (hE : ∀ i, IsEFunK (h i))
    (κ : Fin r → K[X]) : ιF (Rform h κ) = ∑ j, ιL (shiftHom a (κ j)) * ιF (h j) := by
  unfold Rform
  rw [I.sum _ _ fun j _ => (PiTower.Round8NfEFunAlgebra.isEFunK_coe (κ j)).mul (hE j)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [I.mul _ _ (PiTower.Round8NfEFunAlgebra.isEFunK_coe (κ j)) (hE j), I.poly]

end IfaceLemmas

/- ### Derivative of a polynomial combination -/

private lemma T_derivative_Rform {K : Type*} [Field K] {r : ℕ} (h : Fin r → K⟦X⟧) (T : K[X])
    (Ah : Matrix (Fin r) (Fin r) K[X])
    (hode : ∀ j, (T : K⟦X⟧) * PowerSeries.derivative (h j) = ∑ k, (Ah j k : K⟦X⟧) * h k)
    (κ : Fin r → K[X]) :
    (T : K⟦X⟧) * PowerSeries.derivative (Rform h κ) =
      Rform h (fun j => T * Polynomial.derivative (κ j) + ∑ k, κ k * Ah k j) := by
  unfold Rform
  rw [map_sum, Finset.mul_sum]
  have h1 : ∀ j, (T : K⟦X⟧) * PowerSeries.derivative ((κ j : K⟦X⟧) * h j) =
      ((T * Polynomial.derivative (κ j) : K[X]) : K⟦X⟧) * h j +
        ∑ k, ((κ j * Ah j k : K[X]) : K⟦X⟧) * h k := by
    intro j
    rw [Derivation.leibniz, PowerSeries.derivative_coe, smul_eq_mul, smul_eq_mul, mul_add,
      mul_left_comm, hode j, Finset.mul_sum, Polynomial.coe_mul, add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coe_mul]; ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoe : ((∑ k, κ k * Ah k j : K[X]) : K⟦X⟧) = ∑ k, ((κ k * Ah k j : K[X]) : K⟦X⟧) :=
    map_sum Polynomial.coeToPowerSeries.ringHom _ _
  rw [Polynomial.coe_add, add_mul, hcoe, Finset.sum_mul]

/- ### Elements of the domain with a formal derivative and a value at the point -/

/-- `Der f T Ti ιL ιF n x y v`: the element `x` of the domain is a combination
`∑ ιL c * ιF u` with `u` homogeneous of degree `n` in the functions; `y` is its formal derivative
`∑ (ιL c' * ιF u + ιL (c * Ti) * ιF (T u'))`, and `v = ∑ c(0) u` is its value at the point. -/
private inductive Der {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (T : K[X]) (Ti : K⟦X⟧)
    {D : Type*} [CommRing D] (ιL : K⟦X⟧ →+* D) (ιF : K⟦X⟧ → D) (n : ℕ) :
    D → D → K⟦X⟧ → Prop
  | gen (c u : K⟦X⟧) (hu : InLam f n u) :
      Der f T Ti ιL ιF n (ιL c * ιF u)
        (ιL (PowerSeries.derivative c) * ιF u +
          ιL (c * Ti) * ιF ((T : K⟦X⟧) * PowerSeries.derivative u))
        (PowerSeries.C (PowerSeries.constantCoeff c) * u)
  | add {x y : D} {v : K⟦X⟧} {x' y' : D} {v' : K⟦X⟧} :
      Der f T Ti ιL ιF n x y v → Der f T Ti ιL ιF n x' y' v' →
      Der f T Ti ιL ιF n (x + x') (y + y') (v + v')

private lemma Der.congr {K : Type*} [Field K] {m : ℕ} {f : Fin m → K⟦X⟧} {T : K[X]} {Ti : K⟦X⟧}
    {D : Type*} [CommRing D] {ιL : K⟦X⟧ →+* D} {ιF : K⟦X⟧ → D} {n n' : ℕ} {x y x' y' : D}
    {v v' : K⟦X⟧} (h : Der f T Ti ιL ιF n x y v)
    (hn : n = n') (hx : x = x') (hy : y = y') (hv : v = v') :
    Der f T Ti ιL ιF n' x' y' v' := by
  subst hn hx hy hv
  exact h

private lemma Der.zero {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (T : K[X]) (Ti : K⟦X⟧)
    {D : Type*} [CommRing D] (ιL : K⟦X⟧ →+* D) (ιF : K⟦X⟧ → D) (n : ℕ) :
    Der f T Ti ιL ιF n 0 0 0 := by
  refine (Der.gen 0 0 (InLam.zero f n)).congr rfl ?_ ?_ ?_
  · rw [map_zero, zero_mul]
  · rw [map_zero, map_zero, zero_mul, zero_mul, map_zero, zero_mul, add_zero]
  · rw [mul_zero]

private lemma Der.sum {K : Type*} [Field K] {m : ℕ} {f : Fin m → K⟦X⟧} {T : K[X]} {Ti : K⟦X⟧}
    {D : Type*} [CommRing D] {ιL : K⟦X⟧ →+* D} {ιF : K⟦X⟧ → D} {n : ℕ} {ι : Type*}
    (s : Finset ι) (x y : ι → D) (v : ι → K⟦X⟧)
    (h : ∀ i ∈ s, Der f T Ti ιL ιF n (x i) (y i) (v i)) :
    Der f T Ti ιL ιF n (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]
    exact Der.zero f T Ti ιL ιF n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

section DerLemmas

variable {K : Type*} [Field K] [NumberField K] {m : ℕ} {f : Fin m → K⟦X⟧} {T : K[X]}
  {Ti : K⟦X⟧} {a : K} {D : Type*} [CommRing D] {ιL : K⟦X⟧ →+* D} {ιF : K⟦X⟧ → D}

/-- The Leibniz rule across degrees. -/
private lemma Der.mul (I : Iface a ιL ιF) (hE : ∀ i, IsEFunK (f i)) {i j : ℕ} {x y x' y' : D}
    {v v' : K⟦X⟧} (h : Der f T Ti ιL ιF i x y v) (h' : Der f T Ti ιL ιF j x' y' v') :
    Der f T Ti ιL ιF (i + j) (x * x') (y * x' + x * y') (v * v') := by
  induction h with
  | gen c u hu =>
    induction h' with
    | gen c' u' hu' =>
      have hEu : IsEFunK u := hu.isEFunK hE
      have hEu' : IsEFunK u' := hu'.isEFunK hE
      have hEd : IsEFunK ((T : K⟦X⟧) * PowerSeries.derivative u) :=
        (PiTower.Round8NfEFunAlgebra.isEFunK_coe T).mul hEu.derivative
      have hEd' : IsEFunK ((T : K⟦X⟧) * PowerSeries.derivative u') :=
        (PiTower.Round8NfEFunAlgebra.isEFunK_coe T).mul hEu'.derivative
      have hT : (T : K⟦X⟧) * PowerSeries.derivative (u * u') =
          (T : K⟦X⟧) * PowerSeries.derivative u * u' +
            u * ((T : K⟦X⟧) * PowerSeries.derivative u') := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      have hc : PowerSeries.derivative (c * c') =
          PowerSeries.derivative c * c' + c * PowerSeries.derivative c' := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      refine (Der.gen (c * c') (u * u') (hu.mul hu')).congr rfl ?_ ?_ ?_
      · rw [map_mul, I.mul u u' hEu hEu']
        ring
      · rw [hT, hc, I.add _ _ (hEd.mul hEu') (hEu.mul hEd'), I.mul _ _ hEd hEu',
          I.mul _ _ hEu hEd', I.mul u u' hEu hEu']
        simp only [map_add, map_mul]
        ring
      · rw [map_mul, map_mul]
        ring
    | add _ _ ih1 ih2 =>
      exact (ih1.add ih2).congr rfl (by ring) (by ring) (by ring)
  | add _ _ ih1 ih2 =>
    exact (ih1.add ih2).congr rfl (by ring) (by ring) (by ring)

private lemma Der.one (I : Iface a ιL ιF) : Der f T Ti ιL ιF 0 1 0 1 := by
  refine (Der.gen 1 1 (InLam.one f)).congr rfl ?_ ?_ ?_
  · rw [map_one, I.one, mul_one]
  · rw [Derivation.map_one_eq_zero, map_zero, zero_mul, mul_zero, I.zero, mul_zero, add_zero]
  · rw [map_one, map_one, mul_one]

private lemma Der.const (I : Iface a ιL ιF) (r : K) :
    Der f T Ti ιL ιF 0 (ιL (PowerSeries.C r)) 0 (PowerSeries.C r) := by
  refine (Der.gen (PowerSeries.C r) 1 (InLam.one f)).congr rfl ?_ ?_ ?_
  · rw [I.one, mul_one]
  · rw [PowerSeries.derivative_C, Derivation.map_one_eq_zero, map_zero, zero_mul, mul_zero,
      I.zero, mul_zero, add_zero]
  · rw [PowerSeries.constantCoeff_C, mul_one]

private lemma Der.pow (I : Iface a ιL ιF) (hE : ∀ i, IsEFunK (f i)) {n : ℕ} {x : D} {v : K⟦X⟧}
    (h : Der f T Ti ιL ιF n x 0 v) (k : ℕ) : Der f T Ti ιL ιF (k * n) (x ^ k) 0 (v ^ k) := by
  induction k with
  | zero => exact (Der.one I).congr (Nat.zero_mul n).symm (pow_zero x).symm rfl (pow_zero v).symm
  | succ k ih =>
    exact (Der.mul I hE ih h).congr (by ring) (pow_succ x k).symm (by ring) (pow_succ v k).symm

private lemma Der.prod (I : Iface a ιL ιF) (hE : ∀ i, IsEFunK (f i)) {ι : Type*} (s : Finset ι)
    (x : ι → D) (v : ι → K⟦X⟧) (h : ∀ i ∈ s, Der f T Ti ιL ιF 1 (x i) 0 (v i)) (d : ι → ℕ) :
    Der f T Ti ιL ιF (∑ i ∈ s, d i) (∏ i ∈ s, x i ^ d i) 0 (∏ i ∈ s, v i ^ d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty]
    exact Der.one I
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (Der.mul I hE (Der.pow I hE (h i (Finset.mem_insert_self i s)) (d i))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))).congr (by ring) rfl (by ring) rfl

/-- The formal values `ζ_i = ∑ ιL (G i l) * ιF (f l)` have derivative `0` and value `f_i`. -/
private lemma Der.zeta (I : Iface a ιL ιF) (hE : ∀ i, IsEFunK (f i))
    (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (G : Matrix (Fin m) (Fin m) K⟦X⟧)
    (hG0 : ∀ i j, PowerSeries.constantCoeff (G i j) = (1 : Matrix (Fin m) (Fin m) K) i j)
    (hG : ∀ i j, PowerSeries.derivative (G i j) = ∑ l, G i l * -(Ti * shiftHom a (A l j)))
    (i : Fin m) : Der f T Ti ιL ιF 1 (∑ l, ιL (G i l) * ιF (f l)) 0 (f i) := by
  classical
  refine (Der.sum Finset.univ _ _ _ fun l _ => Der.gen (G i l) (f l) (InLam.var f l)).congr
    rfl rfl ?_ ?_
  · have h1 : ∀ l, ιF ((T : K⟦X⟧) * PowerSeries.derivative (f l)) =
        ∑ j, ιL (shiftHom a (A l j)) * ιF (f j) := fun l => by
      rw [hode l]
      exact I.rform f hE (A l)
    simp only [h1, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 : ιL (PowerSeries.derivative (G i j)) +
        ∑ l, ιL (G i l * Ti) * ιL (shiftHom a (A l j)) = 0 := by
      rw [hG i j, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← map_mul, ← map_add]
      have h3 : G i l * -(Ti * shiftHom a (A l j)) + G i l * Ti * shiftHom a (A l j) = 0 := by
        ring
      rw [h3, map_zero]
    calc ιL (PowerSeries.derivative (G i j)) * ιF (f j) +
          ∑ l, ιL (G i l * Ti) * (ιL (shiftHom a (A l j)) * ιF (f j))
        = (ιL (PowerSeries.derivative (G i j)) +
            ∑ l, ιL (G i l * Ti) * ιL (shiftHom a (A l j))) * ιF (f j) := by
          rw [add_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [h2, zero_mul]
  · simp only [hG0, Matrix.one_apply]
    rw [Finset.sum_eq_single i (fun l _ hl => by
      have hne : ¬ i = l := fun h => hl h.symm
      simp only [hne, ↓reduceIte, map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ i) h)]
    simp only [↓reduceIte, map_one, one_mul]

end DerLemmas

/- ### Linearity of polynomial combinations -/

private lemma Rform_add {K : Type*} [Field K] {r : ℕ} (h : Fin r → K⟦X⟧) (κ κ' : Fin r → K[X]) :
    Rform h (κ + κ') = Rform h κ + Rform h κ' := by
  unfold Rform
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, Polynomial.coe_add, add_mul]

private lemma Rform_sub {K : Type*} [Field K] {r : ℕ} (h : Fin r → K⟦X⟧) (κ κ' : Fin r → K[X]) :
    Rform h (κ - κ') = Rform h κ - Rform h κ' := by
  unfold Rform
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply, Polynomial.coe_sub, sub_mul]

private lemma Rform_Rform {K : Type*} [Field K] {r s : ℕ} (h : Fin s → K⟦X⟧)
    (E : Fin r → Fin s → K[X])
    (c : Fin r → K[X]) :
    Rform (fun i => Rform h (E i)) c = Rform h (fun j => ∑ i, c i * E i j) := by
  unfold Rform
  have h1 : ∀ j, ((∑ i, c i * E i j : K[X]) : K⟦X⟧) = ∑ i, (c i : K⟦X⟧) * (E i j : K⟦X⟧) :=
    fun j => by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [h1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/- ### Coordinates in a free basis -/

section Coords

variable {K : Type*} [Field K] [NumberField K] {m : ℕ} {f : Fin m → K⟦X⟧} {T : K[X]}
  {Ti : K⟦X⟧} {a : K} {D : Type*} [CommRing D] {ιL : K⟦X⟧ →+* D} {ιF : K⟦X⟧ → D}

/-- Coordinates, in a basis `h` of the degree `n` part solving `T h' = Ah h`, of an element with
a formal derivative: the derivative has coordinates `w' + w (Ti * shift Ah)`, and the coordinates
at `0` are those of the value, taken at the point `a`. -/
private lemma Der.coords (I : Iface a ιL ιF) (hTi : shiftHom a T * Ti = 1) {n μ : ℕ}
    (h : Fin μ → K⟦X⟧) (hEh : ∀ j, IsEFunK (h j)) (Ah : Matrix (Fin μ) (Fin μ) K[X])
    (hode : ∀ j, (T : K⟦X⟧) * PowerSeries.derivative (h j) = ∑ k, (Ah j k : K⟦X⟧) * h k)
    (hspan : ∀ u, InLam f n u → ∃ κ : Fin μ → K[X], u = Rform h κ) {x y : D} {v : K⟦X⟧}
    (hd : Der f T Ti ιL ιF n x y v) :
    ∃ (w : Fin μ → K⟦X⟧) (κ : Fin μ → K[X]),
      x = ∑ j, ιL (w j) * ιF (h j) ∧
      y = ∑ j, ιL (PowerSeries.derivative (w j) +
        ∑ k, w k * (Ti * shiftHom a (Ah k j))) * ιF (h j) ∧
      v = Rform h κ ∧ ∀ j, PowerSeries.constantCoeff (w j) = (κ j).eval a := by
  induction hd with
  | gen c u hu =>
    obtain ⟨κ, rfl⟩ := hspan u hu
    refine ⟨fun j => c * shiftHom a (κ j),
      fun j => Polynomial.C (PowerSeries.constantCoeff c) * κ j, ?_, ?_, ?_, ?_⟩
    · rw [I.rform h hEh, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    · rw [T_derivative_Rform h T Ah hode κ, I.rform h hEh, I.rform h hEh, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : PowerSeries.derivative (c * shiftHom a (κ j)) +
          ∑ k, c * shiftHom a (κ k) * (Ti * shiftHom a (Ah k j)) =
          PowerSeries.derivative c * shiftHom a (κ j) +
            c * Ti * shiftHom a (T * Polynomial.derivative (κ j) + ∑ k, κ k * Ah k j) := by
        have e0 : shiftHom a (∑ k, κ k * Ah k j) =
            ∑ k, shiftHom a (κ k) * shiftHom a (Ah k j) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun k _ => map_mul _ _ _
        have e1 : c * Ti * (shiftHom a T * shiftHom a (Polynomial.derivative (κ j))) =
            c * shiftHom a (Polynomial.derivative (κ j)) := by
          calc c * Ti * (shiftHom a T * shiftHom a (Polynomial.derivative (κ j)))
              = c * (shiftHom a T * Ti) * shiftHom a (Polynomial.derivative (κ j)) := by ring
            _ = _ := by rw [hTi, mul_one]
        rw [Derivation.leibniz, derivative_shiftHom, smul_eq_mul, smul_eq_mul, map_add, map_mul,
          e0, mul_add, e1, Finset.mul_sum]
        have e2 : ∑ k, c * shiftHom a (κ k) * (Ti * shiftHom a (Ah k j)) =
            ∑ k, c * Ti * (shiftHom a (κ k) * shiftHom a (Ah k j)) :=
          Finset.sum_congr rfl fun k _ => by ring
        rw [e2]
        ring
      change _ = ιL (PowerSeries.derivative (c * shiftHom a (κ j)) +
        ∑ k, c * shiftHom a (κ k) * (Ti * shiftHom a (Ah k j))) * ιF (h j)
      rw [hterm]
      simp only [map_add, map_mul]
      ring
    · unfold Rform
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Polynomial.coe_mul, Polynomial.coe_C]
        ring
    · intro j
      change PowerSeries.constantCoeff (c * shiftHom a (κ j)) =
        (Polynomial.C (PowerSeries.constantCoeff c) * κ j).eval a
      rw [map_mul, constantCoeff_shiftHom, Polynomial.eval_mul, Polynomial.eval_C]
  | add _ _ ih1 ih2 =>
    obtain ⟨w1, κ1, hx1, hy1, hv1, h01⟩ := ih1
    obtain ⟨w2, κ2, hx2, hy2, hv2, h02⟩ := ih2
    refine ⟨w1 + w2, κ1 + κ2, ?_, ?_, ?_, ?_⟩
    · rw [hx1, hx2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, map_add, add_mul]
    · rw [hy1, hy2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      ring
    · rw [hv1, hv2, Rform_add]
    · intro j
      rw [Pi.add_apply, map_add, h01, h02, Pi.add_apply, Polynomial.eval_add]

/-- The value of a homogeneous polynomial with constant coefficients at the formal values has
derivative `0`, and its value at the point is the polynomial evaluated at the functions. -/
private lemma Der.eval (I : Iface a ιL ιF) (hE : ∀ i, IsEFunK (f i)) (ζ : Fin m → D)
    (hζ : ∀ i, Der f T Ti ιL ιF 1 (ζ i) 0 (f i)) {δ : ℕ} (P : MvPolynomial (Fin m) K)
    (hP : P.IsHomogeneous δ) :
    Der f T Ti ιL ιF δ (MvPolynomial.eval₂ (ιL.comp PowerSeries.C) ζ P) 0
      (MvPolynomial.eval₂ PowerSeries.C f P) := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
  refine (Der.sum P.support _ (fun _ => 0) _ fun d hd => ?_).congr rfl rfl
    Finset.sum_const_zero rfl
  have hdeg : ∑ i, d i = δ := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hcon
    exact MvPolynomial.mem_support_iff.mp hd (hP.coeff_eq_zero hcon)
  exact ((Der.const I (P.coeff d)).mul I hE
    (Der.prod I hE Finset.univ ζ f (fun i _ => hζ i) (fun i => d i))).congr
    (by rw [zero_add, hdeg]) rfl (by ring) rfl

end Coords

/- ### Homogeneous polynomials and monomial coordinates -/

/-- A homogeneous polynomial is the sum of its monomials over an enumeration of the exponents of
its degree. -/
private lemma sum_monomial_coeff {R : Type*} [CommSemiring R] {m M δ : ℕ}
    (dμ : Fin M → (Fin m →₀ ℕ))
    (hdinj : Function.Injective dμ) (hdeg : ∀ μ, (dμ μ).degree = δ)
    (hdsurj : ∀ d : Fin m →₀ ℕ, d.degree = δ → ∃ μ, dμ μ = d) (P : MvPolynomial (Fin m) R)
    (hP : P.IsHomogeneous δ) :
    ∑ μ, MvPolynomial.monomial (dμ μ) (P.coeff (dμ μ)) = P := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hdd : d.degree = δ
  · obtain ⟨μ₀, hμ₀⟩ := hdsurj d hdd
    rw [Finset.sum_eq_single μ₀ (fun μ _ hμ => by
      have hne : ¬ dμ μ = d := fun h => hμ (hdinj (h.trans hμ₀.symm))
      simp only [hne, ↓reduceIte]) (fun h => absurd (Finset.mem_univ μ₀) h)]
    simp only [hμ₀, ↓reduceIte]
  · rw [hP.coeff_eq_zero hdd]
    refine Finset.sum_eq_zero fun μ _ => ?_
    have hne : ¬ dμ μ = d := fun h => hdd (by rw [← h]; exact hdeg μ)
    simp only [hne, ↓reduceIte]

/-- Evaluation at the functions of a sum of monomials. -/
private lemma aeval_sum_monomial {K : Type*} [Field K] {m M : ℕ} (f : Fin m → K⟦X⟧)
    (dμ : Fin M → (Fin m →₀ ℕ)) (ℓ : Fin M → K[X]) :
    MvPolynomial.aeval f (∑ μ, MvPolynomial.monomial (dμ μ) (ℓ μ)) =
      Rform (fun μ => ∏ i, f i ^ dμ μ i) ℓ := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.aeval_monomial, algebraMap_poly,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

/-- Evaluation with constant coefficients is evaluation of the constant polynomial. -/
private lemma eval₂_C_eq_aeval {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧)
    (P : MvPolynomial (Fin m) K) :
    MvPolynomial.eval₂ PowerSeries.C f P =
      MvPolynomial.aeval f (MvPolynomial.map Polynomial.C P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun r => by
    rw [RingHom.comp_apply, algebraMap_poly, Polynomial.coe_C]

/-- `P` is the value at `a` of a homogeneous relation of degree `δ` over `K[X]` among the `f_i`. -/
def specRel {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (a : K) (δ : ℕ)
    (P : MvPolynomial (Fin m) K) : Prop :=
  ∃ Q : MvPolynomial (Fin m) K[X], Q.IsHomogeneous δ ∧ MvPolynomial.aeval f Q = 0 ∧
    MvPolynomial.map (Polynomial.evalRingHom a) Q = P

/-- **Key equivalence.** For a homogeneous `P` of degree `δ` with constant coefficients, its value
at the formal values `ζ` vanishes in the domain if and only if `P` is a specialised relation. -/
private lemma eval₂_zeta_eq_zero_iff {K : Type*} [Field K] [NumberField K] {m : ℕ}
    {f : Fin m → K⟦X⟧}
    (hE : ∀ i, IsEFunK (f i)) {T : K[X]} (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    {a : K} {Ti : K⟦X⟧} (hTi : shiftHom a T * Ti = 1) {D : Type*} [CommRing D]
    {ιL : K⟦X⟧ →+* D} {ιF : K⟦X⟧ → D} (I : Iface a ιL ιF) (ζ : Fin m → D)
    (hζ : ∀ i, Der f T Ti ιL ιF 1 (ζ i) 0 (f i)) {δ : ℕ} (P : MvPolynomial (Fin m) K)
    (hP : P.IsHomogeneous δ) :
    MvPolynomial.eval₂ (ιL.comp PowerSeries.C) ζ P = 0 ↔ specRel f a δ P := by
  classical
  obtain ⟨M, e, AN, hsys⟩ :=
    PiTower.Round8HomogeneousMonomialSystem.homogeneous_monomial_system f T A hode δ
  -- the exponents of degree `δ` as finitely supported functions
  obtain ⟨dμ, hdμ⟩ : ∃ dμ : Fin M → (Fin m →₀ ℕ), ∀ μ i, dμ μ i = (e μ).1 i :=
    ⟨fun μ => Finsupp.equivFunOnFinite.symm (e μ).1, fun _ _ => rfl⟩
  have hdeg : ∀ μ, (dμ μ).degree = δ := fun μ => by
    rw [Finsupp.degree_eq_sum]
    simp only [hdμ]
    exact (e μ).2
  have hdinj : Function.Injective dμ := fun μ₁ μ₂ h =>
    e.injective (Subtype.ext (funext fun i => by rw [← hdμ μ₁ i, ← hdμ μ₂ i, h]))
  have hdsurj : ∀ d : Fin m →₀ ℕ, d.degree = δ → ∃ μ, dμ μ = d := fun d hd => by
    refine ⟨e.symm ⟨⇑d, by rw [← Finsupp.degree_eq_sum]; exact hd⟩, ?_⟩
    ext i
    rw [hdμ, Equiv.apply_symm_apply]
  have hg : (fun μ : Fin M => ∏ i, f i ^ dμ μ i) = fun μ => ∏ i, f i ^ (e μ).1 i :=
    funext fun μ => by simp only [hdμ]
  -- the free basis of the degree `δ` part
  obtain ⟨r, Cc, E, Ah, hgE, hli, hodeh, -⟩ :=
    PiTower.Round8NfDependentRank.exists_free_basis_same_T
      (fun μ : Fin M => ∏ i, f i ^ (e μ).1 i) T AN hsys
  have hgEF : ∀ μ : Fin M, IsEFunK (∏ i, f i ^ (e μ).1 i) := fun μ =>
    PiTower.Round8NfEFunAlgebra.IsEFunK.prod_pow hE _
  have hEh : ∀ j, IsEFunK (Rform (fun μ : Fin M => ∏ i, f i ^ (e μ).1 i) (Cc j)) := fun j =>
    PiTower.Round8NfEFunAlgebra.IsEFunK.Rform hgEF (Cc j)
  have hgfun : (fun μ : Fin M => ∏ i, f i ^ (e μ).1 i) =
      fun μ => Rform (fun j => Rform (fun μ : Fin M => ∏ i, f i ^ (e μ).1 i) (Cc j)) (E μ) :=
    funext hgE
  -- coordinates of the value of a homogeneous polynomial
  have hcoord : ∀ Q : MvPolynomial (Fin m) K[X], Q.IsHomogeneous δ →
      MvPolynomial.aeval f Q =
        Rform (fun j => Rform (fun μ : Fin M => ∏ i, f i ^ (e μ).1 i) (Cc j))
          (fun j => ∑ μ, Q.coeff (dμ μ) * E μ j) := by
    intro Q hQ
    conv_lhs => rw [← sum_monomial_coeff dμ hdinj hdeg hdsurj Q hQ]
    rw [aeval_sum_monomial, hg, ← Rform_Rform, ← hgfun]
  have hspan : ∀ u, InLam f δ u → ∃ κ : Fin r → K[X],
      u = Rform (fun j => Rform (fun μ : Fin M => ∏ i, f i ^ (e μ).1 i) (Cc j)) κ := by
    rintro u ⟨Q, hQ, rfl⟩
    exact ⟨_, hcoord Q hQ⟩
  -- specialised relations in coordinates
  have hS : specRel f a δ P ↔ ∀ j, ∑ μ, P.coeff (dμ μ) * (E μ j).eval a = 0 := by
    constructor
    · rintro ⟨Q, hQ, hQ0, hQP⟩ j
      have h1 := hli _ ((hcoord Q hQ).symm.trans hQ0)
      have h2 := congrArg (Polynomial.eval a) (congrFun h1 j)
      rw [Pi.zero_apply, Polynomial.eval_zero, Polynomial.eval_finsetSum] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Polynomial.eval_mul, ← hQP, MvPolynomial.coeff_map, Polynomial.coe_evalRingHom]
    · intro hpE
      -- the lift `ℓ = p (1 - E C)`
      refine ⟨∑ μ, MvPolynomial.monomial (dμ μ) (Polynomial.C (P.coeff (dμ μ)) -
        ∑ j, (∑ ν, Polynomial.C (P.coeff (dμ ν)) * E ν j) * Cc j μ), ?_, ?_, ?_⟩
      · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun μ _ =>
          MvPolynomial.isHomogeneous_monomial _ (hdeg μ)
      · rw [aeval_sum_monomial, hg]
        have h3 : (fun μ => Polynomial.C (P.coeff (dμ μ)) -
            ∑ j, (∑ ν, Polynomial.C (P.coeff (dμ ν)) * E ν j) * Cc j μ) =
            (fun μ => Polynomial.C (P.coeff (dμ μ))) -
              fun μ => ∑ j, (∑ ν, Polynomial.C (P.coeff (dμ ν)) * E ν j) * Cc j μ := rfl
        rw [h3, Rform_sub, ← Rform_Rform, sub_eq_zero]
        conv_lhs => rw [hgfun]
        rw [Rform_Rform]
      · rw [map_sum]
        simp only [MvPolynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, hpE, zero_mul,
          Finset.sum_const_zero, sub_zero]
        exact sum_monomial_coeff dμ hdinj hdeg hdsurj P hP
  -- coordinates of the value at the formal values
  obtain ⟨w, κ, hx, hy, hv, hw0⟩ := (Der.eval I hE ζ hζ P hP).coords I hTi _ hEh Ah hodeh hspan
  have hκ : ∀ j, (κ j).eval a = ∑ μ, P.coeff (dμ μ) * (E μ j).eval a := by
    intro j
    have h1 := hcoord _ (hP.map Polynomial.C)
    rw [← eval₂_C_eq_aeval, hv] at h1
    have h2 : κ - (fun j => ∑ μ, (MvPolynomial.map Polynomial.C P).coeff (dμ μ) * E μ j) = 0 :=
      hli _ (by rw [Rform_sub, h1, sub_self])
    have h3 := congrArg (Polynomial.eval a) (congrFun (sub_eq_zero.mp h2) j)
    rw [h3, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [Polynomial.eval_mul, MvPolynomial.coeff_map, Polynomial.eval_C]
  rw [hS]
  constructor
  · intro h0 j
    have hw : w = 0 := I.ld r _ hEh hli w (hx.symm.trans h0)
    rw [← hκ j, ← hw0 j, hw, Pi.zero_apply, map_zero]
  · intro hpE
    have hode_w : ∀ j, PowerSeries.derivative (w j) =
        ∑ k, w k * (Matrix.of fun k j => -(Ti * shiftHom a (Ah k j))) k j := by
      have h1 := I.ld r _ hEh hli _ hy.symm
      intro j
      have h2 := congrFun h1 j
      rw [Pi.zero_apply] at h2
      rw [eq_neg_of_add_eq_zero_left h2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.of_apply, mul_neg]
    have hw : w = 0 := PiTower.Round8FormalLinearSystems.ode_solution_unique_zero _ w hode_w
      (fun j => by rw [hw0 j, hκ j, hpE j])
    rw [hx]
    exact Finset.sum_eq_zero fun j _ => by rw [hw, Pi.zero_apply, map_zero, zero_mul]

/-- **André's (A2), homogeneous form.** At a regular point the specialised relation ideal of
strict `E`-functions is prime. -/
theorem specRel_mul_prime {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (a : K) (hTa : T.eval a ≠ 0) {e δ : ℕ} {P₁ P₂ : MvPolynomial (Fin m) K}
    (h₁ : P₁.IsHomogeneous e) (h₂ : P₂.IsHomogeneous δ) (h : specRel f a (e + δ) (P₁ * P₂)) :
    specRel f a e P₁ ∨ specRel f a δ P₂ := by
  classical
  obtain ⟨D, _, _, ιL, ιF, hadd, hmul, hpoly, hld⟩ := exists_disjoint_domain a
  have I : Iface a ιL ιF := ⟨hadd, hmul, hpoly, hld⟩
  have hTi : shiftHom a T * (shiftHom a T)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_shiftHom]; exact hTa)
  obtain ⟨G, hG0, hG⟩ := PiTower.Round8FormalLinearSystems.exists_fundamental_matrix
    (Matrix.of fun l j : Fin m => -((shiftHom a T)⁻¹ * shiftHom a (A l j)))
  have hζ := Der.zeta I hE A hode G hG0 (fun i j => by
    rw [hG i j]
    exact Finset.sum_congr rfl fun l _ => by rw [Matrix.of_apply])
  have key := fun (n : ℕ) (P : MvPolynomial (Fin m) K) (hP : P.IsHomogeneous n) =>
    eval₂_zeta_eq_zero_iff hE A hode hTi I (fun i => ∑ l, ιL (G i l) * ιF (f l)) hζ P hP
  have h0 := (key (e + δ) (P₁ * P₂) (h₁.mul h₂)).mpr h
  rw [MvPolynomial.eval₂_mul] at h0
  rcases mul_eq_zero.mp h0 with h3 | h3
  · exact Or.inl ((key e P₁ h₁).mp h3)
  · exact Or.inr ((key δ P₂ h₂).mp h3)

end

end PiTower.Staging.W39A4SpecRelPrime
