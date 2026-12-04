import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.TensorProduct.Free

/-
# Wave 38, leaf A2b: regular extensions in characteristic zero

Strike 8, track A (stretch). Third statement of pin A2: if `k` has characteristic zero and is
algebraically closed in a field `F`, then `F ⊗[k] L` is a domain for every field extension `L`
of `k`. The file is self-contained; it does not import the A2a file.

Route.
1. Monic irreducibility (port of Probe 3): a monic irreducible polynomial over `k` stays
   irreducible over `F`, because a monic factor over `F` has coefficients integral over `k`.
2. Finite case. For `K/k` finite, take a primitive element `α` (characteristic zero, so `K/k`
   is separable) and `g = minpoly k α`. The lift `F[X]/(g) → F ⊗[k] K`, `X ↦ 1 ⊗ α`, is
   injective because its source is a field (step 1), and surjective because it reaches every
   pure tensor. So `F ⊗[k] K` is a domain.
3. Finitely generated domain `B`. A `k`-basis of `F` makes `B ⊗[k] F` free over `B`. For a
   maximal ideal `m`, `B ⧸ m` is finite over `k` (Zariski's lemma), so `(B ⧸ m) ⊗[k] F` is a
   domain by step 2. If `f g = 0`, then for every `m` all coordinates of `f` or all coordinates
   of `g` lie in `m`, so each product `f_i g_j` lies in every maximal ideal. `B` is a Jacobson
   ring and a domain, so `f_i g_j = 0`.
4. Any field `L`. Every element of `L ⊗[k] F` comes from `B ⊗[k] F` for a finitely generated
   subalgebra `B` of `L`, and `B ⊗[k] F → L ⊗[k] F` is injective (flatness over a field).
   Nontriviality also comes from flatness, and `Algebra.TensorProduct.comm` gives the pinned
   order of the factors.

Negative control: `o3_isDomain_tensorProduct_needs_algClosedIn` (`ℂ ⊗[ℝ] ℂ` is not a domain)
shows that the hypothesis on `k` and `F` cannot be dropped. The hypothesis `CharZero k` is used
only to make finite extensions of `k` separable; no control for it is given here.

Staged only: not promoted, no CI run.
-/

namespace PiTower.Staging.W38A2bRegularExtension

noncomputable section

open scoped Polynomial TensorProduct

/-- Port of Probe 3: if `k` is algebraically closed in `F`, a monic irreducible polynomial over
`k` stays irreducible over `F`. -/
private theorem irreducible_map_of_monic {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hcl : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range) {g : k[X]} (hg : g.Monic)
    (hirr : Irreducible g) : Irreducible (g.map (algebraMap k F)) := by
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

/-- Finite case: if `K/k` is finite, `F ⊗[k] K` has no zero divisors. It is the image of the
field `F[X]/(g)`, `g` the minimal polynomial of a primitive element, under a bijective map. -/
private theorem noZeroDivisors_finite {k F K : Type*} [Field k] [CharZero k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [FiniteDimensional k K]
    (hcl : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range) :
    NoZeroDivisors (F ⊗[k] K) := by
  let pb := Field.powerBasisOfFiniteOfSeparable k K
  have hint : IsIntegral k pb.gen := pb.isIntegral_gen
  set gF := (minpoly k pb.gen).map (algebraMap k F)
  have hirr : Irreducible gF :=
    irreducible_map_of_monic hcl (minpoly.monic hint) (minpoly.irreducible hint)
  have : Fact (Irreducible gF) := ⟨hirr⟩
  have : Nontrivial (F ⊗[k] K) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k F K
      (algebraMap k K).injective
  have heval : ∀ p : k[X], (p.map (algebraMap k F)).eval₂
      Algebra.TensorProduct.includeLeftRingHom ((1 : F) ⊗ₜ[k] pb.gen) =
      (1 : F) ⊗ₜ[k] Polynomial.aeval pb.gen p := by
    intro p
    rw [Polynomial.eval₂_map]
    have h1 : (Algebra.TensorProduct.includeLeftRingHom : F →+* F ⊗[k] K).comp
        (algebraMap k F) = algebraMap k (F ⊗[k] K) := by
      ext r
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [h1, ← Polynomial.aeval_def]
    have h2 : ((1 : F) ⊗ₜ[k] pb.gen : F ⊗[k] K) =
        Algebra.TensorProduct.includeRight pb.gen := rfl
    rw [h2, Polynomial.aeval_algHom_apply]
    rfl
  let φ : AdjoinRoot gF →+* F ⊗[k] K :=
    AdjoinRoot.lift Algebra.TensorProduct.includeLeftRingHom ((1 : F) ⊗ₜ[k] pb.gen)
      (by rw [heval, minpoly.aeval, TensorProduct.tmul_zero])
  have hinj : Function.Injective φ := φ.injective
  have hsurj : Function.Surjective φ := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a y =>
      obtain ⟨p, rfl⟩ := pb.exists_eq_aeval' y
      refine ⟨AdjoinRoot.of gF a * AdjoinRoot.mk gF (p.map (algebraMap k F)), ?_⟩
      have hof : φ (AdjoinRoot.of gF a) = a ⊗ₜ[k] (1 : K) := AdjoinRoot.lift_of _
      have hmk : φ (AdjoinRoot.mk gF (p.map (algebraMap k F))) =
          (1 : F) ⊗ₜ[k] Polynomial.aeval pb.gen p := by
        simp only [φ, AdjoinRoot.lift_mk, heval]
      rw [map_mul, hof, hmk, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add φ u v⟩
  exact (RingEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm.toMulEquiv.noZeroDivisors (AdjoinRoot gF)

/-- Finitely generated case: if `B` is a domain of finite type over `k`, then `B ⊗[k] F` has
no zero divisors. Specialise at every maximal ideal and use that `B` is a Jacobson ring. -/
private theorem noZeroDivisors_finiteType {k F B : Type*} [Field k] [CharZero k] [Field F]
    [CommRing B] [IsDomain B] [Algebra k F] [Algebra k B] [Algebra.FiniteType k B]
    (hcl : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range) :
    NoZeroDivisors (B ⊗[k] F) := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  let b := Module.Free.chooseBasis k F
  let bB := Algebra.TensorProduct.basis B b
  -- the coordinates of the image modulo `m` are the coordinates modulo `m`
  have key : ∀ (m : Ideal B) (z : B ⊗[k] F),
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k m) (AlgHom.id k F) z = 0 →
      ∀ i, bB.repr z i ∈ m := by
    intro m z hz i
    let bQ := Algebra.TensorProduct.basis (B ⧸ m) b
    have hcoord : ∀ w : B ⊗[k] F,
        bQ.repr (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k m) (AlgHom.id k F) w) =
          Finsupp.mapRange (Ideal.Quotient.mk m) (map_zero _) (bB.repr w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul a x =>
        ext j
        simp [bQ, bB, Algebra.TensorProduct.basis_repr_tmul]
      | add u v hu hv =>
        rw [map_add, map_add, hu, hv, map_add, Finsupp.mapRange_add]
        exact fun _ _ => map_add _ _ _
    have h := congrArg (fun w => w i) (hcoord z)
    simp only [hz, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.mapRange_apply] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  -- residue fields are finite over `k` (Zariski), so the finite case applies
  have dom : ∀ (m : Ideal B), m.IsMaximal → NoZeroDivisors ((B ⧸ m) ⊗[k] F) := by
    intro m hm
    let _ : Field (B ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
    have := noZeroDivisors_finite (K := B ⧸ m) hcl
    exact (Algebra.TensorProduct.comm k (B ⧸ m) F).toMulEquiv.noZeroDivisors (F ⊗[k] (B ⧸ m))
  -- the Jacobson radical of the domain `B` is zero
  have jac : ∀ x : B, (∀ m : Ideal B, m.IsMaximal → x ∈ m) → x = 0 := by
    intro x hx
    have h := IsJacobsonRing.out' (⊥ : Ideal B) Ideal.isPrime_bot.isRadical
    have hx' : x ∈ (⊥ : Ideal B).jacobson := Ideal.mem_sInf.mpr fun J hJ => hx J hJ.2
    rw [h] at hx'
    exact hx'
  refine ⟨fun {f g} hfg => or_iff_not_imp_left.mpr fun hf => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, bB.repr f i ≠ 0 := by
    by_contra h
    exact hf (bB.repr.injective (by ext i; exact not_not.mp fun hne => h ⟨i, by simpa using hne⟩))
  apply bB.repr.injective
  ext j
  have h0 : bB.repr f i * bB.repr g j = 0 := by
    apply jac
    intro m hm
    have hmap := congrArg (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k m) (AlgHom.id k F)) hfg
    rw [map_mul, map_zero] at hmap
    have := dom m hm
    rcases mul_eq_zero.mp hmap with h | h
    · exact m.mul_mem_right _ (key m f h i)
    · exact m.mul_mem_left _ (key m g h j)
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.mp h0).resolve_left hi

/-- Any field `L` over `k`: `L ⊗[k] F` has no zero divisors. Reduce to a finitely generated
subalgebra of `L`, whose tensor product with `F` injects into `L ⊗[k] F`. -/
private theorem noZeroDivisors_field {k F L : Type*} [Field k] [CharZero k] [Field F] [Field L]
    [Algebra k F] [Algebra k L]
    (hcl : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range) :
    NoZeroDivisors (L ⊗[k] F) := by
  let ι : (B : Subalgebra k L) → B ⊗[k] F →ₐ[k] L ⊗[k] F :=
    fun B => Algebra.TensorProduct.map B.val (AlgHom.id k F)
  have hinj : ∀ B : Subalgebra k L, Function.Injective (ι B) := fun B =>
    Module.Flat.rTensor_preserves_injective_linearMap (M := F) B.val.toLinearMap
      Subtype.val_injective
  have hmono : ∀ {B C : Subalgebra k L} (h : B ≤ C) (z : B ⊗[k] F),
      ι C (Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id k F) z) = ι B z := by
    intro B C h z
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  have hfin : ∀ z : L ⊗[k] F, ∃ B : Subalgebra k L, B.FG ∧ z ∈ Set.range (ι B) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨Algebra.adjoin k {x}, ⟨{x}, by rw [Finset.coe_singleton]⟩,
        (⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩ : Algebra.adjoin k {x}) ⊗ₜ[k] y, ?_⟩
      rfl
    | add u v hu hv =>
      obtain ⟨B, hB, u', rfl⟩ := hu
      obtain ⟨C, hC, v', rfl⟩ := hv
      refine ⟨B ⊔ C, hB.sup hC,
        Algebra.TensorProduct.map (Subalgebra.inclusion (le_sup_left : B ≤ B ⊔ C))
          (AlgHom.id k F) u' +
        Algebra.TensorProduct.map (Subalgebra.inclusion (le_sup_right : C ≤ B ⊔ C))
          (AlgHom.id k F) v', ?_⟩
      rw [map_add, hmono, hmono]
  refine ⟨fun {f g} hfg => ?_⟩
  obtain ⟨B, hB, f', rfl⟩ := hfin f
  obtain ⟨C, hC, g', rfl⟩ := hfin g
  have : Algebra.FiniteType k ↥(B ⊔ C) := (Subalgebra.fg_iff_finiteType _).mp (hB.sup hC)
  have := noZeroDivisors_finiteType (B := ↥(B ⊔ C)) (F := F) hcl
  rw [← hmono (le_sup_left : B ≤ B ⊔ C) f', ← hmono (le_sup_right : C ≤ B ⊔ C) g'] at hfg ⊢
  rw [← map_mul, ← map_zero (ι (B ⊔ C))] at hfg
  rcases mul_eq_zero.mp (hinj _ hfg) with h | h
  · left
    rw [h, map_zero]
  · right
    rw [h, map_zero]

/-- **Regular extensions.** In characteristic zero, if `k` is algebraically closed in `F`, then
`F ⊗[k] L` is a domain for every field extension `L` of `k`. -/
theorem isDomain_tensorProduct_of_algClosedIn {k F L : Type*} [Field k] [CharZero k] [Field F]
    [Field L] [Algebra k F] [Algebra k L]
    (hcl : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range) :
    IsDomain (TensorProduct k F L) := by
  have : Nontrivial (F ⊗[k] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k F L
      (algebraMap k L).injective
  have := noZeroDivisors_field (L := L) hcl
  have : NoZeroDivisors (F ⊗[k] L) :=
    (Algebra.TensorProduct.comm k F L).toMulEquiv.noZeroDivisors (L ⊗[k] F)
  exact NoZeroDivisors.to_isDomain _

/-- Negative control: the hypothesis that `k` is algebraically closed in `F` cannot be dropped.
`ℝ` is not algebraically closed in `ℂ` (`I` is algebraic over `ℝ` and not real), and `ℂ ⊗[ℝ] ℂ`
is not a domain: `(I ⊗ 1 - 1 ⊗ I) (I ⊗ 1 + 1 ⊗ I) = 0`, while the coordinates of the two factors
on the basis vector `1 ⊗ I` are `-1` and `1`. -/
theorem o3_isDomain_tensorProduct_needs_algClosedIn :
    (∃ x : ℂ, IsAlgebraic ℝ x ∧ x ∉ (algebraMap ℝ ℂ).range) ∧
      ¬ IsDomain (TensorProduct ℝ ℂ ℂ) := by
  refine ⟨⟨Complex.I, (Complex.isIntegral_I ℝ).isAlgebraic, ?_⟩, ?_⟩
  · rintro ⟨r, hr⟩
    have h := congrArg Complex.im hr
    simp at h
  · intro hdom
    let bB := Algebra.TensorProduct.basis ℂ Complex.basisOneI
    let u : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I
    let v : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℝ] Complex.I
    have huv : u * v = 0 := by
      have h1 : u * v = (Complex.I ⊗ₜ[ℝ] (1 : ℂ)) ^ 2 - ((1 : ℂ) ⊗ₜ[ℝ] Complex.I) ^ 2 := by
        simp only [u, v]
        ring
      rw [h1, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, Complex.I_sq,
        one_pow, TensorProduct.neg_tmul, TensorProduct.tmul_neg, sub_self]
    have hu : bB.repr u 1 = -1 := by
      simp [u, bB]
    have hv : bB.repr v 1 = 1 := by
      simp [v, bB]
    rcases mul_eq_zero.mp huv with h | h
    · have h' := congrArg (fun w => bB.repr w 1) h
      simp only [hu, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h'
      norm_num at h'
    · have h' := congrArg (fun w => bB.repr w 1) h
      simp only [hv, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h'
      norm_num at h'

end

end PiTower.Staging.W38A2bRegularExtension
