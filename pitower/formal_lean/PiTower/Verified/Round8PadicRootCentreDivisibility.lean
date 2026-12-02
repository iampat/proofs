import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.GaussLemma
import PiTower.Verified.Round8DysonGelfondApproximation
import PiTower.Verified.Round8RothLemmaBivariate

/-
# p-Adic Root-Centre Divisibility for Shifted Multivariate Auxiliary Polynomials

This module proves:
1. `diagonal_shift_coeff_dvd_of_rothIndexGE`: integer diagonal Taylor-shift divisibility
   by `F(A)` below index `t` for an auxiliary polynomial vanishing to index `t` at a real root
   `α` of a primitive `ℚ`-irreducible polynomial `F : ℤ[X]`.
2. `padic_shift_coeff_eq_zero_of_rothIndexGE`: `ℓ`-adic vanishing of all shift coefficients
   below index `t` at every `ℤ_[ℓ]` root `θ` of `F`.
3. `rothShift_padic_centre_divisibility`: `ℓ`-adic root-centre divisibility extracting
   `(ℓ : ℤ) ^ E ∣ Z` for the cleared-denominator integer coefficient `Z` of `rothShift P (x / y)`
   when `x_h` is `ℓ`-adically close to `θ * y_h`.
4. `o3_padic_centre_divisibility_needs_index`: O3 necessity control showing that `ℓ`-adic
   approximation at `θ = 0` without vanishing at `(0)` fails to force divisibility.
-/

namespace PiTower.Round8PadicRootCentreDivisibility

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate (rothShift RothIndexGE mvShift rothShift_eq_mvShift_map)
open PiTower.Round8DysonGelfondApproximation (mvShift_comp)

/- ## Section 1: Univariate Diagonal Shift Specialization and Gauss's Lemma -/

private lemma coeff_aeval_shift_eq_aeval_diagShiftPoly {m : ℕ} {R : Type*} [CommRing R]
    [Algebra ℤ R] (P : MvPolynomial (Fin m) ℤ) (a : R) (i : Fin m →₀ ℕ) :
    (MvPolynomial.aeval
      (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C a : MvPolynomial (Fin m) R)) P).coeff i =
      Polynomial.aeval a
        ((MvPolynomial.aeval
          (fun h : Fin m =>
            (MvPolynomial.X h + MvPolynomial.C Polynomial.X : MvPolynomial (Fin m) (Polynomial ℤ)))
          P).coeff i) := by
  let ψ : Polynomial ℤ →+* R := (Polynomial.aeval a).toRingHom
  have hmap :
      MvPolynomial.aeval
          (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C a : MvPolynomial (Fin m) R)) P =
        MvPolynomial.map ψ
          (MvPolynomial.aeval
            (fun h : Fin m =>
              (MvPolynomial.X h + MvPolynomial.C Polynomial.X :
                MvPolynomial (Fin m) (Polynomial ℤ))) P) := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [ψ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp [map_mul, hp, ψ]
  rw [hmap, MvPolynomial.coeff_map]
  rfl

private lemma int_poly_dvd_of_aeval_zero (F G : Polynomial ℤ) (α : ℝ)
    (hprim : F.IsPrimitive)
    (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hF : Polynomial.aeval α F = 0)
    (hG : Polynomial.aeval α G = 0) :
    F ∣ G := by
  let FQ : Polynomial ℚ := F.map (Int.castRingHom ℚ)
  let GQ : Polynomial ℚ := G.map (Int.castRingHom ℚ)
  have hcast : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ := by
    ext
    simp
  have hF_rat : Polynomial.aeval α FQ = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ ℝ) α (F.map (Int.castRingHom ℚ)) = 0
    rw [Polynomial.eval₂_map, hcast]
    exact hF
  have hG_rat : Polynomial.aeval α GQ = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ ℝ) α (G.map (Int.castRingHom ℚ)) = 0
    rw [Polynomial.eval₂_map, hcast]
    exact hG
  have hmin : FQ * Polynomial.C FQ.leadingCoeff⁻¹ = minpoly ℚ α :=
    minpoly.eq_of_irreducible hirr hF_rat
  have hdvd_min : minpoly ℚ α ∣ GQ := minpoly.dvd ℚ α hG_rat
  have hdvd_Q : FQ ∣ GQ := by
    rcases hdvd_min with ⟨Q, hQ⟩
    refine ⟨Polynomial.C FQ.leadingCoeff⁻¹ * Q, ?_⟩
    rw [hQ, ← hmin]
    ring
  exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F G hprim).mpr hdvd_Q

private lemma diag_shift_poly_dvd {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (r : Fin m → ℕ)
    (α t : ℝ) (F : Polynomial ℤ)
    (hprim : F.IsPrimitive) (hirr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hF : Polynomial.aeval α F = 0) (hRoth : RothIndexGE P (fun _ => α) r t)
    (i : Fin m →₀ ℕ) (hi : (∑ h, (i h : ℝ) / (r h : ℝ)) < t) :
    F ∣ (MvPolynomial.aeval
      (fun h : Fin m =>
        (MvPolynomial.X h + MvPolynomial.C Polynomial.X : MvPolynomial (Fin m) (Polynomial ℤ)))
      P).coeff i := by
  let G : Polynomial ℤ :=
    (MvPolynomial.aeval
      (fun h : Fin m =>
        (MvPolynomial.X h + MvPolynomial.C Polynomial.X : MvPolynomial (Fin m) (Polynomial ℤ)))
      P).coeff i
  have hG_alpha : Polynomial.aeval α G = 0 := by
    rw [← coeff_aeval_shift_eq_aeval_diagShiftPoly P α i]
    exact hRoth i hi
  exact int_poly_dvd_of_aeval_zero F G α hprim hirr hF hG_alpha

/-- Every coefficient of the integer diagonal shift `X h ↦ X h + A` below index `t` is
divisible by `F.eval A` when `P` has Roth index at least `t` at a real root `α` of a primitive
`ℚ`-irreducible polynomial `F : ℤ[X]`. -/
theorem diagonal_shift_coeff_dvd_of_rothIndexGE :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) ℤ) (r : Fin m → ℕ) (α t : ℝ) (F : Polynomial ℤ),
      F.IsPrimitive → Irreducible (F.map (Int.castRingHom ℚ)) → Polynomial.aeval α F = 0 →
      RothIndexGE P (fun _ => α) r t →
      ∀ (A : ℤ) (i : Fin m →₀ ℕ), (∑ h, (i h : ℝ) / (r h : ℝ)) < t →
        Polynomial.eval A F ∣ (MvPolynomial.aeval (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C A : MvPolynomial (Fin m) ℤ)) P).coeff i := by
  intro m P r α t F hprim hirr hF hRoth A i hi
  rw [coeff_aeval_shift_eq_aeval_diagShiftPoly P A i]
  rcases diag_shift_poly_dvd P r α t F hprim hirr hF hRoth i hi with ⟨Q, hQ⟩
  refine ⟨Polynomial.eval A Q, ?_⟩
  change Polynomial.eval A _ = Polynomial.eval A F * Polynomial.eval A Q
  rw [← Polynomial.eval_mul, ← hQ]

/-- Every coefficient of the `ℤ_[ℓ]` diagonal shift `X h ↦ X h + θ` below index `t` vanishes at
any `ℤ_[ℓ]` root `θ` of `F` when `P` has Roth index at least `t` at a real root `α` of `F`. -/
theorem padic_shift_coeff_eq_zero_of_rothIndexGE :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) (P : MvPolynomial (Fin m) ℤ) (r : Fin m → ℕ) (α t : ℝ) (F : Polynomial ℤ),
      F.IsPrimitive → Irreducible (F.map (Int.castRingHom ℚ)) → Polynomial.aeval α F = 0 →
      RothIndexGE P (fun _ => α) r t →
      ∀ θ : ℤ_[ℓ], Polynomial.aeval θ F = 0 →
      ∀ i : Fin m →₀ ℕ, (∑ h, (i h : ℝ) / (r h : ℝ)) < t →
        (MvPolynomial.aeval (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C θ : MvPolynomial (Fin m) ℤ_[ℓ])) P).coeff i = 0 := by
  intro ℓ _ m P r α t F hprim hirr hF hRoth θ hθ i hi
  rw [coeff_aeval_shift_eq_aeval_diagShiftPoly P θ i]
  rcases diag_shift_poly_dvd P r α t F hprim hirr hF hRoth i hi with ⟨Q, hQ⟩
  rw [hQ, map_mul, hθ, zero_mul]

/- ## Section 2: General Multivariate Shift Expansion and Denominator Clearing -/

private lemma coeff_prod_X_add_C_pow {m : ℕ} {R : Type*} [CommRing R]
    (j : Fin m →₀ ℕ) (z : Fin m → R) (i : Fin m →₀ ℕ) :
    (∏ h : Fin m, (MvPolynomial.X h + MvPolynomial.C (z h)) ^ (j h)).coeff i =
      ∏ h : Fin m, ((Nat.choose (j h) (i h) : R) * (z h) ^ (j h - i h)) := by
  classical
  have hpow : ∀ h : Fin m, (MvPolynomial.X h + MvPolynomial.C (z h)) ^ (j h) =
      ∑ k ∈ Finset.range (j h + 1),
        MvPolynomial.C ((Nat.choose (j h) k : R) * (z h) ^ (j h - k)) * (MvPolynomial.X h) ^ k := by
    intro h
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_natCast (MvPolynomial.C : R →+* MvPolynomial (Fin m) R), map_mul]
    ring
  simp_rw [hpow]
  rw [Finset.prod_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ f : (h : Fin m) → h ∈ (Finset.univ : Finset (Fin m)) → ℕ,
      (Finset.univ.attach.prod fun h =>
          MvPolynomial.C ((Nat.choose (j h.1) (f h.1 h.2) : R) * (z h.1) ^ (j h.1 - f h.1 h.2)) *
            (MvPolynomial.X h.1 : MvPolynomial (Fin m) R) ^ (f h.1 h.2)).coeff i =
        if f = (fun h _ => i h) then
          ∏ h : Fin m, ((Nat.choose (j h) (i h) : R) * (z h) ^ (j h - i h))
        else 0 := by
    intro f
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.coeff_C_mul]
    let g : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun h => f h (Finset.mem_univ h))
    have hprodX : (Finset.univ.attach.prod fun h =>
        (MvPolynomial.X h.1 : MvPolynomial (Fin m) R) ^ (f h.1 h.2)) =
        MvPolynomial.monomial g 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul]
      have h1 : (Finset.univ.attach.prod fun h =>
          (MvPolynomial.X h.1 : MvPolynomial (Fin m) R) ^ (f h.1 h.2)) =
          ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (g h) := by
        rw [← Finset.prod_attach (Finset.univ : Finset (Fin m))
          (fun h => (MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (g h))]
        refine Finset.prod_congr rfl fun h _ => ?_
        simp [g]
      rw [h1]
      refine (Finset.prod_subset (Finset.subset_univ _) fun h _ hh => ?_).symm
      rw [Finsupp.notMem_support_iff.mp hh, pow_zero]
    rw [hprodX, MvPolynomial.coeff_monomial]
    have heq : g = i ↔ f = (fun h _ => i h) := by
      constructor
      · intro h; ext t _ht; simpa [g] using congr_arg (fun u : Fin m →₀ ℕ => u t) h
      · intro h; ext t; simp [g, h]
    split_ifs with h1 h2 h2
    · rw [mul_one, ← Finset.prod_attach (Finset.univ : Finset (Fin m))]
      refine Finset.prod_congr rfl fun h _ => by rw [heq.mp h1]
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h2) h1
    · rw [mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq']
  by_cases hle : ∀ h, i h ≤ j h
  · have hmem : (fun (h : Fin m) (_ : h ∈ (Finset.univ : Finset (Fin m))) => i h) ∈
        Finset.univ.pi (fun h => Finset.range (j h + 1)) := by
      simp [Finset.mem_pi, hle]
    simp [hmem]
  · push Not at hle
    rcases hle with ⟨h₀, hh₀⟩
    have hnot : (fun (h : Fin m) (_ : h ∈ (Finset.univ : Finset (Fin m))) => i h) ∉
        Finset.univ.pi (fun h => Finset.range (j h + 1)) := by
      simp only [Finset.mem_pi, Finset.mem_univ, Finset.mem_range, forall_true_left, not_forall, not_lt]
      exact ⟨h₀, hh₀⟩
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    exact (Finset.prod_eq_zero (Finset.mem_univ h₀)
      (by simp [Nat.choose_eq_zero_of_lt hh₀])).symm

private lemma coeff_mvShift_eq_sum {m : ℕ} {R : Type*} [CommRing R]
    (S : MvPolynomial (Fin m) R) (z : Fin m → R) (i : Fin m →₀ ℕ) :
    (mvShift z S).coeff i =
      ∑ j ∈ S.support, (∏ h : Fin m, ((Nat.choose (j h) (i h) : R) * (z h) ^ (j h - i h))) *
        S.coeff j := by
  conv_lhs => rw [S.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmon : MvPolynomial.monomial j (S.coeff j) =
      MvPolynomial.C (S.coeff j) *
        ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (j h) := by
    rw [MvPolynomial.monomial_eq]
    congr 1
    change (∏ h ∈ j.support, (MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (j h)) = _
    exact Finset.prod_subset (Finset.subset_univ _) fun h _ hh => by
      rw [Finsupp.notMem_support_iff.mp hh, pow_zero]
  rw [hmon, map_mul, map_prod]
  have hX : (∏ h : Fin m, mvShift z ((MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (j h))) =
      ∏ h : Fin m, (MvPolynomial.X h + MvPolynomial.C (z h)) ^ (j h) := by
    refine Finset.prod_congr rfl fun h _ => ?_
    simp [mvShift]
  rw [hX, show mvShift z (MvPolynomial.C (S.coeff j)) = MvPolynomial.C (S.coeff j) from by simp [mvShift],
    MvPolynomial.coeff_C_mul, coeff_prod_X_add_C_pow, mul_comm]

private lemma degreeOf_mvShift_le {m : ℕ} {R : Type*} [CommRing R]
    (S : MvPolynomial (Fin m) R) (z : Fin m → R) (h : Fin m) :
    (mvShift z S).degreeOf h ≤ S.degreeOf h := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro i hi
  by_contra hlt
  have hgt : S.degreeOf h < i h := Nat.lt_of_not_ge hlt
  have hzero : (mvShift z S).coeff i = 0 := by
    rw [coeff_mvShift_eq_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j h ≤ S.degreeOf h := MvPolynomial.monomial_le_degreeOf h hj
    have hch : Nat.choose (j h) (i h) = 0 := Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hj_le hgt)
    have hprod : (∏ t : Fin m, ((Nat.choose (j t) (i t) : R) * (z t) ^ (j t - i t))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ h) (by simp [hch])
    rw [hprod, zero_mul]
  exact (MvPolynomial.mem_support_iff.mp hi) hzero

private lemma degreeOf_map_le_self {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : MvPolynomial (Fin m) R) (h : Fin m) :
    (MvPolynomial.map φ P).degreeOf h ≤ P.degreeOf h := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro j hj
  have hjP : j ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply MvPolynomial.mem_support_iff.mp hj
    rw [MvPolynomial.coeff_map, h0, map_zero]
  exact MvPolynomial.monomial_le_degreeOf h hjP

private lemma prod_mul_coeff_mvShift_div {m : ℕ} {K : Type*} [Field K]
    (S : MvPolynomial (Fin m) K) (r : Fin m → ℕ) (u v : Fin m → K)
    (hv : ∀ h, v h ≠ 0) (hdeg : ∀ h, S.degreeOf h ≤ r h) (i : Fin m →₀ ℕ) :
    (∏ h : Fin m, (v h) ^ r h) * (mvShift (fun h => u h / v h) S).coeff i =
      ∑ s ∈ S.support,
        (∏ h : Fin m, ((Nat.choose (s h) (i h) : K) * (u h) ^ (s h - i h) *
          (v h) ^ (r h - (s h - i h)))) * S.coeff s := by
  rw [coeff_mvShift_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  have hs_le : s h - i h ≤ r h :=
    le_trans (Nat.sub_le _ _) (le_trans (MvPolynomial.monomial_le_degreeOf h hs) (hdeg h))
  have hpow : (v h) ^ r h = (v h) ^ (r h - (s h - i h)) * (v h) ^ (s h - i h) := by
    rw [← pow_add, Nat.sub_add_cancel hs_le]
  rw [div_pow, hpow]
  field_simp [hv h]

private lemma aeval_shift_eq_mvShift_map {m : ℕ} {R : Type*} [CommRing R] [Algebra ℤ R]
    (P : MvPolynomial (Fin m) ℤ) (z : Fin m → R) :
    MvPolynomial.aeval
        (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C (z h) : MvPolynomial (Fin m) R)) P =
      mvShift z (MvPolynomial.map (Int.castRingHom R) P) := by
  unfold mvShift
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, hp]

private lemma mvShift_map {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (z : Fin m → R) (Q : MvPolynomial (Fin m) R) :
    MvPolynomial.map φ (mvShift z Q) = mvShift (fun h => φ (z h)) (MvPolynomial.map φ Q) := by
  unfold mvShift
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, map_add, MvPolynomial.map_X,
      MvPolynomial.map_C, hp]

/- ## Section 3: p-Adic Root-Centre Divisibility and O3 Control -/

/-- Clearing denominators in `(rothShift P (x / y)).coeff i` gives an integer `Z` divisible by
`ℓ ^ E` whenever `P` shifted by `θ : ℤ_[ℓ]` vanishes below index `t` and every surviving index
`j ≥ i` with `j ≤ r` and `t ≤ ∑ j_h / r_h` carries at least `E` units of `ℓ`-adic weight
`∑ k_h * (j_h - i_h)`. -/
theorem rothShift_padic_centre_divisibility :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) (P : MvPolynomial (Fin m) ℤ) (r k : Fin m → ℕ)
      (x : Fin m → ℤ) (y : Fin m → ℕ) (θ : ℤ_[ℓ]) (t : ℝ) (E : ℕ),
      (∀ h, 1 ≤ y h) → (∀ h, P.degreeOf h ≤ r h) →
      (∀ i : Fin m →₀ ℕ, (∑ h, (i h : ℝ) / (r h : ℝ)) < t →
        (MvPolynomial.aeval (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C θ : MvPolynomial (Fin m) ℤ_[ℓ])) P).coeff i = 0) →
      (∀ h, ‖(x h : ℤ_[ℓ]) - θ * (y h : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(k h : ℤ))) →
      ∀ i : Fin m →₀ ℕ,
        (∀ j : Fin m →₀ ℕ, (∀ h, i h ≤ j h) → (∀ h, j h ≤ r h) → t ≤ ∑ h, (j h : ℝ) / (r h : ℝ) → E ≤ ∑ h, k h * (j h - i h)) →
        ∃ Z : ℤ, (Z : ℝ) = (∏ h, (y h : ℝ) ^ r h) * (rothShift P (fun h => (x h : ℝ) / (y h : ℝ))).coeff i ∧ (ℓ : ℤ) ^ E ∣ Z := by
  intro ℓ hℓ m P r k x y θ t E hy hdeg hvanish happrox i hE
  let Z : ℤ := ∑ s ∈ P.support,
    (∏ h : Fin m, ((Nat.choose (s h) (i h) : ℤ) * (x h) ^ (s h - i h) *
      (y h : ℤ) ^ (r h - (s h - i h)))) * P.coeff s
  refine ⟨Z, ?_, ?_⟩
  · have hy_real : ∀ h, (y h : ℝ) ≠ 0 := fun h =>
      Nat.cast_ne_zero.mpr (by have := hy h; omega)
    have hdeg_real : ∀ h, (MvPolynomial.map (Int.castRingHom ℝ) P).degreeOf h ≤ r h :=
      fun h => (degreeOf_map_le_self (Int.castRingHom ℝ) P h).trans (hdeg h)
    have hmul := prod_mul_coeff_mvShift_div (MvPolynomial.map (Int.castRingHom ℝ) P) r
      (fun h => (x h : ℝ)) (fun h => (y h : ℝ)) hy_real hdeg_real i
    rw [← rothShift_eq_mvShift_map] at hmul
    rw [hmul, MvPolynomial.support_map_of_injective P Int.cast_injective]
    dsimp [Z]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [MvPolynomial.coeff_map]
  · let P_K : MvPolynomial (Fin m) ℚ_[ℓ] := MvPolynomial.map (Int.castRingHom ℚ_[ℓ]) P
    let Q : MvPolynomial (Fin m) ℤ_[ℓ] :=
      MvPolynomial.aeval
        (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C θ : MvPolynomial (Fin m) ℤ_[ℓ])) P
    let Q_K : MvPolynomial (Fin m) ℚ_[ℓ] := MvPolynomial.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) Q
    have hy_padic : ∀ h, (y h : ℚ_[ℓ]) ≠ 0 := fun h =>
      Nat.cast_ne_zero.mpr (by have := hy h; omega)
    have hdeg_PK : ∀ h, P_K.degreeOf h ≤ r h :=
      fun h => (degreeOf_map_le_self (Int.castRingHom ℚ_[ℓ]) P h).trans (hdeg h)
    have hZ_padic1 : (Z : ℚ_[ℓ]) =
        (∏ h, (y h : ℚ_[ℓ]) ^ r h) *
          (mvShift (fun h => (x h : ℚ_[ℓ]) / (y h : ℚ_[ℓ])) P_K).coeff i := by
      have hmul := prod_mul_coeff_mvShift_div P_K r
        (fun h => (x h : ℚ_[ℓ])) (fun h => (y h : ℚ_[ℓ])) hy_padic hdeg_PK i
      rw [hmul]
      dsimp [Z, P_K]
      rw [MvPolynomial.support_map_of_injective P Int.cast_injective]
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.coeff_map, eq_intCast]
    have hQ_eq : Q = mvShift (fun _ => θ) (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) P) :=
      aeval_shift_eq_mvShift_map P (fun _ => θ)
    have hQK_eq : Q_K = mvShift (fun _ => (θ : ℚ_[ℓ])) P_K := by
      dsimp [Q_K, P_K]
      rw [hQ_eq, mvShift_map]
      have hmap_comp : (algebraMap ℤ_[ℓ] ℚ_[ℓ]).comp (Int.castRingHom ℤ_[ℓ]) =
          Int.castRingHom ℚ_[ℓ] := by
        ext
        simp
      rw [MvPolynomial.map_map, hmap_comp]
      rfl
    have hdeg_QK : ∀ h, Q_K.degreeOf h ≤ r h := by
      intro h
      rw [hQK_eq]
      exact (degreeOf_mvShift_le P_K (fun _ => (θ : ℚ_[ℓ])) h).trans (hdeg_PK h)
    have hshift_QK :
        mvShift (fun h => (x h : ℚ_[ℓ]) / (y h : ℚ_[ℓ])) P_K =
          mvShift (fun h => ((x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])) / (y h : ℚ_[ℓ])) Q_K := by
      rw [hQK_eq, mvShift_comp]
      refine congrArg (fun z => mvShift z P_K) (funext fun h => ?_)
      have hy0 := hy_padic h
      field_simp [hy0]
      ring
    have hZ_padic2 : (Z : ℚ_[ℓ]) =
        ∑ j ∈ Q_K.support,
          (∏ h, ((Nat.choose (j h) (i h) : ℚ_[ℓ]) *
            ((x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])) ^ (j h - i h) *
            (y h : ℚ_[ℓ]) ^ (r h - (j h - i h)))) * Q_K.coeff j := by
      rw [hZ_padic1, hshift_QK]
      exact prod_mul_coeff_mvShift_div Q_K r
        (fun h => (x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ]))
        (fun h => (y h : ℚ_[ℓ])) hy_padic hdeg_QK i
    have hZ_norm : ‖(Z : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(E : ℤ)) := by
      rw [hZ_padic2]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
      have hj_le : ∀ h, j h ≤ r h := fun h =>
        le_trans (MvPolynomial.monomial_le_degreeOf h hj) (hdeg_QK h)
      have hQj_ne : Q.coeff j ≠ 0 := by
        intro h0
        apply MvPolynomial.mem_support_iff.mp hj
        change (MvPolynomial.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) Q).coeff j = 0
        rw [MvPolynomial.coeff_map, h0, map_zero]
      have ht_le : t ≤ ∑ h, (j h : ℝ) / (r h : ℝ) := by
        by_contra hlt
        exact hQj_ne (hvanish j (lt_of_not_ge hlt))
      by_cases hij : ∀ h, i h ≤ j h
      · have hE_le : E ≤ ∑ h, k h * (j h - i h) := hE j hij hj_le ht_le
        have hfac_le : ∀ h : Fin m,
            ‖(Nat.choose (j h) (i h) : ℚ_[ℓ]) *
              ((x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])) ^ (j h - i h) *
              (y h : ℚ_[ℓ]) ^ (r h - (j h - i h))‖ ≤
              (ℓ : ℝ) ^ (-((k h * (j h - i h) : ℕ) : ℤ)) := by
          intro h
          have hch_norm : ‖(Nat.choose (j h) (i h) : ℚ_[ℓ])‖ ≤ 1 := by
            have h1 : ((Nat.choose (j h) (i h) : ℚ_[ℓ])) =
                (((Nat.choose (j h) (i h) : ℤ_[ℓ]) : ℚ_[ℓ])) := by
              simp [PadicInt.coe_natCast]
            rw [h1, ← PadicInt.norm_def]
            exact PadicInt.norm_le_one _
          have hy_norm : ‖(y h : ℚ_[ℓ])‖ ≤ 1 := by
            have h1 : ((y h : ℚ_[ℓ])) = (((y h : ℤ_[ℓ]) : ℚ_[ℓ])) := by
              simp [PadicInt.coe_natCast]
            rw [h1, ← PadicInt.norm_def]
            exact PadicInt.norm_le_one _
          have hdiff_norm : ‖(x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])‖ ≤
              (ℓ : ℝ) ^ (-(k h : ℤ)) := by
            have h1 : (x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ]) =
                (((x h : ℤ_[ℓ]) - θ * (y h : ℤ_[ℓ]) : ℤ_[ℓ]) : ℚ_[ℓ]) := by
              simp [PadicInt.coe_intCast, PadicInt.coe_natCast]
            rw [h1, ← PadicInt.norm_def]
            exact happrox h
          have hdiff_pow :
              ‖(x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])‖ ^ (j h - i h) ≤
                (ℓ : ℝ) ^ (-((k h * (j h - i h) : ℕ) : ℤ)) := by
            calc ‖(x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])‖ ^ (j h - i h)
                ≤ ((ℓ : ℝ) ^ (-(k h : ℤ))) ^ (j h - i h) :=
                  pow_le_pow_left₀ (norm_nonneg _) hdiff_norm _
              _ = (ℓ : ℝ) ^ (-((k h * (j h - i h) : ℕ) : ℤ)) := by
                  rw [← zpow_natCast, ← zpow_mul]
                  congr 1
                  push_cast
                  ring
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          calc ‖(Nat.choose (j h) (i h) : ℚ_[ℓ])‖ *
                ‖(x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])‖ ^ (j h - i h) *
                ‖(y h : ℚ_[ℓ])‖ ^ (r h - (j h - i h))
              ≤ 1 * (ℓ : ℝ) ^ (-((k h * (j h - i h) : ℕ) : ℤ)) * 1 ^ (r h - (j h - i h)) :=
                mul_le_mul (mul_le_mul hch_norm hdiff_pow (by positivity) zero_le_one)
                  (pow_le_pow_left₀ (norm_nonneg _) hy_norm _) (by positivity) (by positivity)
            _ = (ℓ : ℝ) ^ (-((k h * (j h - i h) : ℕ) : ℤ)) := by simp
        have hQ_norm : ‖Q_K.coeff j‖ ≤ 1 := by
          have h1 : Q_K.coeff j = ((Q.coeff j : ℤ_[ℓ]) : ℚ_[ℓ]) := by
            dsimp [Q_K]
            rw [MvPolynomial.coeff_map]
            rfl
          rw [h1, ← PadicInt.norm_def]
          exact PadicInt.norm_le_one _
        have hprod_zpow : ∀ s : Finset (Fin m),
            (∏ h ∈ s, (ℓ : ℝ) ^ (-((k h * (j h - i h) : ℕ) : ℤ))) =
              (ℓ : ℝ) ^ (-((∑ h ∈ s, k h * (j h - i h) : ℕ) : ℤ)) := by
          intro s
          have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
          induction s using Finset.induction_on with
          | empty => simp
          | insert h s hh ih =>
            rw [Finset.prod_insert hh, Finset.sum_insert hh, ih, ← zpow_add₀ hℓ_ne]
            congr 1
            push_cast
            ring
        have hprod_norm :
            ‖∏ h, ((Nat.choose (j h) (i h) : ℚ_[ℓ]) *
              ((x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])) ^ (j h - i h) *
              (y h : ℚ_[ℓ]) ^ (r h - (j h - i h)))‖ ≤
              (ℓ : ℝ) ^ (-((∑ h, k h * (j h - i h) : ℕ) : ℤ)) := by
          rw [norm_prod]
          calc ∏ h : Fin m,
                ‖(Nat.choose (j h) (i h) : ℚ_[ℓ]) *
                  ((x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])) ^ (j h - i h) *
                  (y h : ℚ_[ℓ]) ^ (r h - (j h - i h))‖
              ≤ ∏ h : Fin m, (ℓ : ℝ) ^ (-((k h * (j h - i h) : ℕ) : ℤ)) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun h _ => hfac_le h)
            _ = (ℓ : ℝ) ^ (-((∑ h, k h * (j h - i h) : ℕ) : ℤ)) := hprod_zpow Finset.univ
        have hzpow_le : (ℓ : ℝ) ^ (-((∑ h, k h * (j h - i h) : ℕ) : ℤ)) ≤ (ℓ : ℝ) ^ (-(E : ℤ)) :=
          zpow_le_zpow_right₀ (by exact_mod_cast hℓ.out.one_lt.le) (by omega)
        rw [norm_mul]
        calc ‖∏ h, _‖ * ‖Q_K.coeff j‖
            ≤ (ℓ : ℝ) ^ (-((∑ h, k h * (j h - i h) : ℕ) : ℤ)) * 1 :=
              mul_le_mul hprod_norm hQ_norm (norm_nonneg _) (by positivity)
          _ ≤ (ℓ : ℝ) ^ (-(E : ℤ)) := by simpa using hzpow_le
      · push Not at hij
        rcases hij with ⟨h₀, hh₀⟩
        have hzero :
            (∏ h, ((Nat.choose (j h) (i h) : ℚ_[ℓ]) *
              ((x h : ℚ_[ℓ]) - (θ : ℚ_[ℓ]) * (y h : ℚ_[ℓ])) ^ (j h - i h) *
              (y h : ℚ_[ℓ]) ^ (r h - (j h - i h)))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ h₀)
            (by simp [Nat.choose_eq_zero_of_lt hh₀])
        rw [hzero, zero_mul, norm_zero]
        positivity
    exact (Padic.norm_int_le_pow_iff_dvd Z E).mp hZ_norm

/-- O3 necessity control: formal negation of `rothShift_padic_centre_divisibility` when the
`ℓ`-adic shift-vanishing hypothesis below index `t` is omitted, witnessed by `m = 1`,
`P = X 0 + 1`, `r = 1`, `t = 1`, `θ = 0`, `k = 1`, `x = 0`, `y = 1`, `E = 1`, `i = 0` at `ℓ = 3`. -/
theorem o3_padic_centre_divisibility_needs_index :
    ¬ (∀ (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) (P : MvPolynomial (Fin m) ℤ) (r k : Fin m → ℕ)
      (x : Fin m → ℤ) (y : Fin m → ℕ) (θ : ℤ_[ℓ]) (t : ℝ) (E : ℕ),
      (∀ h, 1 ≤ y h) → (∀ h, P.degreeOf h ≤ r h) →
      (∀ h, ‖(x h : ℤ_[ℓ]) - θ * (y h : ℤ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(k h : ℤ))) →
      ∀ i : Fin m →₀ ℕ,
        (∀ j : Fin m →₀ ℕ, (∀ h, i h ≤ j h) → (∀ h, j h ≤ r h) → t ≤ ∑ h, (j h : ℝ) / (r h : ℝ) → E ≤ ∑ h, k h * (j h - i h)) →
        ∃ Z : ℤ, (Z : ℝ) = (∏ h, (y h : ℝ) ^ r h) * (rothShift P (fun h => (x h : ℝ) / (y h : ℝ))).coeff i ∧ (ℓ : ℤ) ^ E ∣ Z) := by
  intro hall
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 + 1
  have hdeg : ∀ h : Fin 1, P.degreeOf h ≤ (fun _ : Fin 1 => 1) h := by
    intro h
    fin_cases h
    calc P.degreeOf 0 ≤ max ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ).degreeOf 0)
            ((1 : MvPolynomial (Fin 1) ℤ).degreeOf 0) := MvPolynomial.degreeOf_add_le _ _ _
      _ ≤ 1 := by simp
  have happrox : ∀ h : Fin 1, ‖((fun _ : Fin 1 => (0 : ℤ)) h : ℤ_[3]) - (0 : ℤ_[3]) * ((fun _ : Fin 1 => (1 : ℕ)) h : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-((fun _ : Fin 1 => 1) h : ℤ)) := by
    intro h
    simp
  have hE : ∀ j : Fin 1 →₀ ℕ, (∀ h, (0 : Fin 1 →₀ ℕ) h ≤ j h) → (∀ h, j h ≤ (fun _ : Fin 1 => 1) h) →
      (1 : ℝ) ≤ ∑ h : Fin 1, (j h : ℝ) / ((fun _ : Fin 1 => 1) h : ℝ) →
      1 ≤ ∑ h : Fin 1, (fun _ : Fin 1 => 1) h * (j h - (0 : Fin 1 →₀ ℕ) h) := by
    intro j _ _ hsum
    simp at hsum ⊢
    exact_mod_cast hsum
  obtain ⟨Z, hZ_eq, hZ_dvd⟩ := hall 3 1 P (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) 0 1 1
    (fun _ => le_rfl) hdeg happrox 0 hE
  have hshift_zero : (rothShift P (fun h : Fin 1 => ((fun _ : Fin 1 => (0 : ℤ)) h : ℝ) / ((fun _ : Fin 1 => (1 : ℕ)) h : ℝ))).coeff 0 = 1 := by
    simp [P, PiTower.Round8RothLemmaBivariate.rothShift]
  have hZ_real : (Z : ℝ) = 1 := by
    rw [hZ_eq, hshift_zero]
    simp
  have hZ1 : Z = 1 := by exact_mod_cast hZ_real
  rw [hZ1] at hZ_dvd
  norm_num at hZ_dvd

end

end PiTower.Round8PadicRootCentreDivisibility
