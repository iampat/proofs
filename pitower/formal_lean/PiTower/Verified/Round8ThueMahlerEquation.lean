import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Factors
import PiTower.Verified.Round8ThueEquationFiniteness
import PiTower.Verified.Round8RothSlabIndexRootFree
import PiTower.Verified.Round8ThueMahlerCore

/-
# Unconditional Mahler (1933) Thue-Mahler Equation Finiteness

This module reduces arbitrary `ℚ`-irreducible Thue-Mahler equations of degree at least `3`
to `ThueMahlerCoreMonic` via integral normalization and polynomial reversal, and composes
with `Round8RothSlabIndexRootFree` and `Round8ThueMahlerCore` to establish unconditional
Mahler (1933) Thue-Mahler finiteness (`thue_mahler_equation_finite` and the explicit
multiplicative form `thue_mahler_equation_finite_mul`). It also includes O3 necessity
controls for irreducibility (`o3_thue_mahler_needs_irreducible`) and coprimality
(`o3_thue_mahler_needs_coprime`).
-/

namespace PiTower.Round8ThueMahlerEquation

open Polynomial
open PiTower.Round8ThueEquationFiniteness (thueEval)
open PiTower.Round8RothSlabIndexRootFree (roth_slab_index_root_free)
open PiTower.Round8ThueMahlerCore (ThueMahlerCoreMonic thue_mahler_core_of_root_free_slab thue_mahler_core_monic)

/-- Scaling both arguments of `thueEval` multiplies the value by `c ^ F.natDegree`. -/
private lemma thueEval_mul (F : Polynomial ℤ) (c x y : ℤ) :
    thueEval F (c * x) (c * y) = c ^ F.natDegree * thueEval F x y := by
  dsimp [thueEval]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  calc
    F.coeff i * (c ^ i * x ^ i) * (c ^ (F.natDegree - i) * y ^ (F.natDegree - i))
        = (c ^ i * c ^ (F.natDegree - i)) * (F.coeff i * x ^ i * y ^ (F.natDegree - i)) := by ring
    _ = c ^ F.natDegree * (F.coeff i * x ^ i * y ^ (F.natDegree - i)) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]

/-- Negating both arguments of `thueEval` preserves `natAbs`. -/
private lemma natAbs_thueEval_neg (F : Polynomial ℤ) (x y : ℤ) :
    (thueEval F (-x) (-y)).natAbs = (thueEval F x y).natAbs := by
  rw [PiTower.Round8ThueEquationFiniteness.thueEval_neg, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]

/-- Homogeneous evaluation of `F.integralNormalization` at `(F.leadingCoeff * x, y)` equals
`F.leadingCoeff ^ (F.natDegree - 1) * thueEval F x y` when `1 ≤ F.natDegree`. -/
theorem thueEval_integralNormalization :
    ∀ (F : Polynomial ℤ) (x y : ℤ), 1 ≤ F.natDegree →
      thueEval F.integralNormalization (F.leadingCoeff * x) y = F.leadingCoeff ^ (F.natDegree - 1) * thueEval F x y := by
  intro F x y hd
  dsimp [thueEval]
  rw [Polynomial.natDegree_integralNormalization, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    F.integralNormalization.coeff i * (F.leadingCoeff * x) ^ i * y ^ (F.natDegree - i)
        = (F.integralNormalization.coeff i * F.leadingCoeff ^ i) * x ^ i * y ^ (F.natDegree - i) := by
            rw [mul_pow]; ring
    _ = (F.coeff i * F.leadingCoeff ^ (F.natDegree - 1)) * x ^ i * y ^ (F.natDegree - i) := by
            rw [Polynomial.integralNormalization_coeff_mul_leadingCoeff_pow i hd]
    _ = F.leadingCoeff ^ (F.natDegree - 1) * (F.coeff i * x ^ i * y ^ (F.natDegree - i)) := by ring

/-- Integral normalization preserves irreducibility over `ℚ`. -/
private lemma irreducible_integralNormalization_rat {P : Polynomial ℚ} (hP : Irreducible P) :
    Irreducible P.integralNormalization := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hscale : Irreducible (P.scaleRoots P.leadingCoeff) := by
    refine Irreducible.mk ?_ ?_
    · rw [isUnit_iff_degree_eq_zero, degree_scaleRoots, ← isUnit_iff_degree_eq_zero]
      exact hP.not_isUnit
    · intro a b hab
      have h1 : P = a.scaleRoots P.leadingCoeff⁻¹ * b.scaleRoots P.leadingCoeff⁻¹ := by
        calc P = P.scaleRoots 1 := (scaleRoots_one P).symm
          _ = P.scaleRoots (P.leadingCoeff * P.leadingCoeff⁻¹) := by rw [mul_inv_cancel₀ hlead]
          _ = (P.scaleRoots P.leadingCoeff).scaleRoots P.leadingCoeff⁻¹ := scaleRoots_mul _ _ _
          _ = (a * b).scaleRoots P.leadingCoeff⁻¹ := by rw [hab]
          _ = a.scaleRoots P.leadingCoeff⁻¹ * b.scaleRoots P.leadingCoeff⁻¹ :=
                mul_scaleRoots_of_noZeroDivisors a b _
      rcases hP.isUnit_or_isUnit h1 with ha | hb
      · left
        rwa [isUnit_iff_degree_eq_zero, degree_scaleRoots, ← isUnit_iff_degree_eq_zero] at ha
      · right
        rwa [isUnit_iff_degree_eq_zero, degree_scaleRoots, ← isUnit_iff_degree_eq_zero] at hb
  have hassoc : Associated (P.scaleRoots P.leadingCoeff) P.integralNormalization := by
    refine ⟨Units.map C.toMonoidHom (Units.mk0 P.leadingCoeff hlead)⁻¹, ?_⟩
    simp [← integralNormalization_mul_C_leadingCoeff, mul_assoc, ← C_mul, mul_inv_cancel₀ hlead]
  exact hassoc.irreducible hscale

/-- Integral normalization of an integer polynomial preserves irreducibility of its image in `ℚ[X]`. -/
theorem irreducible_integralNormalization_map_rat :
    ∀ F : Polynomial ℤ, Irreducible (F.map (Int.castRingHom ℚ)) →
      Irreducible (F.integralNormalization.map (Int.castRingHom ℚ)) := by
  intro F hF
  have hlead : (Int.castRingHom ℚ) F.leadingCoeff ≠ 0 := by
    rw [← leadingCoeff_map_of_injective Int.cast_injective F]
    exact leadingCoeff_ne_zero.mpr hF.ne_zero
  rw [← integralNormalization_map (Int.castRingHom ℚ) F hlead]
  exact irreducible_integralNormalization_rat hF

/-- Characterization of units in `ℚ[X]` as nonzero polynomials of `natDegree` zero. -/
private lemma isUnit_iff_ne_zero_and_natDegree_eq_zero {q : Polynomial ℚ} :
    IsUnit q ↔ q ≠ 0 ∧ q.natDegree = 0 := by
  rw [isUnit_iff_degree_eq_zero]
  constructor
  · intro h
    have hq : q ≠ 0 := fun h0 => by simp [h0] at h
    exact ⟨hq, natDegree_eq_zero_iff_degree_le_zero.mpr h.le⟩
  · rintro ⟨hq, hdeg⟩
    rw [degree_eq_natDegree hq, hdeg, Nat.cast_zero]

/-- Reversal preserves `natDegree` when the constant term is nonzero. -/
private lemma reverse_natDegree_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {f : R[X]}
    (h0 : f.coeff 0 ≠ 0) : f.reverse.natDegree = f.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h0), Nat.sub_zero]

/-- Double reversal returns the original polynomial when the constant term is nonzero. -/
private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {f : R[X]}
    (h0 : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  change reflect f.reverse.natDegree (reflect f.natDegree f) = f
  rw [reverse_natDegree_of_coeff_zero_ne_zero h0, reflect_reflect]

/-- Reversal preserves unit status in `ℚ[X]` when the constant term is nonzero. -/
private lemma isUnit_reverse_iff_of_coeff_zero_ne_zero {q : Polynomial ℚ} (h0 : q.coeff 0 ≠ 0) :
    IsUnit q.reverse ↔ IsUnit q := by
  simp only [isUnit_iff_ne_zero_and_natDegree_eq_zero, ne_eq, reverse_eq_zero,
    reverse_natDegree_of_coeff_zero_ne_zero h0]

/-- Homogeneous evaluation of `F.reverse` at `(y, x)` equals `thueEval F x y` when `F.coeff 0 ≠ 0`. -/
theorem thueEval_reverse :
    ∀ (F : Polynomial ℤ) (x y : ℤ), F.coeff 0 ≠ 0 → thueEval F.reverse y x = thueEval F x y := by
  intro F x y h0
  dsimp [thueEval]
  rw [reverse_natDegree_of_coeff_zero_ne_zero h0]
  rw [← Finset.sum_range_reflect (fun i => F.coeff i * x ^ i * y ^ (F.natDegree - i)) (F.natDegree + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, coeff_reverse, revAt_le hi_le, Nat.sub_sub_self hi_le]
  ring

/-- Reversal preserves irreducibility in `ℚ[X]` when the constant term is nonzero. -/
private lemma irreducible_reverse_of_coeff_zero_ne_zero {P : Polynomial ℚ}
    (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0) : Irreducible P.reverse := by
  have hP0 : P ≠ 0 := hP.ne_zero
  refine Irreducible.mk ?_ ?_
  · rw [isUnit_reverse_iff_of_coeff_zero_ne_zero h0]
    exact hP.not_isUnit
  · intro a b hab
    have hab0 : a.coeff 0 * b.coeff 0 ≠ 0 := by
      rw [← mul_coeff_zero, ← hab, coeff_zero_reverse]
      exact leadingCoeff_ne_zero.mpr hP0
    have ha0 : a.coeff 0 ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b.coeff 0 ≠ 0 := right_ne_zero_of_mul hab0
    have h1 : P = a.reverse * b.reverse := by
      calc P = P.reverse.reverse := (reverse_reverse_of_coeff_zero_ne_zero h0).symm
        _ = (a * b).reverse := by rw [hab]
        _ = a.reverse * b.reverse := reverse_mul_of_domain a b
    rcases hP.isUnit_or_isUnit h1 with ha | hb
    · left
      exact (isUnit_reverse_iff_of_coeff_zero_ne_zero ha0).mp ha
    · right
      exact (isUnit_reverse_iff_of_coeff_zero_ne_zero hb0).mp hb

/-- Any integer polynomial irreducible over `ℚ` of degree at least `2` has nonzero constant term. -/
private lemma coeff_zero_ne_zero_of_irreducible_map_rat {F : Polynomial ℤ}
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ))) (hd : 2 ≤ F.natDegree) :
    F.coeff 0 ≠ 0 := by
  intro h0
  have hev : (F.map (Int.castRingHom ℚ)).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, h0, map_zero]
  exact PiTower.Round8ThueEquationFiniteness.map_rat_eval_ne_zero hF_irr hd 0 hev

/-- Reversal of an integer polynomial preserves irreducibility over `ℚ` for degree at least `2`. -/
private lemma irreducible_reverse_map_rat {F : Polynomial ℤ}
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ))) (hd : 2 ≤ F.natDegree) :
    Irreducible (F.reverse.map (Int.castRingHom ℚ)) := by
  have h0 : F.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_map_rat hF_irr hd
  have h0Q : (F.map (Int.castRingHom ℚ)).coeff 0 ≠ 0 := by
    rw [coeff_map, eq_intCast, Int.cast_ne_zero]
    exact h0
  have hmap_rev : F.reverse.map (Int.castRingHom ℚ) = (F.map (Int.castRingHom ℚ)).reverse := by
    dsimp [reverse]
    rw [natDegree_map_eq_of_injective Int.cast_injective F, reflect_map]
  rw [hmap_rev]
  exact irreducible_reverse_of_coeff_zero_ne_zero hF_irr h0Q

/-- Wedge finiteness for an arbitrary `ℚ`-irreducible polynomial of degree at least `3`,
reduced to `ThueMahlerCoreMonic` via `F.integralNormalization`. -/
private lemma thue_mahler_wedge_finite_of_core (hcore : ThueMahlerCoreMonic)
    (F : Polynomial ℤ) (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 3 ≤ F.natDegree) (S : Finset ℕ) :
    {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ p.2 ∧
      ∀ q : ℕ, q.Prime → q ∣ (thueEval F p.1 p.2).natAbs → q ∈ S}.Finite := by
  let G : Polynomial ℤ := F.integralNormalization
  let a : ℤ := F.leadingCoeff
  let M : ℕ := a.natAbs
  let S' : Finset ℕ := S ∪ Finset.Icc 1 M
  have hF_ne : F ≠ 0 := fun h0 => by simp [h0] at hd
  have ha_ne : a ≠ 0 := leadingCoeff_ne_zero.mpr hF_ne
  have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha_ne)
  have hG_monic : G.Monic := monic_integralNormalization hF_ne
  have hG_irr : Irreducible (G.map (Int.castRingHom ℚ)) :=
    irreducible_integralNormalization_map_rat F hF_irr
  have hG_deg : 3 ≤ G.natDegree := by
    dsimp [G]
    rw [natDegree_integralNormalization]
    exact hd
  let CoreSet : Set (ℤ × ℤ) :=
    {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ (M : ℤ) * p.2 ∧
      ∀ q : ℕ, q.Prime → q ∣ (thueEval G p.1 p.2).natAbs → q ∈ S'}
  have hCore_fin : CoreSet.Finite := hcore G hG_monic hG_irr hG_deg M hM_pos S'
  let Φ : ℤ × ℤ → ℕ × (ℤ × ℤ) := fun p =>
    let g := Int.gcd (a * p.1) p.2
    (g, ((a * p.1) / (g : ℤ), p.2 / (g : ℤ)))
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    dsimp [Φ] at h
    rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨hg, hp⟩
    rcases Prod.mk.injEq _ _ _ _ |>.mp hp with ⟨hx', hy'⟩
    have hy : y₁ = y₂ := by
      calc y₁ = (Int.gcd (a * x₁) y₁ : ℤ) * (y₁ / (Int.gcd (a * x₁) y₁ : ℤ)) :=
              (Int.mul_ediv_cancel' (Int.gcd_dvd_right (a * x₁) y₁)).symm
        _ = (Int.gcd (a * x₂) y₂ : ℤ) * (y₂ / (Int.gcd (a * x₂) y₂ : ℤ)) := by rw [hy', hg]
        _ = y₂ := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a * x₂) y₂)
    have hax : a * x₁ = a * x₂ := by
      calc a * x₁ = (Int.gcd (a * x₁) y₁ : ℤ) * ((a * x₁) / (Int.gcd (a * x₁) y₁ : ℤ)) :=
              (Int.mul_ediv_cancel' (Int.gcd_dvd_left (a * x₁) y₁)).symm
        _ = (Int.gcd (a * x₂) y₂ : ℤ) * ((a * x₂) / (Int.gcd (a * x₂) y₂ : ℤ)) := by rw [hx', hg]
        _ = a * x₂ := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a * x₂) y₂)
    exact Prod.ext (mul_left_cancel₀ ha_ne hax) hy
  have hProd_fin : ((Finset.Icc 1 M : Set ℕ) ×ˢ CoreSet).Finite :=
    (Finset.Icc 1 M).finite_toSet.prod hCore_fin
  refine Set.Finite.of_finite_image (f := Φ) ?_ hΦ_inj.injOn
  refine hProd_fin.subset ?_
  rintro _ ⟨⟨x, y⟩, ⟨hcop, hy1, hxy, hprimes⟩, rfl⟩
  dsimp [Φ] at hcop hy1 hxy hprimes ⊢
  let g : ℕ := Int.gcd (a * x) y
  let x' : ℤ := (a * x) / (g : ℤ)
  let y' : ℤ := y / (g : ℤ)
  have hg_ne : g ≠ 0 := Int.gcd_ne_zero_right (by omega)
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg_ne
  have hgZ_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg1
  have hgZ_ne : (g : ℤ) ≠ 0 := by omega
  have hx' : (g : ℤ) * x' = a * x := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a * x) y)
  have hy' : (g : ℤ) * y' = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a * x) y)
  rcases hcop with ⟨u, v, huv⟩
  have hgdvd_a : (g : ℤ) ∣ a := by
    have h1 : a = u * (a * x) + v * a * y := by linear_combination -a * huv
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  have hg_le_M : g ≤ M := Nat.le_of_dvd hM_pos (Int.natAbs_dvd_natAbs.mpr hgdvd_a)
  refine ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hg1, hg_le_M⟩), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Int.gcdA (a * x) y, Int.gcdB (a * x) y, ?_⟩
    apply mul_left_cancel₀ hgZ_ne
    calc (g : ℤ) * (Int.gcdA (a * x) y * x' + Int.gcdB (a * x) y * y')
        = ((g : ℤ) * x') * Int.gcdA (a * x) y + ((g : ℤ) * y') * Int.gcdB (a * x) y := by ring
      _ = (a * x) * Int.gcdA (a * x) y + y * Int.gcdB (a * x) y := by rw [hx', hy']
      _ = (g : ℤ) := (Int.gcd_eq_gcd_ab (a * x) y).symm
      _ = (g : ℤ) * 1 := (mul_one _).symm
  · nlinarith
  · apply le_of_mul_le_mul_left _ hgZ_pos
    calc (g : ℤ) * |x'| = |(g : ℤ)| * |x'| := by rw [abs_of_pos hgZ_pos]
      _ = |(g : ℤ) * x'| := (abs_mul (g : ℤ) x').symm
      _ = |a * x| := by rw [hx']
      _ = |a| * |x| := abs_mul a x
      _ = (M : ℤ) * |x| := by rw [Int.natCast_natAbs]
      _ ≤ (M : ℤ) * y := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = (M : ℤ) * ((g : ℤ) * y') := by rw [hy']
      _ = (g : ℤ) * ((M : ℤ) * y') := by ring
  · intro q hq hqdvd
    have hrel : (g : ℤ) ^ G.natDegree * thueEval G x' y' = a ^ (F.natDegree - 1) * thueEval F x y := by
      calc (g : ℤ) ^ G.natDegree * thueEval G x' y'
          = thueEval G ((g : ℤ) * x') ((g : ℤ) * y') := (thueEval_mul G (g : ℤ) x' y').symm
        _ = thueEval G (a * x) y := by rw [hx', hy']
        _ = a ^ (F.natDegree - 1) * thueEval F x y :=
              thueEval_integralNormalization F x y (by omega)
    have hdvdZ : (q : ℤ) ∣ a ^ (F.natDegree - 1) * thueEval F x y := by
      have h1 : (q : ℤ) ∣ thueEval G x' y' := Int.ofNat_dvd_left.mpr hqdvd
      rw [← hrel]
      exact dvd_mul_of_dvd_right h1 _
    have hdvdN : q ∣ M ^ (F.natDegree - 1) * (thueEval F x y).natAbs := by
      have h1 : q ∣ (a ^ (F.natDegree - 1) * thueEval F x y).natAbs :=
        Int.ofNat_dvd_left.mp hdvdZ
      rwa [Int.natAbs_mul, Int.natAbs_pow] at h1
    rw [Finset.mem_union, Finset.mem_Icc]
    rcases hq.dvd_mul.mp hdvdN with hqM | hqF
    · right
      exact ⟨hq.one_le, Nat.le_of_dvd hM_pos (hq.dvd_of_dvd_pow hqM)⟩
    · left
      exact hprimes q hq hqF

/-- Full Mahler (1933) Thue-Mahler equation finiteness deduced from `ThueMahlerCoreMonic` via
sign symmetry, reversal of `F`, and integral normalization. -/
theorem thue_mahler_equation_finite_of_core :
    ThueMahlerCoreMonic →
    ∀ F : Polynomial ℤ, Irreducible (F.map (Int.castRingHom ℚ)) → 3 ≤ F.natDegree → ∀ S : Finset ℕ,
      {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧
        ∀ q : ℕ, q.Prime → q ∣ (thueEval F p.1 p.2).natAbs → q ∈ S}.Finite := by
  intro hcore F hF_irr hd S
  let W : Polynomial ℤ → Set (ℤ × ℤ) := fun P =>
    {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ 1 ≤ p.2 ∧ |p.1| ≤ p.2 ∧
      ∀ q : ℕ, q.Prime → q ∣ (thueEval P p.1 p.2).natAbs → q ∈ S}
  have hF0 : F.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_map_rat hF_irr (by omega)
  have hWF : (W F).Finite := thue_mahler_wedge_finite_of_core hcore F hF_irr hd S
  have hWrev : (W F.reverse).Finite := by
    refine thue_mahler_wedge_finite_of_core hcore F.reverse
      (irreducible_reverse_map_rat hF_irr (by omega)) ?_ S
    rw [reverse_natDegree_of_coeff_zero_ne_zero hF0]
    exact hd
  let U : Set (ℤ × ℤ) :=
    {(0, 0)} ∪ W F ∪ ((fun p : ℤ × ℤ => (-p.1, -p.2)) '' W F) ∪
      (Prod.swap '' W F.reverse) ∪ ((fun p : ℤ × ℤ => (-p.2, -p.1)) '' W F.reverse)
  have hU_fin : U.Finite :=
    ((((Set.finite_singleton (0, 0)).union hWF).union (hWF.image _)).union
      (hWrev.image _)).union (hWrev.image _)
  refine hU_fin.subset ?_
  rintro ⟨x, y⟩ ⟨hcop, hprimes⟩
  dsimp at hcop hprimes
  rcases le_or_gt |x| |y| with hxy | hyx
  · rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · left; left; right
      refine ⟨(-x, -y), ⟨hcop.neg_left.neg_right, by omega, ?_, ?_⟩, by simp⟩
      · rw [abs_neg]
        simpa [abs_of_neg hy_neg] using hxy
      · intro q hq hdvd
        dsimp at hdvd
        rw [natAbs_thueEval_neg] at hdvd
        exact hprimes q hq hdvd
    · left; left; left; left
      have hx0 : x = 0 := abs_nonpos_iff.mp (by simpa using hxy)
      exact Set.mem_singleton_iff.mpr (Prod.ext hx0 rfl)
    · left; left; left; right
      refine ⟨hcop, by omega, ?_, hprimes⟩
      simpa [abs_of_pos hy_pos] using hxy
  · have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, abs_zero] at hyx
      exact not_lt_of_ge (abs_nonneg y) hyx
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · right
      refine ⟨(-y, -x), ⟨hcop.symm.neg_left.neg_right, by omega, ?_, ?_⟩, by simp⟩
      · rw [abs_neg]
        have h1 : |y| ≤ |x| := hyx.le
        simpa [abs_of_neg hx_neg] using h1
      · intro q hq hdvd
        dsimp at hdvd
        rw [natAbs_thueEval_neg, thueEval_reverse F x y hF0] at hdvd
        exact hprimes q hq hdvd
    · left; right
      refine ⟨(y, x), ⟨hcop.symm, by omega, ?_, ?_⟩, rfl⟩
      · have h1 : |y| ≤ |x| := hyx.le
        simpa [abs_of_pos hx_pos] using h1
      · intro q hq hdvd
        dsimp at hdvd
        rw [thueEval_reverse F x y hF0] at hdvd
        exact hprimes q hq hdvd

/-- Explicit homogeneous form evaluation of `(X ^ 2 - 2) ^ 2` at `(x, y)`. -/
private lemma thueEval_quartic_pell (x y : ℤ) :
    thueEval ((Polynomial.X ^ 2 - 2 : Polynomial ℤ) ^ 2) x y = (x ^ 2 - 2 * y ^ 2) ^ 2 := by
  let F : Polynomial ℤ := (Polynomial.X ^ 2 - 2 : Polynomial ℤ) ^ 2
  have hF : F = X ^ 4 - C 4 * X ^ 2 + C 4 := by
    dsimp [F]
    simp only [map_ofNat]
    ring
  have hdeg : F.natDegree = 4 := by
    rw [hF]
    compute_degree <;> decide
  dsimp [thueEval]
  change ∑ i ∈ Finset.range (F.natDegree + 1), F.coeff i * x ^ i * y ^ (F.natDegree - i) = _
  rw [hdeg]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : F.coeff 0 = 4 := by rw [hF]; simp
  have hc1 : F.coeff 1 = 0 := by rw [hF]; simp [coeff_X_pow]
  have hc2 : F.coeff 2 = -4 := by rw [hF]; simp [coeff_X_pow]
  have hc3 : F.coeff 3 = 0 := by rw [hF]; simp [coeff_X_pow]
  have hc4 : F.coeff 4 = 1 := by rw [hF]; simp [coeff_X_pow]
  rw [hc0, hc1, hc2, hc3, hc4]
  ring

/-- O3 control: irreducibility over `ℚ` is essential, as the reducible quartic
`(X ^ 2 - 2) ^ 2` admits infinitely many coprime unit solutions even for `S = ∅`. -/
theorem o3_thue_mahler_needs_irreducible :
    ¬ {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧
      ∀ q : ℕ, q.Prime → q ∣ (thueEval ((Polynomial.X ^ 2 - 2 : Polynomial ℤ) ^ 2) p.1 p.2).natAbs → q ∈ (∅ : Finset ℕ)}.Finite := by
  refine Set.infinite_of_injective_forall_mem
    (f := PiTower.Round8ThueEquationFiniteness.pellPair) ?_ ?_
  · intro m n hmn
    exact PiTower.Round8ThueEquationFiniteness.pellPair_snd_strictMono.injective
      (congrArg Prod.snd hmn)
  · intro n
    have hspec := PiTower.Round8ThueEquationFiniteness.pellPair_spec n
    refine ⟨⟨(PiTower.Round8ThueEquationFiniteness.pellPair n).1,
      -2 * (PiTower.Round8ThueEquationFiniteness.pellPair n).2, by linear_combination hspec⟩, ?_⟩
    intro q hq hdvd
    rw [thueEval_quartic_pell, hspec, one_pow, Int.natAbs_one] at hdvd
    exact False.elim (hq.not_dvd_one hdvd)

/-- Unconditional Mahler (1933) Thue-Mahler equation finiteness: for any integer polynomial `F`
irreducible over `ℚ` of degree at least `3` and any finite set `S : Finset ℕ`, there are only
finitely many coprime integer pairs `(x, y)` whose homogeneous form value `thueEval F x y` has
all prime factors in `S`. -/
theorem thue_mahler_equation_finite :
    ∀ F : Polynomial ℤ, Irreducible (F.map (Int.castRingHom ℚ)) → 3 ≤ F.natDegree → ∀ S : Finset ℕ,
      {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧
        ∀ q : ℕ, q.Prime → q ∣ (thueEval F p.1 p.2).natAbs → q ∈ S}.Finite :=
  thue_mahler_equation_finite_of_core thue_mahler_core_monic

/-- Classical multiplicative form of Mahler's (1933) Thue-Mahler theorem: for any `ℚ`-irreducible
integer polynomial `F` of degree at least `3`, nonzero `c : ℤ`, and finite set `S` of primes,
there are only finitely many coprime integer pairs `(x, y)` satisfying
`(thueEval F x y).natAbs = c.natAbs * ∏ q ∈ S, q ^ k q` for some exponent function `k : ℕ → ℕ`. -/
theorem thue_mahler_equation_finite_mul :
    ∀ (F : Polynomial ℤ), Irreducible (F.map (Int.castRingHom ℚ)) → 3 ≤ F.natDegree →
      ∀ (c : ℤ), c ≠ 0 → ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime) →
        {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ ∃ k : ℕ → ℕ,
          (thueEval F p.1 p.2).natAbs = c.natAbs * ∏ q ∈ S, q ^ k q}.Finite := by
  intro F hF hd c hc S hS
  classical
  let S' : Finset ℕ := S ∪ c.natAbs.primeFactors
  refine (thue_mahler_equation_finite F hF hd S').subset ?_
  rintro ⟨x, y⟩ ⟨hcop, k, hmul⟩
  refine ⟨hcop, ?_⟩
  intro q hq hdvd
  rw [hmul] at hdvd
  rw [Finset.mem_union]
  rcases hq.dvd_mul.mp hdvd with hqc | hqprod
  · right
    exact Nat.mem_primeFactors.mpr ⟨hq, hqc, Int.natAbs_ne_zero.mpr hc⟩
  · left
    have hmem : ∀ T : Finset ℕ, q ∣ ∏ r ∈ T, r ^ k r → ∃ r ∈ T, q ∣ r ^ k r := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro h1
        rw [Finset.prod_empty] at h1
        exact False.elim (hq.not_dvd_one h1)
      | @insert a T ha ih =>
        intro h1
        rw [Finset.prod_insert ha] at h1
        rcases hq.dvd_mul.mp h1 with hqa | hqT
        · exact ⟨a, Finset.mem_insert_self a T, hqa⟩
        · obtain ⟨r, hrT, hqr⟩ := ih hqT
          exact ⟨r, Finset.mem_insert_of_mem hrT, hqr⟩
    obtain ⟨r, hrS, hqr⟩ := hmem S hqprod
    have hqr' : q ∣ r := hq.dvd_of_dvd_pow hqr
    have hrp : r.Prime := hS r hrS
    have hEq : q = r := (hrp.dvd_iff_eq hq.ne_one).mp hqr' |>.symm
    rwa [hEq]

private lemma thueEval_cubic_two_zero (x : ℤ) :
    thueEval (Polynomial.X ^ 3 - 2 : Polynomial ℤ) x 0 = x ^ 3 := by
  have hF : (Polynomial.X ^ 3 - 2 : Polynomial ℤ) = X ^ 3 - C 2 := rfl
  have hdeg : (Polynomial.X ^ 3 - 2 : Polynomial ℤ).natDegree = 3 := by
    rw [hF]
    compute_degree
    decide
  dsimp [thueEval]
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_X_pow]

/-- O3 control: coprimality of `(x, y)` is essential in `thue_mahler_equation_finite`, as
the irreducible cubic `X ^ 3 - 2` admits infinitely many non-coprime solutions `(2 ^ n, 0)`
whose homogeneous value `2 ^ (3 * n)` has only the prime factor `2`. -/
theorem o3_thue_mahler_needs_coprime :
    ¬ {p : ℤ × ℤ | ∀ q : ℕ, q.Prime →
      q ∣ (thueEval (Polynomial.X ^ 3 - 2 : Polynomial ℤ) p.1 p.2).natAbs →
      q ∈ ({2} : Finset ℕ)}.Finite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((2 : ℤ) ^ n, (0 : ℤ))) ?_ ?_
  · intro m n hmn
    have h1 : (2 : ℤ) ^ m = (2 : ℤ) ^ n := congrArg Prod.fst hmn
    have h2 : (2 : ℕ) ^ m = (2 : ℕ) ^ n := by exact_mod_cast h1
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2
  · intro n q hq hdvd
    rw [thueEval_cubic_two_zero, ← pow_mul, Int.natAbs_pow] at hdvd
    have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow (by simpa using hdvd)
    have hEq : q = 2 := ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp hq2).symm
    exact Finset.mem_singleton.mpr hEq

end PiTower.Round8ThueMahlerEquation
