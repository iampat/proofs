import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Linarith
import PiTower.Verified.FrozenRound4

/-!
# Ordered Exponential-Field & Shepherdson Integer-Part Dichotomy Core (`PiTower.Verified.OrderedExpBarrier`)

Formalizes the finite order-theoretic and Shepherdson / Mourgues-Ressayre integer-part core
of Round 4 Track IV (`PiTower.FrozenRound4.T_R4_1c`):

1. Every Shepherdson integer part `Z` of a strictly ordered field `R` contains `ℤ` and has
   unit gap `(0, 1) ∩ Z = ∅` (`∀ z ∈ Z, 0 < z → 1 ≤ z`).
2. **Archimedean-Integer-Part Dichotomy:** `R` is archimedean (`∀ x : R, ∃ n : ℕ, x ≤ n`)
   if and only if `Z` consists solely of standard integers (`∀ z ∈ Z, ∃ n : ℤ, z = n`).
   Equivalently, non-archimedean ordered fields contain nonstandard elements in `Z`.
3. **Ordered Exponential Tower Separation & Consecutive `Z`-Exclusion:** Under a positive
   strictly increasing exponential homomorphism `E : R → R` satisfying `1 + x ≤ E x`, any
   base `b ∈ (3, 4) \ Z` with `E ℓ = b` (`1 < ℓ`) and single-step integer-exponent
   irrationality generates strictly ascending height-4 tower rungs `b < w₂ < w₃ < w₄` with
   no two consecutive rungs lying in `Z`.
-/

namespace PiTower.OrderedExpBarrier

open PiTower.FrozenRound4

section ShepherdsonIntegerPart

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Every subring `Z` of `R` contains the image of `ℤ`. -/
theorem intCast_mem_subring (Z : Subring R) (n : ℤ) : (n : R) ∈ Z :=
  intCast_mem Z n

/-- In a strictly ordered field `R` with Shepherdson integer part `Z`, every strictly positive
element of `Z` is at least `1`. -/
theorem one_le_of_mem_of_pos {Z : Subring R} (hZ : IsShepherdsonIntegerPart Z)
    {z : R} (hz : z ∈ Z) (hz_pos : 0 < z) : 1 ≤ z := by
  by_contra hlt
  push Not at hlt
  obtain ⟨u, _, hu_uniq⟩ := hZ z
  have hz_eq : z = u := hu_uniq z ⟨hz, le_rfl, lt_add_one z⟩
  have h0_eq : (0 : R) = u := hu_uniq 0 ⟨Z.zero_mem, hz_pos.le, by simpa using hlt⟩
  have hz0 : z = 0 := hz_eq.trans h0_eq.symm
  exact hz_pos.ne' hz0

/-- In an archimedean strictly ordered field `R`, every element lies in `[k, k + 1)` for some
standard integer `k : ℤ`. -/
theorem exists_int_bracket_of_archimedean (hArch : ∀ x : R, ∃ n : ℕ, x ≤ (n : R)) (x : R) :
    ∃ k : ℤ, (k : R) ≤ x ∧ x < (k : R) + 1 := by
  classical
  obtain ⟨M, hM⟩ := hArch (-x)
  have hnonneg : (0 : R) ≤ x + (M : R) := by linarith
  have hex : ∃ n : ℕ, x + (M : R) < (n : R) := by
    obtain ⟨N, hN⟩ := hArch (x + (M : R) + 1)
    exact ⟨N, by linarith⟩
  let m : ℕ := Nat.find hex
  have hm_lt : x + (M : R) < (m : R) := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hlt0 : x + (M : R) < 0 := by simpa [hm0] using hm_lt
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hj_le : (j : R) ≤ x + (M : R) := by
    have hnot : ¬ (x + (M : R) < (j : R)) := Nat.find_min hex (by omega : j < m)
    exact le_of_not_gt hnot
  have hj_lt : x + (M : R) < (j : R) + 1 := by
    have hm_cast : (m : R) = (j : R) + 1 := by
      rw [hj]
      push_cast
      rfl
    linarith
  refine ⟨(j : ℤ) - (M : ℤ), ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith

/-- **Archimedean-Integer-Part Dichotomy:** A strictly ordered field `R` with Shepherdson integer
part `Z` is archimedean if and only if every element of `Z` is a standard integer. -/
theorem archimedean_iff_integerPart_eq_intCast {Z : Subring R}
    (hZ : IsShepherdsonIntegerPart Z) :
    (∀ x : R, ∃ n : ℕ, x ≤ (n : R)) ↔ ∀ z : R, z ∈ Z → ∃ n : ℤ, z = (n : R) := by
  constructor
  · intro hArch z hz
    obtain ⟨k, hk_le, hk_lt⟩ := exists_int_bracket_of_archimedean hArch z
    obtain ⟨u, _, hu_uniq⟩ := hZ z
    have hz_eq : z = u := hu_uniq z ⟨hz, le_rfl, lt_add_one z⟩
    have hk_eq : (k : R) = u := hu_uniq (k : R) ⟨intCast_mem Z k, hk_le, hk_lt⟩
    exact ⟨k, hz_eq.trans hk_eq.symm⟩
  · intro hZint x
    obtain ⟨z, ⟨hz, _, hxz⟩, _⟩ := hZ x
    obtain ⟨k, rfl⟩ := hZint z hz
    refine ⟨(k + 1).toNat, ?_⟩
    have hkle : k + 1 ≤ ((k + 1).toNat : ℤ) := Int.self_le_toNat (k + 1)
    have hkleR : ((k + 1 : ℤ) : R) ≤ (((k + 1).toNat : ℤ) : R) := Int.cast_le.mpr hkle
    have hcast : ((k : R) + 1) ≤ ((k + 1).toNat : R) := by
      simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast] using hkleR
    exact le_trans hxz.le hcast

/-- Non-archimedean corollary: `R` fails to be archimedean if and only if its Shepherdson
integer part `Z` contains a nonstandard element outside `ℤ`. -/
theorem nonarchimedean_iff_exists_nonstandard_integer {Z : Subring R}
    (hZ : IsShepherdsonIntegerPart Z) :
    (¬ ∀ x : R, ∃ n : ℕ, x ≤ (n : R)) ↔ ∃ z : R, z ∈ Z ∧ ∀ n : ℤ, z ≠ (n : R) := by
  rw [archimedean_iff_integerPart_eq_intCast hZ]
  push Not
  rfl

end ShepherdsonIntegerPart

section OrderedExponentialTower

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Any map `E : R → R` dominating `1 + x` strictly increases every positive element `x` under
multiplication by `ℓ > 1`. -/
theorem lt_exp_mul {E : R → R} (hElin : ∀ x : R, 1 + x ≤ E x)
    {x ℓ : R} (hx : 0 < x) (hℓ : 1 < ℓ) : x < E (x * ℓ) := by
  have h1 : x < x * ℓ := lt_mul_of_one_lt_right hx hℓ
  have h2 : x * ℓ < 1 + x * ℓ := by linarith
  exact lt_of_lt_of_le (lt_trans h1 h2) (hElin (x * ℓ))

/-- Every exponential homomorphism `E : R → R` with `E 0 = 1`, `E(x + y) = E x * E y`, and
`1 + x ≤ E x` is strictly positive everywhere on `R`. -/
theorem exp_pos_of_ordered {E : R → R} (hE0 : E 0 = 1)
    (hEadd : ∀ x y : R, E (x + y) = E x * E y) (hElin : ∀ x : R, 1 + x ≤ E x) (x : R) :
    0 < E x := by
  rcases le_total 0 x with hx | hx
  · have h1 : (1 : R) ≤ 1 + x := by linarith
    exact lt_of_lt_of_le zero_lt_one (le_trans h1 (hElin x))
  · have hneg : (0 : R) ≤ -x := by linarith
    have hEneg_pos : 0 < E (-x) := by
      have h1 : (1 : R) ≤ 1 + (-x) := by linarith
      exact lt_of_lt_of_le zero_lt_one (le_trans h1 (hElin (-x)))
    have hprod : E x * E (-x) = 1 := by
      rw [← hEadd x (-x), add_neg_cancel, hE0]
    by_contra hle
    push Not at hle
    have hmul_le : E x * E (-x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hEneg_pos.le
    rw [hprod] at hmul_le
    exact not_le_of_gt zero_lt_one hmul_le

/-- Tower separation and consecutive `Z`-exclusion for height-4 ordered exponential towers. -/
theorem ordered_tower_separation_and_consecutive_exclusion
    {Z : Subring R} {E : R → R}
    (hEmono : StrictMono E) (hElin : ∀ x : R, 1 + x ≤ E x)
    {b ℓ : R} (hb3 : 3 < b) (hbZ : b ∉ Z) (hℓ1 : 1 < ℓ) (hEℓ : E ℓ = b)
    (hStep : ∀ z : R, z ∈ Z → 1 ≤ z → E (z * ℓ) ∈ Z → b ∈ Z) :
    let w₂ := E (b * ℓ)
    let w₃ := E (w₂ * ℓ)
    let w₄ := E (w₃ * ℓ)
    b < w₂ ∧ w₂ < w₃ ∧ w₃ < w₄ ∧ ¬ (w₂ ∈ Z ∧ w₃ ∈ Z) ∧ ¬ (w₃ ∈ Z ∧ w₄ ∈ Z) := by
  dsimp only
  have hb_gt1 : (1 : R) < b := by linarith
  have hb_pos : (0 : R) < b := by linarith
  have hℓ_pos : (0 : R) < ℓ := by linarith
  have hbw2 : b < E (b * ℓ) := by
    calc b = E ℓ := hEℓ.symm
      _ < E (b * ℓ) := hEmono (lt_mul_of_one_lt_left hℓ_pos hb_gt1)
  have hw2_pos : 0 < E (b * ℓ) := lt_trans hb_pos hbw2
  have hw2_ge1 : (1 : R) ≤ E (b * ℓ) := (lt_trans hb_gt1 hbw2).le
  have hw2w3 : E (b * ℓ) < E (E (b * ℓ) * ℓ) := lt_exp_mul hElin hw2_pos hℓ1
  have hw3_pos : 0 < E (E (b * ℓ) * ℓ) := lt_trans hw2_pos hw2w3
  have hw3_ge1 : (1 : R) ≤ E (E (b * ℓ) * ℓ) := le_trans hw2_ge1 hw2w3.le
  have hw3w4 : E (E (b * ℓ) * ℓ) < E (E (E (b * ℓ) * ℓ) * ℓ) :=
    lt_exp_mul hElin hw3_pos hℓ1
  refine ⟨hbw2, hw2w3, hw3w4, ?_, ?_⟩
  · rintro ⟨hw2Z, hw3Z⟩
    exact hbZ (hStep (E (b * ℓ)) hw2Z hw2_ge1 hw3Z)
  · rintro ⟨hw3Z, hw4Z⟩
    exact hbZ (hStep (E (E (b * ℓ) * ℓ)) hw3Z hw3_ge1 hw4Z)

end OrderedExponentialTower

/-- Exact proof of the frozen Round 4 Track IV Gold target `PiTower.FrozenRound4.T_R4_1c`. -/
theorem r4_1c : PiTower.FrozenRound4.T_R4_1c := by
  intro R _ _ _ Z E hZ _ _ hEmono hElin
  refine ⟨intCast_mem_subring Z, ?_, archimedean_iff_integerPart_eq_intCast hZ, ?_⟩
  · intro z hz hz_pos
    exact one_le_of_mem_of_pos hZ hz hz_pos
  · intro b ℓ hb3 _ hbZ hℓ1 hEℓ hStep
    exact ordered_tower_separation_and_consecutive_exclusion hEmono hElin hb3 hbZ hℓ1 hEℓ hStep

end PiTower.OrderedExpBarrier
