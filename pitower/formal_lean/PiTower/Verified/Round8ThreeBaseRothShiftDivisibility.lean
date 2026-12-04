import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Minpoly.Field
import PiTower.Verified.Round8DysonGelfondApproximation
import PiTower.Verified.Round8RidoutTwoSidedCore
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8RothSlabIndex
import PiTower.Verified.Round8RothTheorem

/-
# Three-Base Roth Shift Divisibility and One-Centered Vanishing Criterion

This module proves:
- `intShiftOne`: integer coordinate shift `X h ↦ X h + 1`.
- `rothShift_intShiftOne_sub`: compatibility of `intShiftOne` with `rothShift` at center `1`.
- `rothShift_three_base_divisibility`: three-base denominator/numerator clearing extracting
  `a ^ A * b ^ B * g ^ G` when `x + y = z` and `x, y, z` carry `g, a, b` prime-power factors.
- `abs_rothShift_one_center_le`: Taylor upper bound at center `1` in terms of `x / z`.
- `rothShift_three_base_eq_zero_criterion`: combined vanishing criterion when the upper bound
  falls strictly below `a ^ A * b ^ B * g ^ G`.
- `three_centre_auxiliary_of_slab_index`: existence of the three-centre auxiliary polynomial.
- O3 necessity and evaluation controls.
-/

namespace PiTower.Round8ThreeBaseRothShiftDivisibility

noncomputable section

open PiTower.Round8RothLemmaBivariate (rothShift RothIndexGE rothShift_eq_mvShift_map)
open PiTower.Round8DysonGelfondApproximation (rothShift_coeff_eq_sum
  rothShift_eq_mvShift_rothShift degreeOf_rothShift_le)
open PiTower.Round8RidoutTwoSidedCore (rothShift_two_sided_divisibility)
open PiTower.Round8RothSlabIndex (roth_slab_index_two_sided)
open PiTower.Round8RothTheorem (support_card_le_two_pow_sum abs_rothShift_diag_coeff_le)

/- Section 1: Integer Shift by One and Compatibility with `rothShift` -/

/-- Shift an integer multivariate polynomial by `1` in every coordinate. -/
noncomputable def intShiftOne {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : MvPolynomial (Fin m) ℤ :=
  MvPolynomial.aeval (fun h : Fin m => MvPolynomial.X h + 1) P

/-- Compatibility of `intShiftOne` with `rothShift` at `1` and shifted evaluation points. -/
theorem rothShift_intShiftOne_sub :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ) (x : Fin n → ℝ),
      MvPolynomial.map (Int.castRingHom ℝ) (intShiftOne P) = rothShift P (fun _ => 1) ∧
      rothShift P x = rothShift (intShiftOne P) (fun h => x h - 1) := by
  intro n P x
  have hmap : MvPolynomial.map (Int.castRingHom ℝ) (intShiftOne P) = rothShift P (fun _ => 1) := by
    unfold intShiftOne rothShift
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.aeval_X, map_add, map_one, MvPolynomial.map_X, hp]
  refine ⟨hmap, ?_⟩
  rw [rothShift_eq_mvShift_rothShift P (fun _ => 1) x, ← hmap, ← rothShift_eq_mvShift_map]

/- Section 2: Degree and Coefficient Bounds for `intShiftOne` -/

private lemma degreeOf_intShiftOne_le {n : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (r : Fin n → ℕ) (hdeg : ∀ h, P.degreeOf h ≤ r h) (h : Fin n) :
    (intShiftOne P).degreeOf h ≤ r h := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro s hs
  have hs_map : s ∈ (MvPolynomial.map (Int.castRingHom ℝ) (intShiftOne P)).support := by
    rwa [MvPolynomial.support_map_of_injective _ Int.cast_injective]
  rw [(rothShift_intShiftOne_sub n P (fun _ => 0)).1] at hs_map
  exact le_trans (MvPolynomial.monomial_le_degreeOf h hs_map)
    (le_trans (degreeOf_rothShift_le P (fun _ => 1) h) (hdeg h))

private lemma abs_coeff_intShiftOne_le {n B_c : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (r : Fin n → ℕ) (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hB : ∀ j, |P.coeff j| ≤ (B_c : ℤ) ^ (∑ h, r h)) (s : Fin n →₀ ℕ) :
    |((intShiftOne P).coeff s : ℝ)| ≤ (4 * (B_c : ℝ)) ^ (∑ h, r h) := by
  have hcoeff : ((intShiftOne P).coeff s : ℝ) = (rothShift P (fun _ => 1)).coeff s := by
    rw [← (rothShift_intShiftOne_sub n P (fun _ => 0)).1, MvPolynomial.coeff_map, eq_intCast]
  rw [hcoeff]
  have h1 := abs_rothShift_diag_coeff_le hdeg hB (le_refl (1 : ℝ)) (by norm_num : |(1 : ℝ)| ≤ 1) s
  simpa using h1

/- Section 3: Three-Base Roth Shift Divisibility -/

/-- Three-base divisibility for `rothShift P (y / z)` when `x + y = z` and `x, y, z` carry
the power factors `g ^ f`, `a ^ l`, `b ^ k`, with `g` coprime to `a` and to `b`. -/
theorem rothShift_three_base_divisibility :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ) (r f l k u_x u_y u_z x y z : Fin n → ℕ)
      (a b g A B G : ℕ),
      1 ≤ a → 1 ≤ b → 1 ≤ g →
      Nat.Coprime a g → Nat.Coprime b g →
      (∀ h, 1 ≤ z h) → (∀ h, x h + y h = z h) →
      (∀ h, x h = u_x h * g ^ f h) → (∀ h, y h = u_y h * a ^ l h) → (∀ h, z h = u_z h * b ^ k h) →
      (∀ h, P.degreeOf h ≤ r h) →
      ∀ i : Fin n →₀ ℕ,
        (∀ j ∈ P.support, A ≤ ∑ h, l h * (j h - i h)) →
        (∀ j ∈ P.support, B ≤ ∑ h, k h * (r h - j h)) →
        (∀ s ∈ (intShiftOne P).support, G ≤ ∑ h, f h * (s h - i h)) →
        ∃ W : ℤ, (W : ℝ) * ((a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G) =
          (∏ h, (z h : ℝ) ^ r h) * (rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i := by
  intro n P r f l k u_x u_y u_z x y z a b g A B G ha hb hg hag hbg hz_pos hxyz hx hy hz
    hdeg i hA hB hG
  have hu_z : ∀ h, 1 ≤ u_z h := by
    intro h
    by_contra hlt
    have h0 : u_z h = 0 := by omega
    have hz0 : z h = 0 := by rw [hz h, h0, zero_mul]
    have := hz_pos h
    omega
  obtain ⟨W₁, hW₁⟩ := rothShift_two_sided_divisibility n P r k l (fun h => (u_y h : ℤ)) u_z
    a b A B ha hb hu_z hdeg i hA hB
  have h_eq₁ : (W₁ : ℝ) * ((a : ℝ) ^ A * (b : ℝ) ^ B) =
      (∏ h, (z h : ℝ) ^ r h) * (rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i := by
    have hy_cast : ∀ h, ((u_y h : ℤ) : ℝ) * (a : ℝ) ^ l h = (y h : ℝ) := fun h => by
      exact_mod_cast (hy h).symm
    have hz_cast : ∀ h, (u_z h : ℝ) * (b : ℝ) ^ k h = (z h : ℝ) := fun h => by
      exact_mod_cast (hz h).symm
    have h_fn_eq : (fun h => ((u_y h : ℤ) : ℝ) * (a : ℝ) ^ l h / ((u_z h : ℝ) * (b : ℝ) ^ k h)) =
        fun h => (y h : ℝ) / (z h : ℝ) := by
      funext h
      rw [hy_cast h, hz_cast h]
    have h_prod_eq : (∏ h, ((u_z h : ℝ) * (b : ℝ) ^ k h) ^ r h) = ∏ h, (z h : ℝ) ^ r h :=
      Finset.prod_congr rfl fun h _ => by rw [hz_cast h]
    rw [h_fn_eq, h_prod_eq] at hW₁
    exact hW₁
  have hdeg_shift : ∀ h, (intShiftOne P).degreeOf h ≤ r h := degreeOf_intShiftOne_le P r hdeg
  let uxZ : Fin n → ℤ := fun h => -(u_x h : ℤ)
  obtain ⟨W₂, hW₂⟩ := rothShift_two_sided_divisibility n (intShiftOne P) r (fun _ => 0) f
    uxZ z g 1 G 0 hg (le_refl 1) hz_pos hdeg_shift i hG (fun _ _ => Nat.zero_le _)
  have h_eq₂ : (W₂ : ℝ) * (g : ℝ) ^ G =
      (∏ h, (z h : ℝ) ^ r h) * (rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i := by
    have hshift_sub := (rothShift_intShiftOne_sub n P (fun h => (y h : ℝ) / (z h : ℝ))).2
    have harg : (fun h => ((uxZ h : ℝ) * (g : ℝ) ^ f h) / ((z h : ℝ) * ((1 : ℕ) : ℝ) ^ 0)) =
        (fun h => (y h : ℝ) / (z h : ℝ) - 1) := by
      funext h
      have hxz_pos : (z h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hz_pos h; omega)
      have hx_cast : (u_x h : ℝ) * (g : ℝ) ^ f h = (x h : ℝ) := by exact_mod_cast (hx h).symm
      have hxyz_cast : (x h : ℝ) + (y h : ℝ) = (z h : ℝ) := by exact_mod_cast hxyz h
      have hux_cast : (uxZ h : ℝ) * (g : ℝ) ^ f h = -((x h : ℝ)) := by
        dsimp [uxZ]
        rw [Int.cast_neg, Int.cast_natCast, neg_mul, hx_cast]
      rw [hux_cast, Nat.cast_one, one_pow, mul_one]
      field_simp [hxz_pos]
      linarith
    rw [harg] at hW₂
    simp only [Nat.cast_one, pow_zero, mul_one] at hW₂
    rwa [← hshift_sub] at hW₂
  have h_int : W₁ * ((a : ℤ) ^ A * (b : ℤ) ^ B) = W₂ * (g : ℤ) ^ G := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [h_eq₁, h_eq₂]
  have hcop_nat : Nat.Coprime (a ^ A * b ^ B) (g ^ G) :=
    ((hag.pow_left A).mul_left (hbg.pow_left B)).pow_right G
  have hcop_int : IsCoprime ((a : ℤ) ^ A * (b : ℤ) ^ B) ((g : ℤ) ^ G) := by
    exact_mod_cast hcop_nat.isCoprime
  have hdvd : (g : ℤ) ^ G ∣ W₁ := by
    refine hcop_int.symm.dvd_of_dvd_mul_right ?_
    rw [h_int]
    exact dvd_mul_left _ _
  obtain ⟨W, hW⟩ := hdvd
  refine ⟨W, ?_⟩
  have hW_real : (W₁ : ℝ) = (g : ℝ) ^ G * (W : ℝ) := by exact_mod_cast hW
  calc (W : ℝ) * ((a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G)
      = ((g : ℝ) ^ G * (W : ℝ)) * ((a : ℝ) ^ A * (b : ℝ) ^ B) := by ring
    _ = (W₁ : ℝ) * ((a : ℝ) ^ A * (b : ℝ) ^ B) := by rw [← hW_real]
    _ = (∏ h, (z h : ℝ) ^ r h) * (rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i := h_eq₁

/- Section 4: Taylor Upper Bound at Center `1` and Vanishing Criterion -/

/-- Quantitative Taylor upper bound for `(∏ h, z h ^ r h) * (rothShift P (y / z)).coeff i`
via expansion around center `1`. -/
theorem abs_rothShift_one_center_le :
    ∀ (n B_c : ℕ) (P : MvPolynomial (Fin n) ℤ) (r x y z : Fin n → ℕ) (θ E : ℝ),
      0 ≤ E → (∀ h, 1 ≤ z h) → (∀ h, x h + y h = z h) →
      (∀ h, P.degreeOf h ≤ r h) →
      (∀ j, |P.coeff j| ≤ (B_c : ℤ) ^ (∑ h, r h)) →
      RothIndexGE P (fun _ => 1) r θ →
      ∀ i : Fin n →₀ ℕ,
        (∀ s : Fin n →₀ ℕ, (∀ h, s h ≤ r h) → θ ≤ (∑ h, (s h : ℝ) / (r h : ℝ)) →
          (∏ h, ((x h : ℝ) / (z h : ℝ)) ^ (s h - i h)) ≤ E) →
        |(∏ h, (z h : ℝ) ^ r h) * (rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i| ≤
          (16 * (B_c : ℝ)) ^ (∑ h, r h) * (∏ h, (z h : ℝ) ^ r h) * E := by
  intro n B_c P r x y z θ E hE hz_pos hxyz hdeg hB hRoth i hE_bound
  let R : ℕ := ∑ h : Fin n, r h
  let Z : ℝ := ∏ h : Fin n, (z h : ℝ) ^ r h
  have hZ_nonneg : 0 ≤ Z := Finset.prod_nonneg fun h _ => by positivity
  have hdeg_shift : ∀ h, (intShiftOne P).degreeOf h ≤ r h := degreeOf_intShiftOne_le P r hdeg
  have hshift_coeff : (rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i =
      ∑ s ∈ (intShiftOne P).support,
        (∏ h, ((Nat.choose (s h) (i h) : ℝ) * ((y h : ℝ) / (z h : ℝ) - 1) ^ (s h - i h))) *
          ((intShiftOne P).coeff s : ℝ) := by
    rw [(rothShift_intShiftOne_sub n P (fun h => (y h : ℝ) / (z h : ℝ))).2, rothShift_coeff_eq_sum]
  have hterm : ∀ s ∈ (intShiftOne P).support,
      |(∏ h, ((Nat.choose (s h) (i h) : ℝ) * ((y h : ℝ) / (z h : ℝ) - 1) ^ (s h - i h))) *
        ((intShiftOne P).coeff s : ℝ)| ≤ (8 * (B_c : ℝ)) ^ R * E := by
    intro s hs
    have hs_le : ∀ h, s h ≤ r h := fun h =>
      le_trans (MvPolynomial.monomial_le_degreeOf h hs) (hdeg_shift h)
    have hs_ne : (rothShift P (fun _ => 1)).coeff s ≠ 0 := by
      rw [← (rothShift_intShiftOne_sub n P (fun _ => 0)).1, MvPolynomial.coeff_map, eq_intCast]
      exact Int.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hs)
    have hθ_le : θ ≤ ∑ h, (s h : ℝ) / (r h : ℝ) := by
      by_contra hlt
      exact hs_ne (hRoth s (lt_of_not_ge hlt))
    have hE_s : (∏ h, ((x h : ℝ) / (z h : ℝ)) ^ (s h - i h)) ≤ E := hE_bound s hs_le hθ_le
    have hchoose_prod : (∏ h : Fin n, (Nat.choose (s h) (i h) : ℝ)) ≤ (2 : ℝ) ^ R := by
      calc ∏ h : Fin n, (Nat.choose (s h) (i h) : ℝ)
          ≤ ∏ h : Fin n, (2 : ℝ) ^ r h := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun h _ => ?_
            exact_mod_cast (Nat.choose_le_two_pow (s h) (i h)).trans
              (Nat.pow_le_pow_right (by omega) (hs_le h))
        _ = (2 : ℝ) ^ R := Finset.prod_pow_eq_pow_sum Finset.univ r 2
    have hpow_abs : |∏ h : Fin n, ((y h : ℝ) / (z h : ℝ) - 1) ^ (s h - i h)| =
        ∏ h : Fin n, ((x h : ℝ) / (z h : ℝ)) ^ (s h - i h) := by
      rw [Finset.abs_prod]
      refine Finset.prod_congr rfl fun h _ => ?_
      have hsub : (y h : ℝ) / (z h : ℝ) - 1 = -((x h : ℝ) / (z h : ℝ)) := by
        have hxz_pos : (z h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hz_pos h; omega)
        have hxyz_cast : (x h : ℝ) + (y h : ℝ) = (z h : ℝ) := by exact_mod_cast hxyz h
        field_simp [hxz_pos]
        linarith
      rw [hsub, abs_pow, abs_neg, abs_of_nonneg (by positivity)]
    have hprod_split :
        |∏ h : Fin n, ((Nat.choose (s h) (i h) : ℝ) * ((y h : ℝ) / (z h : ℝ) - 1) ^ (s h - i h))| =
          (∏ h : Fin n, (Nat.choose (s h) (i h) : ℝ)) *
            |∏ h : Fin n, ((y h : ℝ) / (z h : ℝ) - 1) ^ (s h - i h)| := by
      rw [Finset.prod_mul_distrib, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
    have hcoeff_le : |((intShiftOne P).coeff s : ℝ)| ≤ (4 * (B_c : ℝ)) ^ R :=
      abs_coeff_intShiftOne_le P r hdeg hB s
    rw [abs_mul, hprod_split, hpow_abs]
    calc (∏ h : Fin n, (Nat.choose (s h) (i h) : ℝ)) *
          (∏ h : Fin n, ((x h : ℝ) / (z h : ℝ)) ^ (s h - i h)) * |((intShiftOne P).coeff s : ℝ)|
        ≤ ((2 : ℝ) ^ R * E) * (4 * (B_c : ℝ)) ^ R := by
          refine mul_le_mul (mul_le_mul hchoose_prod hE_s
            (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
            hcoeff_le (abs_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ R * (4 * (B_c : ℝ)) ^ R) * E := by ring
      _ = (8 * (B_c : ℝ)) ^ R * E := by
          rw [← mul_pow]
          congr 1
          ring
  have hcard : ((intShiftOne P).support.card : ℝ) ≤ (2 : ℝ) ^ R := by
    exact_mod_cast support_card_le_two_pow_sum (intShiftOne P) r hdeg_shift
  have hcoeff_bound : |(rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i| ≤
      (16 * (B_c : ℝ)) ^ R * E := by
    rw [hshift_coeff]
    calc |∑ s ∈ (intShiftOne P).support,
          (∏ h, ((Nat.choose (s h) (i h) : ℝ) * ((y h : ℝ) / (z h : ℝ) - 1) ^ (s h - i h))) *
            ((intShiftOne P).coeff s : ℝ)|
        ≤ ∑ s ∈ (intShiftOne P).support,
            |(∏ h, ((Nat.choose (s h) (i h) : ℝ) * ((y h : ℝ) / (z h : ℝ) - 1) ^ (s h - i h))) *
              ((intShiftOne P).coeff s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ (intShiftOne P).support, (8 * (B_c : ℝ)) ^ R * E := Finset.sum_le_sum hterm
      _ = ((intShiftOne P).support.card : ℝ) * ((8 * (B_c : ℝ)) ^ R * E) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ R * ((8 * (B_c : ℝ)) ^ R * E) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (16 * (B_c : ℝ)) ^ R * E := by
          rw [← mul_assoc, ← mul_pow]
          congr 2
          ring
  rw [abs_mul, abs_of_nonneg hZ_nonneg]
  calc Z * |(rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i|
      ≤ Z * ((16 * (B_c : ℝ)) ^ R * E) := mul_le_mul_of_nonneg_left hcoeff_bound hZ_nonneg
    _ = (16 * (B_c : ℝ)) ^ R * Z * E := by ring

/-- Combined vanishing criterion when the three-base divisibility denominator exceeds the
one-centered Taylor upper bound. -/
theorem rothShift_three_base_eq_zero_criterion :
    ∀ (n B_c : ℕ) (P : MvPolynomial (Fin n) ℤ) (r f l k u_x u_y u_z x y z : Fin n → ℕ)
      (a b g A B G : ℕ) (θ E : ℝ),
      0 ≤ E → 1 ≤ a → 1 ≤ b → 1 ≤ g →
      Nat.Coprime a g → Nat.Coprime b g →
      (∀ h, 1 ≤ z h) → (∀ h, x h + y h = z h) →
      (∀ h, x h = u_x h * g ^ f h) → (∀ h, y h = u_y h * a ^ l h) → (∀ h, z h = u_z h * b ^ k h) →
      (∀ h, P.degreeOf h ≤ r h) →
      (∀ j, |P.coeff j| ≤ (B_c : ℤ) ^ (∑ h, r h)) →
      RothIndexGE P (fun _ => 1) r θ →
      ∀ i : Fin n →₀ ℕ,
        (∀ j ∈ P.support, A ≤ ∑ h, l h * (j h - i h)) →
        (∀ j ∈ P.support, B ≤ ∑ h, k h * (r h - j h)) →
        (∀ s ∈ (intShiftOne P).support, G ≤ ∑ h, f h * (s h - i h)) →
        (∀ s : Fin n →₀ ℕ, (∀ h, s h ≤ r h) → θ ≤ (∑ h, (s h : ℝ) / (r h : ℝ)) →
          (∏ h, ((x h : ℝ) / (z h : ℝ)) ^ (s h - i h)) ≤ E) →
        (16 * (B_c : ℝ)) ^ (∑ h, r h) * (∏ h, (z h : ℝ) ^ r h) * E < (a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G →
        (rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i = 0 := by
  intro n B_c P r f l k u_x u_y u_z x y z a b g A B G θ E hE ha hb hg hag hbg
    hz_pos hxyz hx hy hz hdeg hB hRoth i hA hB_exp hG hE_bound hlt
  obtain ⟨W, hW⟩ := rothShift_three_base_divisibility n P r f l k u_x u_y u_z x y z a b g A B G
    ha hb hg hag hbg hz_pos hxyz hx hy hz hdeg i hA hB_exp hG
  have habs := abs_rothShift_one_center_le n B_c P r x y z θ E hE hz_pos hxyz hdeg hB hRoth i hE_bound
  have hD_pos : 0 < (a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G := by positivity
  have hW_abs_lt : |(W : ℝ)| < 1 := by
    have hmul_lt : |(W : ℝ)| * ((a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G) <
        1 * ((a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G) := by
      calc |(W : ℝ)| * ((a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G)
          = |(W : ℝ) * ((a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G)| := by
            rw [abs_mul, abs_of_pos hD_pos]
        _ = |(∏ h, (z h : ℝ) ^ r h) * (rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i| := by
            rw [hW]
        _ ≤ (16 * (B_c : ℝ)) ^ (∑ h, r h) * (∏ h, (z h : ℝ) ^ r h) * E := habs
        _ < (a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G := hlt
        _ = 1 * ((a : ℝ) ^ A * (b : ℝ) ^ B * (g : ℝ) ^ G) := by ring
    exact lt_of_mul_lt_mul_right hmul_lt hD_pos.le
  have hW_int_lt : |W| < 1 := by exact_mod_cast hW_abs_lt
  have hW0 : W = 0 := Int.abs_lt_one_iff.mp hW_int_lt
  have hprod0 : (∏ h, (z h : ℝ) ^ r h) * (rothShift P (fun h => (y h : ℝ) / (z h : ℝ))).coeff i = 0 := by
    rw [← hW, hW0, Int.cast_zero, zero_mul]
  have hZ_pos : 0 < ∏ h : Fin n, (z h : ℝ) ^ r h :=
    Finset.prod_pos fun h _ => pow_pos (Nat.cast_pos.mpr (hz_pos h)) (r h)
  exact (mul_eq_zero.mp hprod0).resolve_left hZ_pos.ne'

/- Section 5: Three-Centre Auxiliary Polynomial and O3 Controls -/

/-- The auxiliary polynomial for the three centres `0`, `1`, `∞`: the two-sided slab index theorem
at the rational point `1`. -/
theorem three_centre_auxiliary_of_slab_index :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ m : ℕ, 16 * Real.log 8 ≤ ε ^ 2 * (m : ℝ) →
      ∀ r : Fin m → ℕ, (∀ h, 1 ≤ r h) → ∃ P : MvPolynomial (Fin m) ℤ, P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧
        (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h)) ∧
        (∀ j ∈ P.support, (m : ℝ) / 2 * (1 - ε) ≤ (∑ h, (j h : ℝ) / (r h : ℝ)) ∧
          (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)) ∧
        RothIndexGE P (fun _ => 1) r ((m : ℝ) / 2 * (1 - ε)) := by
  have hdeg : (minpoly ℚ (1 : ℝ)).natDegree = 1 := by
    rw [minpoly.one]
    exact Polynomial.natDegree_X_sub_C 1
  obtain ⟨B, hB, h⟩ := roth_slab_index_two_sided 1 isAlgebraic_one
  refine ⟨B, hB, fun ε hε hε1 m hm r hr => h ε hε hε1 m ?_ r hr⟩
  rw [hdeg]
  simpa using hm

/-- O3 control: the exponent `G` must be bounded on the support of the shifted polynomial. For
`P = X₀` the shift `X₀ + 1` has a constant term, and with the coprime bases `a = 2`, `g = 3`
(`x = 3`, `y = 2`, `z = 5`) the product `2 ^ 1 * 3 ^ 1` does not divide `5 * (2 / 5)`. -/
theorem o3_three_base_div_needs_shift_support_bound :
    ¬ ∃ W : ℤ, (W : ℝ) * ((2 : ℝ) ^ 1 * (1 : ℝ) ^ 0 * (3 : ℝ) ^ 1) =
      (5 : ℝ) ^ 1 * (rothShift (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) (fun _ => (2 : ℝ) / (5 : ℝ))).coeff 0 := by
  rintro ⟨W, hW⟩
  have hcoeff : (rothShift (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) (fun _ => (2 : ℝ) / (5 : ℝ))).coeff 0 =
      (2 : ℝ) / 5 := by
    simp [rothShift]
  rw [hcoeff] at hW
  have hW_int : W * 6 = 2 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  omega

/-- O3 exact evaluation control: Catalan pair `(x, y, z) = (1, 8, 9)` on `X₀ * (X₀ - 1)`. -/
theorem o3_catalan_shift_eval :
    (9 : ℝ) ^ 2 * (rothShift (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) : MvPolynomial (Fin 1) ℤ) (fun _ => (8 : ℝ) / (9 : ℝ))).coeff 0 = -8 := by
  have hcoeff : (rothShift (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) : MvPolynomial (Fin 1) ℤ) (fun _ => (8 : ℝ) / (9 : ℝ))).coeff 0 =
      ((8 : ℝ) / (9 : ℝ)) * ((8 : ℝ) / (9 : ℝ) - 1) := by
    change MvPolynomial.constantCoeff (rothShift (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) : MvPolynomial (Fin 1) ℤ) (fun _ => (8 : ℝ) / (9 : ℝ))) = _
    simp [rothShift]
  rw [hcoeff]
  norm_num

end

end PiTower.Round8ThreeBaseRothShiftDivisibility
