import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8ThueApproximation
import PiTower.Verified.SiegelAndSubharmonicBounds

/-
# Dyson-Gelfond Approximation Theorem

This module proves the Dyson-Gelfond (1947) irrationality exponent bound
`mu(alpha) <= sqrt(2 * d)` for real algebraic numbers `alpha` of degree `d >= 2`.
It establishes:
- `exists_bivariate_roth_aux_poly`: Siegel auxiliary bivariate integer polynomial
  vanishing to normalized index at least `t` at `(alpha, alpha)` whenever `d * t^2 < 2`.
- `dyson_gelfond_not_liouvilleWith`: `¬ LiouvilleWith mu alpha` for `sqrt(2 * d) < mu`,
  combining the auxiliary polynomial, rational Taylor vanishing, and `roth_lemma_bivariate`.
- `rothShift_coeff_shift_eq`: general `m`-variable Taylor shift coefficient composition
  formula for downstream multivariate Roth reductions.
- Two O3 controls: sharpness at `sqrt 2` (`d = 2`) and the transcendental `liouvilleNumber 2`.
-/

namespace PiTower.Staging.W17B1DysonGelfondSqrtTwoD

open PiTower.Round8RothLemmaBivariate
open scoped Polynomial

/- Section 1: Multivariate Shift Composition and Taylor Coefficient Formula -/

private lemma mvShift_comp {m : ℕ} {R : Type*} [CommRing R] (x z : Fin m → R)
    (Q : MvPolynomial (Fin m) R) :
    mvShift z (mvShift x Q) = mvShift (fun h => x h + z h) Q := by
  unfold mvShift
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, hp]
    ring

private lemma mvShift_zero {m : ℕ} {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin m) R) :
    mvShift (fun _ => (0 : R)) Q = Q := by
  unfold mvShift
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.C_0, add_zero, hp]

private lemma rothShift_eq_mvShift_rothShift {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (x y : Fin m → ℝ) :
    rothShift P y = mvShift (fun h => y h - x h) (rothShift P x) := by
  rw [rothShift_eq_mvShift_map, rothShift_eq_mvShift_map, mvShift_comp]
  exact congrArg (fun z => mvShift z _) (funext fun h => by ring)

private lemma rothShift_zero_eq_map {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    rothShift P (fun _ => 0) = MvPolynomial.map (Int.castRingHom ℝ) P := by
  rw [rothShift_eq_mvShift_map, mvShift_zero]

private lemma coeff_prod_X_add_C_pow {m : ℕ} {R : Type*} [CommRing R]
    (s : Finset (Fin m)) (j : Fin m →₀ ℕ) (z : Fin m → R) (i : Fin m →₀ ℕ) :
    (∏ h ∈ s, (MvPolynomial.X h + MvPolynomial.C (z h)) ^ (j h)).coeff i =
      if (∀ h ∉ s, i h = 0) then
        ∏ h ∈ s, ((Nat.choose (j h) (i h) : R) * (z h) ^ (j h - i h))
      else 0 := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_const]
    have hcoeff : (1 : MvPolynomial (Fin m) R).coeff i = if (0 : Fin m →₀ ℕ) = i then 1 else 0 := by
      rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    rw [hcoeff]
    have heq : (0 : Fin m →₀ ℕ) = i ↔ ∀ h : Fin m, i h = 0 := by
      constructor
      · intro h0 h; rw [← h0]; rfl
      · intro h; ext t; simp [h t]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (heq.mp h1))
    · exact False.elim (h1 (heq.mpr h2))
    · rfl
  | @insert h₀ s hh₀ ih =>
    rw [Finset.prod_insert hh₀]
    let c : ℕ → R := fun k => (Nat.choose (j h₀) k : R) * (z h₀) ^ (j h₀ - k)
    let F : MvPolynomial (Fin m) R := ∏ h ∈ s, (MvPolynomial.X h + MvPolynomial.C (z h)) ^ (j h)
    have hpow : (MvPolynomial.X h₀ + MvPolynomial.C (z h₀)) ^ (j h₀) =
        ∑ k ∈ Finset.range (j h₀ + 1), MvPolynomial.monomial (Finsupp.single h₀ k) (c k) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_pow, show ((Nat.choose (j h₀) k : MvPolynomial (Fin m) R)) =
          MvPolynomial.C (Nat.choose (j h₀) k : R) from by simp,
        MvPolynomial.X_pow_eq_monomial, mul_assoc, ← MvPolynomial.C_mul,
        mul_comm (MvPolynomial.monomial _ _), MvPolynomial.C_mul_monomial, mul_one]
      dsimp [c]
      ring_nf
    rw [hpow, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hterm : ∀ k ∈ Finset.range (j h₀ + 1),
        (MvPolynomial.monomial (Finsupp.single h₀ k) (c k) * F).coeff i =
          if k = i h₀ ∧ ∀ h ∉ insert h₀ s, i h = 0 then
            c (i h₀) * ∏ h ∈ s, ((Nat.choose (j h) (i h) : R) * (z h) ^ (j h - i h))
          else 0 := by
      intro k _
      rw [MvPolynomial.coeff_monomial_mul']
      by_cases hle : Finsupp.single h₀ k ≤ i
      · have hki : k ≤ i h₀ := Finsupp.single_le_iff.mp hle
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h hle)), ih (i - Finsupp.single h₀ k)]
        have hcond : (∀ h ∉ s, (i - Finsupp.single h₀ k) h = 0) ↔
            (k = i h₀ ∧ ∀ h ∉ insert h₀ s, i h = 0) := by
          constructor
          · intro hsub
            have h0 := hsub h₀ hh₀
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
            refine ⟨by omega, fun h hnot => ?_⟩
            have hns : h ∉ s := fun hs => hnot (Finset.mem_insert_of_mem hs)
            have hne : h ≠ h₀ := fun heq => hnot (heq ▸ Finset.mem_insert_self h₀ s)
            simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne] using hsub h hns
          · rintro ⟨rfl, hrest⟩ h hns
            by_cases heq : h = h₀
            · subst heq; simp
            · have hnot : h ∉ insert h₀ s := by simp [heq, hns]
              simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne heq, hrest h hnot]
        split_ifs with h1 h2 h2
        · obtain ⟨rfl, _⟩ := hcond.mp h1
          congr 1
          refine Finset.prod_congr rfl fun h hs => ?_
          have hne : h ≠ h₀ := fun heq => hh₀ (heq ▸ hs)
          simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne]
        · exact False.elim (h2 (hcond.mp h1))
        · exact False.elim (h1 (hcond.mpr h2))
        · rw [mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hle h))]
        split_ifs with hcond
        · exfalso; apply hle
          rw [Finsupp.single_le_iff, hcond.1]
        · rfl
    rw [Finset.sum_congr rfl hterm]
    by_cases hrest : ∀ h ∉ insert h₀ s, i h = 0
    · by_cases hle : i h₀ ≤ j h₀
      · have hmem : i h₀ ∈ Finset.range (j h₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        rw [Finset.sum_eq_single (i h₀)]
        · simp only [true_and, Finset.prod_insert hh₀, c]
        · intro k _ hne; simp [hne]
        · intro hnot; exact absurd hmem hnot
      · have hlt : j h₀ < i h₀ := Nat.lt_of_not_ge hle
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h hrest)), Finset.prod_insert hh₀,
          Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
        exact Finset.sum_eq_zero fun k hk => by
          have hk_lt : k < i h₀ :=
            Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hlt
          simp [hk_lt.ne]
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hrest h))]
      exact Finset.sum_eq_zero fun k _ => by simp only [hrest, and_false, ↓reduceIte]

private lemma mvShift_monomial_coeff {m : ℕ} {R : Type*} [CommRing R]
    (z : Fin m → R) (j : Fin m →₀ ℕ) (c : R) (i : Fin m →₀ ℕ) :
    (mvShift z (MvPolynomial.monomial j c)).coeff i =
      (∏ h : Fin m, ((Nat.choose (j h) (i h) : R) * (z h) ^ (j h - i h))) * c := by
  have hmon : MvPolynomial.monomial j c =
      MvPolynomial.C c * ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (j h) := by
    rw [MvPolynomial.monomial_eq]
    congr 1
    change (∏ h ∈ j.support, (MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (j h)) = _
    exact Finset.prod_subset (Finset.subset_univ _) fun h _ hj => by
      simp [Finsupp.notMem_support_iff.mp hj]
  rw [hmon, map_mul, map_prod]
  have hX : (∏ h : Fin m, mvShift z ((MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (j h))) =
      ∏ h : Fin m, (MvPolynomial.X h + MvPolynomial.C (z h)) ^ (j h) := by
    refine Finset.prod_congr rfl fun h _ => ?_
    simp [mvShift]
  rw [hX, show mvShift z (MvPolynomial.C c) = MvPolynomial.C c from by simp [mvShift],
    MvPolynomial.coeff_C_mul, coeff_prod_X_add_C_pow]
  simp only [Finset.mem_univ, not_true_eq_false, false_implies, implies_true, ↓reduceIte]
  rw [mul_comm]

private lemma rothShift_coeff_shift_aux {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (x y : Fin m → ℝ) (i : Fin m →₀ ℕ) :
    (rothShift P y).coeff i =
      ∑ j ∈ (rothShift P x).support,
        (∏ h, ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
          (rothShift P x).coeff j := by
  rw [rothShift_eq_mvShift_rothShift P x y]
  conv_lhs => rw [(rothShift P x).as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mvShift_monomial_coeff (fun h => y h - x h) j ((rothShift P x).coeff j) i

private lemma rothShift_coeff_eq_sum {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (y : Fin m → ℝ) (i : Fin m →₀ ℕ) :
    (rothShift P y).coeff i =
      ∑ j ∈ P.support,
        (∏ h, ((Nat.choose (j h) (i h) : ℝ) * (y h) ^ (j h - i h))) * (P.coeff j : ℝ) := by
  have h := rothShift_coeff_shift_aux P (fun _ => 0) y i
  rw [rothShift_zero_eq_map, MvPolynomial.support_map_of_injective P Int.cast_injective] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sub_zero, MvPolynomial.coeff_map, eq_intCast]

private lemma degreeOf_rothShift_le {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (x : Fin m → ℝ) (h : Fin m) :
    (rothShift P x).degreeOf h ≤ P.degreeOf h := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro i hi
  by_contra hlt
  have hgt : P.degreeOf h < i h := Nat.lt_of_not_ge hlt
  have hzero : (rothShift P x).coeff i = 0 := by
    rw [rothShift_coeff_eq_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j h ≤ P.degreeOf h := MvPolynomial.monomial_le_degreeOf h hj
    have hch : Nat.choose (j h) (i h) = 0 := Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hj_le hgt)
    have hprod : (∏ t : Fin m, ((Nat.choose (j t) (i t) : ℝ) * (x t) ^ (j t - i t))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ h) (by simp [hch])
    rw [hprod, zero_mul]
  exact (MvPolynomial.mem_support_iff.mp hi) hzero

private lemma support_card_le_of_degreeOf_le_ring {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin 2) R) {r0 r1 : ℕ}
    (h0 : Q.degreeOf 0 ≤ r0) (h1 : Q.degreeOf 1 ≤ r1) :
    Q.support.card ≤ (r0 + 1) * (r1 + 1) := by
  let S : Finset (ℕ × ℕ) := Finset.range (r0 + 1) ×ˢ Finset.range (r1 + 1)
  have hinj : Set.InjOn (fun a : Fin 2 →₀ ℕ => (a 0, a 1)) ↑Q.support := fun a _ b _ hab => by
    ext t; fin_cases t
    · exact congr_arg Prod.fst hab
    · exact congr_arg Prod.snd hab
  have hmaps : Set.MapsTo (fun a : Fin 2 →₀ ℕ => (a 0, a 1)) ↑Q.support ↑S := fun a ha => by
    simp [S, Nat.lt_succ_of_le (le_trans (MvPolynomial.monomial_le_degreeOf 0 ha) h0),
      Nat.lt_succ_of_le (le_trans (MvPolynomial.monomial_le_degreeOf 1 ha) h1)]
  simpa [S, Finset.card_product, Finset.card_range] using
    Finset.card_le_card_of_injOn (fun a : Fin 2 →₀ ℕ => (a 0, a 1)) hmaps hinj

/- Section 2: Lattice Point Bound and Bivariate Auxiliary Polynomial Gate -/

private lemma sum_range_cast_real (m : ℕ) :
    ∑ u ∈ Finset.range m, (u : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private lemma triangle_lattice_card_le {r₀ r₁ : ℕ} {t : ℝ}
    (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₀) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((Finset.univ.filter fun u : Fin (r₀ + 1) × Fin (r₁ + 1) =>
      (u.1.val : ℝ) / (r₀ : ℝ) + (u.2.val : ℝ) / (r₁ : ℝ) < t).card : ℝ) ≤
      (t ^ 2 / 2) * (r₀ : ℝ) * (r₁ : ℝ) + 3 * (r₀ : ℝ) := by
  let S : Finset (Fin (r₀ + 1) × Fin (r₁ + 1)) :=
    Finset.univ.filter fun u => (u.1.val : ℝ) / (r₀ : ℝ) + (u.2.val : ℝ) / (r₁ : ℝ) < t
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr hr₁
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr₁ hr)
  let K : ℕ := Nat.floor (t * (r₁ : ℝ))
  have hK_le_r₁ : K ≤ r₁ := Nat.floor_le_of_le (by nlinarith)
  have hfib_sum : S.card = ∑ i₁ : Fin (r₁ + 1), (S.filter fun u => u.2 = i₁).card := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := Prod.snd) (s := S) (t := (Finset.univ : Finset (Fin (r₁ + 1)))) (fun u _ => Finset.mem_univ _)
  have hfib_bd : ∀ i₁ : Fin (r₁ + 1),
      ((S.filter fun u => u.2 = i₁).card : ℝ) ≤
        if i₁.val ≤ K then (t - (i₁.val : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1 else 0 := by
    intro i₁
    by_cases hi₁ : i₁.val ≤ K
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hi₁))]
      let X : ℝ := (t - (i₁.val : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ)
      have hi₁_le_tr : (i₁.val : ℝ) ≤ t * (r₁ : ℝ) :=
        le_trans (Nat.cast_le.mpr hi₁) (Nat.floor_le (by positivity))
      have hX0 : 0 ≤ X := by
        have hsub : 0 ≤ t - (i₁.val : ℝ) / (r₁ : ℝ) := by
          rw [sub_nonneg, div_le_iff₀ hr₁_pos]; exact hi₁_le_tr
        exact mul_nonneg hsub hr₀_pos.le
      have hinj : Set.InjOn (fun u : Fin (r₀ + 1) × Fin (r₁ + 1) => u.1.val)
          ↑(S.filter fun u => u.2 = i₁) := by
        intro u hu v hv huv
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
        ext
        · exact huv
        · exact congr_arg Fin.val (hu.2.trans hv.2.symm)
      have hmaps : Set.MapsTo (fun u : Fin (r₀ + 1) × Fin (r₁ + 1) => u.1.val)
          ↑(S.filter fun u => u.2 = i₁) ↑(Finset.range (Nat.floor X + 1)) := by
        intro u hu
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq, S] at hu
        rw [Finset.mem_coe, Finset.mem_range]
        have hu1_lt : (u.1.val : ℝ) < X := by
          have h1 : (u.1.val : ℝ) / (r₀ : ℝ) < t - (i₁.val : ℝ) / (r₁ : ℝ) := by
            rw [hu.2] at hu; linarith
          exact (div_lt_iff₀ hr₀_pos).mp h1
        have hu1_lt_fl : (u.1.val : ℝ) < ((Nat.floor X + 1 : ℕ) : ℝ) := by
          push_cast; exact hu1_lt.trans (Nat.lt_floor_add_one X)
        exact_mod_cast hu1_lt_fl
      have hcard_le : (S.filter fun u => u.2 = i₁).card ≤ Nat.floor X + 1 := by
        simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
      have hreal : ((S.filter fun u => u.2 = i₁).card : ℝ) ≤ (Nat.floor X : ℝ) + 1 := by
        exact_mod_cast hcard_le
      linarith [Nat.floor_le hX0]
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hi₁ h))]
      have hlt : K + 1 ≤ i₁.val := Nat.lt_of_not_ge hi₁
      have htr_lt : t * (r₁ : ℝ) < (i₁.val : ℝ) :=
        (Nat.lt_floor_add_one (t * (r₁ : ℝ))).trans_le (by exact_mod_cast hlt)
      have hempty : S.filter (fun u => u.2 = i₁) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
        have hnonneg : 0 ≤ (u.1.val : ℝ) / (r₀ : ℝ) := by positivity
        have hlt_t : t < (i₁.val : ℝ) / (r₁ : ℝ) := (lt_div_iff₀ hr₁_pos).mpr htr_lt
        rw [heq] at hu
        linarith
      simp [hempty]
  have hsum_cast : (S.card : ℝ) ≤
      ∑ i₁ : Fin (r₁ + 1), if i₁.val ≤ K then (t - (i₁.val : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1 else 0 := by
    rw [hfib_sum]; push_cast
    exact Finset.sum_le_sum fun i₁ _ => hfib_bd i₁
  have hsum_range :
      (∑ i₁ : Fin (r₁ + 1),
        if i₁.val ≤ K then (t - (i₁.val : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1 else 0) =
      ∑ k ∈ Finset.range (K + 1), ((t - (k : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k => if k ≤ K then (t - (k : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1 else 0) (r₁ + 1)]
    have hsplit :
        ∑ k ∈ Finset.range (K + 1),
            (if k ≤ K then (t - (k : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1 else 0) =
          ∑ k ∈ Finset.range (r₁ + 1),
            (if k ≤ K then (t - (k : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1 else 0) :=
      Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hK_le_r₁)) fun k _ hk => by
        rw [Finset.mem_range] at hk
        exact ite_eq_right_iff.mpr fun h => False.elim (hk (Nat.lt_succ_of_le h))
    rw [← hsplit]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [Nat.lt_succ_iff.mp hk]
  have hsum_eval :
      ∑ k ∈ Finset.range (K + 1), ((t - (k : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1) =
        ((r₀ : ℝ) / (2 * (r₁ : ℝ))) * (2 * ((K : ℝ) + 1) * (t * (r₁ : ℝ) - (K : ℝ) / 2)) +
          ((K : ℝ) + 1) := by
    have hsub :
        ∑ k ∈ Finset.range (K + 1), ((t - (k : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1) =
          (∑ _k ∈ Finset.range (K + 1), (t * (r₀ : ℝ) + 1)) -
            ((r₀ : ℝ) / (r₁ : ℝ)) * ∑ k ∈ Finset.range (K + 1), (k : ℝ) := by
      have hterm : ∀ k : ℕ, (t - (k : ℝ) / (r₁ : ℝ)) * (r₀ : ℝ) + 1 =
          (t * (r₀ : ℝ) + 1) - ((r₀ : ℝ) / (r₁ : ℝ)) * (k : ℝ) := fun k => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_cast_real]
    have hr₁_ne : (r₁ : ℝ) ≠ 0 := hr₁_pos.ne'
    push_cast
    field_simp [hr₁_ne]
    ring
  have hK_le_x : (K : ℝ) ≤ t * (r₁ : ℝ) := Nat.floor_le (by positivity)
  have hx_lt_K1 : t * (r₁ : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hquad : 2 * ((K : ℝ) + 1) * (t * (r₁ : ℝ) - (K : ℝ) / 2) ≤
      (t * (r₁ : ℝ)) ^ 2 + t * (r₁ : ℝ) + 1 := by
    nlinarith [sq_nonneg (t * (r₁ : ℝ) - (K : ℝ) - 1 / 2)]
  have hstep1 :
      ((r₀ : ℝ) / (2 * (r₁ : ℝ))) * (2 * ((K : ℝ) + 1) * (t * (r₁ : ℝ) - (K : ℝ) / 2)) +
        ((K : ℝ) + 1) ≤
      ((r₀ : ℝ) / (2 * (r₁ : ℝ))) * ((t * (r₁ : ℝ)) ^ 2 + t * (r₁ : ℝ) + 1) +
        (t * (r₁ : ℝ) + 1) := by
    exact add_le_add (mul_le_mul_of_nonneg_left hquad (by positivity)) (by linarith)
  have hmain_id :
      ((r₀ : ℝ) / (2 * (r₁ : ℝ))) * ((t * (r₁ : ℝ)) ^ 2 + t * (r₁ : ℝ) + 1) +
        (t * (r₁ : ℝ) + 1) =
      (t ^ 2 / 2) * (r₀ : ℝ) * (r₁ : ℝ) + (t / 2) * (r₀ : ℝ) + (r₀ : ℝ) / (2 * (r₁ : ℝ)) +
        t * (r₁ : ℝ) + 1 := by
    have hr₁_ne : (r₁ : ℝ) ≠ 0 := hr₁_pos.ne'
    field_simp [hr₁_ne]
    ring
  have h1 : (t / 2) * (r₀ : ℝ) ≤ (1 / 2) * (r₀ : ℝ) := by nlinarith
  have h2 : (r₀ : ℝ) / (2 * (r₁ : ℝ)) ≤ (1 / 2) * (r₀ : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hr₁_real : (1 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
    nlinarith
  have h3 : t * (r₁ : ℝ) ≤ (r₀ : ℝ) := by
    have hr_real : (r₁ : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr
    nlinarith
  have h4 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast (le_trans hr₁ hr)
  calc (S.card : ℝ)
      ≤ ((r₀ : ℝ) / (2 * (r₁ : ℝ))) * (2 * ((K : ℝ) + 1) * (t * (r₁ : ℝ) - (K : ℝ) / 2)) +
          ((K : ℝ) + 1) := hsum_cast.trans_eq (hsum_range.trans hsum_eval)
    _ ≤ (t ^ 2 / 2) * (r₀ : ℝ) * (r₁ : ℝ) + (t / 2) * (r₀ : ℝ) + (r₀ : ℝ) / (2 * (r₁ : ℝ)) +
          t * (r₁ : ℝ) + 1 := hstep1.trans_eq hmain_id
    _ ≤ (t ^ 2 / 2) * (r₀ : ℝ) * (r₁ : ℝ) + 3 * (r₀ : ℝ) := by linarith

private lemma aeval_rat_map_int (P : Polynomial ℤ) (α : ℝ) :
    (P.map (algebraMap ℤ ℚ)).aeval α = P.aeval α := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ,
    ← Polynomial.aeval_def]

/-- Gate theorem: existence of a bivariate integer auxiliary polynomial with bounded coefficients and normalized Roth index at `(alpha, alpha)` whenever `d * t^2 < 2`. -/
theorem exists_bivariate_roth_aux_poly :
    ∀ α : ℝ, IsAlgebraic ℚ α →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        ((minpoly ℚ α).natDegree : ℝ) * t ^ 2 < 2 →
        ∃ B R : ℕ, 1 ≤ B ∧
          ∀ r : Fin 2 → ℕ, R ≤ r 1 → r 1 ≤ r 0 →
            ∃ P : MvPolynomial (Fin 2) ℤ,
              P ≠ 0 ∧
              (∀ h, P.degreeOf h ≤ r h) ∧
              (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (r 0)) ∧
              RothIndexGE P (fun _ => α) r t := by
  intro α hα t ht0 ht1 hdt2
  let f := minpoly ℚ α
  let d := f.natDegree
  have hd0 : 0 < d := minpoly.natDegree_pos hα.isIntegral
  obtain ⟨c₀, fZ, hc₀, hfZ⟩ := PiTower.Round8ThueApproximation.clear_rat_poly_denoms f
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hfZ_coeff : ∀ i, (fZ.coeff i : ℚ) = (c₀ : ℚ) * f.coeff i := fun i => by
    simpa [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul] using
      congrArg (fun p : ℚ[X] => p.coeff i) hfZ
  have hfZ_d : fZ.coeff d = (c₀ : ℤ) := by
    have hmon : f.coeff d = 1 := (minpoly.monic hα.isIntegral).leadingCoeff
    have h := hfZ_coeff d
    rw [hmon, mul_one] at h
    exact_mod_cast h
  have hfZ_gt : ∀ i, d < i → fZ.coeff i = 0 := fun i hi => by
    have h := hfZ_coeff i
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, mul_zero] at h
    exact_mod_cast h
  have hfZ_deg : fZ.natDegree < d + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hfZ_gt) (Nat.lt_succ_self d)
  have hfZ_aeval : fZ.aeval α = 0 := by
    rw [← aeval_rat_map_int fZ α, hfZ, map_mul, minpoly.aeval, mul_zero]
  let a : ℕ → ℤ := fun i => fZ.coeff i
  have hrel : (c₀ : ℝ) * α ^ d = - ∑ i ∈ Finset.range d, (a i : ℝ) * α ^ i := by
    have hsum : fZ.aeval α = ∑ i ∈ Finset.range (d + 1), (fZ.coeff i : ℝ) * α ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ hfZ_deg]; rfl
    rw [hfZ_aeval, Finset.sum_range_succ, hfZ_d, Int.cast_natCast] at hsum
    linarith
  let Mf : ℕ := c₀ + ∑ i ∈ Finset.range d, (a i).natAbs
  have hMf_pos : 1 ≤ Mf := by omega
  have hc₀_le_Mf : c₀ ≤ Mf := Nat.le_add_right _ _
  have hMf_bound : ∀ l : Fin d, (c₀ : ℤ) + |a l.val| ≤ (Mf : ℤ) := fun l => by
    have h1 : |a l.val| ≤ ((∑ i ∈ Finset.range d, (a i).natAbs : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun i => (a i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr l.isLt)
    have h2 : (Mf : ℤ) = (c₀ : ℤ) + ((∑ i ∈ Finset.range d, (a i).natAbs : ℕ) : ℤ) :=
      Nat.cast_add c₀ _
    omega
  let gap : ℝ := 1 - (d : ℝ) * t ^ 2 / 2
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have hgap_lt1 : gap < 1 := by
    have hdt_pos : 0 < (d : ℝ) * t ^ 2 / 2 := by positivity
    dsimp [gap]; linarith
  let E : ℕ := Nat.ceil (2 / gap)
  let R : ℕ := max 1 (Nat.ceil (6 * (d : ℝ) / gap))
  let B : ℕ := (4 * Mf) ^ (2 * E)
  refine ⟨B, R, Nat.one_le_pow _ _ (by omega), fun r hr1_R hr1_r0 => ?_⟩
  have hr1_ge1 : 1 ≤ r 1 := (le_max_left _ _).trans hr1_R
  have hr0_ge1 : 1 ≤ r 0 := hr1_ge1.trans hr1_r0
  let Iset : Finset (Fin (r 0 + 1) × Fin (r 1 + 1)) :=
    Finset.univ.filter fun u => (u.1.val : ℝ) / (r 0 : ℝ) + (u.2.val : ℝ) / (r 1 : ℝ) < t
  let M : ℕ := Iset.card * d
  let N : ℕ := (r 0 + 1) * (r 1 + 1)
  have hcard_Iset : (Iset.card : ℝ) ≤ (t ^ 2 / 2) * (r 0 : ℝ) * (r 1 : ℝ) + 3 * (r 0 : ℝ) :=
    triangle_lattice_card_le hr1_ge1 hr1_r0 ht0 ht1
  have h3d_le : 3 * (d : ℝ) ≤ (gap / 2) * (r 1 : ℝ) := by
    have hceil : 6 * (d : ℝ) / gap ≤ (r 1 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hr1_R)
    rw [div_le_iff₀ hgap_pos] at hceil
    linarith
  have hM_le_gap : (M : ℝ) ≤ (1 - gap / 2) * (N : ℝ) := by
    have hr0_nonneg : (0 : ℝ) ≤ (r 0 : ℝ) := Nat.cast_nonneg _
    have hN_ge : (r 0 : ℝ) * (r 1 : ℝ) ≤ (N : ℝ) := by
      dsimp [N]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (r 1)]
    have hM_cast : (M : ℝ) = (Iset.card : ℝ) * (d : ℝ) := by dsimp [M]; push_cast; rfl
    have h1 : (M : ℝ) ≤ (1 - gap) * (r 0 : ℝ) * (r 1 : ℝ) + 3 * (d : ℝ) * (r 0 : ℝ) := by
      rw [hM_cast]
      calc (Iset.card : ℝ) * (d : ℝ)
          ≤ ((t ^ 2 / 2) * (r 0 : ℝ) * (r 1 : ℝ) + 3 * (r 0 : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_Iset (Nat.cast_nonneg d)
        _ = (1 - gap) * (r 0 : ℝ) * (r 1 : ℝ) + 3 * (d : ℝ) * (r 0 : ℝ) := by
            dsimp [gap]; ring
    have h2 : 3 * (d : ℝ) * (r 0 : ℝ) ≤ (gap / 2) * (r 0 : ℝ) * (r 1 : ℝ) := by
      calc 3 * (d : ℝ) * (r 0 : ℝ)
          ≤ ((gap / 2) * (r 1 : ℝ)) * (r 0 : ℝ) := mul_le_mul_of_nonneg_right h3d_le hr0_nonneg
        _ = (gap / 2) * (r 0 : ℝ) * (r 1 : ℝ) := by ring
    have h3 : (1 - gap / 2) * ((r 0 : ℝ) * (r 1 : ℝ)) ≤ (1 - gap / 2) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hN_ge (by linarith)
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hMN : M < N := by
    have hlt : (M : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hM_le_E : M ≤ E * (N - M) := by
    have hE_mul : 1 ≤ (E : ℝ) * (gap / 2) := by
      have hceil := (div_le_iff₀ hgap_pos).mp (Nat.le_ceil (2 / gap))
      linarith
    have hNM_cast : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := by exact_mod_cast Nat.cast_sub hMN.le
    have hgapN : (gap / 2) * (N : ℝ) ≤ (N : ℝ) - (M : ℝ) := by linarith
    have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN.le
    have hM_le_R : (M : ℝ) ≤ (E : ℝ) * ((N - M : ℕ) : ℝ) := by
      calc (M : ℝ) ≤ (N : ℝ) := hM_le_N
        _ ≤ ((E : ℝ) * (gap / 2)) * (N : ℝ) := by nlinarith
        _ = (E : ℝ) * ((gap / 2) * (N : ℝ)) := by ring
        _ ≤ (E : ℝ) * ((N - M : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (by rw [hNM_cast]; exact hgapN) (Nat.cast_nonneg E)
    exact_mod_cast hM_le_R
  have hexp_le_E : (M + (N - M) - 1) / (N - M) ≤ E := by
    have hlt : M + (N - M) - 1 < (E + 1) * (N - M) := by rw [Nat.add_mul, one_mul]; omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
  let mat : (Iset × Fin d) → (Fin (r 0 + 1) × Fin (r 1 + 1)) → ℤ := fun ul v =>
    ((v.1.val.choose ul.1.val.1.val : ℕ) : ℤ) *
      ((v.2.val.choose ul.1.val.2.val : ℕ) : ℤ) *
      (c₀ : ℤ) ^ (r 0 + r 1 - ((v.1.val - ul.1.val.1.val) + (v.2.val - ul.1.val.2.val))) *
      PiTower.Round8ThueApproximation.powCoeff d c₀ hd0 a
        ((v.1.val - ul.1.val.1.val) + (v.2.val - ul.1.val.2.val)) ul.2
  let Bnd : ℕ := (2 * Mf) ^ (r 0 + r 1)
  have hBnd_pos : 1 ≤ Bnd := Nat.one_le_pow _ _ (by omega)
  have hmat_bound : ∀ ul v, |mat ul v| ≤ (Bnd : ℤ) := by
    rintro ⟨⟨⟨i₀, i₁⟩, _⟩, l⟩ ⟨v₀, v₁⟩
    have hc₀_le_Z : (c₀ : ℤ) ≤ (Mf : ℤ) := by exact_mod_cast hc₀_le_Mf
    let e : ℕ := (v₀.val - i₀.val) + (v₁.val - i₁.val)
    have he_le : e ≤ r 0 + r 1 := by
      have hv0 : v₀.val ≤ r 0 := Nat.lt_succ_iff.mp v₀.isLt
      have hv1 : v₁.val ≤ r 1 := Nat.lt_succ_iff.mp v₁.isLt
      omega
    have hch0 : ((v₀.val.choose i₀.val : ℕ) : ℤ) ≤ (2 : ℤ) ^ r 0 := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp v₀.isLt))
    have hch1 : ((v₁.val.choose i₁.val : ℕ) : ℤ) ≤ (2 : ℤ) ^ r 1 := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp v₁.isLt))
    have hpow_bd : (c₀ : ℤ) ^ (r 0 + r 1 - e) *
        |PiTower.Round8ThueApproximation.powCoeff d c₀ hd0 a e l| ≤ (Mf : ℤ) ^ (r 0 + r 1) := by
      calc (c₀ : ℤ) ^ (r 0 + r 1 - e) * |PiTower.Round8ThueApproximation.powCoeff d c₀ hd0 a e l|
          ≤ (Mf : ℤ) ^ (r 0 + r 1 - e) * (Mf : ℤ) ^ e :=
            mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg c₀) hc₀_le_Z _)
              (PiTower.Round8ThueApproximation.powCoeff_abs_le d c₀ Mf hd0 a hMf_bound e l)
              (abs_nonneg _) (pow_nonneg (Int.natCast_nonneg Mf) _)
        _ = (Mf : ℤ) ^ (r 0 + r 1) := by rw [← pow_add, Nat.sub_add_cancel he_le]
    have hBnd_eq : (Bnd : ℤ) = ((2 : ℤ) ^ r 0 * (2 : ℤ) ^ r 1) * (Mf : ℤ) ^ (r 0 + r 1) := by
      dsimp [Bnd]
      rw [mul_pow, pow_add]
    dsimp [mat]
    calc |((v₀.val.choose i₀.val : ℕ) : ℤ) * ((v₁.val.choose i₁.val : ℕ) : ℤ) *
          (c₀ : ℤ) ^ (r 0 + r 1 - e) * PiTower.Round8ThueApproximation.powCoeff d c₀ hd0 a e l|
        = ((v₀.val.choose i₀.val : ℕ) : ℤ) * ((v₁.val.choose i₁.val : ℕ) : ℤ) *
            ((c₀ : ℤ) ^ (r 0 + r 1 - e) *
              |PiTower.Round8ThueApproximation.powCoeff d c₀ hd0 a e l|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
            abs_of_nonneg (Int.natCast_nonneg _),
            abs_of_nonneg (pow_nonneg (Int.natCast_nonneg c₀) _)]
          ring
      _ ≤ ((2 : ℤ) ^ r 0 * (2 : ℤ) ^ r 1) * (Mf : ℤ) ^ (r 0 + r 1) :=
          mul_le_mul (mul_le_mul hch0 hch1 (Int.natCast_nonneg _) (by positivity))
            hpow_bd (by positivity) (by positivity)
      _ = (Bnd : ℤ) := hBnd_eq.symm
  let H : ℕ := (N * Bnd) ^ ((M + (N - M) - 1) / (N - M))
  have hcard :
      (Fintype.card (Fin (r 0 + 1) × Fin (r 1 + 1)) * Bnd * H + 1) ^
        Fintype.card (Iset × Fin d) <
      (H + 1) ^ Fintype.card (Fin (r 0 + 1) × Fin (r 1 + 1)) := by
    rw [show Fintype.card (Iset × Fin d) = M by simp [Fintype.card_prod, M],
      show Fintype.card (Fin (r 0 + 1) × Fin (r 1 + 1)) = N by simp [Fintype.card_prod, N]]
    exact PiTower.SiegelAndSubharmonicBounds.siegel_sharp_height_ok hMN hBnd_pos
  obtain ⟨x, hx_nz, hx_H, hx_eq⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int mat Bnd H hmat_bound hcard
  have hH_le_Br : H ≤ B ^ (r 0) := by
    have hN_le : N ≤ 2 ^ (r 0 + r 1) := by
      dsimp [N]; rw [pow_add]
      exact Nat.mul_le_mul (nat_add_one_le_two_pow (r 0)) (nat_add_one_le_two_pow (r 1))
    have hNB_le : N * Bnd ≤ (4 * Mf) ^ (2 * r 0) := by
      calc N * Bnd ≤ 2 ^ (r 0 + r 1) * (2 * Mf) ^ (r 0 + r 1) :=
            Nat.mul_le_mul_right Bnd hN_le
        _ = (4 * Mf) ^ (r 0 + r 1) := by rw [← mul_pow]; ring_nf
        _ ≤ (4 * Mf) ^ (2 * r 0) := Nat.pow_le_pow_right (by omega) (by omega)
    calc H ≤ ((4 * Mf) ^ (2 * r 0)) ^ ((M + (N - M) - 1) / (N - M)) :=
          Nat.pow_le_pow_left hNB_le _
      _ ≤ ((4 * Mf) ^ (2 * r 0)) ^ E :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hexp_le_E
      _ = B ^ (r 0) := by dsimp [B]; rw [← pow_mul, ← pow_mul]; ring_nf
  let mon : Fin (r 0 + 1) × Fin (r 1 + 1) → (Fin 2 →₀ ℕ) := fun v =>
    Finsupp.single (0 : Fin 2) v.1.val + Finsupp.single (1 : Fin 2) v.2.val
  have hmon_inj : Function.Injective mon := fun u v huv => by
    have h0 := congr_fun (congr_arg DFunLike.coe huv) 0
    have h1 := congr_fun (congr_arg DFunLike.coe huv) 1
    simp only [mon, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
      add_zero, zero_add] at h0 h1
    ext <;> assumption
  let P : MvPolynomial (Fin 2) ℤ :=
    ∑ v : Fin (r 0 + 1) × Fin (r 1 + 1), MvPolynomial.monomial (mon v) (x v)
  have hP_coeff : ∀ j : Fin 2 →₀ ℕ,
      P.coeff j =
        if h : j 0 < r 0 + 1 ∧ j 1 < r 1 + 1 then x (⟨j 0, h.1⟩, ⟨j 1, h.2⟩) else 0 := by
    intro j
    dsimp [P]
    rw [MvPolynomial.coeff_sum]
    by_cases hj : j 0 < r 0 + 1 ∧ j 1 < r 1 + 1
    · split_ifs
      let v₀ : Fin (r 0 + 1) × Fin (r 1 + 1) := (⟨j 0, hj.1⟩, ⟨j 1, hj.2⟩)
      have hv₀_eq : mon v₀ = j := by
        ext t; fin_cases t <;> simp [mon, v₀]
      rw [Finset.sum_eq_single v₀]
      · simp [hv₀_eq, v₀]
      · intro v _ hvne
        rw [MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr (fun heq => False.elim (hvne (hmon_inj (heq.trans hv₀_eq.symm))))]
      · intro hnot; exact absurd (Finset.mem_univ v₀) hnot
    · split_ifs
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun heq => False.elim <| hj <| by
        rw [← heq]; simp [mon, v.1.isLt, v.2.isLt]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hx_nz
    intro hP0
    have hc := hP_coeff (mon v)
    rw [hP0, AddMonoidAlgebra.coeff_zero] at hc
    split_ifs at hc with hmem
    · have hveq : (⟨(mon v) 0, hmem.1⟩, ⟨(mon v) 1, hmem.2⟩) = v := by
        ext <;> simp [mon]
      rw [hveq] at hc
      exact hv hc.symm
    · exfalso; apply hmem
      exact ⟨by simp [mon, v.1.isLt], by simp [mon, v.2.isLt]⟩
  · intro h
    rw [MvPolynomial.degreeOf_le_iff]
    intro j hj
    rw [MvPolynomial.mem_support_iff, hP_coeff] at hj
    split_ifs at hj with hlt
    · fin_cases h
      · exact Nat.lt_succ_iff.mp hlt.1
      · exact Nat.lt_succ_iff.mp hlt.2
    · exact absurd rfl hj
  · intro j
    rw [hP_coeff]
    split_ifs with hlt
    · exact (hx_H _).trans (by exact_mod_cast hH_le_Br)
    · rw [abs_zero]; exact pow_nonneg (Int.natCast_nonneg B) (r 0)
  · intro i hi
    rw [Fin.sum_univ_two] at hi
    have hi0_lt : i 0 < r 0 := by
      have hdiv : (i 0 : ℝ) / (r 0 : ℝ) < 1 := by
        have h1 : 0 ≤ (i 1 : ℝ) / (r 1 : ℝ) := by positivity
        linarith
      have hr0_pos : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr hr0_ge1
      exact_mod_cast (div_lt_one hr0_pos).mp hdiv
    have hi1_lt : i 1 < r 1 := by
      have hdiv : (i 1 : ℝ) / (r 1 : ℝ) < 1 := by
        have h0 : 0 ≤ (i 0 : ℝ) / (r 0 : ℝ) := by positivity
        linarith
      have hr1_pos : (0 : ℝ) < (r 1 : ℝ) := Nat.cast_pos.mpr hr1_ge1
      exact_mod_cast (div_lt_one hr1_pos).mp hdiv
    let u : Fin (r 0 + 1) × Fin (r 1 + 1) :=
      (⟨i 0, Nat.lt_succ_of_lt hi0_lt⟩, ⟨i 1, Nat.lt_succ_of_lt hi1_lt⟩)
    have hu_mem : u ∈ Iset := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ u, by simpa [u] using hi⟩
    have hsum_mat :
        ∑ l : Fin d, (∑ v : Fin (r 0 + 1) × Fin (r 1 + 1),
          (mat (⟨u, hu_mem⟩, l) v : ℝ) * (x v : ℝ)) * α ^ l.val = 0 :=
      Finset.sum_eq_zero fun l _ => by
        have hrow : ∑ v : Fin (r 0 + 1) × Fin (r 1 + 1),
            (mat (⟨u, hu_mem⟩, l) v : ℝ) * (x v : ℝ) = 0 := by
          exact_mod_cast hx_eq (⟨u, hu_mem⟩, l)
        rw [hrow, zero_mul]
    have hcol : ∀ v : Fin (r 0 + 1) × Fin (r 1 + 1),
        (∑ l : Fin d, (mat (⟨u, hu_mem⟩, l) v : ℝ) * α ^ l.val) * (x v : ℝ) =
          (c₀ : ℝ) ^ (r 0 + r 1) *
            (((v.1.val.choose (i 0) : ℕ) : ℝ) * α ^ (v.1.val - i 0) *
              (((v.2.val.choose (i 1) : ℕ) : ℝ) * α ^ (v.2.val - i 1)) * (x v : ℝ)) := by
      intro v
      let e : ℕ := (v.1.val - i 0) + (v.2.val - i 1)
      have he_le : e ≤ r 0 + r 1 := by
        have hv0 : v.1.val ≤ r 0 := Nat.lt_succ_iff.mp v.1.isLt
        have hv1 : v.2.val ≤ r 1 := Nat.lt_succ_iff.mp v.2.isLt
        omega
      have hmul :
          ∑ l : Fin d, (mat (⟨u, hu_mem⟩, l) v : ℝ) * α ^ l.val =
            ((v.1.val.choose (i 0) : ℕ) : ℝ) * ((v.2.val.choose (i 1) : ℕ) : ℝ) *
              (c₀ : ℝ) ^ (r 0 + r 1 - e) *
              ∑ l : Fin d, (PiTower.Round8ThueApproximation.powCoeff d c₀ hd0 a e l : ℝ) * α ^ l.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp [mat, u, e]
        push_cast
        ring
      rw [hmul, ← PiTower.Round8ThueApproximation.powCoeff_eval d c₀ hd0 a α hrel e]
      calc (((v.1.val.choose (i 0) : ℕ) : ℝ) * ((v.2.val.choose (i 1) : ℕ) : ℝ) *
              (c₀ : ℝ) ^ (r 0 + r 1 - e) * ((c₀ : ℝ) ^ e * α ^ e)) * (x v : ℝ)
          = ((c₀ : ℝ) ^ (r 0 + r 1 - e) * (c₀ : ℝ) ^ e) *
              (((v.1.val.choose (i 0) : ℕ) : ℝ) * ((v.2.val.choose (i 1) : ℕ) : ℝ) *
                α ^ ((v.1.val - i 0) + (v.2.val - i 1)) * (x v : ℝ)) := by
            dsimp [e]; ring
        _ = (c₀ : ℝ) ^ (r 0 + r 1) *
              (((v.1.val.choose (i 0) : ℕ) : ℝ) * α ^ (v.1.val - i 0) *
                (((v.2.val.choose (i 1) : ℕ) : ℝ) * α ^ (v.2.val - i 1)) * (x v : ℝ)) := by
            rw [← pow_add, Nat.sub_add_cancel he_le, pow_add]; ring
    have hcoeff_sum :
        (rothShift P (fun _ => α)).coeff i =
          ∑ v : Fin (r 0 + 1) × Fin (r 1 + 1),
            ((v.1.val.choose (i 0) : ℕ) : ℝ) * α ^ (v.1.val - i 0) *
              (((v.2.val.choose (i 1) : ℕ) : ℝ) * α ^ (v.2.val - i 1)) * (x v : ℝ) := by
      rw [rothShift_eq_mvShift_map]
      dsimp [P]
      rw [map_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [MvPolynomial.map_monomial, mvShift_monomial_coeff, Fin.prod_univ_two]
      simp [mon, eq_intCast]
    have hswap :
        ∑ l : Fin d, (∑ v : Fin (r 0 + 1) × Fin (r 1 + 1),
            (mat (⟨u, hu_mem⟩, l) v : ℝ) * (x v : ℝ)) * α ^ l.val =
          (c₀ : ℝ) ^ (r 0 + r 1) * (rothShift P (fun _ => α)).coeff i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hre : ∀ v : Fin (r 0 + 1) × Fin (r 1 + 1),
          ∑ l : Fin d, (mat (⟨u, hu_mem⟩, l) v : ℝ) * (x v : ℝ) * α ^ l.val =
            (∑ l : Fin d, (mat (⟨u, hu_mem⟩, l) v : ℝ) * α ^ l.val) * (x v : ℝ) := fun v => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hre, hcol, ← Finset.mul_sum, ← hcoeff_sum]
    rw [hswap] at hsum_mat
    exact (mul_eq_zero.mp hsum_mat).resolve_left (pow_ne_zero _ hc₀_pos.ne')

/- Section 3: Coprime Approximants, Taylor Integrality Bound, and Headline -/

private lemma exists_coprime_approx_gt {α μ μ' : ℝ}
    (hL : LiouvilleWith μ α) (hμ' : 1 ≤ μ') (hμ'_lt : μ' < μ) (Q : ℕ) :
    ∃ (p : ℤ) (q : ℕ), Q < q ∧ IsCoprime p (q : ℤ) ∧
      |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-μ') := by
  have hα_irr : Irrational α := hL.irrational (by linarith)
  let δ : ℕ → ℝ := fun q =>
    min (α - (⌊α * (q : ℝ)⌋ : ℝ) / (q : ℝ))
      (((⌊α * (q : ℝ)⌋ + 1 : ℤ) : ℝ) / (q : ℝ) - α)
  have hδ_pos : ∀ q : ℕ, 1 ≤ q → 0 < δ q := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hne1 : α ≠ ((⌊α * (q : ℝ)⌋ : ℚ) / (q : ℚ) : ℝ) := by
      simpa using hα_irr.ne_rat ((⌊α * (q : ℝ)⌋ : ℚ) / (q : ℚ))
    have hne2 : α ≠ (((⌊α * (q : ℝ)⌋ + 1 : ℤ) : ℚ) / (q : ℚ) : ℝ) := by
      simpa using hα_irr.ne_rat (((⌊α * (q : ℝ)⌋ + 1 : ℤ) : ℚ) / (q : ℚ))
    have hle1 : (⌊α * (q : ℝ)⌋ : ℝ) / (q : ℝ) ≤ α :=
      (div_le_iff₀ hq_pos).mpr (Int.floor_le (α * (q : ℝ)))
    have hle2 : α ≤ ((⌊α * (q : ℝ)⌋ + 1 : ℤ) : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos, Int.cast_add, Int.cast_one]
      exact (Int.lt_floor_add_one (α * (q : ℝ))).le
    have hlt1 : (⌊α * (q : ℝ)⌋ : ℝ) / (q : ℝ) < α :=
      lt_of_le_of_ne hle1 (by simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hne1.symm)
    have hlt2 : α < ((⌊α * (q : ℝ)⌋ + 1 : ℤ) : ℝ) / (q : ℝ) :=
      lt_of_le_of_ne hle2 (by simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hne2)
    exact lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)
  have hδ_le : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, δ q ≤ |α - (p : ℝ) / (q : ℝ)| := by
    intro q hq p
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    rcases le_or_gt p ⌊α * (q : ℝ)⌋ with hp | hp
    · have hp_le : (p : ℝ) / (q : ℝ) ≤ (⌊α * (q : ℝ)⌋ : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr hp) hq_pos.le
      have h1 : α - (⌊α * (q : ℝ)⌋ : ℝ) / (q : ℝ) ≤ α - (p : ℝ) / (q : ℝ) := by linarith
      exact (min_le_left _ _).trans (h1.trans (le_abs_self _))
    · have hp_ge : ⌊α * (q : ℝ)⌋ + 1 ≤ p := hp
      have hp_geR : ((⌊α * (q : ℝ)⌋ + 1 : ℤ) : ℝ) / (q : ℝ) ≤ (p : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr hp_ge) hq_pos.le
      have h2 : ((⌊α * (q : ℝ)⌋ + 1 : ℤ) : ℝ) / (q : ℝ) - α ≤ (p : ℝ) / (q : ℝ) - α := by linarith
      exact (min_le_right _ _).trans (h2.trans (neg_le_abs (α - (p : ℝ) / (q : ℝ)) |>.trans_eq' (by ring)))
  let s : Finset ℕ := Finset.Icc 1 (max 1 Q)
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  let ε : ℝ := s.inf' hs_ne δ
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).mpr fun q hq =>
    hδ_pos q (Finset.mem_Icc.mp hq).1
  have hε_le : ∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ p : ℤ, ε ≤ |α - (p : ℝ) / (q : ℝ)| := by
    intro q hq1 hqQ p
    have hmem : q ∈ s := Finset.mem_Icc.mpr ⟨hq1, hqQ.trans (le_max_right _ _)⟩
    exact (Finset.inf'_le δ hmem).trans (hδ_le q hq1 p)
  let N₀ : ℕ := max 1 (Nat.ceil (1 / ε) + 1)
  have hfreq := Filter.frequently_atTop.mp (hL.frequently_lt_rpow_neg hμ'_lt)
  obtain ⟨n, hn_ge, m, _, happrox⟩ := hfreq N₀
  have hn_ge1 : 1 ≤ n := (le_max_left _ _).trans hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
  let rQ : ℚ := (m : ℚ) / (n : ℚ)
  let p : ℤ := rQ.num
  let q : ℕ := rQ.den
  have hq_ge1 : 1 ≤ q := rQ.pos
  have hcop : IsCoprime p (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [p, q] using rQ.reduced
  have hpq_eq : (p : ℝ) / (q : ℝ) = (m : ℝ) / (n : ℝ) := by
    have hQ : (p : ℚ) / (q : ℚ) = (m : ℚ) / (n : ℚ) := by
      dsimp [p, q, rQ]; exact Rat.num_div_den _
    have hR := congrArg (fun x : ℚ => (x : ℝ)) hQ
    push_cast at hR
    exact hR
  have hq_le_n : q ≤ n := by
    have hcross : p * (n : ℤ) = m * (q : ℤ) := by
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hQ : (p : ℚ) / (q : ℚ) = (m : ℚ) / (n : ℚ) := by
        dsimp [p, q, rQ]; exact Rat.num_div_den _
      rw [div_eq_div_iff hq_ne hn_ne] at hQ
      exact_mod_cast hQ
    have hdvdZ : (q : ℤ) ∣ (n : ℤ) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨m, by linarith⟩
    have hdvdN : q ∣ n := Int.natCast_dvd_natCast.mp hdvdZ
    exact Nat.le_of_dvd hn_ge1 hdvdN
  have hpow_le : (n : ℝ) ^ (-μ') ≤ (q : ℝ) ^ (-μ') := by
    have h1 : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_le_n
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_ge1
    rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hq_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_le_rpow hq_pos.le h1 (by linarith))
  have happrox_pq : |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-μ') := by
    rw [hpq_eq]
    exact happrox.trans_le hpow_le
  have hlt_eps : |α - (p : ℝ) / (q : ℝ)| < ε := by
    have h1 : (n : ℝ) ^ (-μ') ≤ (n : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_ge1) (by linarith)
    have h2 : (n : ℝ) ^ (-1 : ℝ) = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
    have hceil : 1 / ε < (n : ℝ) := by
      have hnt : Nat.ceil (1 / ε) < n :=
        lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn_ge)
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hinv_lt : (n : ℝ)⁻¹ < ε := by
      rw [inv_lt_comm₀ hn_pos hε_pos]
      rwa [one_div] at hceil
    rw [hpq_eq]
    exact happrox.trans_le (h1.trans (h2.trans_lt hinv_lt).le)
  have hQ_lt_q : Q < q := by
    by_contra hle
    exact absurd (hε_le q hq_ge1 (not_lt.mp hle) p) (not_le.mpr hlt_eps)
  exact ⟨p, q, hQ_lt_q, hcop, happrox_pq⟩

private lemma abs_rothShift_coeff_le {P : MvPolynomial (Fin 2) ℤ} {r : Fin 2 → ℕ} {B : ℕ}
    {α Mα : ℝ} (hr : r 1 ≤ r 0) (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hB : ∀ k, |P.coeff k| ≤ (B : ℤ) ^ (r 0)) (hMα : 1 ≤ Mα) (hα : |α| ≤ Mα)
    (j : Fin 2 →₀ ℕ) :
    |(rothShift P (fun _ => α)).coeff j| ≤ (16 * Mα ^ 2 * (B : ℝ)) ^ (r 0) := by
  rw [rothShift_coeff_eq_sum]
  have hterm : ∀ k ∈ P.support,
      |(∏ h : Fin 2, ((Nat.choose (k h) (j h) : ℝ) * α ^ (k h - j h))) * (P.coeff k : ℝ)| ≤
        (4 * Mα ^ 2 * (B : ℝ)) ^ (r 0) := by
    intro k hk
    have hk0 : k 0 ≤ r 0 := le_trans (MvPolynomial.monomial_le_degreeOf 0 hk) (hdeg 0)
    have hk1 : k 1 ≤ r 0 := le_trans (le_trans (MvPolynomial.monomial_le_degreeOf 1 hk) (hdeg 1)) hr
    have hc0 : (Nat.choose (k 0) (j 0) : ℝ) ≤ (2 : ℝ) ^ (r 0) := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hk0)
    have hc1 : (Nat.choose (k 1) (j 1) : ℝ) ≤ (2 : ℝ) ^ (r 0) := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hk1)
    have ha0 : |α| ^ (k 0 - j 0) ≤ Mα ^ (r 0) :=
      (pow_le_pow_left₀ (abs_nonneg α) hα _).trans (pow_le_pow_right₀ hMα (by omega))
    have ha1 : |α| ^ (k 1 - j 1) ≤ Mα ^ (r 0) :=
      (pow_le_pow_left₀ (abs_nonneg α) hα _).trans (pow_le_pow_right₀ hMα (by omega))
    have hP : |(P.coeff k : ℝ)| ≤ (B : ℝ) ^ (r 0) := by exact_mod_cast hB k
    simp only [Fin.prod_univ_two, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    calc (Nat.choose (k 0) (j 0) : ℝ) * |α| ^ (k 0 - j 0) *
          ((Nat.choose (k 1) (j 1) : ℝ) * |α| ^ (k 1 - j 1)) * |(P.coeff k : ℝ)|
        ≤ ((2 : ℝ) ^ (r 0) * Mα ^ (r 0)) * ((2 : ℝ) ^ (r 0) * Mα ^ (r 0)) * (B : ℝ) ^ (r 0) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul hc0 ha0 (by positivity) (by positivity))
              (mul_le_mul hc1 ha1 (by positivity) (by positivity)) (by positivity) (by positivity))
            hP (by positivity) (by positivity)
      _ = (4 * Mα ^ 2 * (B : ℝ)) ^ (r 0) := by
          rw [mul_pow, mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow,
            show (Mα ^ 2) ^ (r 0) = Mα ^ (r 0) * Mα ^ (r 0) by rw [← pow_mul, ← pow_add]; congr 1; omega]
          ring
  have hcard : (P.support.card : ℝ) ≤ (4 : ℝ) ^ (r 0) := by
    have hs := support_card_le_of_degreeOf_le P (hdeg 0) (hdeg 1)
    have h4 : (r 0 + 1) * (r 1 + 1) ≤ 4 ^ (r 0) := by
      calc (r 0 + 1) * (r 1 + 1) ≤ (r 0 + 1) * (r 0 + 1) :=
            Nat.mul_le_mul_left _ (Nat.succ_le_succ hr)
        _ ≤ 2 ^ (r 0) * 2 ^ (r 0) :=
            Nat.mul_le_mul (nat_add_one_le_two_pow (r 0)) (nat_add_one_le_two_pow (r 0))
        _ = 4 ^ (r 0) := by rw [← mul_pow]; norm_num
    exact_mod_cast hs.trans h4
  calc |∑ k ∈ P.support,
        (∏ h : Fin 2, ((Nat.choose (k h) (j h) : ℝ) * α ^ (k h - j h))) * (P.coeff k : ℝ)|
      ≤ ∑ k ∈ P.support,
          |(∏ h : Fin 2, ((Nat.choose (k h) (j h) : ℝ) * α ^ (k h - j h))) * (P.coeff k : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ P.support, (4 * Mα ^ 2 * (B : ℝ)) ^ (r 0) := Finset.sum_le_sum hterm
    _ = (P.support.card : ℝ) * (4 * Mα ^ 2 * (B : ℝ)) ^ (r 0) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ (r 0) * (4 * Mα ^ 2 * (B : ℝ)) ^ (r 0) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (16 * Mα ^ 2 * (B : ℝ)) ^ (r 0) := by
        rw [← mul_pow]; congr 1; ring

private lemma rothShift_rat_mul_pow_eq_int (P : MvPolynomial (Fin 2) ℤ) (r : Fin 2 → ℕ)
    (p : Fin 2 → ℤ) (q : Fin 2 → ℕ) (hq : ∀ h, 1 ≤ q h)
    (hdeg : ∀ h, P.degreeOf h ≤ r h) (i : Fin 2 →₀ ℕ) :
    ∃ Z : ℤ,
      (Z : ℝ) =
        (q 0 : ℝ) ^ (r 0) * (q 1 : ℝ) ^ (r 1) *
          (rothShift P (fun h => (p h : ℝ) / (q h : ℝ))).coeff i := by
  let Z : ℤ := ∑ j ∈ P.support,
    ((j 0).choose (i 0) : ℤ) * ((j 1).choose (i 1) : ℤ) *
      (p 0) ^ (j 0 - i 0) * (q 0 : ℤ) ^ (r 0 - (j 0 - i 0)) *
      (p 1) ^ (j 1 - i 1) * (q 1 : ℤ) ^ (r 1 - (j 1 - i 1)) * P.coeff j
  refine ⟨Z, ?_⟩
  rw [rothShift_coeff_eq_sum, Finset.mul_sum]
  dsimp [Z]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : j 0 - i 0 ≤ r 0 := le_trans (Nat.sub_le _ _) (le_trans (MvPolynomial.monomial_le_degreeOf 0 hj) (hdeg 0))
  have hj1 : j 1 - i 1 ≤ r 1 := le_trans (Nat.sub_le _ _) (le_trans (MvPolynomial.monomial_le_degreeOf 1 hj) (hdeg 1))
  have hq0_ne : (q 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq 0; omega)
  have hq1_ne : (q 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq 1; omega)
  have hpow0 : (q 0 : ℝ) ^ (r 0) = (q 0 : ℝ) ^ (r 0 - (j 0 - i 0)) * (q 0 : ℝ) ^ (j 0 - i 0) := by
    rw [← pow_add, Nat.sub_add_cancel hj0]
  have hpow1 : (q 1 : ℝ) ^ (r 1) = (q 1 : ℝ) ^ (r 1 - (j 1 - i 1)) * (q 1 : ℝ) ^ (j 1 - i 1) := by
    rw [← pow_add, Nat.sub_add_cancel hj1]
  rw [Fin.prod_univ_two, div_pow, div_pow, hpow0, hpow1]
  field_simp [hq0_ne, hq1_ne]

private lemma rothIndexGE_rat_of_taylor
    {P : MvPolynomial (Fin 2) ℤ} {r : Fin 2 → ℕ} {p : Fin 2 → ℤ} {q : Fin 2 → ℕ}
    {B : ℕ} {α Mα t η μ' : ℝ}
    (hr1 : 1 ≤ r 1) (hr : r 1 ≤ r 0)
    (hq0 : 2 ≤ q 0) (hq1 : 1 ≤ q 1)
    (hqq_lo : (q 0 : ℝ) ^ (r 0) ≤ (q 1 : ℝ) ^ (r 1))
    (hqq_hi : (q 1 : ℝ) ^ (r 1) ≤ (q 0 : ℝ) ^ (r 0 + 1))
    (hμ' : 0 < μ')
    (hMα : 1 ≤ Mα) (hα : |α| ≤ Mα)
    (happrox : ∀ h, |(p h : ℝ) / (q h : ℝ) - α| < (q h : ℝ) ^ (-μ'))
    (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hB : ∀ j, |P.coeff j| ≤ (B : ℤ) ^ (r 0))
    (hidx : RothIndexGE P (fun _ => α) r t)
    (hCT : 256 * Mα ^ 2 * (B : ℝ) < (q 0 : ℝ) ^ ((μ' * (t - η) - 2) / 2))
    (hr0_big : 1 < ((μ' * (t - η) - 2) / 2) * (r 0 : ℝ)) :
    RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r η := by
  intro i hi
  let x : Fin 2 → ℝ := fun _ => α
  let y : Fin 2 → ℝ := fun h => (p h : ℝ) / (q h : ℝ)
  have hr0_ge1 : 1 ≤ r 0 := hr1.trans hr
  have hr0_pos : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr hr0_ge1
  have hr1_pos : (0 : ℝ) < (r 1 : ℝ) := Nat.cast_pos.mpr hr1
  have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q 1 : ℝ) := Nat.cast_pos.mpr hq1
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  have hcard_shift : ((rothShift P x).support.card : ℝ) ≤ (4 : ℝ) ^ (r 0) := by
    have h0 : (rothShift P x).degreeOf 0 ≤ r 0 := (degreeOf_rothShift_le P x 0).trans (hdeg 0)
    have h1 : (rothShift P x).degreeOf 1 ≤ r 1 := (degreeOf_rothShift_le P x 1).trans (hdeg 1)
    have hs := support_card_le_of_degreeOf_le_ring (rothShift P x) h0 h1
    have h4 : (r 0 + 1) * (r 1 + 1) ≤ 4 ^ (r 0) := by
      calc (r 0 + 1) * (r 1 + 1) ≤ (r 0 + 1) * (r 0 + 1) :=
            Nat.mul_le_mul_left _ (Nat.succ_le_succ hr)
        _ ≤ 2 ^ (r 0) * 2 ^ (r 0) :=
            Nat.mul_le_mul (nat_add_one_le_two_pow (r 0)) (nat_add_one_le_two_pow (r 0))
        _ = 4 ^ (r 0) := by rw [← mul_pow]; norm_num
    exact_mod_cast hs.trans h4
  have hterm_bd : ∀ j ∈ (rothShift P x).support,
      |(∏ h : Fin 2, ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
          (rothShift P x).coeff j| ≤
        (64 * Mα ^ 2 * (B : ℝ)) ^ (r 0) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
    intro j hj
    by_cases hij : i 0 ≤ j 0 ∧ i 1 ≤ j 1
    · have hji_sum : t ≤ (j 0 : ℝ) / (r 0 : ℝ) + (j 1 : ℝ) / (r 1 : ℝ) := by
        by_contra hlt
        push Not at hlt
        have hz := hidx j (by rw [Fin.sum_univ_two]; exact hlt)
        exact (MvPolynomial.mem_support_iff.mp hj) hz
      have hdiff_sum : t - η ≤
          ((j 0 - i 0 : ℕ) : ℝ) / (r 0 : ℝ) + ((j 1 - i 1 : ℕ) : ℝ) / (r 1 : ℝ) := by
        rw [Nat.cast_sub hij.1, Nat.cast_sub hij.2, sub_div, sub_div]
        rw [Fin.sum_univ_two] at hi
        linarith
      have hdeg0 : j 0 ≤ r 0 :=
        le_trans (MvPolynomial.monomial_le_degreeOf 0 hj) ((degreeOf_rothShift_le P x 0).trans (hdeg 0))
      have hdeg1 : j 1 ≤ r 0 :=
        le_trans (le_trans (MvPolynomial.monomial_le_degreeOf 1 hj) ((degreeOf_rothShift_le P x 1).trans (hdeg 1))) hr
      have hc0 : (Nat.choose (j 0) (i 0) : ℝ) ≤ (2 : ℝ) ^ (r 0) := by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hdeg0)
      have hc1 : (Nat.choose (j 1) (i 1) : ℝ) ≤ (2 : ℝ) ^ (r 0) := by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hdeg1)
      have hshift_coeff : |(rothShift P x).coeff j| ≤ (16 * Mα ^ 2 * (B : ℝ)) ^ (r 0) :=
        abs_rothShift_coeff_le hr hdeg hB hMα hα j
      have hpow0 : |y 0 - x 0| ^ (j 0 - i 0) ≤
          (q 0 : ℝ) ^ (-μ' * ((j 0 - i 0 : ℕ) : ℝ)) := by
        have h1 : |y 0 - x 0| ^ (j 0 - i 0) ≤ ((q 0 : ℝ) ^ (-μ')) ^ (j 0 - i 0) :=
          pow_le_pow_left₀ (abs_nonneg _) (happrox 0).le _
        rw [← Real.rpow_natCast ((q 0 : ℝ) ^ (-μ')), ← Real.rpow_mul hq0_pos.le] at h1
        simpa [mul_comm] using h1
      have hpow1 : |y 1 - x 1| ^ (j 1 - i 1) ≤
          (q 0 : ℝ) ^ (-μ' * (r 0 : ℝ) * (((j 1 - i 1 : ℕ) : ℝ) / (r 1 : ℝ))) := by
        have h1 : |y 1 - x 1| ^ (j 1 - i 1) ≤ ((q 1 : ℝ) ^ (-μ')) ^ (j 1 - i 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (happrox 1).le _
        have hq1_to_q0 : ((q 1 : ℝ) ^ (-μ')) ^ (j 1 - i 1) ≤
            (q 0 : ℝ) ^ (-μ' * (r 0 : ℝ) * (((j 1 - i 1 : ℕ) : ℝ) / (r 1 : ℝ))) := by
          have hexp : ((q 1 : ℝ) ^ (-μ')) ^ (j 1 - i 1) =
              ((q 1 : ℝ) ^ (r 1)) ^ (-μ' * (((j 1 - i 1 : ℕ) : ℝ) / (r 1 : ℝ))) := by
            rw [← Real.rpow_natCast ((q 1 : ℝ) ^ (-μ')), ← Real.rpow_mul hq1_pos.le,
              ← Real.rpow_natCast (q 1 : ℝ) (r 1), ← Real.rpow_mul hq1_pos.le]
            congr 1
            field_simp [hr1_pos.ne']
          have hq0_exp : ((q 0 : ℝ) ^ (r 0)) ^ (-μ' * (((j 1 - i 1 : ℕ) : ℝ) / (r 1 : ℝ))) =
              (q 0 : ℝ) ^ (-μ' * (r 0 : ℝ) * (((j 1 - i 1 : ℕ) : ℝ) / (r 1 : ℝ))) := by
            rw [← Real.rpow_natCast (q 0 : ℝ) (r 0), ← Real.rpow_mul hq0_pos.le]
            ring_nf
          rw [hexp, ← hq0_exp]
          exact Real.rpow_le_rpow_of_nonpos (pow_pos hq0_pos _) hqq_lo
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ'.le) (by positivity))
        exact h1.trans hq1_to_q0
      have hprod_err : |y 0 - x 0| ^ (j 0 - i 0) * |y 1 - x 1| ^ (j 1 - i 1) ≤
          (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
        have hmul := mul_le_mul hpow0 hpow1 (by positivity) (by positivity)
        rw [← Real.rpow_add hq0_pos] at hmul
        have hmul_r0 : (t - η) * (r 0 : ℝ) ≤
            ((j 0 - i 0 : ℕ) : ℝ) + (r 0 : ℝ) * (((j 1 - i 1 : ℕ) : ℝ) / (r 1 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hdiff_sum hr0_pos.le
          rwa [add_mul, div_mul_cancel₀ _ hr0_pos.ne', mul_comm (((j 1 - i 1 : ℕ) : ℝ) / (r 1 : ℝ))] at this
        have hexp_le : -μ' * ((j 0 - i 0 : ℕ) : ℝ) +
            -μ' * (r 0 : ℝ) * (((j 1 - i 1 : ℕ) : ℝ) / (r 1 : ℝ)) ≤
            -μ' * (t - η) * (r 0 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hmul_r0 hμ'.le
          linarith
        exact hmul.trans (Real.rpow_le_rpow_of_exponent_le hq0_gt1.le hexp_le)
      simp only [Fin.prod_univ_two, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      calc (Nat.choose (j 0) (i 0) : ℝ) * |y 0 - x 0| ^ (j 0 - i 0) *
            ((Nat.choose (j 1) (i 1) : ℝ) * |y 1 - x 1| ^ (j 1 - i 1)) * |(rothShift P x).coeff j|
          = ((Nat.choose (j 0) (i 0) : ℝ) * (Nat.choose (j 1) (i 1) : ℝ) * |(rothShift P x).coeff j|) *
              (|y 0 - x 0| ^ (j 0 - i 0) * |y 1 - x 1| ^ (j 1 - i 1)) := by ring
        _ ≤ ((2 : ℝ) ^ (r 0) * (2 : ℝ) ^ (r 0) * (16 * Mα ^ 2 * (B : ℝ)) ^ (r 0)) *
              (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hc0 hc1 (by positivity) (by positivity))
                hshift_coeff (by positivity) (by positivity))
              hprod_err (by positivity) (by positivity)
        _ = (64 * Mα ^ 2 * (B : ℝ)) ^ (r 0) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
            rw [← mul_pow, ← mul_pow]; congr 2; ring
    · have hch_zero : (Nat.choose (j 0) (i 0) : ℝ) * (Nat.choose (j 1) (i 1) : ℝ) = 0 := by
        rw [not_and_or] at hij
        rcases hij with h0 | h1
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h0), Nat.cast_zero, zero_mul]
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h1), Nat.cast_zero, mul_zero]
      have hterm0 : (∏ h : Fin 2, ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
          (rothShift P x).coeff j = 0 := by
        rw [Fin.prod_univ_two]
        calc ((Nat.choose (j 0) (i 0) : ℝ) * (y 0 - x 0) ^ (j 0 - i 0) *
              ((Nat.choose (j 1) (i 1) : ℝ) * (y 1 - x 1) ^ (j 1 - i 1))) *
              (rothShift P x).coeff j
            = ((Nat.choose (j 0) (i 0) : ℝ) * (Nat.choose (j 1) (i 1) : ℝ)) *
                ((y 0 - x 0) ^ (j 0 - i 0) * (y 1 - x 1) ^ (j 1 - i 1) *
                  (rothShift P x).coeff j) := by ring
          _ = 0 := by rw [hch_zero, zero_mul]
      rw [hterm0, abs_zero]
      positivity
  have hcoeff_ub :
      |(rothShift P y).coeff i| ≤
        (256 * Mα ^ 2 * (B : ℝ)) ^ (r 0) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
    rw [rothShift_coeff_shift_aux P x y i]
    calc |∑ j ∈ (rothShift P x).support,
          (∏ h : Fin 2, ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
            (rothShift P x).coeff j|
        ≤ ∑ j ∈ (rothShift P x).support,
            |(∏ h : Fin 2, ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
              (rothShift P x).coeff j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ (rothShift P x).support,
            (64 * Mα ^ 2 * (B : ℝ)) ^ (r 0) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) :=
          Finset.sum_le_sum hterm_bd
      _ = ((rothShift P x).support.card : ℝ) *
            ((64 * Mα ^ 2 * (B : ℝ)) ^ (r 0) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ (r 0) *
            ((64 * Mα ^ 2 * (B : ℝ)) ^ (r 0) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_shift (by positivity)
      _ = (256 * Mα ^ 2 * (B : ℝ)) ^ (r 0) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
          rw [← mul_assoc, ← mul_pow]; congr 2; ring
  have hq_pair_hi : (q 0 : ℝ) ^ (r 0) * (q 1 : ℝ) ^ (r 1) ≤ (q 0 : ℝ) ^ ((2 : ℝ) * (r 0 : ℝ) + 1) := by
    calc (q 0 : ℝ) ^ (r 0) * (q 1 : ℝ) ^ (r 1)
        ≤ (q 0 : ℝ) ^ (r 0) * (q 0 : ℝ) ^ (r 0 + 1) := mul_le_mul_of_nonneg_left hqq_hi (by positivity)
      _ = (q 0 : ℝ) ^ (2 * r 0 + 1) := by rw [← pow_add]; congr 1; omega
      _ = (q 0 : ℝ) ^ ((2 : ℝ) * (r 0 : ℝ) + 1) := by rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  let ε : ℝ := μ' * (t - η) - 2
  have hCT_pow : (256 * Mα ^ 2 * (B : ℝ)) ^ (r 0) < (q 0 : ℝ) ^ ((ε / 2) * (r 0 : ℝ)) := by
    have hpow := pow_lt_pow_left₀ hCT (by positivity) (by omega : r 0 ≠ 0)
    rwa [← Real.rpow_natCast ((q 0 : ℝ) ^ (ε / 2)) (r 0), ← Real.rpow_mul hq0_pos.le] at hpow
  have hden_lt : (q 0 : ℝ) ^ (r 0) * (q 1 : ℝ) ^ (r 1) * |(rothShift P y).coeff i| < 1 := by
    have h1 : (256 * Mα ^ 2 * (B : ℝ)) ^ (r 0) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) <
        (q 0 : ℝ) ^ ((ε / 2) * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) :=
      mul_lt_mul_of_pos_right hCT_pow (Real.rpow_pos_of_pos hq0_pos _)
    have h2 : (q 0 : ℝ) ^ (r 0) * (q 1 : ℝ) ^ (r 1) * |(rothShift P y).coeff i| <
        (q 0 : ℝ) ^ ((2 : ℝ) * (r 0 : ℝ) + 1) *
          ((q 0 : ℝ) ^ ((ε / 2) * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ))) :=
      mul_lt_mul' hq_pair_hi (hcoeff_ub.trans_lt h1) (abs_nonneg _) (by positivity)
    have h3 : (q 0 : ℝ) ^ ((2 : ℝ) * (r 0 : ℝ) + 1) *
          ((q 0 : ℝ) ^ ((ε / 2) * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ))) =
        (q 0 : ℝ) ^ (1 - (ε / 2) * (r 0 : ℝ)) := by
      rw [← Real.rpow_add hq0_pos, ← Real.rpow_add hq0_pos]
      congr 1; dsimp [ε]; ring
    have h4 : (q 0 : ℝ) ^ (1 - (ε / 2) * (r 0 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq0_gt1 (by dsimp [ε]; linarith)
    calc (q 0 : ℝ) ^ (r 0) * (q 1 : ℝ) ^ (r 1) * |(rothShift P y).coeff i|
        < (q 0 : ℝ) ^ ((2 : ℝ) * (r 0 : ℝ) + 1) *
            ((q 0 : ℝ) ^ ((ε / 2) * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ))) := h2
      _ = (q 0 : ℝ) ^ (1 - (ε / 2) * (r 0 : ℝ)) := h3
      _ < 1 := h4
  obtain ⟨Z, hZ⟩ := rothShift_rat_mul_pow_eq_int P r p q
    (fun h => match h with | ⟨0, _⟩ => (by omega : 1 ≤ q 0) | ⟨1, _⟩ => hq1) hdeg i
  have hZ_abs : |(Z : ℝ)| < 1 := by
    rw [hZ, abs_mul, abs_of_pos (mul_pos (pow_pos hq0_pos _) (pow_pos hq1_pos _))]
    exact hden_lt
  have hZ_int : |Z| < 1 := by exact_mod_cast hZ_abs
  have hZ_zero : Z = 0 := Int.abs_lt_one_iff.mp hZ_int
  rw [hZ_zero, Int.cast_zero] at hZ
  have hmul_ne : (q 0 : ℝ) ^ (r 0) * (q 1 : ℝ) ^ (r 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq0_pos.ne') (pow_ne_zero _ hq1_pos.ne')
  exact (mul_eq_zero.mp hZ.symm).resolve_left hmul_ne

/-- Headline theorem: Dyson-Gelfond approximation bound `¬ LiouvilleWith mu alpha` for `sqrt(2 * d) < mu` when `alpha` is real algebraic of degree `d >= 2`. -/
theorem dyson_gelfond_not_liouvilleWith :
    ∀ α : ℝ, IsAlgebraic ℚ α →
      2 ≤ (minpoly ℚ α).natDegree →
      ∀ μ : ℝ, Real.sqrt (2 * ((minpoly ℚ α).natDegree : ℝ)) < μ →
        ¬ LiouvilleWith μ α := by
  intro α hα hd μ hμ hL
  let d : ℕ := (minpoly ℚ α).natDegree
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  let μ' : ℝ := (Real.sqrt (2 * (d : ℝ)) + μ) / 2
  have hsqrt_ge2 : 2 ≤ Real.sqrt (2 * (d : ℝ)) := by
    calc (2 : ℝ) = Real.sqrt (2 * 2) := by
          rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hμ'_gt : Real.sqrt (2 * (d : ℝ)) < μ' := by dsimp [μ']; linarith
  have hμ'_lt : μ' < μ := by dsimp [μ']; linarith
  have hμ'_gt2 : 2 < μ' := hsqrt_ge2.trans_lt hμ'_gt
  let s : ℝ := Real.sqrt (2 / (d : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_le1 : s ≤ 1 := by
    rw [Real.sqrt_le_one]; rw [div_le_one hd_pos]; exact hd_real
  have hs_sq : s ^ 2 = 2 / (d : ℝ) := Real.sq_sqrt (by positivity)
  have hs_mul : 2 < μ' * s := by
    have hmul := mul_lt_mul_of_pos_right hμ'_gt hs_pos
    have hprod : Real.sqrt (2 * (d : ℝ)) * s = 2 := by
      dsimp [s]
      rw [← Real.sqrt_mul (by positivity),
        show 2 * (d : ℝ) * (2 / (d : ℝ)) = 2 ^ 2 by field_simp [hd_pos.ne'],
        Real.sqrt_sq (by norm_num)]
    linarith
  let u : ℝ := (2 / μ' + s) / 2
  have hu_pos : 0 < u := by positivity
  have hu_lt_s : u < s := by
    have h2 : 2 / μ' < s := (div_lt_iff₀ (by linarith)).mpr (hs_mul.trans_eq (mul_comm _ _))
    dsimp [u]; linarith
  have hμ'u : 2 < μ' * u := by
    have h1 : 2 = μ' * (2 / μ') := (mul_div_cancel₀ 2 (by linarith)).symm
    have h2 : 2 / μ' < u := by
      have hs' : 2 / μ' < s := (div_lt_iff₀ (by linarith)).mpr (hs_mul.trans_eq (mul_comm _ _))
      dsimp [u]; linarith
    nlinarith
  let t : ℝ := (u + s) / 2
  let η : ℝ := (s - u) / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have ht_lt_s : t < s := by dsimp [t]; linarith
  have hdt2 : (d : ℝ) * t ^ 2 < 2 := by
    have htsq : t ^ 2 < s ^ 2 := by nlinarith
    calc (d : ℝ) * t ^ 2 < (d : ℝ) * s ^ 2 := mul_lt_mul_of_pos_left htsq hd_pos
      _ = 2 := by rw [hs_sq]; field_simp [hd_pos.ne']
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  have htη_eq : t - η = u := by dsimp [t, η]; ring
  have hμ'_tη : 2 < μ' * (t - η) := by rw [htη_eq]; exact hμ'u
  let ε : ℝ := μ' * (t - η) - 2
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨B, R, hB1, hgate⟩ := exists_bivariate_roth_aux_poly α hα t ht0 ht1 hdt2
  obtain ⟨ω, hω0, hω1, hroth⟩ := roth_lemma_bivariate η hη0 hη1
  let Mα : ℝ := |α| + 1
  have hMα : 1 ≤ Mα := le_add_of_nonneg_left (abs_nonneg α)
  have hα_le : |α| ≤ Mα := le_add_of_nonneg_right zero_le_one
  let C_T : ℝ := 256 * Mα ^ 2 * (B : ℝ)
  have hCT_pos : 0 < C_T := by positivity
  let Q₀ : ℕ :=
    max 2 (max (Nat.ceil ((max (64 : ℝ) (B : ℝ)) ^ (1 / ω)) + 1)
      (Nat.ceil (C_T ^ (2 / ε)) + 1))
  obtain ⟨p₀, q₀, hQ₀_lt, hcop₀, happrox₀⟩ :=
    exists_coprime_approx_gt hL (by linarith) hμ'_lt Q₀
  have hq₀_ge2 : 2 ≤ q₀ := by have := (le_max_left _ _).trans hQ₀_lt.le; omega
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq₀_64B : max (64 : ℝ) (B : ℝ) < (q₀ : ℝ) ^ ω := by
    have hnt : Nat.ceil ((max (64 : ℝ) (B : ℝ)) ^ (1 / ω)) < q₀ := by
      have h1 : Nat.ceil ((max (64 : ℝ) (B : ℝ)) ^ (1 / ω)) + 1 ≤ Q₀ :=
        (le_max_left _ _).trans (le_max_right _ _)
      omega
    have hlt : (max (64 : ℝ) (B : ℝ)) ^ (1 / ω) < (q₀ : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt hω0
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hω0.ne', Real.rpow_one] at hrpow
  have hq₀_64 : (64 : ℝ) ≤ (q₀ : ℝ) ^ ω := (le_max_left _ _).trans hq₀_64B.le
  have hq₀_B : (B : ℝ) ≤ (q₀ : ℝ) ^ ω := (le_max_right _ _).trans hq₀_64B.le
  have hCT_lt : C_T < (q₀ : ℝ) ^ (ε / 2) := by
    have hnt : Nat.ceil (C_T ^ (2 / ε)) < q₀ := by
      have h1 : Nat.ceil (C_T ^ (2 / ε)) + 1 ≤ Q₀ :=
        (le_max_right _ _).trans (le_max_right _ _)
      omega
    have hlt : C_T ^ (2 / ε) < (q₀ : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt (by positivity : 0 < ε / 2)
    rw [← Real.rpow_mul (by positivity), show (2 / ε) * (ε / 2) = 1 by field_simp [hε0.ne'],
      Real.rpow_one] at hrpow
    exact hrpow
  let r₁ : ℕ := max 1 (max R (Nat.ceil (2 / ε) + 1))
  let K₁ : ℕ := Nat.ceil (1 / ω) + 1
  have hr₁_ge1 : 1 ≤ r₁ := le_max_left _ _
  have hr₁_R : R ≤ r₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁_ge1 : 1 ≤ K₁ := Nat.le_add_left 1 _
  obtain ⟨p₁, q₁, hq₁_gt, hcop₁, happrox₁⟩ :=
    exists_coprime_approx_gt hL (by linarith) hμ'_lt (q₀ ^ K₁)
  have hq₁_ge1 : 1 ≤ q₁ := (Nat.one_le_pow K₁ q₀ (by omega)).trans hq₁_gt.le
  let r₀ : ℕ := Nat.log q₀ (q₁ ^ r₁)
  have hpow_q₁_pos : q₁ ^ r₁ ≠ 0 := pow_ne_zero _ (by omega)
  have hqq_lo : (q₀ : ℝ) ^ r₀ ≤ (q₁ : ℝ) ^ r₁ := by
    exact_mod_cast Nat.pow_log_le_self q₀ hpow_q₁_pos
  have hqq_hi : (q₁ : ℝ) ^ r₁ ≤ (q₀ : ℝ) ^ (r₀ + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by omega : 1 < q₀) (q₁ ^ r₁)).le
  have hK₁r₁_le_r₀ : K₁ * r₁ ≤ r₀ := by
    refine Nat.le_log_of_pow_le (by omega : 1 < q₀) ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left hq₁_gt.le r₁
  have hr₁_le_r₀ : r₁ ≤ r₀ := (Nat.le_mul_of_pos_left r₁ hK₁_ge1).trans hK₁r₁_le_r₀
  have hr_ratio : (r₁ : ℝ) ≤ ω * (r₀ : ℝ) := by
    have hK₁_real : 1 / ω ≤ (K₁ : ℝ) :=
      (Nat.le_ceil (1 / ω)).trans (by exact_mod_cast Nat.le_succ _)
    have h1 : (1 / ω) * (r₁ : ℝ) ≤ (r₀ : ℝ) :=
      (mul_le_mul_of_nonneg_right hK₁_real (Nat.cast_nonneg r₁)).trans (by exact_mod_cast hK₁r₁_le_r₀)
    have h2 := mul_le_mul_of_nonneg_left h1 hω0.le
    rwa [← mul_assoc, mul_one_div_cancel hω0.ne', one_mul] at h2
  have hr₀_big : 1 < (ε / 2) * (r₀ : ℝ) := by
    have hnt : Nat.ceil (2 / ε) < r₁ := by
      have h1 : Nat.ceil (2 / ε) + 1 ≤ r₁ := (le_max_right _ _).trans (le_max_right _ _)
      omega
    have hlt : 2 / ε < (r₁ : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hlt' : 2 / ε < (r₀ : ℝ) := hlt.trans_le (by exact_mod_cast hr₁_le_r₀)
    have hmul := (div_lt_iff₀ hε0).mp hlt'
    linarith
  let r : Fin 2 → ℕ := fun h => if h = 0 then r₀ else r₁
  let p : Fin 2 → ℤ := fun h => if h = 0 then p₀ else p₁
  let q : Fin 2 → ℕ := fun h => if h = 0 then q₀ else q₁
  obtain ⟨P, hP_ne, hP_deg, hP_coeff, hP_idx⟩ :=
    hgate r (by simpa [r] using hr₁_R) (by simpa [r] using hr₁_le_r₀)
  have hP_coeff_roth : ∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by
    intro j
    have h1 : (|P.coeff j| : ℝ) ≤ (B : ℝ) ^ (r 0) := by exact_mod_cast hP_coeff j
    have h2 : (B : ℝ) ^ (r 0) ≤ ((q 0 : ℝ) ^ ω) ^ (r 0) :=
      pow_le_pow_left₀ (Nat.cast_nonneg B) (by simpa [q] using hq₀_B) (r 0)
    rw [← Real.rpow_natCast ((q 0 : ℝ) ^ ω) (r 0), ← Real.rpow_mul (by simp [q])] at h2
    exact h1.trans h2
  have hP_rat_idx : RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r η :=
    rothIndexGE_rat_of_taylor hr₁_ge1 hr₁_le_r₀ hq₀_ge2 hq₁_ge1 hqq_lo hqq_hi
      (by linarith) hMα hα_le
      (fun h => by
        fin_cases h
        · change |(p 0 : ℝ) / (q 0 : ℝ) - α| < (q 0 : ℝ) ^ (-μ')
          dsimp [p, q]; rw [abs_sub_comm]; exact happrox₀
        · change |(p 1 : ℝ) / (q 1 : ℝ) - α| < (q 1 : ℝ) ^ (-μ')
          dsimp [p, q]; rw [abs_sub_comm]; exact happrox₁)
      hP_deg hP_coeff hP_idx hCT_lt hr₀_big
  exact hroth r p q P hr₁_ge1 hr_ratio
    (fun h => by
      fin_cases h
      · exact hcop₀
      · exact hcop₁)
    hq₀_64 hqq_lo hP_ne hP_deg hP_coeff_roth hP_rat_idx

/- Section 4: Wave 18 Export and O3 Controls -/

/-- Multivariate Taylor shift coefficient composition formula for Wave 18 reductions. -/
theorem rothShift_coeff_shift_eq :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) ℤ) (x y : Fin m → ℝ) (i : Fin m →₀ ℕ),
      (rothShift P y).coeff i =
        ∑ j ∈ (rothShift P x).support,
          (∏ h, ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
            (rothShift P x).coeff j :=
  fun _ => rothShift_coeff_shift_aux

/-- O3 sharpness witness: `sqrt 2` has degree `2` and satisfies `LiouvilleWith (sqrt (2 * 2))`. -/
theorem o3_dyson_gelfond_sharp_at_sqrt_two :
    IsAlgebraic ℚ (Real.sqrt 2) ∧
      (minpoly ℚ (Real.sqrt 2)).natDegree = 2 ∧
      LiouvilleWith (Real.sqrt (2 * ((minpoly ℚ (Real.sqrt 2)).natDegree : ℝ))) (Real.sqrt 2) := by
  let Q : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff 2) h0
    simp [Q] at hc
  have hQ_aeval : Polynomial.aeval (Real.sqrt 2) Q = 0 := by
    dsimp [Q]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_ofNat]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hQ_deg : Q.natDegree = 2 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (by simp) (by simp))
    · simp [Q]
  have halg : IsAlgebraic ℚ (Real.sqrt 2) := ⟨Q, hQ_ne, hQ_aeval⟩
  have hdeg_pos : 0 < (minpoly ℚ (Real.sqrt 2)).natDegree :=
    minpoly.natDegree_pos halg.isIntegral
  have hdeg_le2 : (minpoly ℚ (Real.sqrt 2)).natDegree ≤ 2 := by
    have hdvd : minpoly ℚ (Real.sqrt 2) ∣ Q := minpoly.dvd ℚ (Real.sqrt 2) hQ_aeval
    exact (Polynomial.natDegree_le_of_dvd hdvd hQ_ne).trans_eq hQ_deg
  have hdeg_ne1 : (minpoly ℚ (Real.sqrt 2)).natDegree ≠ 1 := by
    intro h1
    let f := minpoly ℚ (Real.sqrt 2)
    have hmon : f.Monic := minpoly.monic halg.isIntegral
    have hdeg_f : f.natDegree = 1 := h1
    have hf1 : f.coeff 1 = 1 := by
      calc f.coeff 1 = f.coeff f.natDegree := by rw [hdeg_f]
        _ = f.leadingCoeff := Polynomial.coeff_natDegree
        _ = 1 := hmon.leadingCoeff
    have hf_eq : f = Polynomial.X + Polynomial.C (f.coeff 0) := by
      ext n
      rcases lt_trichotomy n 1 with hn0 | rfl | hn1
      · obtain rfl : n = 0 := by omega
        simp
      · rw [hf1]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_f.symm ▸ hn1)]
        simp [Polynomial.coeff_X, hn1.ne, Polynomial.coeff_C_of_ne_zero (by omega : n ≠ 0)]
    have haev := minpoly.aeval ℚ (Real.sqrt 2)
    change Polynomial.aeval (Real.sqrt 2) f = 0 at haev
    rw [hf_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at haev
    have hrat : Real.sqrt 2 = ((-f.coeff 0 : ℚ) : ℝ) := by
      push_cast; linarith
    exact irrational_sqrt_two.ne_rat (-f.coeff 0) hrat
  have hdeg2 : (minpoly ℚ (Real.sqrt 2)).natDegree = 2 := by omega
  refine ⟨halg, hdeg2, ?_⟩
  rw [hdeg2]
  have hsqrt4 : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  exact PiTower.Round8ThueApproximation.o3_liouvilleWith_two_sqrt_two

/-- O3 non-algebraic control: `liouvilleNumber 2` satisfies `LiouvilleWith mu` for all `mu`. -/
theorem o3_dyson_gelfond_needs_algebraic :
    ∀ μ : ℝ, LiouvilleWith μ (liouvilleNumber 2) :=
  PiTower.Round8ThueApproximation.o3_thue_needs_algebraic.2

end PiTower.Staging.W17B1DysonGelfondSqrtTwoD
