import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Multiset.Sort
import PiTower.Verified.Round8ThueApproximation

/-
# Finiteness of Solutions to Thue Equations

This module proves that for any polynomial `F : ℤ[X]` whose image in `ℚ[X]` is
irreducible of degree at least `3` and for any integer `k : ℤ`, the Thue equation
`F_hom(x, y) = k` has only finitely many integer solutions `(x, y) : ℤ × ℤ`.

The proof handles `k = 0` directly via absence of rational roots, bounds `|y|` in
general using complex root factorization, a root-factor distance inequality,
pigeonhole over the roots of `F`, and `thue_not_liouvilleWith_of_natDegree_ge_three`,
and includes infinite-solution controls at degree `2` (Pell) and reducible degree `4`.
-/

namespace PiTower.Staging.W16B2ThueEquationFiniteness

open Polynomial

/- ## Section 1: Homogeneous Form and Rational Root Exclusion -/

/-- Homogeneous evaluation of `F : ℤ[X]` at `(x, y) : ℤ × ℤ`. -/
def thueEval (F : Polynomial ℤ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (F.natDegree + 1),
    F.coeff i * x ^ i * y ^ (F.natDegree - i)

lemma thueEval_neg (F : Polynomial ℤ) (x y : ℤ) :
    thueEval F (-x) (-y) = (-1 : ℤ) ^ F.natDegree * thueEval F x y := by
  dsimp [thueEval]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [neg_eq_neg_one_mul x, neg_eq_neg_one_mul y, mul_pow, mul_pow]
  calc
    F.coeff i * ((-1 : ℤ) ^ i * x ^ i) * ((-1 : ℤ) ^ (F.natDegree - i) * y ^ (F.natDegree - i))
        = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (F.natDegree - i)) *
            (F.coeff i * x ^ i * y ^ (F.natDegree - i)) := by ring
    _ = (-1 : ℤ) ^ F.natDegree * (F.coeff i * x ^ i * y ^ (F.natDegree - i)) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]

lemma cast_thueEval_eq_pow_mul_eval {K : Type*} [Field K] (F : Polynomial ℤ) (x y : ℤ)
    (hy : (y : K) ≠ 0) :
    ((thueEval F x y : ℤ) : K) =
      (y : K) ^ F.natDegree * (F.map (Int.castRingHom K)).eval ((x : K) / (y : K)) := by
  have hdeg : (F.map (Int.castRingHom K)).natDegree < F.natDegree + 1 :=
    natDegree_map_le.trans_lt (Nat.lt_succ_self _)
  rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
  dsimp [thueEval]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  have hpow : (y : K) ^ F.natDegree = (y : K) ^ i * (y : K) ^ (F.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi_le]
  rw [hpow]
  field_simp [hy]

lemma thueEval_zero_right (F : Polynomial ℤ) (x : ℤ) :
    thueEval F x 0 = F.leadingCoeff * x ^ F.natDegree := by
  dsimp [thueEval]
  rw [Finset.sum_range_succ]
  have hsum0 : ∑ i ∈ Finset.range F.natDegree,
      F.coeff i * x ^ i * (0 : ℤ) ^ (F.natDegree - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < F.natDegree := Finset.mem_range.mp hi
    rw [zero_pow (by omega), mul_zero]
  rw [hsum0, zero_add, Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]

lemma map_rat_eval_ne_zero {F : Polynomial ℤ}
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ F.natDegree) (q : ℚ) :
    (F.map (Int.castRingHom ℚ)).eval q ≠ 0 := by
  intro h0
  let FQ := F.map (Int.castRingHom ℚ)
  have hdeg_eq : FQ.natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
  rcases dvd_iff_isRoot.mpr h0 with ⟨g, hg⟩
  change FQ = (X - C q) * g at hg
  rcases hF_irr.isUnit_or_isUnit hg with hu | hu
  · have h1 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at h1
    omega
  · have hdeg : FQ.natDegree = (X - C q).natDegree := by
      rw [hg, natDegree_mul (X_sub_C_ne_zero q) hu.ne_zero, natDegree_eq_zero_of_isUnit hu, add_zero]
    rw [natDegree_X_sub_C, hdeg_eq] at hdeg
    omega

lemma thueEval_ne_zero_of_y_ne_zero {F : Polynomial ℤ}
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ F.natDegree) {x y : ℤ} (hy : y ≠ 0) :
    thueEval F x y ≠ 0 := by
  intro h0
  have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hQ : ((thueEval F x y : ℤ) : ℚ) = 0 := by exact_mod_cast h0
  rw [cast_thueEval_eq_pow_mul_eval F x y hyQ] at hQ
  rcases mul_eq_zero.mp hQ with hpow | hev
  · exact pow_ne_zero F.natDegree hyQ hpow
  · exact map_rat_eval_ne_zero hF_irr hd ((x : ℚ) / (y : ℚ)) hev

/-- For an irreducible `F` of degree at least `2`, the homogeneous equation `F_hom(x, y) = 0`
has `(0, 0)` as its only integer solution. -/
theorem thue_equation_zero_eq_singleton (F : Polynomial ℤ)
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ F.natDegree) :
    {p : ℤ × ℤ | thueEval F p.1 p.2 = 0} = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h0
    by_cases hy : y = 0
    · subst hy
      rw [thueEval_zero_right F x] at h0
      have hF_ne : F ≠ 0 := by
        intro hF0
        rw [hF0] at hd
        simp at hd
      have hlead_ne : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_ne
      have hx_pow : x ^ F.natDegree = 0 := (mul_eq_zero.mp h0).resolve_left hlead_ne
      exact ⟨eq_zero_of_pow_eq_zero hx_pow, rfl⟩
    · exact False.elim (thueEval_ne_zero_of_y_ne_zero hF_irr hd hy h0)
  · rintro ⟨rfl, rfl⟩
    rw [thueEval_zero_right F 0, zero_pow (by omega), mul_zero]

/-- For each fixed `y : ℤ`, only finitely many `x : ℤ` solve `F_hom(x, y) = k`. -/
lemma finite_fst_of_fixed_snd (F : Polynomial ℤ) (hd : 1 ≤ F.natDegree) (y k : ℤ) :
    {x : ℤ | thueEval F x y = k}.Finite := by
  let Py : Polynomial ℤ :=
    (∑ i ∈ Finset.range (F.natDegree + 1), C (F.coeff i * y ^ (F.natDegree - i)) * X ^ i) - C k
  have hF_ne : F ≠ 0 := by
    intro hF0
    rw [hF0] at hd
    simp at hd
  have hPy_coeff : Py.coeff F.natDegree = F.leadingCoeff := by
    simp only [Py, coeff_sub, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), sub_zero,
      Finset.sum_eq_single F.natDegree]
    · simp only [Nat.sub_self, pow_zero, mul_one, ite_true]
      rfl
    · intro i _ hi
      rw [ite_eq_right_iff]
      exact fun h => absurd h.symm hi
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self F.natDegree)))
  have hPy_ne : Py ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hPy_coeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hF_ne hPy_coeff.symm
  have hPy_eval : ∀ x : ℤ, Py.eval x = thueEval F x y - k := by
    intro x
    dsimp [Py, thueEval]
    rw [eval_sub, eval_C]
    have hsum :
        (∑ i ∈ Finset.range (F.natDegree + 1),
          C (F.coeff i * y ^ (F.natDegree - i)) * X ^ i).eval x =
        ∑ i ∈ Finset.range (F.natDegree + 1),
          F.coeff i * x ^ i * y ^ (F.natDegree - i) := by
      change evalRingHom x
          (∑ i ∈ Finset.range (F.natDegree + 1), C (F.coeff i * y ^ (F.natDegree - i)) * X ^ i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [hsum]
  refine (Py.roots.toFinset.finite_toSet).subset fun x hx => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots hPy_ne, IsRoot.def, hPy_eval x]
  exact sub_eq_zero.mpr hx

/- ## Section 2: Complex Root Factorization and Root-Factor Distance Bound -/

/-- Half-distance separation product from root `α i₀` to all other indexed roots. -/
noncomputable def rootSepProd {d : ℕ} (α : Fin d → ℂ) (i₀ : Fin d) : ℝ :=
  ∏ j ∈ Finset.univ.erase i₀, (‖α i₀ - α j‖ / 2)

lemma rootSepProd_pos {d : ℕ} {α : Fin d → ℂ} (hα : Function.Injective α) (i₀ : Fin d) :
    0 < rootSepProd α i₀ := by
  refine Finset.prod_pos fun j hj => ?_
  have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
  have hdiff : α i₀ ≠ α j := fun h => hne (hα h).symm
  exact half_pos (norm_sub_pos_iff.mpr hdiff)

/-- Root-factor distance bound: if `α i₀` minimizes distance to `z` among all roots, then every
other factor `‖z - α j‖` is at least `‖α i₀ - α j‖ / 2`, giving a linear lower bound on the product. -/
theorem mul_rootSepProd_le_prod_dist {d : ℕ} (α : Fin d → ℂ) (i₀ : Fin d) (z : ℂ)
    (hmin : ∀ j : Fin d, ‖z - α i₀‖ ≤ ‖z - α j‖) :
    ‖z - α i₀‖ * rootSepProd α i₀ ≤ ∏ j : Fin d, ‖z - α j‖ := by
  have hprod_le : rootSepProd α i₀ ≤ ∏ j ∈ Finset.univ.erase i₀, ‖z - α j‖ := by
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    have htri : ‖α i₀ - α j‖ ≤ ‖z - α j‖ + ‖z - α i₀‖ := by
      calc
        ‖α i₀ - α j‖ = ‖(z - α j) - (z - α i₀)‖ := by ring_nf
        _ ≤ ‖z - α j‖ + ‖z - α i₀‖ := norm_sub_le _ _
    have h2 : ‖α i₀ - α j‖ ≤ 2 * ‖z - α j‖ := by linarith [hmin j]
    linarith
  calc
    ‖z - α i₀‖ * rootSepProd α i₀
        ≤ ‖z - α i₀‖ * ∏ j ∈ Finset.univ.erase i₀, ‖z - α j‖ :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    _ = ∏ j : Fin d, ‖z - α j‖ :=
          Finset.mul_prod_erase Finset.univ (fun j => ‖z - α j‖) (Finset.mem_univ i₀)

private lemma map_int_eq_map_rat_complex (F : Polynomial ℤ) :
    F.map (Int.castRingHom ℂ) = (F.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
  rw [Polynomial.map_map]
  congr 1

lemma complex_root_factorization (F : Polynomial ℤ)
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ α : Fin F.natDegree → ℂ,
      Function.Injective α ∧
      (∀ i : Fin F.natDegree, (F.map (Int.castRingHom ℂ)).IsRoot (α i)) ∧
      (∀ z : ℂ, ‖(F.map (Int.castRingHom ℂ)).eval z‖ =
        ‖(F.leadingCoeff : ℂ)‖ * ∏ i : Fin F.natDegree, ‖z - α i‖) := by
  let d : ℕ := F.natDegree
  let FQ : Polynomial ℚ := F.map (Int.castRingHom ℚ)
  let FC : Polynomial ℂ := F.map (Int.castRingHom ℂ)
  have hmap_comp : FC = FQ.map (algebraMap ℚ ℂ) := map_int_eq_map_rat_complex F
  have hFC_sep : FC.Separable := by
    rw [hmap_comp]
    exact hF_irr.separable.map
  have hFC_nodup : FC.roots.Nodup := Polynomial.nodup_roots hFC_sep
  have hFC_splits : FC.Splits := IsAlgClosed.splits FC
  have hFC_deg : FC.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
  have hroots_card : FC.roots.card = d := by
    rw [← hFC_deg, hFC_splits.natDegree_eq_card_roots]
  have hFC_ne : FC ≠ 0 := by
    intro h0
    rw [h0] at hmap_comp
    exact hF_irr.ne_zero
      ((Polynomial.map_eq_zero_iff (RingHom.injective (algebraMap ℚ ℂ))).mp hmap_comp.symm)
  let rootsList : List ℂ := FC.roots.toList
  have hlen : rootsList.length = d := by
    dsimp [rootsList]
    rw [Multiset.length_toList, hroots_card]
  let α : Fin d → ℂ := fun i => rootsList[i.1]'(by omega)
  have hrootsList_nodup : rootsList.Nodup :=
    Multiset.coe_nodup.mp (by simpa [rootsList] using hFC_nodup)
  have hα_inj : Function.Injective α := fun i j hij =>
    Fin.ext (hrootsList_nodup.getElem_inj_iff.mp hij)
  have hα_root : ∀ i : Fin d, FC.IsRoot (α i) := fun i => by
    have hmem_list : α i ∈ rootsList := List.getElem_mem _
    have hmem_roots : α i ∈ FC.roots := by
      rw [← Multiset.mem_toList]
      exact hmem_list
    exact (Polynomial.mem_roots hFC_ne).mp hmem_roots
  have hofFn : (List.ofFn α : Multiset ℂ) = FC.roots := by
    have hl : List.ofFn α = rootsList :=
      List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp [α]
    rw [hl]
    exact Multiset.coe_toList FC.roots
  have hFC_eq : FC = C (F.leadingCoeff : ℂ) * (Multiset.map (fun a => X - C a) FC.roots).prod := by
    have h1 := hFC_splits.eq_prod_roots
    rwa [Polynomial.leadingCoeff_map_of_injective Int.cast_injective F, eq_intCast] at h1
  refine ⟨α, hα_inj, hα_root, fun z => ?_⟩
  have heval : FC.eval z = (F.leadingCoeff : ℂ) * ∏ i : Fin d, (z - α i) := by
    conv_lhs => rw [hFC_eq]
    rw [eval_mul, eval_C, eval_multiset_prod, ← hofFn]
    simp only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, Fin.prod_ofFn,
      Function.comp_def, eval_sub, eval_X, eval_C]
  rw [heval, norm_mul, norm_prod]

/- ## Section 3: Unbounded Denominator Exclusion via Thue's Theorem -/

lemma fin_pigeonhole_unbounded {d : ℕ} (P : Fin d → ℕ → Prop)
    (hmono : ∀ i {a b : ℕ}, a ≤ b → P i b → P i a)
    (hall : ∀ B : ℕ, ∃ i : Fin d, P i B) :
    ∃ i : Fin d, ∀ B : ℕ, P i B := by
  by_contra hnot
  push Not at hnot
  let B₀ : ℕ := Finset.univ.sup fun i => Classical.choose (hnot i)
  obtain ⟨i, hiB⟩ := hall B₀
  have hle : Classical.choose (hnot i) ≤ B₀ :=
    Finset.le_sup (f := fun j => Classical.choose (hnot j)) (Finset.mem_univ i)
  exact Classical.choose_spec (hnot i) (hmono i hle hiB)

lemma exists_pos_y_bound (F : Polynomial ℤ)
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 3 ≤ F.natDegree) (M : ℝ) :
    ∃ B : ℕ, ∀ x : ℤ, ∀ y : ℕ, B ≤ y → M < ‖(thueEval F x (y : ℤ) : ℂ)‖ := by
  by_contra hnot
  push Not at hnot
  let d : ℕ := F.natDegree
  let FQ : Polynomial ℚ := F.map (Int.castRingHom ℚ)
  let FC : Polynomial ℂ := F.map (Int.castRingHom ℂ)
  obtain ⟨α, hα_inj, hα_root, hFC_norm⟩ := complex_root_factorization F hF_irr
  have hd_pos : 0 < d := by omega
  have hF_ne : F ≠ 0 := by
    intro h0
    rw [h0] at hd
    simp at hd
  have hlead_ge1 : (1 : ℝ) ≤ ‖(F.leadingCoeff : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hF_ne)
  let P : Fin d → ℕ → Prop := fun i B =>
    ∃ x : ℤ, ∃ y : ℕ, B ≤ y ∧ 1 ≤ y ∧
      ‖(x : ℂ) / (y : ℂ) - α i‖ ≤ (max M 1 / rootSepProd α i) / (y : ℝ) ^ d
  have hP_mono : ∀ i {a b : ℕ}, a ≤ b → P i b → P i a := by
    rintro i a b hab ⟨x, y, hby, hy1, hdist⟩
    exact ⟨x, y, hab.trans hby, hy1, hdist⟩
  have hP_all : ∀ B : ℕ, ∃ i : Fin d, P i B := by
    intro B
    obtain ⟨x, y, hBy, hleM⟩ := hnot (max B 1)
    have hB_le : B ≤ y := (le_max_left B 1).trans hBy
    have hy1 : 1 ≤ y := (le_max_right B 1).trans hBy
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
    have hyC_ne : ((y : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
    let z : ℂ := (x : ℂ) / (y : ℂ)
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image Finset.univ (fun i : Fin d => ‖z - α i‖)
        ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    have hsep_pos : 0 < rootSepProd α i₀ := rootSepProd_pos hα_inj i₀
    have hmul_le : ‖z - α i₀‖ * rootSepProd α i₀ ≤ ‖FC.eval z‖ := by
      calc
        ‖z - α i₀‖ * rootSepProd α i₀
            ≤ ∏ j : Fin d, ‖z - α j‖ :=
              mul_rootSepProd_le_prod_dist α i₀ z fun j => hi₀_min j (Finset.mem_univ j)
        _ = 1 * ∏ j : Fin d, ‖z - α j‖ := (one_mul _).symm
        _ ≤ ‖(F.leadingCoeff : ℂ)‖ * ∏ j : Fin d, ‖z - α j‖ :=
              mul_le_mul_of_nonneg_right hlead_ge1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = ‖FC.eval z‖ := (hFC_norm z).symm
    have hcast_eq : ((thueEval F x (y : ℤ) : ℤ) : ℂ) = ((y : ℂ) ^ d) * FC.eval z := by
      simpa [z, d] using cast_thueEval_eq_pow_mul_eval (K := ℂ) F x (y : ℤ) hyC_ne
    have hnorm_thue : ‖(thueEval F x (y : ℤ) : ℂ)‖ = (y : ℝ) ^ d * ‖FC.eval z‖ := by
      have hnorm := congrArg norm hcast_eq
      rw [norm_mul, norm_pow, Complex.norm_natCast] at hnorm
      exact hnorm
    have hFC_le : ‖FC.eval z‖ ≤ max M 1 / (y : ℝ) ^ d := by
      rw [le_div_iff₀ (pow_pos hy_pos d), mul_comm]
      calc
        (y : ℝ) ^ d * ‖FC.eval z‖ = ‖(thueEval F x (y : ℤ) : ℂ)‖ := hnorm_thue.symm
        _ ≤ M := hleM
        _ ≤ max M 1 := le_max_left M 1
    refine ⟨i₀, x, y, hB_le, hy1, ?_⟩
    have hdiv_sep : ‖z - α i₀‖ ≤ ‖FC.eval z‖ / rootSepProd α i₀ :=
      (le_div_iff₀ hsep_pos).mpr hmul_le
    calc
      ‖z - α i₀‖ ≤ ‖FC.eval z‖ / rootSepProd α i₀ := hdiv_sep
      _ ≤ (max M 1 / (y : ℝ) ^ d) / rootSepProd α i₀ :=
            div_le_div_of_nonneg_right hFC_le hsep_pos.le
      _ = (max M 1 / rootSepProd α i₀) / (y : ℝ) ^ d := by ring
  obtain ⟨i₀, hi₀⟩ := fin_pigeonhole_unbounded P hP_mono hP_all
  let C₀ : ℝ := max 1 (max M 1 / rootSepProd α i₀)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hi₀' : ∀ B : ℕ, ∃ x : ℤ, ∃ y : ℕ, B ≤ y ∧ 1 ≤ y ∧
      ‖(x : ℂ) / (y : ℂ) - α i₀‖ ≤ C₀ / (y : ℝ) ^ d := by
    intro B
    obtain ⟨x, y, hBy, hy1, hdist⟩ := hi₀ B
    have hy_pow_pos : (0 : ℝ) < (y : ℝ) ^ d := pow_pos (by exact_mod_cast hy1) d
    refine ⟨x, y, hBy, hy1, hdist.trans ?_⟩
    exact div_le_div_of_nonneg_right (le_max_right _ _) hy_pow_pos.le
  by_cases him : (α i₀).im = 0
  · let r : ℝ := (α i₀).re
    have hα_eq : α i₀ = (r : ℂ) := Complex.ext_iff.mpr ⟨rfl, him⟩
    have haeval : Polynomial.aeval r FQ = 0 := by
      have hFC_eval : FC.eval (r : ℂ) = 0 := by
        rw [← hα_eq]
        exact hα_root i₀
      have hhom : Complex.ofRealHom (Polynomial.aeval r FQ) = FC.eval (r : ℂ) := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by
          ext q
          simp
        rw [hcomp, ← Polynomial.eval_map, ← map_int_eq_map_rat_complex F]
        rfl
      rw [hFC_eval] at hhom
      exact Complex.ofReal_eq_zero.mp hhom
    have hα_alg : IsAlgebraic ℚ r := ⟨FQ, hF_irr.ne_zero, haeval⟩
    have hmin_eq : FQ * C FQ.leadingCoeff⁻¹ = minpoly ℚ r :=
      minpoly.eq_of_irreducible hF_irr haeval
    have hleadQ_ne : FQ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_irr.ne_zero
    have hmin_deg : (minpoly ℚ r).natDegree = d := by
      rw [← hmin_eq, Polynomial.natDegree_mul_C (inv_ne_zero hleadQ_ne)]
      exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
    have hd_min : 3 ≤ (minpoly ℚ r).natDegree := by omega
    have hnotL :=
      PiTower.Round8ThueApproximation.thue_not_liouvilleWith_of_natDegree_ge_three
        r hα_alg hd_min (d : ℝ) (by
          rw [hmin_deg]
          have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith)
    apply hnotL
    refine ⟨C₀ + 1, Filter.frequently_atTop.mpr fun N => ?_⟩
    obtain ⟨x, y, hNy, hy1, hdist⟩ := hi₀' N
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
    have hy_pow_pos : (0 : ℝ) < (y : ℝ) ^ d := pow_pos hy_pos d
    have hne : r ≠ (x : ℝ) / (y : ℝ) := by
      intro heq
      let q : ℚ := (x : ℚ) / (y : ℚ)
      have hrat_eq : r = (q : ℝ) := by
        dsimp [q]
        rw [heq]
        push_cast
        rfl
      have hevalR : ((FQ.eval q : ℚ) : ℝ) = 0 := by
        have h1 : ((FQ.eval q : ℚ) : ℝ) = Polynomial.aeval r FQ := by
          rw [hrat_eq, Polynomial.aeval_def, Polynomial.eval_eq_sum_range,
            Polynomial.eval₂_eq_sum_range]
          push_cast
          rfl
        rw [h1, haeval]
      exact map_rat_eval_ne_zero hF_irr (by omega) q (Rat.cast_eq_zero.mp hevalR)
    have habs : |r - (x : ℝ) / (y : ℝ)| = ‖(x : ℂ) / (y : ℂ) - α i₀‖ := by
      have hsub : ((x : ℂ) / (y : ℂ) - α i₀) = (((x : ℝ) / (y : ℝ) - r : ℝ) : ℂ) := by
        rw [hα_eq]
        push_cast
        rfl
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    refine ⟨y, hNy, x, hne, ?_⟩
    rw [habs, Real.rpow_natCast]
    calc
      ‖(x : ℂ) / (y : ℂ) - α i₀‖ ≤ C₀ / (y : ℝ) ^ d := hdist
      _ < (C₀ + 1) / (y : ℝ) ^ d :=
            div_lt_div_of_pos_right (by linarith) hy_pow_pos
  · let B : ℕ := Nat.ceil (C₀ / |(α i₀).im|) + 1
    obtain ⟨x, y, hBy, hy1, hdist⟩ := hi₀' B
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
    have hy1_R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
    have hym : |(α i₀).im| ≤ ‖(x : ℂ) / (y : ℂ) - α i₀‖ := by
      have him_eq : ((x : ℂ) / (y : ℂ) - α i₀).im = - (α i₀).im := by
        have hreal : (x : ℂ) / (y : ℂ) = (((x : ℝ) / (y : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [Complex.sub_im, hreal, Complex.ofReal_im, zero_sub]
      calc
        |(α i₀).im| = |- (α i₀).im| := (abs_neg _).symm
        _ = |((x : ℂ) / (y : ℂ) - α i₀).im| := by rw [him_eq]
        _ ≤ ‖(x : ℂ) / (y : ℂ) - α i₀‖ := Complex.abs_im_le_norm _
    have hy_le_pow : (y : ℝ) ≤ (y : ℝ) ^ d := le_self_pow₀ hy1_R (by omega)
    have hdiv_le : C₀ / (y : ℝ) ^ d ≤ C₀ / (y : ℝ) :=
      div_le_div_of_nonneg_left hC₀_pos.le hy_pos hy_le_pow
    have him_pos : 0 < |(α i₀).im| := abs_pos.mpr him
    have hy_le_ceil : (y : ℝ) ≤ C₀ / |(α i₀).im| := by
      have h1 : |(α i₀).im| ≤ C₀ / (y : ℝ) := hym.trans (hdist.trans hdiv_le)
      exact (le_div_iff₀ him_pos).mpr (by rwa [le_div_iff₀ hy_pos, mul_comm] at h1)
    have hB_lt : C₀ / |(α i₀).im| < (B : ℝ) := by
      have hceil := Nat.le_ceil (C₀ / |(α i₀).im|)
      dsimp [B]
      push_cast
      linarith
    have hBy_R : (B : ℝ) ≤ (y : ℝ) := by exact_mod_cast hBy
    linarith

lemma exists_natAbs_snd_bound (F : Polynomial ℤ)
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 3 ≤ F.natDegree) (k : ℤ) :
    ∃ B : ℕ, ∀ p : ℤ × ℤ, thueEval F p.1 p.2 = k → p.2.natAbs < B := by
  obtain ⟨B, hB⟩ := exists_pos_y_bound F hF_irr hd ‖(k : ℂ)‖
  refine ⟨B, fun ⟨x, y⟩ hxy => ?_⟩
  by_contra hnot
  have hle : B ≤ y.natAbs := Nat.le_of_not_lt hnot
  by_cases hy0 : 0 ≤ y
  · have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy0
    have hlt := hB x y.natAbs hle
    rw [hy_eq, hxy] at hlt
    exact lt_irrefl _ hlt
  · have hy_neg : y < 0 := lt_of_not_ge hy0
    have hy_eq : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos hy_neg.le
    have hneg : thueEval F (-x) (y.natAbs : ℤ) = (-1 : ℤ) ^ F.natDegree * k := by
      rw [hy_eq, thueEval_neg, hxy]
    have hlt := hB (-x) y.natAbs hle
    rw [hneg] at hlt
    have hnorm_eq : ‖(((-1 : ℤ) ^ F.natDegree * k : ℤ) : ℂ)‖ = ‖(k : ℂ)‖ := by
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul]
    rw [hnorm_eq] at hlt
    exact lt_irrefl _ hlt

/-- **Thue Equation Finiteness Theorem:** For any polynomial `F : ℤ[X]` irreducible over `ℚ`
with `3 ≤ F.natDegree` and any integer `k : ℤ`, the homogeneous equation `F_hom(x, y) = k`
has only finitely many integer solutions `(x, y) : ℤ × ℤ`. -/
theorem thue_equation_finite :
    ∀ F : Polynomial ℤ,
      Irreducible (F.map (Int.castRingHom ℚ)) →
      3 ≤ F.natDegree →
      ∀ k : ℤ,
        {p : ℤ × ℤ |
          ∑ i ∈ Finset.range (F.natDegree + 1),
            F.coeff i * p.1 ^ i * p.2 ^ (F.natDegree - i) = k}.Finite := by
  intro F hF_irr hd k
  by_cases hk : k = 0
  · subst hk
    have hsing :
        {p : ℤ × ℤ |
          ∑ i ∈ Finset.range (F.natDegree + 1),
            F.coeff i * p.1 ^ i * p.2 ^ (F.natDegree - i) = 0} = {(0, 0)} :=
      thue_equation_zero_eq_singleton F hF_irr (by omega)
    rw [hsing]
    exact Set.finite_singleton (0, 0)
  · obtain ⟨B, hB⟩ := exists_natAbs_snd_bound F hF_irr hd k
    let S : Set (ℤ × ℤ) :=
      ⋃ y ∈ (Finset.Icc (-(B : ℤ)) (B : ℤ) : Set ℤ),
        (fun x : ℤ => (x, y)) '' {x : ℤ | thueEval F x y = k}
    have hS_fin : S.Finite := by
      refine (Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet.biUnion fun y _ => ?_
      exact (finite_fst_of_fixed_snd F (by omega) y k).image (fun x => (x, y))
    refine hS_fin.subset fun ⟨x, y⟩ hp => ?_
    have hnat : y.natAbs < B := hB (x, y) hp
    have hy_mem : y ∈ (Finset.Icc (-(B : ℤ)) (B : ℤ) : Set ℤ) := by
      rw [Finset.mem_coe, Finset.mem_Icc]
      have habs : |y| ≤ (B : ℤ) := by
        rw [← Int.natCast_natAbs y]
        exact_mod_cast hnat.le
      exact abs_le.mp habs
    exact Set.mem_biUnion hy_mem ⟨x, hp, rfl⟩

/- ## Section 4: O3 Controls (Degree 2 and Reducible Quartic) -/

/-- Recursive Pell solution sequence for `x^2 - 2 y^2 = 1`. -/
def pellPair : ℕ → ℤ × ℤ
  | 0 => (3, 2)
  | n + 1 => (3 * (pellPair n).1 + 4 * (pellPair n).2, 2 * (pellPair n).1 + 3 * (pellPair n).2)

lemma pellPair_spec (n : ℕ) : (pellPair n).1 ^ 2 - 2 * (pellPair n).2 ^ 2 = 1 := by
  induction n with
  | zero => norm_num [pellPair]
  | succ n ih =>
    dsimp [pellPair]
    linear_combination ih

lemma pellPair_pos (n : ℕ) : 0 < (pellPair n).1 ∧ 0 < (pellPair n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp [pellPair]
    omega

lemma pellPair_snd_strictMono : StrictMono fun n => (pellPair n).2 := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have ⟨hx, hy⟩ := pellPair_pos n
  dsimp [pellPair]
  omega

/-- Degree-2 O3 control: Pell's equation `x^2 - 2 y^2 = 1` has infinitely many solutions. -/
theorem o3_pell_degree_two_infinite :
    {p : ℤ × ℤ | p.1 ^ 2 - 2 * p.2 ^ 2 = 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := pellPair) ?_ pellPair_spec
  intro m n hmn
  exact pellPair_snd_strictMono.injective (congrArg Prod.snd hmn)

/-- Reducible quartic O3 control: `(x^2 - 2 y^2)^2 = 1` has infinitely many solutions. -/
theorem o3_reducible_quartic_infinite :
    {p : ℤ × ℤ | (p.1 ^ 2 - 2 * p.2 ^ 2) ^ 2 = 1}.Infinite := by
  refine o3_pell_degree_two_infinite.mono fun p hp => ?_
  simp only [Set.mem_ofPred_eq] at hp ⊢
  rw [hp, one_pow]

end PiTower.Staging.W16B2ThueEquationFiniteness
