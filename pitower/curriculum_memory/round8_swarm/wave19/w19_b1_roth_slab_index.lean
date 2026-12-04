import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Minpoly.Field
import PiTower.Verified.Round8RothIndexTheoremMVar
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8ThueApproximation
import PiTower.Verified.SiegelAndSubharmonicBounds

/-
# Two-Sided and Upper-Tail Multivariate Roth Slab Index Theorem

This module proves the two-sided central slab variant `roth_slab_index_two_sided`
of the multivariate Roth index theorem and derives the upper-tail `RothSlabIndex`
interface `roth_slab_index`, together with O3 slab-violation controls.
-/

namespace PiTower.Staging.W19B1RothSlabIndex

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate
open PiTower.Round8ThueApproximation
open PiTower.SiegelAndSubharmonicBounds
open PiTower.Round8RothIndexTheoremMVar

/- Section 1: Verbatim Pinned Slab Interfaces -/

def RothSlabIndex : Prop := ∀ α : ℝ, IsAlgebraic ℚ α → ∃ B : ℕ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ m : ℕ, 16 * Real.log (8 * ((minpoly ℚ α).natDegree : ℝ)) ≤ ε ^ 2 * (m : ℝ) → ∀ r : Fin m → ℕ, (∀ h, 1 ≤ r h) → ∃ P : MvPolynomial (Fin m) ℤ, P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧ (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h)) ∧ (∀ j ∈ P.support, (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)) ∧ RothIndexGE P (fun _ => α) r ((m : ℝ) / 2 * (1 - ε))

def RothSlabIndexTwoSided : Prop := ∀ α : ℝ, IsAlgebraic ℚ α → ∃ B : ℕ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ m : ℕ, 16 * Real.log (8 * ((minpoly ℚ α).natDegree : ℝ)) ≤ ε ^ 2 * (m : ℝ) → ∀ r : Fin m → ℕ, (∀ h, 1 ≤ r h) → ∃ P : MvPolynomial (Fin m) ℤ, P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧ (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h)) ∧ (∀ j ∈ P.support, (m : ℝ) / 2 * (1 - ε) ≤ (∑ h, (j h : ℝ) / (r h : ℝ)) ∧ (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)) ∧ RothIndexGE P (fun _ => α) r ((m : ℝ) / 2 * (1 - ε))

/- Section 2: Upper-Tail Reflection Bound -/

private lemma roth_upper_tail_card_le (m : ℕ) (r : Fin m → ℕ) (hr : ∀ h, 1 ≤ r h)
    (ε : ℝ) :
    ((Fintype.piFinset fun h => Finset.range (r h + 1)).filter fun i =>
        (m : ℝ) / 2 * (1 + ε) < ∑ h, (i h : ℝ) / (r h : ℝ)).card ≤
      ((Fintype.piFinset fun h => Finset.range (r h + 1)).filter fun i =>
        ∑ h, (i h : ℝ) / (r h : ℝ) < (m : ℝ) / 2 * (1 - ε)).card := by
  let Bbox := Fintype.piFinset fun h => Finset.range (r h + 1)
  let S_hi := Bbox.filter fun i => (m : ℝ) / 2 * (1 + ε) < ∑ h, (i h : ℝ) / (r h : ℝ)
  let S_lo := Bbox.filter fun i => ∑ h, (i h : ℝ) / (r h : ℝ) < (m : ℝ) / 2 * (1 - ε)
  let inv : (Fin m → ℕ) → (Fin m → ℕ) := fun i h => r h - i h
  refine Finset.card_le_card_of_injOn inv ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_box, hi_gt⟩
    have hi_le : ∀ h, i h ≤ r h := fun h =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hi_box h))
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun h =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)), ?_⟩
    have hsum_inv : ∑ h : Fin m, ((inv i h : ℕ) : ℝ) / (r h : ℝ) =
        (m : ℝ) - ∑ h : Fin m, (i h : ℝ) / (r h : ℝ) := by
      have hterm : ∀ h : Fin m, ((inv i h : ℕ) : ℝ) / (r h : ℝ) =
          1 - (i h : ℝ) / (r h : ℝ) := by
        intro h
        have hr_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr h)
        dsimp [inv]
        rw [Nat.cast_sub (hi_le h)]
        field_simp [hr_pos.ne']
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum_inv]
    linarith
  · intro i₁ hi₁ i₂ hi₂ h_eq
    have hi₁_le : ∀ h, i₁ h ≤ r h := fun h =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hi₁).1 h))
    have hi₂_le : ∀ h, i₂ h ≤ r h := fun h =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hi₂).1 h))
    ext h
    have hh := congr_fun h_eq h
    dsimp [inv] at hh
    have h1 := hi₁_le h
    have h2 := hi₂_le h
    omega

/- Section 3: Two-Sided and Upper-Tail Multivariate Roth Slab Index Theorems -/

/-- Two-sided central slab multivariate Roth index theorem. -/
theorem roth_slab_index_two_sided : RothSlabIndexTwoSided := by
  intro α hα
  let f := minpoly ℚ α
  let d := f.natDegree
  have hd0 : 0 < d := minpoly.natDegree_pos hα.isIntegral
  obtain ⟨c₀, fZ, hc₀, hfZ⟩ := clear_rat_poly_denoms f
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hfZ_coeff : ∀ i, (fZ.coeff i : ℚ) = (c₀ : ℚ) * f.coeff i := fun i => by
    simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using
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
    have hmap : (fZ.map (algebraMap ℤ ℚ)).aeval α = fZ.aeval α := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ,
        ← Polynomial.aeval_def]
    rw [← hmap, hfZ, map_mul, minpoly.aeval, mul_zero]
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
  refine ⟨4 * Mf, by omega, fun ε hε0 hε1 m hm r hr => ?_⟩
  let κ := (h : Fin m) → Fin (r h + 1)
  let Bbox := Fintype.piFinset fun h => Finset.range (r h + 1)
  let S_lo := Bbox.filter fun i => (∑ h, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε)
  let S_hi := Bbox.filter fun i => (m : ℝ) / 2 * (1 + ε) < (∑ h, (i h : ℝ) / (r h : ℝ))
  let S_slab := Bbox.filter fun i =>
    (m : ℝ) / 2 * (1 - ε) ≤ (∑ h, (i h : ℝ) / (r h : ℝ)) ∧
      (∑ h, (i h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)
  let S_idx := { i : κ // (∑ h : Fin m, ((i h : ℕ) : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε) }
  let SlabPred : κ → Prop := fun j =>
    (m : ℝ) / 2 * (1 - ε) ≤ (∑ h : Fin m, ((j h : ℕ) : ℝ) / (r h : ℝ)) ∧
      (∑ h : Fin m, ((j h : ℕ) : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)
  let Slab := { j : κ // SlabPred j }
  have hS_idx_le : (Fintype.card S_idx : ℝ) ≤ (S_lo.card : ℝ) := by
    let toS : S_idx → S_lo := fun i => ⟨fun h => (i.1 h : ℕ), Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr (i.1 h).isLt, i.2⟩⟩
    have htoS_inj : Function.Injective toS := by
      intro i₁ i₂ h
      refine Subtype.ext (funext fun k => Fin.ext ?_)
      exact congr_fun (congr_arg Subtype.val h) k
    have hcard_le : Fintype.card S_idx ≤ S_lo.card := by
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective toS htoS_inj
    exact_mod_cast hcard_le
  have hS_slab_le : S_slab.card ≤ Fintype.card Slab := by
    let toSlab : S_slab → Slab := fun i =>
      ⟨fun h => ⟨i.1 h, Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp i.2).1 h)⟩,
        (Finset.mem_filter.mp i.2).2⟩
    have htoSlab_inj : Function.Injective toSlab := by
      intro i₁ i₂ h
      refine Subtype.ext (funext fun k => ?_)
      exact congr_arg (fun j : Slab => (j.1 k : ℕ)) h
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective toSlab htoSlab_inj
  have hS_lo_bound : (S_lo.card : ℝ) ≤ (∏ h, ((r h : ℝ) + 1)) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) :=
    roth_subsimplex_card_le m r hr ε hε0 hε1
  have hS_hi_le : S_hi.card ≤ S_lo.card := roth_upper_tail_card_le m r hr ε
  have h8d_exp : 8 * (d : ℝ) ≤ Real.exp (ε ^ 2 * (m : ℝ) / 16) := by
    have hlog_le : Real.log (8 * (d : ℝ)) ≤ ε ^ 2 * (m : ℝ) / 16 := by linarith
    have h8d_pos : (0 : ℝ) < 8 * (d : ℝ) := by positivity
    calc 8 * (d : ℝ) = Real.exp (Real.log (8 * (d : ℝ))) := (Real.exp_log h8d_pos).symm
      _ ≤ Real.exp (ε ^ 2 * (m : ℝ) / 16) := Real.exp_le_exp.mpr hlog_le
  have hd_exp : (d : ℝ) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) ≤ 1 / 8 := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp (ε ^ 2 * (m : ℝ) / 16) := Real.exp_pos _
    rw [mul_inv_le_iff₀ hexp_pos]
    linarith
  have hexp_le_one_eighth : Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) ≤ 1 / 8 := by
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
    calc Real.exp (-(ε ^ 2 * (m : ℝ) / 16))
        = 1 * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) := (one_mul _).symm
      _ ≤ (d : ℝ) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) :=
            mul_le_mul_of_nonneg_right hd_ge (Real.exp_pos _).le
      _ ≤ 1 / 8 := hd_exp
  let M : ℕ := Fintype.card (S_idx × Fin d)
  let N : ℕ := Fintype.card κ
  let N_slab : ℕ := Fintype.card Slab
  have hN_eq : N = ∏ h : Fin m, (r h + 1) := by simp [N, κ, Fintype.card_pi]
  have hBbox_card : Bbox.card = N := by
    dsimp [Bbox]
    rw [Fintype.card_piFinset]
    simp_rw [Finset.card_range]
    exact hN_eq.symm
  have hN_pos : 1 ≤ N := by
    rw [hN_eq]
    exact Finset.prod_pos fun h _ => Nat.succ_pos _
  have hN_cast : (N : ℝ) = ∏ h : Fin m, ((r h : ℝ) + 1) := by
    rw [hN_eq]; push_cast; rfl
  have h8M_le_N : 8 * M ≤ N := by
    have hM_real : (M : ℝ) = (d : ℝ) * (Fintype.card S_idx : ℝ) := by
      dsimp [M]; rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]; push_cast; rfl
    have hM_le : (M : ℝ) ≤ (N : ℝ) / 8 := by
      calc (M : ℝ) = (d : ℝ) * (Fintype.card S_idx : ℝ) := hM_real
        _ ≤ (d : ℝ) * (S_lo.card : ℝ) := mul_le_mul_of_nonneg_left hS_idx_le (Nat.cast_nonneg d)
        _ ≤ (d : ℝ) * ((∏ h, ((r h : ℝ) + 1)) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16))) :=
              mul_le_mul_of_nonneg_left hS_lo_bound (Nat.cast_nonneg d)
        _ = (N : ℝ) * ((d : ℝ) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16))) := by
              rw [← hN_cast]; ring
        _ ≤ (N : ℝ) * (1 / 8) := mul_le_mul_of_nonneg_left hd_exp (Nat.cast_nonneg N)
        _ = (N : ℝ) / 8 := by ring
    exact_mod_cast (by linarith : (8 * (M : ℝ) ≤ (N : ℝ)))
  have h8S_lo_le_N : 8 * S_lo.card ≤ N := by
    have hle : (S_lo.card : ℝ) ≤ (N : ℝ) / 8 := by
      calc (S_lo.card : ℝ)
          ≤ (∏ h, ((r h : ℝ) + 1)) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) := hS_lo_bound
        _ = (N : ℝ) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) := by rw [hN_cast]
        _ ≤ (N : ℝ) * (1 / 8) := mul_le_mul_of_nonneg_left hexp_le_one_eighth (Nat.cast_nonneg N)
        _ = (N : ℝ) / 8 := by ring
    exact_mod_cast (by linarith : (8 * (S_lo.card : ℝ) ≤ (N : ℝ)))
  have hBbox_cover : Bbox ⊆ S_lo ∪ (S_hi ∪ S_slab) := by
    intro i hi
    by_cases h1 : (∑ h : Fin m, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
    · by_cases h2 : (m : ℝ) / 2 * (1 + ε) < ∑ h : Fin m, (i h : ℝ) / (r h : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hi, not_lt.mp h1, not_lt.mp h2⟩))
  have hN_cover : N ≤ S_lo.card + S_hi.card + S_slab.card := by
    calc N = Bbox.card := hBbox_card.symm
      _ ≤ (S_lo ∪ (S_hi ∪ S_slab)).card := Finset.card_le_card hBbox_cover
      _ ≤ S_lo.card + (S_hi ∪ S_slab).card := Finset.card_union_le _ _
      _ ≤ S_lo.card + (S_hi.card + S_slab.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S_lo.card + S_hi.card + S_slab.card := by ring
  have h3N_le_4N_slab : 3 * N ≤ 4 * N_slab := by
    have h_slab_bound : 3 * N ≤ 4 * S_slab.card := by omega
    exact le_trans h_slab_bound (Nat.mul_le_mul_left 4 hS_slab_le)
  have hN_slab_le_N : N_slab ≤ N := Fintype.card_subtype_le SlabPred
  have hN_slab_pos : 1 ≤ N_slab := by omega
  have hMN_slab : M < N_slab := by omega
  have hexp_le_one : (M + (N_slab - M) - 1) / (N_slab - M) ≤ 1 := by
    have hlt : M + (N_slab - M) - 1 < 2 * (N_slab - M) := by omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
  let R : ℕ := ∑ h : Fin m, r h
  let mat : (S_idx × Fin d) → κ → ℤ := fun il j =>
    let s := ∑ h : Fin m, ((j h : ℕ) - (il.1.1 h : ℕ))
    (∏ h : Fin m, ((j h : ℕ).choose (il.1.1 h : ℕ) : ℤ)) *
      (c₀ : ℤ) ^ (R - s) * powCoeff d c₀ hd0 a s il.2
  let mat_slab : (S_idx × Fin d) → Slab → ℤ := fun il j => mat il j.1
  let Bnd : ℕ := (2 * Mf) ^ R
  have hBnd_pos : 1 ≤ Bnd := Nat.one_le_pow _ _ (by omega)
  have hmat_bound : ∀ il j, |mat il j| ≤ (Bnd : ℤ) := by
    rintro ⟨⟨i, hi⟩, l⟩ j
    let s : ℕ := ∑ h : Fin m, ((j h : ℕ) - (i h : ℕ))
    have hs_le_R : s ≤ R := Finset.sum_le_sum fun h _ =>
      le_trans (Nat.sub_le _ _) (Nat.lt_succ_iff.mp (j h).isLt)
    have hc₀_le_Z : (c₀ : ℤ) ≤ (Mf : ℤ) := by exact_mod_cast hc₀_le_Mf
    have hch_le : |∏ h : Fin m, ((j h : ℕ).choose (i h : ℕ) : ℤ)| ≤ (2 : ℤ) ^ R := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun h _ => Int.natCast_nonneg _)]
      have hprod : (∏ h : Fin m, ((j h : ℕ).choose (i h : ℕ) : ℤ)) ≤ ∏ h : Fin m, (2 : ℤ) ^ (r h) := by
        refine Finset.prod_le_prod₀ (fun h _ => Int.natCast_nonneg _) fun h _ => ?_
        have hch : (j h : ℕ).choose (i h : ℕ) ≤ 2 ^ (r h) :=
          le_trans (Nat.choose_le_two_pow _ _)
            (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (j h).isLt))
        exact_mod_cast hch
      rwa [Finset.prod_pow_eq_pow_sum] at hprod
    have hpow_le : (c₀ : ℤ) ^ (R - s) * |powCoeff d c₀ hd0 a s l| ≤ (Mf : ℤ) ^ R := by
      have h1 := pow_le_pow_left₀ (Int.natCast_nonneg c₀) hc₀_le_Z (R - s)
      have h2 := powCoeff_abs_le d c₀ Mf hd0 a hMf_bound s l
      have hmul := mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (Int.natCast_nonneg Mf) _)
      rwa [← pow_add, Nat.sub_add_cancel hs_le_R] at hmul
    have hBnd_eq : (Bnd : ℤ) = (2 : ℤ) ^ R * (Mf : ℤ) ^ R := by
      dsimp [Bnd]; exact_mod_cast mul_pow 2 Mf R
    dsimp [mat]
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg c₀) _), mul_assoc, hBnd_eq]
    exact mul_le_mul hch_le hpow_le (by positivity) (by positivity)
  have hmat_slab_bound : ∀ il j, |mat_slab il j| ≤ (Bnd : ℤ) := fun il j => hmat_bound il j.1
  let H : ℕ := (N_slab * Bnd) ^ ((M + (N_slab - M) - 1) / (N_slab - M))
  have hcard : (Fintype.card Slab * Bnd * H + 1) ^ Fintype.card (S_idx × Fin d) <
      (H + 1) ^ Fintype.card Slab := by
    have hcard0 := siegel_sharp_height_ok hMN_slab hBnd_pos
    change (N_slab * Bnd * H + 1) ^ M < (H + 1) ^ N_slab at hcard0
    exact hcard0
  obtain ⟨v_slab, hv_slab_nz, hv_slab_H, hv_slab_eq⟩ :=
    siegel_pigeonhole_int mat_slab Bnd H hmat_slab_bound hcard
  have hN_le_twoR : N ≤ 2 ^ R := by
    rw [hN_eq]
    calc ∏ h : Fin m, (r h + 1) ≤ ∏ h : Fin m, 2 ^ (r h) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            fun h _ => succ_le_two_pow_of_pos (r h) (hr h)
      _ = 2 ^ R := Finset.prod_pow_eq_pow_sum Finset.univ r 2
  have hH_le : H ≤ (4 * Mf) ^ R := by
    have hNB_pos : 1 ≤ N_slab * Bnd := Nat.mul_pos hN_slab_pos hBnd_pos
    calc H ≤ (N_slab * Bnd) ^ 1 := Nat.pow_le_pow_right hNB_pos hexp_le_one
      _ = N_slab * Bnd := pow_one _
      _ ≤ N * Bnd := Nat.mul_le_mul_right Bnd hN_slab_le_N
      _ ≤ 2 ^ R * (2 * Mf) ^ R := Nat.mul_le_mul_right Bnd hN_le_twoR
      _ = (4 * Mf) ^ R := by rw [← mul_pow]; ring_nf
  let v : κ → ℤ := fun j => if hj : SlabPred j then v_slab ⟨j, hj⟩ else 0
  let P : MvPolynomial (Fin m) ℤ := polyOfBox r v
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hv_slab_nz
    intro hP0
    have hc := congr_arg (fun q : MvPolynomial (Fin m) ℤ => q.coeff (boxToFinsupp r j₀.1)) hP0
    rw [coeff_polyOfBox] at hc
    split_ifs at hc with h_in
    · have hj_eq : (fun k => (⟨boxToFinsupp r j₀.1 k, h_in k⟩ : Fin (r k + 1))) = j₀.1 := by
        ext k; rfl
      rw [hj_eq, AddMonoidAlgebra.coeff_zero] at hc
      have hv_eq : v j₀.1 = v_slab j₀ := by simp [v, j₀.2]
      rw [hv_eq] at hc
      exact hj₀ hc
    · exact absurd (fun k => (j₀.1 k).isLt) h_in
  · intro h
    rw [MvPolynomial.degreeOf_le_iff]
    intro b hb
    have hb_ne : P.coeff b ≠ 0 := MvPolynomial.mem_support_iff.mp hb
    by_contra hnot
    have hlt : ¬ ∀ k : Fin m, b k < r k + 1 := fun hall => hnot (Nat.lt_succ_iff.mp (hall h))
    have hc0 : P.coeff b = 0 := by
      dsimp [P]
      rw [coeff_polyOfBox]
      exact dite_eq_right_iff.mpr (fun hall => absurd hall hlt)
    exact hb_ne hc0
  · intro b
    dsimp [P]
    rw [coeff_polyOfBox]
    split_ifs with hb
    · dsimp [v]
      split_ifs with hslab
      · exact le_trans (hv_slab_H _) (by exact_mod_cast hH_le)
      · rw [abs_zero]; positivity
    · rw [abs_zero]; positivity
  · intro b hb
    have hb_ne : P.coeff b ≠ 0 := MvPolynomial.mem_support_iff.mp hb
    have hb_box : ∀ k : Fin m, b k < r k + 1 := by
      by_contra hnot
      have hc0 : P.coeff b = 0 := by
        dsimp [P]
        rw [coeff_polyOfBox]
        exact dite_eq_right_iff.mpr (fun hall => absurd hall hnot)
      exact hb_ne hc0
    let j : κ := fun k => ⟨b k, hb_box k⟩
    have hj_slab : SlabPred j := by
      by_contra hnot
      have hc0 : P.coeff b = 0 := by
        dsimp [P]
        rw [coeff_polyOfBox]
        split_ifs
        dsimp [v]
        split_ifs with h2
        · exact absurd h2 hnot
        · rfl
      exact hb_ne hc0
    simpa [j] using hj_slab
  · intro i hi
    by_cases hi_box : ∀ h : Fin m, i h < r h + 1
    · let i' : S_idx := ⟨fun h => ⟨i h, hi_box h⟩, by simpa using hi⟩
      have hc₀R_ne : (c₀ : ℝ) ^ R ≠ 0 := pow_ne_zero R hc₀_pos.ne'
      have hmul_eq : (c₀ : ℝ) ^ R * (rothShift P (fun _ => α)).coeff i =
          ∑ l : Fin d, (∑ j : κ, (mat (i', l) j : ℝ) * (v j : ℝ)) * α ^ (l : ℕ) := by
        dsimp [P]
        rw [coeff_rothShift_polyOfBox, Finset.mul_sum]
        have hterm : ∀ j : κ,
            (c₀ : ℝ) ^ R * ((v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
              α ^ (∑ h : Fin m, ((j h : ℕ) - i h))) =
            ∑ l : Fin d, ((mat (i', l) j : ℝ) * (v j : ℝ)) * α ^ (l : ℕ) := by
          intro j
          let s : ℕ := ∑ h : Fin m, ((j h : ℕ) - i h)
          have hs_le : s ≤ R := Finset.sum_le_sum fun h _ =>
            le_trans (Nat.sub_le _ _) (Nat.lt_succ_iff.mp (j h).isLt)
          have hc₀_split : (c₀ : ℝ) ^ R * α ^ s =
              (c₀ : ℝ) ^ (R - s) * ∑ l : Fin d, (powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ) := by
            rw [← powCoeff_eval d c₀ hd0 a α hrel s, ← mul_assoc, ← pow_add,
              Nat.sub_add_cancel hs_le]
          have hdist : (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                ((c₀ : ℝ) ^ (R - s) * ∑ l : Fin d, (powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ)) =
              ∑ l : Fin d, (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                ((c₀ : ℝ) ^ (R - s) * ((powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
          calc (c₀ : ℝ) ^ R * ((v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                  α ^ s)
              = (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                  ((c₀ : ℝ) ^ R * α ^ s) := by ring
            _ = (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                  ((c₀ : ℝ) ^ (R - s) * ∑ l : Fin d, (powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ)) := by
                    rw [hc₀_split]
            _ = ∑ l : Fin d, (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                  ((c₀ : ℝ) ^ (R - s) * ((powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ))) := hdist
            _ = ∑ l : Fin d, ((mat (i', l) j : ℝ) * (v j : ℝ)) * α ^ (l : ℕ) := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  have hi'_apply : ∀ h, (i'.1 h : ℕ) = i h := fun _ => rfl
                  simp only [mat, hi'_apply, Int.cast_mul, Int.cast_prod, Int.cast_natCast,
                    Int.cast_pow]
                  ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
      have hzero_rhs : (∑ l : Fin d, (∑ j : κ, (mat (i', l) j : ℝ) * (v j : ℝ)) * α ^ (l : ℕ)) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        have hZ : (∑ j : κ, mat (i', l) j * v j) = 0 := by
          have hite : ∑ j : κ, mat (i', l) j * v j =
              ∑ j : κ, if SlabPred j then mat (i', l) j * v j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : SlabPred j
            · simp [hj]
            · simp [v, hj]
          rw [hite, ← Finset.sum_filter]
          have hsub : ∑ j ∈ Finset.univ.filter SlabPred, mat (i', l) j * v j =
              ∑ j : Slab, mat_slab (i', l) j * v_slab j := by
            rw [Finset.sum_subtype (Finset.univ.filter SlabPred) (p := SlabPred) (by simp)
              (fun j => mat (i', l) j * v j)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [mat_slab, v, j.2]
          rw [hsub]
          exact hv_slab_eq (i', l)
        have hR : (∑ j : κ, (mat (i', l) j : ℝ) * (v j : ℝ)) = 0 := by
          exact_mod_cast hZ
        rw [hR, zero_mul]
      rw [hzero_rhs] at hmul_eq
      exact (mul_eq_zero.mp hmul_eq).resolve_left hc₀R_ne
    · push Not at hi_box
      obtain ⟨h₀, hh₀⟩ := hi_box
      dsimp [P]
      rw [coeff_rothShift_polyOfBox]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj_lt : (j h₀ : ℕ) < i h₀ := Nat.lt_of_lt_of_le (j h₀).isLt hh₀
      have hch0 : ((j h₀ : ℕ).choose (i h₀) : ℝ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt hj_lt]; simp
      have hprod0 : (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h₀) hch0
      rw [hprod0, mul_zero, zero_mul]

/-- Verbatim upper-tail Roth slab index theorem, obtained from the two-sided slab theorem. -/
theorem roth_slab_index : RothSlabIndex := by
  intro α hα
  obtain ⟨B, hB, h⟩ := roth_slab_index_two_sided α hα
  refine ⟨B, hB, fun ε hε0 hε1 m hm r hr => ?_⟩
  obtain ⟨P, hP0, hdeg, hcoeff, hslab, hidx⟩ := h ε hε0 hε1 m hm r hr
  exact ⟨P, hP0, hdeg, hcoeff, fun j hj => (hslab j hj).2, hidx⟩

/- Section 4: O3 Slab-Violation Controls -/

/-- O3 upper-slab control: for `m ≥ 1`, `ε < 1`, and `∀ h, 1 ≤ r h`, the top monomial violates the upper slab bound. -/
theorem o3_top_monomial_violates_upper_slab :
    ∀ (m : ℕ), 1 ≤ m → ∀ ε : ℝ, ε < 1 → ∀ r : Fin m → ℕ, (∀ h, 1 ≤ r h) →
      ∃ j ∈ (∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) ℤ) ^ r h).support,
        ¬ ((∑ h, (j h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)) := by
  intro m hm ε hε1 r hr
  let j : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm r
  have hmon : (∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) ℤ) ^ r h) =
      MvPolynomial.monomial j (1 : ℤ) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
    · refine Finset.prod_congr rfl fun h _ => ?_
      simp [j]
    · intro _; simp
  refine ⟨j, ?_, ?_⟩
  · rw [hmon, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial]
    simp
  · have hsum : (∑ h : Fin m, (j h : ℝ) / (r h : ℝ)) = (m : ℝ) := by
      have hterm : ∀ h : Fin m, (j h : ℝ) / (r h : ℝ) = 1 := fun h => by
        have hr_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr h)
        have hjh : j h = r h := by simp [j]
        rw [hjh, div_self hr_pos.ne']
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    nlinarith

/-- O3 lower-slab control: for `m ≥ 1`, `0 < ε < 1`, and `∀ h, 1 ≤ r h`, the constant polynomial `1` has support element `0` violating the lower slab bound. -/
theorem o3_constant_one_violates_lower_slab :
    ∀ (m : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ r : Fin m → ℕ, (∀ h, 1 ≤ r h) →
      (0 : Fin m →₀ ℕ) ∈ (1 : MvPolynomial (Fin m) ℤ).support ∧
        ¬ ((m : ℝ) / 2 * (1 - ε) ≤ ∑ h, (((0 : Fin m →₀ ℕ) h : ℝ) / (r h : ℝ))) := by
  intro m hm ε _ hε1 r _
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff]
    simp
  · have hsum : (∑ h : Fin m, (((0 : Fin m →₀ ℕ) h : ℝ) / (r h : ℝ))) = 0 := by simp
    rw [hsum]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    nlinarith

end

end PiTower.Staging.W19B1RothSlabIndex
