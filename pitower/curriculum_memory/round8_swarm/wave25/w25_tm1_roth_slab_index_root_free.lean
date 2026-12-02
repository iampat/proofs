import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.Padics.PadicIntegers
import PiTower.Verified.Round8RothIndexTheoremMVar
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8ThueApproximation
import PiTower.Verified.SiegelAndSubharmonicBounds

/-
# Root-Free Multivariate Roth Slab Index Theorem

This module proves `roth_slab_index_root_free` for a monic `ℚ`-irreducible integer
polynomial `F`, constructing a nonzero auxiliary polynomial `P : MvPolynomial (Fin m) ℤ`
with uniform box bounds, upper-tail support bound, and simultaneous vanishing below index
`(m / 2) * (1 - ε)` at every real root and every `ℤ_[ℓ]` root of `F`, together with an
O3 slab-index compatibility control `o3_roth_slab_root_free_impossible_above_upper_slab`.
-/

namespace PiTower.Staging.W25TM1RothSlabIndexRootFree

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate (rothShift RothIndexGE)
open PiTower.Round8ThueApproximation (powCoeff powCoeff_abs_le)
open PiTower.SiegelAndSubharmonicBounds (siegel_pigeonhole_int siegel_sharp_height_ok)
open PiTower.Round8RothIndexTheoremMVar
  (roth_subsimplex_card_le boxToFinsupp boxToFinsupp_apply polyOfBox coeff_polyOfBox
    succ_le_two_pow_of_pos)

/- Section 1: Shared Interface -/

/-- Root-free multivariate Roth slab index statement for a monic `ℚ`-irreducible integer
polynomial `F`, producing a nonzero auxiliary polynomial with uniform coefficient bound,
upper-tail support bound, and simultaneous vanishing below index `(m / 2) * (1 - ε)` at
every real root and every `ℤ_[ℓ]` root of `F`. -/
def RothSlabIndexRootFree : Prop :=
  ∀ (F : Polynomial ℤ), F.Monic → Irreducible (F.map (Int.castRingHom ℚ)) →
    ∃ B : ℕ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ m : ℕ, 16 * Real.log (8 * (F.natDegree : ℝ)) ≤ ε ^ 2 * (m : ℝ) →
        ∀ r : Fin m → ℕ, (∀ h, 1 ≤ r h) →
          ∃ P : MvPolynomial (Fin m) ℤ, P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧
            (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h)) ∧
            (∀ j ∈ P.support, (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)) ∧
            (∀ α : ℝ, Polynomial.aeval α F = 0 → RothIndexGE P (fun _ => α) r ((m : ℝ) / 2 * (1 - ε))) ∧
            (∀ (ℓ : ℕ) [Fact ℓ.Prime] (θ : ℤ_[ℓ]), Polynomial.aeval θ F = 0 →
              ∀ i : Fin m →₀ ℕ, (∑ h, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε) →
                (MvPolynomial.aeval (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C θ : MvPolynomial (Fin m) ℤ_[ℓ])) P).coeff i = 0)

/- Section 2: Power Reduction, Shift Expansion, and Reflection Cardinality -/

private lemma monic_natDegree_pos_of_irreducible_map (F : Polynomial ℤ) (hF : F.Monic)
    (hIrr : Irreducible (F.map (Int.castRingHom ℚ))) : 0 < F.natDegree := by
  by_contra hd0
  have hd : F.natDegree = 0 := Nat.eq_zero_of_not_pos hd0
  have hF_eq : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hlead : F.coeff 0 = 1 := by
    have hlc := hF.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at hlc
    exact hlc
  have hF1 : F = 1 := by
    rw [hF_eq, hlead, Polynomial.C_1]
  have hmap1 : F.map (Int.castRingHom ℚ) = 1 := by
    rw [hF1, Polynomial.map_one]
  exact hIrr.not_isUnit (hmap1 ▸ isUnit_one)

private lemma pow_natDegree_eq_neg_sum_of_monic_aeval_zero {R : Type*} [CommRing R] [Algebra ℤ R]
    (F : Polynomial ℤ) (hF : F.Monic) (z : R) (hz : Polynomial.aeval z F = 0) :
    z ^ F.natDegree = - ∑ i ∈ Finset.range F.natDegree, (F.coeff i : R) * z ^ i := by
  have hsum : ∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i : R) * z ^ i = 0 := by
    have h := hz
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self F.natDegree)] at h
    simpa only [eq_intCast] using h
  rw [Finset.sum_range_succ] at hsum
  have hlead : F.coeff F.natDegree = 1 := hF.leadingCoeff
  rw [hlead, Int.cast_one, one_mul] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private lemma powCoeff_eval_ring {R : Type*} [CommRing R] (d : ℕ) (hd : 0 < d) (a : ℕ → ℤ)
    (z : R) (hrel : z ^ d = - ∑ i ∈ Finset.range d, (a i : R) * z ^ i) (n : ℕ) :
    z ^ n = ∑ l : Fin d, (powCoeff d 1 hd a n l : R) * z ^ (l : ℕ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [Finset.sum_eq_single (0 : Fin (d' + 1))]
    · simp [powCoeff]
    · intro l _ hl
      have hl0 : l.val ≠ 0 := fun h => hl (Fin.ext h)
      simp [powCoeff, hl0]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  | succ n ih =>
    have hstep : z ^ (n + 1) =
        ∑ l : Fin (d' + 1), (powCoeff (d' + 1) 1 hd a n l : R) * z ^ (l.val + 1) := by
      calc z ^ (n + 1) = z * z ^ n := by ring
        _ = z * ∑ l : Fin (d' + 1), (powCoeff (d' + 1) 1 hd a n l : R) * z ^ l.val := by rw [ih]
        _ = ∑ l : Fin (d' + 1), (powCoeff (d' + 1) 1 hd a n l : R) * z ^ (l.val + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [pow_succ']
            ring
    rw [hstep, Fin.sum_univ_castSucc]
    have hsplit : ∑ l : Fin (d' + 1), (powCoeff (d' + 1) 1 hd a (n + 1) l : R) * z ^ l.val =
        (∑ l : Fin (d' + 1), if 0 < l.val then
          (powCoeff (d' + 1) 1 hd a n ⟨l.val - 1, by omega⟩ : R) * z ^ l.val else 0) -
          (powCoeff (d' + 1) 1 hd a n ⟨d' + 1 - 1, by omega⟩ : R) *
            ∑ l : Fin (d' + 1), (a l.val : R) * z ^ l.val := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [powCoeff]
      split_ifs <;> push_cast <;> ring
    have hfirst : (∑ l : Fin (d' + 1), if 0 < l.val then
          (powCoeff (d' + 1) 1 hd a n ⟨l.val - 1, by omega⟩ : R) * z ^ l.val else 0) =
        ∑ k : Fin d', (powCoeff (d' + 1) 1 hd a n k.castSucc : R) * z ^ (k.val + 1) := by
      rw [Fin.sum_univ_succ]
      have h0 : ¬ (0 : ℕ) < (0 : Fin (d' + 1)).val := by simp
      simp only [h0, ite_false, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · simp only [Fin.val_succ, Nat.add_sub_cancel]; rfl
      · exact False.elim (hk (Nat.succ_pos k.val))
    have hrel' : ∑ l : Fin (d' + 1), (a l.val : R) * z ^ l.val = -(z ^ (d' + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (a i : R) * z ^ i) (d' + 1), hrel]; ring
    have hlast1 : (Fin.last d').val + 1 = d' + 1 := rfl
    have hlast2 : (⟨d' + 1 - 1, by omega⟩ : Fin (d' + 1)) = Fin.last d' := by ext; simp
    rw [hsplit, hfirst, hrel', hlast1, hlast2]
    simp only [Fin.val_castSucc]
    have hsum_eq : (∑ k : Fin d', (powCoeff (d' + 1) 1 hd a n k.castSucc : R) * z ^ (k.val + 1)) =
        ∑ x : Fin d', (powCoeff (d' + 1) 1 hd a n x.castSucc : R) * z * z ^ x.val :=
      Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
    rw [hsum_eq]
    ring

private lemma coeff_shift_monomial_ring {m : ℕ} {R : Type*} [CommRing R] [Algebra ℤ R]
    (a : Fin m →₀ ℕ) (c : ℤ) (z : R) (i : Fin m →₀ ℕ) :
    (MvPolynomial.aeval
      (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C z : MvPolynomial (Fin m) R))
      (MvPolynomial.monomial a c)).coeff i =
      (c : R) * (∏ h : Fin m, ((a h).choose (i h) : R)) * z ^ (∑ h : Fin m, (a h - i h)) := by
  classical
  have hmon : MvPolynomial.monomial a c =
      MvPolynomial.C c * ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) ℤ) ^ (a h) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    intro _; simp
  have hshift : MvPolynomial.aeval
      (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C z : MvPolynomial (Fin m) R))
      (MvPolynomial.monomial a c) =
      MvPolynomial.C (c : R) * ∏ h : Fin m,
        ∑ k ∈ Finset.range (a h + 1),
          MvPolynomial.C (((a h).choose k : R) * z ^ (a h - k)) * (MvPolynomial.X h) ^ k := by
    rw [hmon, map_mul, MvPolynomial.aeval_C, eq_intCast,
      ← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Fin m) R), map_prod]
    congr 1
    refine Finset.prod_congr rfl fun h _ => ?_
    rw [map_pow, MvPolynomial.aeval_X, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_natCast (MvPolynomial.C : R →+* MvPolynomial (Fin m) R),
      ← MvPolynomial.C_pow, mul_assoc, ← MvPolynomial.C_mul, mul_comm (MvPolynomial.X h ^ k)]
    ring_nf
  have hexpand : (∏ h : Fin m, ∑ k ∈ Finset.range (a h + 1),
        MvPolynomial.C (((a h).choose k : R) * z ^ (a h - k)) * (MvPolynomial.X h) ^ k) =
      ∑ f ∈ Fintype.piFinset (fun h => Finset.range (a h + 1)),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f)
          (∏ h : Fin m, ((a h).choose (f h) : R) * z ^ (a h - f h)) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hprod_C : (∏ h : Fin m, MvPolynomial.C (((a h).choose (f h) : R) * z ^ (a h - f h)) *
          (MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (f h)) =
        MvPolynomial.C (∏ h : Fin m, ((a h).choose (f h) : R) * z ^ (a h - f h)) *
          ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (f h) := by
      rw [Finset.prod_mul_distrib, map_prod]
    have hmon_f : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f)
          (∏ h : Fin m, ((a h).choose (f h) : R) * z ^ (a h - f h)) =
        MvPolynomial.C (∏ h : Fin m, ((a h).choose (f h) : R) * z ^ (a h - f h)) *
          ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) R) ^ (f h) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      · simp
      · intro _; simp
    rw [hprod_C, hmon_f]
  rw [hshift, hexpand, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  by_cases hi : ∀ h : Fin m, i h < a h + 1
  · have hi_mem : (fun h => i h) ∈ Fintype.piFinset (fun h => Finset.range (a h + 1)) :=
      Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr (hi h)
    rw [Finset.sum_eq_single (fun h => i h)]
    · have hsymm : Finsupp.equivFunOnFinite.symm (fun h => i h) = i :=
        Finsupp.equivFunOnFinite_symm_coe i
      rw [hsymm, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
    · intro f _ hf
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      exfalso
      apply hf
      ext h
      have := congr_arg (fun g : Fin m →₀ ℕ => g h) heq
      simpa using this
    · intro hmem; exact (hmem hi_mem).elim
  · push Not at hi
    obtain ⟨h₀, hh₀⟩ := hi
    have hsum0 : (∑ f ∈ Fintype.piFinset (fun h => Finset.range (a h + 1)),
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f)
          (∏ h : Fin m, ((a h).choose (f h) : R) * z ^ (a h - f h))).coeff i) = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      have hf_lt : f h₀ < a h₀ + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf h₀)
      have heq_h₀ : f h₀ = i h₀ := by
        have := congr_arg (fun g : Fin m →₀ ℕ => g h₀) heq
        simpa using this
      omega
    have hch0 : ((a h₀).choose (i h₀) : R) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hprod0 : (∏ h : Fin m, ((a h).choose (i h) : R)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ h₀) hch0
    rw [hsum0, mul_zero, hprod0, mul_zero, zero_mul]

private lemma coeff_shift_polyOfBox_ring {m : ℕ} {R : Type*} [CommRing R] [Algebra ℤ R]
    (r : Fin m → ℕ) (v : ((h : Fin m) → Fin (r h + 1)) → ℤ) (z : R) (i : Fin m →₀ ℕ) :
    (MvPolynomial.aeval
      (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C z : MvPolynomial (Fin m) R))
      (polyOfBox r v)).coeff i =
      ∑ j : (h : Fin m) → Fin (r h + 1),
        (v j : R) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : R)) *
          z ^ (∑ h : Fin m, ((j h : ℕ) - i h)) := by
  unfold polyOfBox
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [boxToFinsupp_apply] using coeff_shift_monomial_ring (boxToFinsupp r j) (v j) z i

private lemma upper_tail_card_le (m : ℕ) (r : Fin m → ℕ) (hr : ∀ h, 1 ≤ r h) (ε : ℝ) :
    ((Fintype.piFinset fun h => Finset.range (r h + 1)).filter fun i =>
        (m : ℝ) / 2 * (1 + ε) < ∑ h, (i h : ℝ) / (r h : ℝ)).card ≤
      ((Fintype.piFinset fun h => Finset.range (r h + 1)).filter fun i =>
        ∑ h, (i h : ℝ) / (r h : ℝ) < (m : ℝ) / 2 * (1 - ε)).card := by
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

/- Section 3: Main Root-Free Roth Slab Index Theorem -/

/-- Root-free multivariate Roth slab index theorem for any monic `ℚ`-irreducible integer
polynomial `F`, proved via integer power-reduction modulo `F` and Siegel's lemma on the
upper-tail-filtered lattice box. -/
theorem roth_slab_index_root_free : RothSlabIndexRootFree := by
  intro F hF hIrr
  let d := F.natDegree
  have hd0 : 0 < d := monic_natDegree_pos_of_irreducible_map F hF hIrr
  let a : ℕ → ℤ := fun k => F.coeff k
  let Mf : ℕ := 1 + ∑ k ∈ Finset.range d, (a k).natAbs
  have hMf_pos : 1 ≤ Mf := by omega
  have hMf_bound : ∀ l : Fin d, ((1 : ℕ) : ℤ) + |a l.val| ≤ (Mf : ℤ) := fun l => by
    have h1 : |a l.val| ≤ ((∑ k ∈ Finset.range d, (a k).natAbs : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun k => (a k).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr l.isLt)
    dsimp [Mf]
    linarith
  refine ⟨4 * Mf, by omega, fun ε hε0 hε1 m hm r hr => ?_⟩
  let κ := (h : Fin m) → Fin (r h + 1)
  let Bbox := Fintype.piFinset fun h => Finset.range (r h + 1)
  let S_lo := Bbox.filter fun i => (∑ h, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε)
  let S_hi := Bbox.filter fun i => (m : ℝ) / 2 * (1 + ε) < (∑ h, (i h : ℝ) / (r h : ℝ))
  let S_up := Bbox.filter fun i => (∑ h, (i h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)
  let S_idx := { i : κ // (∑ h : Fin m, ((i h : ℕ) : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε) }
  let UpperPred : κ → Prop := fun j =>
    (∑ h : Fin m, ((j h : ℕ) : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)
  let Upper := { j : κ // UpperPred j }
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
  have hS_up_le : S_up.card ≤ Fintype.card Upper := by
    let toUp : S_up → Upper := fun i =>
      ⟨fun h => ⟨i.1 h, Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp i.2).1 h)⟩,
        (Finset.mem_filter.mp i.2).2⟩
    have htoUp_inj : Function.Injective toUp := by
      intro i₁ i₂ h
      refine Subtype.ext (funext fun k => ?_)
      exact congr_arg (fun j : Upper => (j.1 k : ℕ)) h
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective toUp htoUp_inj
  have hS_lo_bound : (S_lo.card : ℝ) ≤ (∏ h, ((r h : ℝ) + 1)) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) :=
    roth_subsimplex_card_le m r hr ε hε0 hε1
  have hS_hi_le : S_hi.card ≤ S_lo.card := upper_tail_card_le m r hr ε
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
  let N_up : ℕ := Fintype.card Upper
  have hN_eq : N = ∏ h : Fin m, (r h + 1) := by simp [N, κ, Fintype.card_pi]
  have hBbox_card : Bbox.card = N := by
    dsimp [Bbox]
    rw [Fintype.card_piFinset]
    simp_rw [Finset.card_range]
    exact hN_eq.symm
  have hN_pos : 1 ≤ N := by
    rw [hN_eq]
    exact Finset.prod_pos fun _ _ => Nat.succ_pos _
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
  have hBbox_cover : Bbox ⊆ S_hi ∪ S_up := by
    intro i hi
    by_cases hgt : (m : ℝ) / 2 * (1 + ε) < ∑ h : Fin m, (i h : ℝ) / (r h : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hgt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, not_lt.mp hgt⟩)
  have hN_cover : N ≤ S_hi.card + S_up.card := by
    calc N = Bbox.card := hBbox_card.symm
      _ ≤ (S_hi ∪ S_up).card := Finset.card_le_card hBbox_cover
      _ ≤ S_hi.card + S_up.card := Finset.card_union_le _ _
  have h7N_le_8N_up : 7 * N ≤ 8 * N_up := by
    have h_up_bound : 7 * N ≤ 8 * S_up.card := by omega
    exact le_trans h_up_bound (Nat.mul_le_mul_left 8 hS_up_le)
  have hN_up_le_N : N_up ≤ N := Fintype.card_subtype_le UpperPred
  have hN_up_pos : 1 ≤ N_up := by omega
  have hMN_up : M < N_up := by omega
  have hexp_le_one : (M + (N_up - M) - 1) / (N_up - M) ≤ 1 := by
    have hlt : M + (N_up - M) - 1 < 2 * (N_up - M) := by omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
  let R : ℕ := ∑ h : Fin m, r h
  let mat : (S_idx × Fin d) → κ → ℤ := fun il j =>
    let s := ∑ h : Fin m, ((j h : ℕ) - (il.1.1 h : ℕ))
    (∏ h : Fin m, ((j h : ℕ).choose (il.1.1 h : ℕ) : ℤ)) * powCoeff d 1 hd0 a s il.2
  let mat_up : (S_idx × Fin d) → Upper → ℤ := fun il j => mat il j.1
  let Bnd : ℕ := (2 * Mf) ^ R
  have hBnd_pos : 1 ≤ Bnd := Nat.one_le_pow _ _ (by omega)
  have hmat_bound : ∀ il j, |mat il j| ≤ (Bnd : ℤ) := by
    rintro ⟨⟨i, _⟩, l⟩ j
    let s : ℕ := ∑ h : Fin m, ((j h : ℕ) - (i h : ℕ))
    have hs_le_R : s ≤ R := Finset.sum_le_sum fun h _ =>
      le_trans (Nat.sub_le _ _) (Nat.lt_succ_iff.mp (j h).isLt)
    have hch_le : |∏ h : Fin m, ((j h : ℕ).choose (i h : ℕ) : ℤ)| ≤ (2 : ℤ) ^ R := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun h _ => Int.natCast_nonneg _)]
      have hprod : (∏ h : Fin m, ((j h : ℕ).choose (i h : ℕ) : ℤ)) ≤ ∏ h : Fin m, (2 : ℤ) ^ (r h) := by
        refine Finset.prod_le_prod₀ (fun h _ => Int.natCast_nonneg _) fun h _ => ?_
        have hch : (j h : ℕ).choose (i h : ℕ) ≤ 2 ^ (r h) :=
          le_trans (Nat.choose_le_two_pow _ _)
            (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (j h).isLt))
        exact_mod_cast hch
      rwa [Finset.prod_pow_eq_pow_sum] at hprod
    have hpow_le : |powCoeff d 1 hd0 a s l| ≤ (Mf : ℤ) ^ R := by
      have h1 : |powCoeff d 1 hd0 a s l| ≤ (Mf : ℤ) ^ s :=
        powCoeff_abs_le d 1 Mf hd0 a hMf_bound s l
      have h2 : (Mf : ℤ) ^ s ≤ (Mf : ℤ) ^ R :=
        pow_le_pow_right₀ (by exact_mod_cast hMf_pos) hs_le_R
      exact le_trans h1 h2
    have hBnd_eq : (Bnd : ℤ) = (2 : ℤ) ^ R * (Mf : ℤ) ^ R := by
      dsimp [Bnd]; exact_mod_cast mul_pow 2 Mf R
    dsimp [mat]
    rw [abs_mul, hBnd_eq]
    exact mul_le_mul hch_le hpow_le (by positivity) (by positivity)
  have hmat_up_bound : ∀ il j, |mat_up il j| ≤ (Bnd : ℤ) := fun il j => hmat_bound il j.1
  let H : ℕ := (N_up * Bnd) ^ ((M + (N_up - M) - 1) / (N_up - M))
  have hcard : (Fintype.card Upper * Bnd * H + 1) ^ Fintype.card (S_idx × Fin d) <
      (H + 1) ^ Fintype.card Upper := by
    have hcard0 := siegel_sharp_height_ok hMN_up hBnd_pos
    change (N_up * Bnd * H + 1) ^ M < (H + 1) ^ N_up at hcard0
    exact hcard0
  obtain ⟨v_up, hv_up_nz, hv_up_H, hv_up_eq⟩ :=
    siegel_pigeonhole_int mat_up Bnd H hmat_up_bound hcard
  have hN_le_twoR : N ≤ 2 ^ R := by
    rw [hN_eq]
    calc ∏ h : Fin m, (r h + 1) ≤ ∏ h : Fin m, 2 ^ (r h) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            fun h _ => succ_le_two_pow_of_pos (r h) (hr h)
      _ = 2 ^ R := Finset.prod_pow_eq_pow_sum Finset.univ r 2
  have hH_le : H ≤ (4 * Mf) ^ R := by
    have hNB_pos : 1 ≤ N_up * Bnd := Nat.mul_pos hN_up_pos hBnd_pos
    calc H ≤ (N_up * Bnd) ^ 1 := Nat.pow_le_pow_right hNB_pos hexp_le_one
      _ = N_up * Bnd := pow_one _
      _ ≤ N * Bnd := Nat.mul_le_mul_right Bnd hN_up_le_N
      _ ≤ 2 ^ R * (2 * Mf) ^ R := Nat.mul_le_mul_right Bnd hN_le_twoR
      _ = (4 * Mf) ^ R := by rw [← mul_pow]; ring_nf
  let v : κ → ℤ := fun j => if hj : UpperPred j then v_up ⟨j, hj⟩ else 0
  let P : MvPolynomial (Fin m) ℤ := polyOfBox r v
  have hvanish : ∀ {R' : Type} [CommRing R'] [Algebra ℤ R'] (z : R'),
      Polynomial.aeval z F = 0 →
      ∀ i : Fin m →₀ ℕ, (∑ h, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε) →
        (MvPolynomial.aeval
          (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C z : MvPolynomial (Fin m) R'))
          P).coeff i = 0 := by
    intro R' _ _ z hz i hi
    by_cases hi_box : ∀ h : Fin m, i h < r h + 1
    · let i' : S_idx := ⟨fun h => ⟨i h, hi_box h⟩, by simpa using hi⟩
      have hrel : z ^ d = - ∑ k ∈ Finset.range d, (a k : R') * z ^ k :=
        pow_natDegree_eq_neg_sum_of_monic_aeval_zero F hF z hz
      have hmul_eq : (MvPolynomial.aeval
          (fun h : Fin m => (MvPolynomial.X h + MvPolynomial.C z : MvPolynomial (Fin m) R'))
          P).coeff i =
          ∑ l : Fin d, (∑ j : κ, (mat (i', l) j : R') * (v j : R')) * z ^ (l : ℕ) := by
        dsimp [P]
        rw [coeff_shift_polyOfBox_ring]
        have hterm : ∀ j : κ,
            (v j : R') * (∏ h : Fin m, ((j h : ℕ).choose (i h) : R')) *
              z ^ (∑ h : Fin m, ((j h : ℕ) - i h)) =
            ∑ l : Fin d, ((mat (i', l) j : R') * (v j : R')) * z ^ (l : ℕ) := by
          intro j
          let s : ℕ := ∑ h : Fin m, ((j h : ℕ) - i h)
          have hpow_s : z ^ s = ∑ l : Fin d, (powCoeff d 1 hd0 a s l : R') * z ^ (l : ℕ) :=
            powCoeff_eval_ring d hd0 a z hrel s
          calc (v j : R') * (∏ h : Fin m, ((j h : ℕ).choose (i h) : R')) * z ^ s
              = (v j : R') * (∏ h : Fin m, ((j h : ℕ).choose (i h) : R')) *
                  ∑ l : Fin d, (powCoeff d 1 hd0 a s l : R') * z ^ (l : ℕ) := by rw [hpow_s]
            _ = ∑ l : Fin d, (v j : R') * (∏ h : Fin m, ((j h : ℕ).choose (i h) : R')) *
                  ((powCoeff d 1 hd0 a s l : R') * z ^ (l : ℕ)) := by rw [Finset.mul_sum]
            _ = ∑ l : Fin d, ((mat (i', l) j : R') * (v j : R')) * z ^ (l : ℕ) := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  have hi'_apply : ∀ h, (i'.1 h : ℕ) = i h := fun _ => rfl
                  simp only [mat, hi'_apply, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
                  ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
      rw [hmul_eq]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hZ : (∑ j : κ, mat (i', l) j * v j) = 0 := by
        have hite : ∑ j : κ, mat (i', l) j * v j =
            ∑ j : κ, if UpperPred j then mat (i', l) j * v j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : UpperPred j
          · simp [hj]
          · simp [v, hj]
        rw [hite, ← Finset.sum_filter]
        have hsub : ∑ j ∈ Finset.univ.filter UpperPred, mat (i', l) j * v j =
            ∑ j : Upper, mat_up (i', l) j * v_up j := by
          rw [Finset.sum_subtype (Finset.univ.filter UpperPred) (p := UpperPred) (by simp)
            (fun j => mat (i', l) j * v j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [mat_up, v, j.2]
        rw [hsub]
        exact hv_up_eq (i', l)
      have hR' : (∑ j : κ, (mat (i', l) j : R') * (v j : R')) = 0 := by
        have hcast := congrArg (Int.cast : ℤ → R') hZ
        simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using hcast
      rw [hR', zero_mul]
    · push Not at hi_box
      obtain ⟨h₀, hh₀⟩ := hi_box
      dsimp [P]
      rw [coeff_shift_polyOfBox_ring]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj_lt : (j h₀ : ℕ) < i h₀ := Nat.lt_of_lt_of_le (j h₀).isLt hh₀
      have hch0 : ((j h₀ : ℕ).choose (i h₀) : R') = 0 := by
        rw [Nat.choose_eq_zero_of_lt hj_lt]; simp
      have hprod0 : (∏ h : Fin m, ((j h : ℕ).choose (i h) : R')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h₀) hch0
      rw [hprod0, mul_zero, zero_mul]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hv_up_nz
    intro hP0
    have hc := congr_arg (fun q : MvPolynomial (Fin m) ℤ => q.coeff (boxToFinsupp r j₀.1)) hP0
    rw [coeff_polyOfBox] at hc
    split_ifs at hc with h_in
    · have hj_eq : (fun k => (⟨boxToFinsupp r j₀.1 k, h_in k⟩ : Fin (r k + 1))) = j₀.1 := by
        ext k; rfl
      rw [hj_eq, AddMonoidAlgebra.coeff_zero] at hc
      have hv_eq : v j₀.1 = v_up j₀ := by simp [v, j₀.2]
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
      split_ifs with hup
      · exact le_trans (hv_up_H _) (by exact_mod_cast hH_le)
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
    have hj_up : UpperPred j := by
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
    simpa [j] using hj_up
  · intro α hα i hi
    exact hvanish α hα i hi
  · intro _ _ θ hθ i hi
    exact hvanish θ hθ i hi

/- Section 4: O3 Slab-Index Compatibility Control -/

/-- O3 slab-index compatibility control: no nonzero integer polynomial supported on the
lower half-box `∑ h, j h / r h ≤ m / 2` can simultaneously achieve Roth index `m / 2 + 1`
at the origin. -/
theorem o3_roth_slab_root_free_impossible_above_upper_slab :
    ¬ (∀ (m : ℕ) (r : Fin m → ℕ), (∀ h, 1 ≤ r h) →
      ∃ P : MvPolynomial (Fin m) ℤ, P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧
        (∀ j ∈ P.support, (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2) ∧
        RothIndexGE P (fun _ => (0 : ℝ)) r ((m : ℝ) / 2 + 1)) := by
  intro h
  obtain ⟨P, hP_ne, _, hsupp, hidx⟩ := h 1 (fun _ => 1) (fun _ => le_refl 1)
  have hsupp_ne : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hP_ne)
  obtain ⟨j, hj⟩ := hsupp_ne
  have hj_le : (∑ h : Fin 1, (j h : ℝ) / ((1 : ℕ) : ℝ)) ≤ (1 : ℝ) / 2 := hsupp j hj
  have hj_lt : (∑ h : Fin 1, (j h : ℝ) / ((1 : ℕ) : ℝ)) < (1 : ℝ) / 2 + 1 := by linarith
  have hcoeff0 : (rothShift P (fun _ => (0 : ℝ))).coeff j = 0 := hidx j hj_lt
  have hzero : (fun h : Fin 1 => (MvPolynomial.X h + MvPolynomial.C (0 : ℝ) : MvPolynomial (Fin 1) ℝ)) =
      MvPolynomial.X := by
    funext _
    simp
  have hshift_map : ∀ Q : MvPolynomial (Fin 1) ℤ,
      rothShift Q (fun _ => (0 : ℝ)) = MvPolynomial.map (Int.castRingHom ℝ) Q := by
    intro Q
    rw [rothShift, hzero]
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p _ hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, hp]
  rw [hshift_map P, MvPolynomial.coeff_map] at hcoeff0
  have hPj : P.coeff j = 0 := Int.cast_eq_zero.mp hcoeff0
  exact MvPolynomial.mem_support_iff.mp hj hPj

end

end PiTower.Staging.W25TM1RothSlabIndexRootFree
