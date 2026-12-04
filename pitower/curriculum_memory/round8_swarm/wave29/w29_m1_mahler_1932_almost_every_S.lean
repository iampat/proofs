import Mathlib.Analysis.PSeries
import Mathlib.FieldTheory.Separable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8MahlerClassification
import PiTower.Verified.SylvesterResultantAndGelfond

/-
# Mahler (1932) Metric Theorem: Almost Every Real Number Is a Mahler S-Number

Formalization of Mahler's 1932 metric theorem over `MeasureTheory.volume` on `ℝ`:
for Lebesgue-almost every real `x : ℝ`, `x` is transcendental and satisfies the uniform
linear Mahler exponent upper bound `MahlerExponentLE n x (4 * n)` for all `n ≥ 1`, hence
`IsMahlerS x`. Consequently `volume {x : ℝ | ¬ IsMahlerS x} = 0` and
`volume {x : ℝ | IsMahlerT x ∨ IsMahlerU x} = 0`, while both `{x : ℝ | ¬ IsMahlerS x}`
and `{x : ℝ | IsMahlerU x}` are nonempty (`0` in class `A`, `superLiouville` in class `U`).

Proof structure:
1. Signed coefficient boxes give a finite enumeration `polyFinset n H` of integer
   polynomials of degree at most `n` and sup-norm at most `H`, yielding measure zero for
   Mahler class `A`.
2. For each irreducible integer polynomial `P` of degree `1 ≤ d ≤ n`, `P` and
   `P.derivative` are coprime over `ℚ`, so `|Res(P, P')| ≥ 1`. Applying
   `norm_resultant_int_le_eval` at any complex root `r` of `P` with `‖r‖ ≤ M + 1` gives
   `|P'(r)| ≥ C₁(n, M)⁻¹ * (polyNorm P) ^ (-(2 * n - 2))`. Combining with root-separation
   over `ℂ` bounds the Lebesgue measure of `{x ∈ [-M, M] | |P(x)| < δ}` by
   `2 * n * C₂(n, M) * (polyNorm P) ^ (2 * n - 2) * δ`.
3. Summing over `H ≥ 1` with `δ = H ^ (-(4 * n))` gives a convergent `H ^ (-2)` majorant,
   so Borel-Cantelli yields `a.e.` irreducible polynomial lower bounds of exponent `4 * n`.
4. Gel'fond primary-factor extraction (`exists_primitive_irreducible_primary_split`) and
   Mignotte/Mahler measure inequalities (`polyL2Int_le_two_pow_mul_mahler`,
   `mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm`) lift the irreducible lower bound to
   all nonzero integer polynomials of degree at most `n`.
-/

namespace PiTower.Staging.W29M1Mahler1932AlmostEveryS

open scoped ENNReal NNReal Polynomial Topology
open Polynomial MeasureTheory Filter Set Metric Finset
open PiTower.Round8BivariateGelfondResultant
open PiTower.Round8MahlerClassification
open PiTower.SylvesterResultantAndGelfond

noncomputable section

/- ## Section 1: Finite Signed Coefficient Boxes and Measure Zero of Class A -/

private def polyOfSignedBox (n H : ℕ) (f : Fin (n + 1) → Fin (2 * H + 1)) : Polynomial ℤ :=
  ∑ i : Fin (n + 1), Polynomial.C (((f i).1 : ℤ) - (H : ℤ)) * Polynomial.X ^ i.1

private lemma coeff_polyOfSignedBox (n H : ℕ) (f : Fin (n + 1) → Fin (2 * H + 1)) (k : ℕ) :
    (polyOfSignedBox n H f).coeff k =
      if hk : k < n + 1 then ((f ⟨k, hk⟩).1 : ℤ) - (H : ℤ) else 0 := by
  dsimp [polyOfSignedBox]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ i.1 := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : k ≠ i.1 := fun h => hk (h ▸ i.2)
    simp [hne]

private def polyFinset (n H : ℕ) : Finset (Polynomial ℤ) :=
  Finset.univ.image (polyOfSignedBox n H)

private lemma card_polyFinset_le (n H : ℕ) :
    (polyFinset n H).card ≤ (2 * H + 1) ^ (n + 1) := by
  refine Finset.card_image_le.trans_eq ?_
  simp [Fintype.card_fin]

private lemma mem_polyFinset_of_natDegree_le_of_polyNorm_le {n H : ℕ} {P : Polynomial ℤ}
    (hdeg : P.natDegree ≤ n) (hnorm : polyNorm P ≤ H) : P ∈ polyFinset n H := by
  refine Finset.mem_image.mpr ?_
  have hcoeff_bd : ∀ i : Fin (n + 1),
      0 ≤ P.coeff i.1 + (H : ℤ) ∧ P.coeff i.1 + (H : ℤ) ≤ 2 * (H : ℤ) := by
    intro i
    have habs : (P.coeff i.1).natAbs ≤ H := (natAbs_coeff_le_polyNorm P i.1).trans hnorm
    have hle : -(H : ℤ) ≤ P.coeff i.1 ∧ P.coeff i.1 ≤ (H : ℤ) := by omega
    omega
  let f : Fin (n + 1) → Fin (2 * H + 1) := fun i =>
    ⟨Int.toNat (P.coeff i.1 + (H : ℤ)), by
      have h1 := (hcoeff_bd i).1
      have h2 := (hcoeff_bd i).2
      omega⟩
  refine ⟨f, Finset.mem_univ f, ?_⟩
  ext k
  rw [coeff_polyOfSignedBox]
  split_ifs with hk
  · have h1 := (hcoeff_bd ⟨k, hk⟩).1
    have hto : ((Int.toNat (P.coeff k + (H : ℤ)) : ℕ) : ℤ) = P.coeff k + (H : ℤ) :=
      Int.toNat_of_nonneg h1
    dsimp [f]
    omega
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma aeval_real_eq_map (x : ℝ) (P : Polynomial ℤ) :
    Polynomial.aeval x P = (P.map (Int.castRingHom ℝ)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval_map]
  rfl

private lemma exists_nonzero_int_poly_aeval_eq_zero_of_isAlgebraic {x : ℝ}
    (hx : IsAlgebraic ℚ x) : ∃ P : Polynomial ℤ, P ≠ 0 ∧ Polynomial.aeval x P = 0 := by
  obtain ⟨q, hq_ne, hq_eval⟩ := hx
  let P : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
  obtain ⟨b, hb, hb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hP_map : P.map (Int.castRingHom ℚ) = Polynomial.C (b : ℚ) * q := by
    change P.map (algebraMap ℤ ℚ) = _
    rw [hb_eq, Algebra.smul_def, Polynomial.algebraMap_apply]
    rfl
  have hP_ne : P ≠ 0 := by
    intro h0
    have hCq : Polynomial.C (b : ℚ) * q = 0 := by rw [← hP_map, h0, Polynomial.map_zero]
    exact hq_ne ((mul_eq_zero.mp hCq).resolve_left (Polynomial.C_ne_zero.mpr hbQ))
  have hP_eval : Polynomial.aeval x P = 0 := by
    have h1 : Polynomial.aeval x (P.map (Int.castRingHom ℚ)) = Polynomial.aeval x P := by
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
    rw [← h1, hP_map, map_mul, hq_eval, mul_zero]
  exact ⟨P, hP_ne, hP_eval⟩

private lemma volume_setOf_isMahlerA :
    volume {x : ℝ | IsMahlerA x} = 0 := by
  let S : Set ℝ := ⋃ (n : ℕ) (H : ℕ) (P ∈ (polyFinset n H).filter (fun Q => Q ≠ 0)),
    ((P.map (Int.castRingHom ℝ)).roots.toFinset : Set ℝ)
  have hsub : {x : ℝ | IsMahlerA x} ⊆ S := by
    intro x hx
    change IsMahlerA x at hx
    rw [isMahlerA_iff_isAlgebraic] at hx
    obtain ⟨P, hP_ne, hP_eval⟩ := exists_nonzero_int_poly_aeval_eq_zero_of_isAlgebraic hx
    refine Set.mem_iUnion.mpr ⟨P.natDegree, Set.mem_iUnion.mpr ⟨polyNorm P, ?_⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨P, Finset.mem_filter.mpr
      ⟨mem_polyFinset_of_natDegree_le_of_polyNorm_le le_rfl le_rfl, hP_ne⟩, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne)]
    rw [Polynomial.IsRoot.def, ← aeval_real_eq_map, hP_eval]
  have hS_cnt : S.Countable := by
    refine Set.countable_iUnion fun n => Set.countable_iUnion fun H => ?_
    exact ((polyFinset n H).filter (fun Q => Q ≠ 0)).countable_toSet.biUnion fun P _ =>
      Finset.countable_toSet _
  exact measure_mono_null hsub (hS_cnt.measure_zero volume)

private lemma ae_not_isMahlerA : ∀ᵐ x : ℝ, ¬ IsMahlerA x := by
  simpa only [ae_iff, Classical.not_not] using volume_setOf_isMahlerA

/- ## Section 2: Separable Root-Separation and Sublevel Measure Bound -/

private lemma isCoprime_map_rat_derivative {P : Polynomial ℤ}
    (hirr : Irreducible (P.map (Int.castRingHom ℚ))) (hdeg : 1 ≤ P.natDegree) :
    IsCoprime (P.map (Int.castRingHom ℚ)) (P.derivative.map (Int.castRingHom ℚ)) := by
  have hdegQ : (P.map (Int.castRingHom ℚ)).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    omega
  have hsep : (P.map (Int.castRingHom ℚ)).Separable :=
    (Polynomial.separable_iff_derivative_ne_zero hirr).mpr
      (Polynomial.derivative_ne_zero.mpr hdegQ)
  rw [Polynomial.separable_def, Polynomial.derivative_map] at hsep
  exact hsep

private lemma polyNorm_derivative_le (P : Polynomial ℤ) :
    polyNorm P.derivative ≤ P.natDegree * polyNorm P := by
  refine polyNorm_le_iff.mpr fun k => ?_
  rw [Polynomial.coeff_derivative, Int.natAbs_mul]
  by_cases hk : k < P.natDegree
  · have hk1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hk1, Int.natAbs_natCast, mul_comm]
    exact Nat.mul_le_mul (by omega : k + 1 ≤ P.natDegree) (natAbs_coeff_le_polyNorm P (k + 1))
  · have hcz : P.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hcz]

private def derivBoundConst (n M : ℕ) : ℝ :=
  (n : ℝ) * ((M : ℝ) + 1) ^ (n - 1) *
    (Real.sqrt ((n : ℝ) + 1)) ^ (n - 1) *
    (Real.sqrt ((n : ℝ) + 1) * (n : ℝ)) ^ (n - 1)

private lemma one_le_derivBoundConst (n M : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ derivBoundConst n M := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.one_le_sqrt]
    linarith
  have hsqn1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) * (n : ℝ) :=
    one_le_mul_of_one_le_of_one_le hsq1 hn1
  dsimp only [derivBoundConst]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ hM1))
      (one_le_pow₀ hsq1))
    (one_le_pow₀ hsqn1)

private lemma derivative_lower_bound_at_root {n M : ℕ} (hn : 1 ≤ n) {P : Polynomial ℤ}
    (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (hdeg1 : 1 ≤ P.natDegree) (hdegn : P.natDegree ≤ n)
    {r : ℂ} (hr_root : r ∈ (P.map (Int.castRingHom ℂ)).roots)
    (hr_norm : ‖r‖ ≤ (M : ℝ) + 1) :
    (1 : ℝ) ≤ derivBoundConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) *
      ‖Polynomial.aeval r P.derivative‖ := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hdeg1
  have hH_ge1 : (1 : ℝ) ≤ (polyNorm P : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hP0
  have hcop := isCoprime_map_rat_derivative hirr hdeg1
  have hres1 : (1 : ℝ) ≤ ‖((P.resultant P.derivative : ℤ) : ℂ)‖ :=
    one_le_norm_resultant_int_of_isCoprime hcop
  have hev := norm_resultant_int_le_eval P P.derivative le_rfl le_rfl (by omega) r
  have haevalP : Polynomial.aeval r P = 0 := by
    have hevP : Polynomial.aeval r P = (P.map (Int.castRingHom ℂ)).eval r := by
      simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [hevP]
    exact (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP0)).mp
      hr_root
  rw [haevalP, norm_zero, mul_zero, zero_add] at hev
  have hdeg_deriv : P.derivative.natDegree = P.natDegree - 1 := Polynomial.natDegree_derivative P
  have hm_le : (P.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdegn
  have hW_le : max 1 ‖r‖ ≤ (M : ℝ) + 1 :=
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) hr_norm
  have hW_pow : (max 1 ‖r‖) ^ (P.natDegree - 1) ≤ ((M : ℝ) + 1) ^ (n - 1) := by
    have h1 : (max 1 ‖r‖) ^ (P.natDegree - 1) ≤ ((M : ℝ) + 1) ^ (P.natDegree - 1) :=
      pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hW_le _
    have h2 : ((M : ℝ) + 1) ^ (P.natDegree - 1) ≤ ((M : ℝ) + 1) ^ (n - 1) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by omega)
    exact h1.trans h2
  have hL2P : polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ≤
      Real.sqrt ((n : ℝ) + 1) * (polyNorm P : ℝ) := by
    have h1 := polyL2_le_sqrt_mul_supNorm (P.map (Int.castRingHom ℂ)) P.natDegree
    have hsup : (P.map (Int.castRingHom ℂ)).supNorm = (polyNorm P : ℝ) := by
      simpa [polySupNormInt] using polySupNormInt_eq_polyNorm P
    have hsq : Real.sqrt ((P.natDegree : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [hsup] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
  have hL2P' : polyL2 (P.derivative.map (Int.castRingHom ℂ)) P.derivative.natDegree ≤
      Real.sqrt ((n : ℝ) + 1) * (n : ℝ) * (polyNorm P : ℝ) := by
    have h1 := polyL2_le_sqrt_mul_supNorm (P.derivative.map (Int.castRingHom ℂ))
      P.derivative.natDegree
    have hsup : (P.derivative.map (Int.castRingHom ℂ)).supNorm = (polyNorm P.derivative : ℝ) := by
      simpa [polySupNormInt] using polySupNormInt_eq_polyNorm P.derivative
    have hsq : Real.sqrt ((P.derivative.natDegree : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) := by
      refine Real.sqrt_le_sqrt ?_
      have hd : P.derivative.natDegree ≤ n := by omega
      exact_mod_cast Nat.add_le_add_right hd 1
    have hnd : (polyNorm P.derivative : ℝ) ≤ (n : ℝ) * (polyNorm P : ℝ) := by
      have hpn : polyNorm P.derivative ≤ n * polyNorm P :=
        (polyNorm_derivative_le P).trans (Nat.mul_le_mul_right _ hdegn)
      exact_mod_cast hpn
    rw [hsup] at h1
    calc polyL2 (P.derivative.map (Int.castRingHom ℂ)) P.derivative.natDegree
        ≤ Real.sqrt ((P.derivative.natDegree : ℝ) + 1) * (polyNorm P.derivative : ℝ) := h1
      _ ≤ Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) * (polyNorm P : ℝ)) :=
          mul_le_mul hsq hnd (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((n : ℝ) + 1) * (n : ℝ) * (polyNorm P : ℝ) := by ring
  have hL2P_pow : (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ P.derivative.natDegree ≤
      (Real.sqrt ((n : ℝ) + 1)) ^ (n - 1) * (polyNorm P : ℝ) ^ (n - 1) := by
    have h1 : (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ P.derivative.natDegree ≤
        (Real.sqrt ((n : ℝ) + 1) * (polyNorm P : ℝ)) ^ P.derivative.natDegree :=
      pow_le_pow_left₀ (polyL2_nonneg _ _) hL2P _
    have h2 : (Real.sqrt ((n : ℝ) + 1) * (polyNorm P : ℝ)) ^ P.derivative.natDegree ≤
        (Real.sqrt ((n : ℝ) + 1) * (polyNorm P : ℝ)) ^ (n - 1) := by
      refine pow_le_pow_right₀ ?_ (by omega)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
        rw [Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_le_mul_of_one_le_of_one_le hsq1 hH_ge1
    exact h1.trans (h2.trans_eq (mul_pow _ _ _))
  have hL2P'_pow :
      (polyL2 (P.derivative.map (Int.castRingHom ℂ)) P.derivative.natDegree) ^ (P.natDegree - 1) ≤
      (Real.sqrt ((n : ℝ) + 1) * (n : ℝ)) ^ (n - 1) * (polyNorm P : ℝ) ^ (n - 1) := by
    have h1 : (polyL2 (P.derivative.map (Int.castRingHom ℂ)) P.derivative.natDegree) ^
          (P.natDegree - 1) ≤
        (Real.sqrt ((n : ℝ) + 1) * (n : ℝ) * (polyNorm P : ℝ)) ^ (P.natDegree - 1) :=
      pow_le_pow_left₀ (polyL2_nonneg _ _) hL2P' _
    have h2 : (Real.sqrt ((n : ℝ) + 1) * (n : ℝ) * (polyNorm P : ℝ)) ^ (P.natDegree - 1) ≤
        (Real.sqrt ((n : ℝ) + 1) * (n : ℝ) * (polyNorm P : ℝ)) ^ (n - 1) := by
      refine pow_le_pow_right₀ ?_ (by omega)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
        rw [Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsq1 hn1) hH_ge1
    exact h1.trans (h2.trans_eq (mul_pow _ _ _))
  have hH_pow : (polyNorm P : ℝ) ^ (n - 1) * (polyNorm P : ℝ) ^ (n - 1) =
      (polyNorm P : ℝ) ^ (2 * n - 2) := by
    rw [← pow_add, show (n - 1) + (n - 1) = 2 * n - 2 by omega]
  have hpref :
      (P.natDegree : ℝ) * (max 1 ‖r‖) ^ (P.natDegree - 1) *
          (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ P.derivative.natDegree *
          (polyL2 (P.derivative.map (Int.castRingHom ℂ)) P.derivative.natDegree) ^
            (P.natDegree - 1) ≤
        derivBoundConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) := by
    have hW_nn : (0 : ℝ) ≤ (max 1 ‖r‖) ^ (P.natDegree - 1) := by positivity
    have hstep1 : (P.natDegree : ℝ) * (max 1 ‖r‖) ^ (P.natDegree - 1) ≤
        (n : ℝ) * ((M : ℝ) + 1) ^ (n - 1) :=
      mul_le_mul hm_le hW_pow hW_nn (Nat.cast_nonneg _)
    have hstep2 :
        (P.natDegree : ℝ) * (max 1 ‖r‖) ^ (P.natDegree - 1) *
            (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ P.derivative.natDegree ≤
          (n : ℝ) * ((M : ℝ) + 1) ^ (n - 1) *
            ((Real.sqrt ((n : ℝ) + 1)) ^ (n - 1) * (polyNorm P : ℝ) ^ (n - 1)) :=
      mul_le_mul hstep1 hL2P_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
    have hstep3 := mul_le_mul hstep2 hL2P'_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
    refine hstep3.trans_eq ?_
    dsimp only [derivBoundConst]
    rw [← hH_pow]
    ring
  refine hres1.trans (hev.trans ?_)
  exact mul_le_mul_of_nonneg_right hpref (norm_nonneg _)

private lemma norm_multiset_prod_complex (S : Multiset ℂ) :
    ‖S.prod‖ = (S.map norm).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma multiset_prod_le_of_forall_le {α : Type*} (S : Multiset α) (f g : α → ℝ)
    (hf : ∀ a ∈ S, 0 ≤ f a) (hfg : ∀ a ∈ S, f a ≤ g a) :
    (S.map f).prod ≤ (S.map g).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (Multiset.mem_cons_self a S)
    have hag : f a ≤ g a := hfg a (Multiset.mem_cons_self a S)
    have hS0 : 0 ≤ (S.map f).prod :=
      Multiset.prod_nonneg fun y hy => by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hy
        exact hf b (Multiset.mem_cons_of_mem hb)
    have hS : (S.map f).prod ≤ (S.map g).prod :=
      ih (fun b hb => hf b (Multiset.mem_cons_of_mem hb))
        (fun b hb => hfg b (Multiset.mem_cons_of_mem hb))
    exact mul_le_mul hag hS hS0 (ha0.trans hag)

private lemma multiset_prod_two_mul (S : Multiset ℂ) (f : ℂ → ℝ) :
    (S.map fun a => 2 * f a).prod = (2 : ℝ) ^ S.card * (S.map f).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      ih, Multiset.card_cons, pow_succ']
    ring

private lemma one_le_multiset_prod_of_forall_one_le {α : Type*} (S : Multiset α) (f : α → ℝ)
    (hf : ∀ a ∈ S, 1 ≤ f a) : 1 ≤ (S.map f).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf a (Multiset.mem_cons_self a S))
      (ih fun b hb => hf b (Multiset.mem_cons_of_mem hb))

private def rootSepConst (n M : ℕ) : ℝ :=
  (2 : ℝ) ^ (n - 1) * derivBoundConst n M

private lemma rootSepConst_nonneg (n M : ℕ) : 0 ≤ rootSepConst n M := by
  unfold rootSepConst derivBoundConst
  positivity

private lemma one_le_rootSepConst (n M : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ rootSepConst n M :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_derivBoundConst n M hn)

private lemma dist_closest_root_bounds {n : ℕ} (hn : 1 ≤ n) {P : Polynomial ℤ}
    (hdeg1 : 1 ≤ P.natDegree) (hdegn : P.natDegree ≤ n) (x : ℝ) :
    ∃ r₀ ∈ (P.map (Int.castRingHom ℂ)).roots,
      (1 ≤ ‖(x : ℂ) - r₀‖ → (1 : ℝ) ≤ |Polynomial.aeval x P|) ∧
      ‖(x : ℂ) - r₀‖ * ‖Polynomial.aeval r₀ P.derivative‖ ≤
        (2 : ℝ) ^ (n - 1) * |Polynomial.aeval x P| := by
  classical
  have hP0 : P ≠ 0 := fun h => by simp [h] at hdeg1
  let PC : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  have hPC_splits : PC.Splits := IsAlgClosed.splits PC
  have hPC_deg : PC.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hroots_card : PC.roots.card = P.natDegree := by
    rw [← hPC_deg, hPC_splits.natDegree_eq_card_roots]
  have hroots_ne_zero : PC.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hroots_card
    omega
  have hroots_ne : PC.roots.toFinset.Nonempty := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hroots_ne_zero
    exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    PC.roots.toFinset.exists_min_image (fun r : ℂ => ‖(x : ℂ) - r‖) hroots_ne
  rw [Multiset.mem_toFinset] at hr₀_mem
  have hmin_all : ∀ a ∈ PC.roots, ‖(x : ℂ) - r₀‖ ≤ ‖(x : ℂ) - a‖ :=
    fun a ha => hr₀_min a (Multiset.mem_toFinset.mpr ha)
  have hlead_ge1 : (1 : ℝ) ≤ ‖PC.leadingCoeff‖ := by
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hPC_lc : PC.leadingCoeff = (P.leadingCoeff : ℂ) := by
      dsimp only [PC]
      rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℂ))]
      simp
    rw [hPC_lc, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hlc
  have hPC_eval_eq : ‖PC.eval (x : ℂ)‖ = |Polynomial.aeval x P| := by
    have h1 : PC.eval (x : ℂ) = ((Polynomial.aeval x P : ℝ) : ℂ) := by
      dsimp only [PC]
      rw [Polynomial.eval_map]
      change Polynomial.eval₂ (Int.castRingHom ℂ) (Complex.ofRealHom x) P =
        Complex.ofRealHom (Polynomial.eval₂ (Int.castRingHom ℝ) x P)
      rw [Polynomial.hom_eval₂]
      congr 1
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have heval_prod :
      ‖PC.eval (x : ℂ)‖ = ‖PC.leadingCoeff‖ * (PC.roots.map fun a => ‖(x : ℂ) - a‖).prod := by
    rw [hPC_splits.eval_eq_prod_roots, norm_mul, norm_multiset_prod_complex, Multiset.map_map]
    rfl
  refine ⟨r₀, hr₀_mem, ?_, ?_⟩
  · intro hge1
    rw [← hPC_eval_eq, heval_prod]
    refine one_le_mul_of_one_le_of_one_le hlead_ge1 ?_
    exact one_le_multiset_prod_of_forall_one_le _ _ fun a ha => hge1.trans (hmin_all a ha)
  · let S : Multiset ℂ := PC.roots.erase r₀
    have hcons : r₀ ::ₘ S = PC.roots := Multiset.cons_erase hr₀_mem
    have hS_card : S.card ≤ n - 1 := by
      have hc : (r₀ ::ₘ S).card = PC.roots.card := congrArg Multiset.card hcons
      rw [Multiset.card_cons, hroots_card] at hc
      omega
    have hPC_eval_split :
        ‖PC.eval (x : ℂ)‖ =
          ‖PC.leadingCoeff‖ * ‖(x : ℂ) - r₀‖ * (S.map fun a => ‖(x : ℂ) - a‖).prod := by
      rw [heval_prod, ← hcons, Multiset.map_cons, Multiset.prod_cons]
      ring
    have hderiv_eq : Polynomial.aeval r₀ P.derivative =
        PC.leadingCoeff * (S.map (r₀ - ·)).prod := by
      have hmap_deriv : P.derivative.map (Int.castRingHom ℂ) = PC.derivative :=
        (Polynomial.derivative_map P (Int.castRingHom ℂ)).symm
      have hfac : PC = Polynomial.C PC.leadingCoeff * (PC.roots.map (X - C ·)).prod :=
        hPC_splits.eq_prod_roots
      have hderiv_poly : PC.derivative =
          Polynomial.C PC.leadingCoeff * (PC.roots.map (X - C ·)).prod.derivative := by
        conv_lhs => rw [hfac]
        rw [Polynomial.derivative_C_mul]
      have hev_deriv : Polynomial.aeval r₀ P.derivative =
          (P.derivative.map (Int.castRingHom ℂ)).eval r₀ := by
        simp [Polynomial.aeval_def, Polynomial.eval_map]
      rw [hev_deriv, hmap_deriv, hderiv_poly, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod_X_sub_C_derivative hr₀_mem]
    have hderiv_norm :
        ‖Polynomial.aeval r₀ P.derivative‖ = ‖PC.leadingCoeff‖ * (S.map fun a => ‖r₀ - a‖).prod := by
      rw [hderiv_eq, norm_mul, norm_multiset_prod_complex, Multiset.map_map]
      rfl
    have htri : ∀ a ∈ S, ‖r₀ - a‖ ≤ 2 * ‖(x : ℂ) - a‖ := by
      intro a ha
      have ha_root : a ∈ PC.roots := Multiset.mem_of_mem_erase ha
      have hsub : r₀ - a = ((x : ℂ) - a) - ((x : ℂ) - r₀) := by ring
      rw [hsub]
      calc ‖((x : ℂ) - a) - ((x : ℂ) - r₀)‖
          ≤ ‖(x : ℂ) - a‖ + ‖(x : ℂ) - r₀‖ := norm_sub_le _ _
        _ ≤ ‖(x : ℂ) - a‖ + ‖(x : ℂ) - a‖ := add_le_add le_rfl (hmin_all a ha_root)
        _ = 2 * ‖(x : ℂ) - a‖ := by ring
    have hprod_le : (S.map fun a => ‖r₀ - a‖).prod ≤
        (2 : ℝ) ^ S.card * (S.map fun a => ‖(x : ℂ) - a‖).prod := by
      calc (S.map fun a => ‖r₀ - a‖).prod
          ≤ (S.map fun a => 2 * ‖(x : ℂ) - a‖).prod :=
            multiset_prod_le_of_forall_le S _ _ (fun _ _ => norm_nonneg _) htri
        _ = (2 : ℝ) ^ S.card * (S.map fun a => ‖(x : ℂ) - a‖).prod :=
            multiset_prod_two_mul S (fun a => ‖(x : ℂ) - a‖)
    have h2_le : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num) hS_card
    calc ‖(x : ℂ) - r₀‖ * ‖Polynomial.aeval r₀ P.derivative‖
        = (‖PC.leadingCoeff‖ * ‖(x : ℂ) - r₀‖) * (S.map fun a => ‖r₀ - a‖).prod := by
          rw [hderiv_norm]; ring
      _ ≤ (‖PC.leadingCoeff‖ * ‖(x : ℂ) - r₀‖) *
            ((2 : ℝ) ^ S.card * (S.map fun a => ‖(x : ℂ) - a‖).prod) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (2 : ℝ) ^ S.card * ‖PC.eval (x : ℂ)‖ := by
          rw [hPC_eval_split]; ring
      _ ≤ (2 : ℝ) ^ (n - 1) * |Polynomial.aeval x P| := by
          rw [hPC_eval_eq]
          exact mul_le_mul_of_nonneg_right h2_le (abs_nonneg _)

private lemma sublevel_subset_ball_union {n M : ℕ} (hn : 1 ≤ n) {P : Polynomial ℤ}
    (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (hdeg1 : 1 ≤ P.natDegree) (hdegn : P.natDegree ≤ n) {δ : ℝ} (hδ1 : δ ≤ 1) :
    {x : ℝ | x ∈ Set.Icc (-(M : ℝ)) (M : ℝ) ∧ |Polynomial.aeval x P| < δ} ⊆
      ⋃ r ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset,
        Metric.ball r.re (rootSepConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) * δ) := by
  intro x hx
  rcases hx with ⟨hxI, hxlt⟩
  obtain ⟨r₀, hr₀_mem, hge1, hsep⟩ := dist_closest_root_bounds hn hdeg1 hdegn x
  have hr₀_dist_lt1 : ‖(x : ℂ) - r₀‖ < 1 := by
    by_contra hnot
    push Not at hnot
    linarith [hge1 hnot]
  have hx_norm : ‖(x : ℂ)‖ ≤ (M : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hxI
  have hr₀_norm : ‖r₀‖ ≤ (M : ℝ) + 1 := by
    have hsub : r₀ = (x : ℂ) - ((x : ℂ) - r₀) := by ring
    calc ‖r₀‖ = ‖(x : ℂ) - ((x : ℂ) - r₀)‖ := by rw [← hsub]
      _ ≤ ‖(x : ℂ)‖ + ‖(x : ℂ) - r₀‖ := norm_sub_le _ _
      _ ≤ (M : ℝ) + 1 := by linarith
  have hderiv := derivative_lower_bound_at_root hn hirr hdeg1 hdegn hr₀_mem hr₀_norm
  have hmul_lt : ‖(x : ℂ) - r₀‖ < rootSepConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) * δ := by
    have h1 : ‖(x : ℂ) - r₀‖ * ‖Polynomial.aeval r₀ P.derivative‖ <
        (2 : ℝ) ^ (n - 1) * δ := by
      calc ‖(x : ℂ) - r₀‖ * ‖Polynomial.aeval r₀ P.derivative‖
          ≤ (2 : ℝ) ^ (n - 1) * |Polynomial.aeval x P| := hsep
        _ < (2 : ℝ) ^ (n - 1) * δ := mul_lt_mul_of_pos_left hxlt (by positivity)
    have hpref_pos : 0 < derivBoundConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) := by
      have := one_le_derivBoundConst n M hn
      have hP0 : P ≠ 0 := fun h => by simp [h] at hdeg1
      have : (1 : ℝ) ≤ (polyNorm P : ℝ) := by
        exact_mod_cast one_le_polyNorm_of_ne_zero hP0
      positivity
    have hle_lhs : ‖(x : ℂ) - r₀‖ ≤
        derivBoundConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) *
          (‖(x : ℂ) - r₀‖ * ‖Polynomial.aeval r₀ P.derivative‖) := by
      have hmul := mul_le_mul_of_nonneg_left hderiv (norm_nonneg ((x : ℂ) - r₀))
      rw [mul_one] at hmul
      exact hmul.trans_eq (by ring)
    have hlt_rhs :
        derivBoundConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) *
            (‖(x : ℂ) - r₀‖ * ‖Polynomial.aeval r₀ P.derivative‖) <
          rootSepConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) * δ := by
      refine (mul_lt_mul_of_pos_left h1 hpref_pos).trans_eq ?_
      dsimp only [rootSepConst]
      ring
    exact hle_lhs.trans_lt hlt_rhs
  refine Set.mem_iUnion₂.mpr ⟨r₀, Multiset.mem_toFinset.mpr hr₀_mem, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have hre : |x - r₀.re| ≤ ‖(x : ℂ) - r₀‖ := by
    have hre_eq : x - r₀.re = ((x : ℂ) - r₀).re := by simp
    rw [hre_eq]
    exact Complex.abs_re_le_norm _
  exact hre.trans_lt hmul_lt

private lemma volume_sublevel_le {n M : ℕ} (hn : 1 ≤ n) {P : Polynomial ℤ}
    (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (hdeg1 : 1 ≤ P.natDegree) (hdegn : P.natDegree ≤ n) {δ : ℝ} (hδ1 : δ ≤ 1) :
    volume {x : ℝ | x ∈ Set.Icc (-(M : ℝ)) (M : ℝ) ∧ |Polynomial.aeval x P| < δ} ≤
      ENNReal.ofReal (2 * (n : ℝ) * rootSepConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) * δ) := by
  have hsub := sublevel_subset_ball_union (M := M) hn hirr hdeg1 hdegn hδ1
  refine (measure_mono hsub).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  let rad : ℝ := rootSepConst n M * (polyNorm P : ℝ) ^ (2 * n - 2) * δ
  have hsum_eq :
      ∑ _r ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, volume (Metric.ball _r.re rad) =
        (((P.map (Int.castRingHom ℂ)).roots.toFinset.card : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (2 * rad) := by
    simp_rw [Real.volume_ball]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hcard_le : (P.map (Int.castRingHom ℂ)).roots.toFinset.card ≤ n := by
    have h1 := Multiset.toFinset_card_le (P.map (Int.castRingHom ℂ)).roots
    have h2 : (P.map (Int.castRingHom ℂ)).roots.card ≤ (P.map (Int.castRingHom ℂ)).natDegree :=
      Polynomial.card_roots' _
    have h3 : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
    omega
  have hcard_cast : (((P.map (Int.castRingHom ℂ)).roots.toFinset.card : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (n : ℝ) := by
    rw [ENNReal.ofReal_natCast]
    exact_mod_cast hcard_le
  refine (mul_le_mul_of_nonneg_right hcard_cast bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [rad]
  linarith

/- ## Section 3: Borel-Cantelli for Irreducible Polynomials -/

private def irredFinset (n H : ℕ) : Finset (Polynomial ℤ) := by
  classical
  exact (polyFinset n H).filter fun P =>
    P.IsPrimitive ∧ Irreducible (P.map (Int.castRingHom ℚ)) ∧ 1 ≤ P.natDegree ∧ polyNorm P = H

private lemma mem_irredFinset_iff {n H : ℕ} {P : Polynomial ℤ} :
    P ∈ irredFinset n H ↔
      P.natDegree ≤ n ∧ P.IsPrimitive ∧ Irreducible (P.map (Int.castRingHom ℚ)) ∧
        1 ≤ P.natDegree ∧ polyNorm P = H := by
  classical
  rw [irredFinset, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hp, hirr, hd1, hnorm⟩
    have hP0 : P ≠ 0 := fun h => by simp [h] at hd1
    have hdeg_le : P.natDegree ≤ n := by
      by_contra hgt
      obtain ⟨f, _, hfeq⟩ := Finset.mem_image.mp hmem
      have hcz : (polyOfSignedBox n H f).coeff P.natDegree = 0 := by
        rw [coeff_polyOfSignedBox, dite_eq_right (fun h => hgt (Nat.lt_succ_iff.mp h))]
      rw [hfeq] at hcz
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0 (by rw [Polynomial.leadingCoeff]; exact hcz)
    exact ⟨hdeg_le, hp, hirr, hd1, hnorm⟩
  · rintro ⟨hdegn, hp, hirr, hd1, hnorm⟩
    exact ⟨mem_polyFinset_of_natDegree_le_of_polyNorm_le hdegn hnorm.le, hp, hirr, hd1, hnorm⟩

private lemma card_irredFinset_le (n H : ℕ) :
    (irredFinset n H).card ≤ (2 * H + 1) ^ (n + 1) := by
  classical
  exact (Finset.card_filter_le _ _).trans (card_polyFinset_le n H)

private def badAt (n M H : ℕ) (x : ℝ) : Prop :=
  x ∈ Set.Icc (-(M : ℝ)) (M : ℝ) ∧
    ∃ P ∈ irredFinset n H, |Polynomial.aeval x P| < (H : ℝ) ^ (-(4 * (n : ℝ)))

private def bcConstNN (n M : ℕ) : ℝ≥0 :=
  ⟨(3 : ℝ) ^ (n + 1) * (2 * (n : ℝ) * rootSepConst n M), by
    have := rootSepConst_nonneg n M
    positivity⟩

private lemma volume_badAt_le (n M H : ℕ) (hn : 1 ≤ n) :
    volume {x : ℝ | badAt n M H x} ≤ ↑(bcConstNN n M * ((H : ℝ≥0) ^ (2 : ℝ))⁻¹) := by
  by_cases hH : H = 0
  · subst hH
    have hempty : irredFinset n 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      rw [mem_irredFinset_iff] at hP
      have hP0 : P ≠ 0 := fun h => by simp [h] at hP
      have h1 := one_le_polyNorm_of_ne_zero hP0
      omega
    have hset : {x : ℝ | badAt n M 0 x} = ∅ := by
      ext x
      simp [badAt, hempty]
    rw [hset, measure_empty]
    exact bot_le
  · have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr hH
    have hH_ge1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    have hH_posR : (0 : ℝ) < (H : ℝ) := by positivity
    let δ : ℝ := (H : ℝ) ^ (-(4 * (n : ℝ)))
    have hδ0 : 0 ≤ δ := Real.rpow_nonneg hH_posR.le _
    have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH_ge1R (neg_nonpos.mpr (by positivity))
    have hsub : {x : ℝ | badAt n M H x} ⊆
        ⋃ P ∈ irredFinset n H,
          {x : ℝ | x ∈ Set.Icc (-(M : ℝ)) (M : ℝ) ∧ |Polynomial.aeval x P| < δ} := by
      intro x hx
      rcases hx with ⟨hxI, P, hP, hPlt⟩
      exact Set.mem_iUnion₂.mpr ⟨P, hP, hxI, hPlt⟩
    refine (measure_mono hsub).trans ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ P ∈ irredFinset n H,
        volume {x : ℝ | x ∈ Set.Icc (-(M : ℝ)) (M : ℝ) ∧ |Polynomial.aeval x P| < δ} ≤
          ENNReal.ofReal (2 * (n : ℝ) * rootSepConst n M * (H : ℝ) ^ (2 * n - 2) * δ) := by
      intro P hP
      rw [mem_irredFinset_iff] at hP
      rcases hP with ⟨hdegn, _, hirr, hdeg1, hnorm⟩
      simpa [hnorm] using volume_sublevel_le hn hirr hdeg1 hdegn hδ1
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((irredFinset n H).card : ℝ≥0∞) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (n + 1) * (H : ℝ) ^ (n + 1)) := by
      rw [← ENNReal.ofReal_natCast]
      have h1 : (irredFinset n H).card ≤ (2 * H + 1) ^ (n + 1) := card_irredFinset_le n H
      have h2 : 2 * H + 1 ≤ 3 * H := by omega
      have h3 : (2 * H + 1) ^ (n + 1) ≤ (3 * H) ^ (n + 1) := Nat.pow_le_pow_left h2 _
      have h4 : ((irredFinset n H).card : ℝ) ≤ (3 : ℝ) ^ (n + 1) * (H : ℝ) ^ (n + 1) := by
        have hnat : ((irredFinset n H).card : ℝ) ≤ (((3 * H) ^ (n + 1) : ℕ) : ℝ) := by
          exact_mod_cast h1.trans h3
        simpa [mul_pow] using hnat
      exact ENNReal.ofReal_le_ofReal h4
    have hcoeff_le :
        ENNReal.ofReal ((3 : ℝ) ^ (n + 1) * (H : ℝ) ^ (n + 1)) *
            ENNReal.ofReal (2 * (n : ℝ) * rootSepConst n M * (H : ℝ) ^ (2 * n - 2) * δ) ≤
          ↑(bcConstNN n M * ((H : ℝ≥0) ^ (2 : ℝ))⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h_rhs_eq : (↑(bcConstNN n M * ((H : ℝ≥0) ^ (2 : ℝ))⁻¹) : ℝ≥0∞) =
          ENNReal.ofReal ((3 : ℝ) ^ (n + 1) * (2 * (n : ℝ) * rootSepConst n M) *
            ((H : ℝ) ^ (2 : ℝ))⁻¹) := by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_rpow,
          NNReal.coe_natCast]
        rfl
      rw [h_rhs_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_nat : (n + 1) + (2 * n - 2) ≤ 4 * n - 2 := by omega
      have hpow_le : (H : ℝ) ^ ((n + 1) + (2 * n - 2)) ≤ (H : ℝ) ^ (4 * n - 2) :=
        pow_le_pow_right₀ hH_ge1R hexp_nat
      have hH_prod : (H : ℝ) ^ (n + 1) * (H : ℝ) ^ (2 * n - 2) * δ ≤ ((H : ℝ) ^ (2 : ℝ))⁻¹ := by
        calc (H : ℝ) ^ (n + 1) * (H : ℝ) ^ (2 * n - 2) * δ
            = (H : ℝ) ^ ((n + 1) + (2 * n - 2)) * δ := by rw [← pow_add]
          _ ≤ (H : ℝ) ^ (4 * n - 2) * δ := mul_le_mul_of_nonneg_right hpow_le hδ0
          _ = (H : ℝ) ^ (((4 * n - 2 : ℕ) : ℝ)) * (H : ℝ) ^ (-(4 * (n : ℝ))) := by
              rw [Real.rpow_natCast]
          _ = (H : ℝ) ^ (((4 * n - 2 : ℕ) : ℝ) + -(4 * (n : ℝ))) :=
              (Real.rpow_add hH_posR _ _).symm
          _ = (H : ℝ) ^ (-(2 : ℝ)) := by
              congr 1
              have h4n : 2 ≤ 4 * n := by omega
              have hcast : ((4 * n - 2 : ℕ) : ℝ) = 4 * (n : ℝ) - 2 := by
                rw [Nat.cast_sub h4n]
                push_cast
                ring
              rw [hcast]
              ring
          _ = ((H : ℝ) ^ (2 : ℝ))⁻¹ := Real.rpow_neg hH_posR.le 2
      have hc_nn : 0 ≤ (3 : ℝ) ^ (n + 1) * (2 * (n : ℝ) * rootSepConst n M) := by
        have := one_le_rootSepConst n M hn
        positivity
      calc (3 : ℝ) ^ (n + 1) * (H : ℝ) ^ (n + 1) *
              (2 * (n : ℝ) * rootSepConst n M * (H : ℝ) ^ (2 * n - 2) * δ)
          = ((3 : ℝ) ^ (n + 1) * (2 * (n : ℝ) * rootSepConst n M)) *
              ((H : ℝ) ^ (n + 1) * (H : ℝ) ^ (2 * n - 2) * δ) := by ring
        _ ≤ ((3 : ℝ) ^ (n + 1) * (2 * (n : ℝ) * rootSepConst n M)) * ((H : ℝ) ^ (2 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hH_prod hc_nn
    exact (mul_le_mul_of_nonneg_right hcard bot_le).trans hcoeff_le

private lemma volume_frequently_badAt_eq_zero (n M : ℕ) (hn : 1 ≤ n) :
    volume {x : ℝ | ∃ᶠ H in atTop, badAt n M H x} = 0 := by
  refine measure_setOfPred_frequently_eq_zero ?_
  refine ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.2 ?_)
    (tsum_le_tsum (fun H => volume_badAt_le n M H hn))
  exact (NNReal.summable_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left (bcConstNN n M)

private lemma ae_irred_lower_bound :
    ∀ᵐ x : ℝ, ¬ IsMahlerA x ∧
      ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
        ∀ P : Polynomial ℤ, P.IsPrimitive → Irreducible (P.map (Int.castRingHom ℚ)) →
          1 ≤ P.natDegree → P.natDegree ≤ n →
          c * (polyNorm P : ℝ) ^ (-(4 * (n : ℝ))) ≤ |Polynomial.aeval x P| := by
  have hfreq_one : ∀ n : ℕ, 1 ≤ n → ∀ᵐ x : ℝ, ∀ M : ℕ, ¬ ∃ᶠ H in atTop, badAt n M H x := by
    intro n hn
    rw [ae_all_iff]
    intro M
    simpa only [ae_iff, Classical.not_not] using volume_frequently_badAt_eq_zero n M hn
  have hfreq : ∀ᵐ x : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ, ¬ ∃ᶠ H in atTop, badAt n M H x := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · exact (hfreq_one n hn).mono fun x hx _ => hx
    · exact Eventually.of_forall fun _ h => absurd h hn
  refine (ae_not_isMahlerA.and hfreq).mono fun x ⟨hxA, hxB⟩ => ⟨hxA, fun n hn => ?_⟩
  have hx_tr : Transcendental ℚ x := fun halg => hxA ((isMahlerA_iff_isAlgebraic x).mpr halg)
  let M : ℕ := Nat.ceil |x|
  have hxI : x ∈ Set.Icc (-(M : ℝ)) (M : ℝ) := by
    have hceil : |x| ≤ (M : ℝ) := Nat.le_ceil |x|
    exact abs_le.mp hceil
  have hnot_freq : ¬ ∃ᶠ H in atTop, badAt n M H x := hxB n hn M
  rw [Filter.not_frequently] at hnot_freq
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hnot_freq
  let S₀ : Finset (Polynomial ℤ) := (Finset.range H₀).biUnion (irredFinset n)
  let f : Polynomial ℤ → ℝ := fun P => |Polynomial.aeval x P| * (polyNorm P : ℝ) ^ (4 * (n : ℝ))
  have hf_pos : ∀ P ∈ S₀, 0 < f P := by
    intro P hP
    rw [Finset.mem_biUnion] at hP
    rcases hP with ⟨H, _, hPH⟩
    rw [mem_irredFinset_iff] at hPH
    have hP0 : P ≠ 0 := fun h => by simp [h] at hPH
    have hnorm_pos : (0 : ℝ) < (polyNorm P : ℝ) := by
      exact_mod_cast one_le_polyNorm_of_ne_zero hP0
    have haev_ne : Polynomial.aeval x P ≠ 0 := aeval_ne_zero_of_transcendental hx_tr hP0
    exact mul_pos (abs_pos.mpr haev_ne) (Real.rpow_pos_of_pos hnorm_pos _)
  by_cases hne : S₀.Nonempty
  · obtain ⟨P₀, hP₀_mem, hP₀_min⟩ := S₀.exists_min_image f hne
    let c : ℝ := min 1 (f P₀)
    have hc_pos : 0 < c := lt_min zero_lt_one (hf_pos P₀ hP₀_mem)
    have hc_le1 : c ≤ 1 := min_le_left 1 (f P₀)
    refine ⟨c, hc_pos, hc_le1, fun P hPp hPi hPd1 hPdn => ?_⟩
    have hP0 : P ≠ 0 := hPp.ne_zero
    have hnorm_pos : (0 : ℝ) < (polyNorm P : ℝ) := by
      exact_mod_cast one_le_polyNorm_of_ne_zero hP0
    by_cases hge : H₀ ≤ polyNorm P
    · have hnbad := hH₀ (polyNorm P) hge
      have hmem : P ∈ irredFinset n (polyNorm P) :=
        mem_irredFinset_iff.mpr ⟨hPdn, hPp, hPi, hPd1, rfl⟩
      have hge_pow : (polyNorm P : ℝ) ^ (-(4 * (n : ℝ))) ≤ |Polynomial.aeval x P| := by
        by_contra hlt
        push Not at hlt
        exact hnbad ⟨hxI, P, hmem, hlt⟩
      calc c * (polyNorm P : ℝ) ^ (-(4 * (n : ℝ)))
          ≤ 1 * (polyNorm P : ℝ) ^ (-(4 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hc_le1 (Real.rpow_nonneg hnorm_pos.le _)
        _ = (polyNorm P : ℝ) ^ (-(4 * (n : ℝ))) := one_mul _
        _ ≤ |Polynomial.aeval x P| := hge_pow
    · have hlt : polyNorm P < H₀ := Nat.lt_of_not_ge hge
      have hmem : P ∈ S₀ := Finset.mem_biUnion.mpr
        ⟨polyNorm P, Finset.mem_range.mpr hlt, mem_irredFinset_iff.mpr ⟨hPdn, hPp, hPi, hPd1, rfl⟩⟩
      have hminP : c ≤ f P := (min_le_right 1 (f P₀)).trans (hP₀_min P hmem)
      have hmul := mul_le_mul_of_nonneg_right hminP (Real.rpow_nonneg hnorm_pos.le (-(4 * (n : ℝ))))
      have hcancel : (polyNorm P : ℝ) ^ (4 * (n : ℝ)) *
          (polyNorm P : ℝ) ^ (-(4 * (n : ℝ))) = 1 := by
        rw [← Real.rpow_add hnorm_pos, add_neg_cancel, Real.rpow_zero]
      calc c * (polyNorm P : ℝ) ^ (-(4 * (n : ℝ)))
          ≤ f P * (polyNorm P : ℝ) ^ (-(4 * (n : ℝ))) := hmul
        _ = |Polynomial.aeval x P| := by
            dsimp only [f]
            rw [mul_assoc, hcancel, mul_one]
  · refine ⟨1, zero_lt_one, le_rfl, fun P hPp hPi hPd1 hPdn => ?_⟩
    have hge : H₀ ≤ polyNorm P := by
      by_contra hlt
      have hmem : P ∈ S₀ := Finset.mem_biUnion.mpr
        ⟨polyNorm P, Finset.mem_range.mpr (Nat.lt_of_not_ge hlt),
          mem_irredFinset_iff.mpr ⟨hPdn, hPp, hPi, hPd1, rfl⟩⟩
      exact hne ⟨P, hmem⟩
    have hnbad := hH₀ (polyNorm P) hge
    have hmem : P ∈ irredFinset n (polyNorm P) :=
      mem_irredFinset_iff.mpr ⟨hPdn, hPp, hPi, hPd1, rfl⟩
    have hge_pow : (polyNorm P : ℝ) ^ (-(4 * (n : ℝ))) ≤ |Polynomial.aeval x P| := by
      by_contra hlt
      push Not at hlt
      exact hnbad ⟨hxI, P, hmem, hlt⟩
    simpa only [one_mul] using hge_pow

/- ## Section 4: Gel'fond Factorization Lift and Public Metric Theorems -/

private lemma polyNorm_le_polyL2Int (P : Polynomial ℤ) :
    (polyNorm P : ℝ) ≤ polyL2Int P := by
  by_cases hP0 : P = 0
  · subst hP0
    simp [polyL2Int, polyL2, polyL2Sq]
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
  obtain ⟨k, hk_supp, hk_sup⟩ := Finset.exists_mem_eq_sup P.support hne (fun i => (P.coeff i).natAbs)
  have hk_deg : k ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp k hk_supp
  have hsq : ((polyNorm P : ℝ)) ^ 2 ≤ (polyL2Int P) ^ 2 := by
    change ((P.support.sup (fun i => (P.coeff i).natAbs) : ℕ) : ℝ) ^ 2 ≤ _
    rw [hk_sup, polyL2Int, polyL2_sq]
    unfold polyL2Sq
    have hterm : ((P.coeff k).natAbs : ℝ) ^ 2 =
        ‖(P.map (Int.castRingHom ℂ)).coeff k‖ ^ 2 := by
      rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hterm]
    exact Finset.single_le_sum (f := fun j => ‖(P.map (Int.castRingHom ℂ)).coeff j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_deg))
  exact le_of_sq_le_sq hsq (polyL2_nonneg _ _)

private lemma polyMahlerInt_pow (P : Polynomial ℤ) (e : ℕ) :
    polyMahlerInt (P ^ e) = (polyMahlerInt P) ^ e := by
  induction e with
  | zero =>
    unfold polyMahlerInt
    simp
  | succ e ih =>
    unfold polyMahlerInt
    rw [pow_succ, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
    unfold polyMahlerInt at ih
    rw [ih, pow_succ]

private lemma polyMahlerInt_primPart_le {R : Polynomial ℤ} (hR : R ≠ 0) :
    polyMahlerInt R.primPart ≤ polyMahlerInt R := by
  have hcont_ne : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR
  have hcont_ge1 : (1 : ℝ) ≤ ‖((R.content : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hcont_ne
  have heq : polyMahlerInt R = ‖((R.content : ℤ) : ℂ)‖ * polyMahlerInt R.primPart := by
    unfold polyMahlerInt
    conv_lhs => rw [R.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_const]
    rfl
  rw [heq]
  exact le_mul_of_one_le_left (Polynomial.mahlerMeasure_nonneg _) hcont_ge1

private lemma polyMahlerInt_le_sqrt_mul_polyNorm (R : Polynomial ℤ) :
    polyMahlerInt R ≤ Real.sqrt ((R.natDegree : ℝ) + 1) * (polyNorm R : ℝ) := by
  have h1 := (R.map (Int.castRingHom ℂ)).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
  have hdeg : (R.map (Int.castRingHom ℂ)).natDegree = R.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective R
  have hsup : (R.map (Int.castRingHom ℂ)).supNorm = (polyNorm R : ℝ) := by
    simpa [polySupNormInt] using polySupNormInt_eq_polyNorm R
  rw [hdeg, hsup] at h1
  exact h1

private lemma gelfond_factor_lift_primitive {x : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (hirr_bd : ∀ P : Polynomial ℤ, P.IsPrimitive → Irreducible (P.map (Int.castRingHom ℚ)) →
      1 ≤ P.natDegree → P.natDegree ≤ n →
      c * (polyNorm P : ℝ) ^ (-(4 * (n : ℝ))) ≤ |Polynomial.aeval x P|) :
    ∀ d : ℕ, ∀ F : Polynomial ℤ, F.natDegree = d → F.IsPrimitive → 1 ≤ F.natDegree →
      F.natDegree ≤ n →
      c ^ F.natDegree * ((2 : ℝ) ^ F.natDegree * polyMahlerInt F) ^ (-(4 * (n : ℝ))) ≤
        |Polynomial.aeval x F| := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro F hd Fp Fd1 Fdn
    obtain ⟨Q, B, e, hQp, hQi, hQd1, he1, hBp, hFB, _⟩ :=
      exists_primitive_irreducible_primary_split Fp Fd1
    have hQ0 : Q ≠ 0 := hQp.ne_zero
    have hQe0 : Q ^ e ≠ 0 := pow_ne_zero e hQ0
    have hB0 : B ≠ 0 := hBp.ne_zero
    have hdeg_eq : F.natDegree = e * Q.natDegree + B.natDegree := by
      rw [hFB, Polynomial.natDegree_mul hQe0 hB0, Polynomial.natDegree_pow]
    have hQd_le : Q.natDegree ≤ n := by nlinarith
    have hQ_bd := hirr_bd Q hQp hQi hQd1 hQd_le
    have hMQ_pos : 0 < polyMahlerInt Q := polyMahlerInt_pos_of_ne_zero hQ0
    have hQ_norm_le : (polyNorm Q : ℝ) ≤ (2 : ℝ) ^ Q.natDegree * polyMahlerInt Q :=
      (polyNorm_le_polyL2Int Q).trans (polyL2Int_le_two_pow_mul_mahler Q)
    have hQ_norm_pos : (0 : ℝ) < (polyNorm Q : ℝ) := by
      exact_mod_cast one_le_polyNorm_of_ne_zero hQ0
    have hrpow_Q : ((2 : ℝ) ^ Q.natDegree * polyMahlerInt Q) ^ (-(4 * (n : ℝ))) ≤
        (polyNorm Q : ℝ) ^ (-(4 * (n : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hQ_norm_pos hQ_norm_le (neg_nonpos.mpr (by positivity))
    have hQ_mahler_bd :
        c * ((2 : ℝ) ^ Q.natDegree * polyMahlerInt Q) ^ (-(4 * (n : ℝ))) ≤
          |Polynomial.aeval x Q| :=
      (mul_le_mul_of_nonneg_left hrpow_Q hc_pos.le).trans hQ_bd
    have hQe_pow :
        c ^ e * ((2 : ℝ) ^ (e * Q.natDegree) * (polyMahlerInt Q) ^ e) ^ (-(4 * (n : ℝ))) ≤
          |Polynomial.aeval x (Q ^ e)| := by
      have hpow_le := pow_le_pow_left₀ (by positivity) hQ_mahler_bd e
      have hbase_pos : 0 < (2 : ℝ) ^ Q.natDegree * polyMahlerInt Q := by positivity
      have hlhs_eq :
          (c * ((2 : ℝ) ^ Q.natDegree * polyMahlerInt Q) ^ (-(4 * (n : ℝ)))) ^ e =
            c ^ e * ((2 : ℝ) ^ (e * Q.natDegree) * (polyMahlerInt Q) ^ e) ^ (-(4 * (n : ℝ))) := by
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast _ e, ← Real.rpow_mul hbase_pos.le,
          mul_comm _ (e : ℝ), Real.rpow_mul hbase_pos.le, Real.rpow_natCast, mul_pow,
          ← pow_mul, mul_comm Q.natDegree e]
      rw [hlhs_eq] at hpow_le
      rw [map_pow, abs_pow]
      exact hpow_le
    have hc_pow : c ^ (e * Q.natDegree) ≤ c ^ e :=
      pow_le_pow_of_le_one hc_pos.le hc_le1 (Nat.le_mul_of_pos_right e hQd1)
    have hQe_bd :
        c ^ (e * Q.natDegree) *
            ((2 : ℝ) ^ (e * Q.natDegree) * (polyMahlerInt Q) ^ e) ^ (-(4 * (n : ℝ))) ≤
          |Polynomial.aeval x (Q ^ e)| :=
      (mul_le_mul_of_nonneg_right hc_pow (Real.rpow_nonneg (by positivity) _)).trans hQe_pow
    by_cases hB0_deg : B.natDegree = 0
    · have hBC : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB0_deg
      have hBu : IsUnit (B.coeff 0) := hBp (B.coeff 0) (by rw [← hBC])
      have hBabs : |Polynomial.aeval x B| = 1 := by
        rw [hBC, Polynomial.aeval_C, eq_intCast]
        rcases Int.isUnit_iff.mp hBu with h1 | h1 <;> simp [h1]
      have hBM : polyMahlerInt B = 1 := by
        rw [polyMahlerInt, hBC, Polynomial.map_C, Int.coe_castRingHom,
          Polynomial.mahlerMeasure_const, Complex.norm_intCast]
        rcases Int.isUnit_iff.mp hBu with h1 | h1 <;> simp [h1]
      have hF_M : polyMahlerInt F = (polyMahlerInt Q) ^ e := by
        rw [polyMahlerInt, hFB, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
        change polyMahlerInt (Q ^ e) * polyMahlerInt B = (polyMahlerInt Q) ^ e
        rw [polyMahlerInt_pow, hBM, mul_one]
      have hF_deg_eq : F.natDegree = e * Q.natDegree := by omega
      rw [hF_deg_eq, hF_M, hFB, map_mul, abs_mul, hBabs, mul_one]
      exact hQe_bd
    · have hBd1 : 1 ≤ B.natDegree := by omega
      have hB_lt : B.natDegree < d := by
        have hQe_deg1 : 1 ≤ e * Q.natDegree := Nat.mul_pos he1 hQd1
        omega
      have hB_bd := ih B.natDegree hB_lt B rfl hBp hBd1 (by omega)
      have hMB_pos : 0 < polyMahlerInt B := polyMahlerInt_pos_of_ne_zero hB0
      have hF_M : polyMahlerInt F = (polyMahlerInt Q) ^ e * polyMahlerInt B := by
        rw [polyMahlerInt, hFB, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
        change polyMahlerInt (Q ^ e) * polyMahlerInt B = _
        rw [polyMahlerInt_pow]
      have hmul := mul_le_mul hQe_bd hB_bd (by positivity) (abs_nonneg _)
      have hlhs_eq :
          (c ^ (e * Q.natDegree) *
              ((2 : ℝ) ^ (e * Q.natDegree) * (polyMahlerInt Q) ^ e) ^ (-(4 * (n : ℝ)))) *
            (c ^ B.natDegree *
              ((2 : ℝ) ^ B.natDegree * polyMahlerInt B) ^ (-(4 * (n : ℝ)))) =
            c ^ F.natDegree * ((2 : ℝ) ^ F.natDegree * polyMahlerInt F) ^ (-(4 * (n : ℝ))) := by
        have hcomb_rpow :
            ((2 : ℝ) ^ (e * Q.natDegree) * (polyMahlerInt Q) ^ e) ^ (-(4 * (n : ℝ))) *
              ((2 : ℝ) ^ B.natDegree * polyMahlerInt B) ^ (-(4 * (n : ℝ))) =
              ((2 : ℝ) ^ F.natDegree * polyMahlerInt F) ^ (-(4 * (n : ℝ))) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [hdeg_eq, pow_add, hF_M]
          ring
        calc (c ^ (e * Q.natDegree) *
                ((2 : ℝ) ^ (e * Q.natDegree) * (polyMahlerInt Q) ^ e) ^ (-(4 * (n : ℝ)))) *
              (c ^ B.natDegree *
                ((2 : ℝ) ^ B.natDegree * polyMahlerInt B) ^ (-(4 * (n : ℝ))))
            = (c ^ (e * Q.natDegree) * c ^ B.natDegree) *
                (((2 : ℝ) ^ (e * Q.natDegree) * (polyMahlerInt Q) ^ e) ^ (-(4 * (n : ℝ))) *
                  ((2 : ℝ) ^ B.natDegree * polyMahlerInt B) ^ (-(4 * (n : ℝ)))) := by ring
          _ = c ^ F.natDegree * ((2 : ℝ) ^ F.natDegree * polyMahlerInt F) ^ (-(4 * (n : ℝ))) := by
              rw [← pow_add, ← hdeg_eq, hcomb_rpow]
      rw [hlhs_eq, ← abs_mul, ← map_mul, ← hFB] at hmul
      exact hmul

private lemma mahlerExponentLE_of_irred_lower_bound {x : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (hirr_bd : ∀ P : Polynomial ℤ, P.IsPrimitive → Irreducible (P.map (Int.castRingHom ℚ)) →
      1 ≤ P.natDegree → P.natDegree ≤ n →
      c * (polyNorm P : ℝ) ^ (-(4 * (n : ℝ))) ≤ |Polynomial.aeval x P|) :
    MahlerExponentLE n x (4 * (n : ℝ)) := by
  intro ε hε
  let K : ℝ := (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) + 1)
  have hK_ge1 : (1 : ℝ) ≤ K := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hsq : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
      rw [Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_le_mul_of_one_le_of_one_le h2 hsq
  let cR : ℝ := c ^ n * K ^ (-(4 * (n : ℝ)))
  have hcR_pos : 0 < cR := by positivity
  have hcR_le1 : cR ≤ 1 := by
    have h1 : c ^ n ≤ 1 := pow_le_one₀ hc_pos.le hc_le1
    have h2 : K ^ (-(4 * (n : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hK_ge1 (neg_nonpos.mpr (by positivity))
    exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
  refine ⟨cR, hcR_pos, fun R hR_deg hR_ne_eval => ?_⟩
  have hR_ne : R ≠ 0 := fun h0 => hR_ne_eval (by simp [h0])
  have hR_norm_ge1 : (1 : ℝ) ≤ (polyNorm R : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hR_norm_pos : (0 : ℝ) < (polyNorm R : ℝ) := by positivity
  have heps_le : (polyNorm R : ℝ) ^ (-(4 * (n : ℝ) + ε)) ≤
      (polyNorm R : ℝ) ^ (-(4 * (n : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hR_norm_ge1 (by linarith)
  refine (mul_le_mul_of_nonneg_left heps_le hcR_pos.le).trans ?_
  by_cases hR0 : R.natDegree = 0
  · have hRC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR0
    have hc0 : R.coeff 0 ≠ 0 := fun hz => hR_ne (by rw [hRC, hz, Polynomial.C_0])
    have haev1 : (1 : ℝ) ≤ |Polynomial.aeval x R| := by
      rw [hRC, Polynomial.aeval_C, eq_intCast]
      exact_mod_cast Int.one_le_abs hc0
    have hrpow1 : (polyNorm R : ℝ) ^ (-(4 * (n : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR_norm_ge1 (neg_nonpos.mpr (by positivity))
    calc cR * (polyNorm R : ℝ) ^ (-(4 * (n : ℝ)))
        ≤ 1 * 1 := mul_le_mul hcR_le1 hrpow1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
      _ ≤ |Polynomial.aeval x R| := haev1
  · have hRd1 : 1 ≤ R.natDegree := by omega
    let F : Polynomial ℤ := R.primPart
    have hFp : F.IsPrimitive := R.isPrimitive_primPart
    have hF_deg : F.natDegree = R.natDegree := R.natDegree_primPart
    have hF_bd := gelfond_factor_lift_primitive hn hc_pos hc_le1 hirr_bd
      F.natDegree F rfl hFp (by omega) (by omega)
    have hM_le : polyMahlerInt F ≤ Real.sqrt ((n : ℝ) + 1) * (polyNorm R : ℝ) := by
      have h1 : polyMahlerInt F ≤ polyMahlerInt R := polyMahlerInt_primPart_le hR_ne
      have h2 := polyMahlerInt_le_sqrt_mul_polyNorm R
      have hsq : Real.sqrt ((R.natDegree : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hR_deg 1)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hsq hR_norm_pos.le))
    have h2_le : (2 : ℝ) ^ F.natDegree ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod_le : (2 : ℝ) ^ F.natDegree * polyMahlerInt F ≤ K * (polyNorm R : ℝ) := by
      have h1 := mul_le_mul h2_le hM_le (Polynomial.mahlerMeasure_nonneg _) (by positivity)
      exact h1.trans_eq (by dsimp only [K]; ring)
    have hF_M_pos : 0 < (2 : ℝ) ^ F.natDegree * polyMahlerInt F := by
      have := polyMahlerInt_pos_of_ne_zero hFp.ne_zero
      positivity
    have hrpow_le : (K * (polyNorm R : ℝ)) ^ (-(4 * (n : ℝ))) ≤
        ((2 : ℝ) ^ F.natDegree * polyMahlerInt F) ^ (-(4 * (n : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hF_M_pos hprod_le (neg_nonpos.mpr (by positivity))
    have hc_pow : c ^ n ≤ c ^ F.natDegree :=
      pow_le_pow_of_le_one hc_pos.le hc_le1 (by omega)
    have hcont_ne : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR_ne
    have hcont_ge1 : (1 : ℝ) ≤ |(R.content : ℝ)| := by exact_mod_cast Int.one_le_abs hcont_ne
    have haev_le : |Polynomial.aeval x F| ≤ |Polynomial.aeval x R| := by
      conv_rhs => rw [R.eq_C_content_mul_primPart, map_mul, Polynomial.aeval_C, eq_intCast,
        abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) hcont_ge1
    calc cR * (polyNorm R : ℝ) ^ (-(4 * (n : ℝ)))
        = c ^ n * (K * (polyNorm R : ℝ)) ^ (-(4 * (n : ℝ))) := by
          dsimp only [cR]
          rw [Real.mul_rpow (by positivity) hR_norm_pos.le, mul_assoc]
      _ ≤ c ^ F.natDegree * ((2 : ℝ) ^ F.natDegree * polyMahlerInt F) ^ (-(4 * (n : ℝ))) :=
          mul_le_mul hc_pow hrpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ ≤ |Polynomial.aeval x F| := hF_bd
      _ ≤ |Polynomial.aeval x R| := haev_le

/-- Mahler's (1932) metric exponent bound: for Lebesgue-almost every real `x : ℝ`,
every degree `n ≥ 1` satisfies `MahlerExponentLE n x (4 * n)`. -/
theorem mahler_1932_ae_mahlerExponentLE :
    ∀ᵐ x : ℝ, ∀ n : ℕ, 1 ≤ n → MahlerExponentLE n x (4 * (n : ℝ)) := by
  refine ae_irred_lower_bound.mono fun x ⟨_, hx⟩ n hn => ?_
  obtain ⟨c, hc_pos, hc_le1, hbd⟩ := hx n hn
  exact mahlerExponentLE_of_irred_lower_bound hn hc_pos hc_le1 hbd

/-- Mahler's (1932) metric theorem: Lebesgue-almost every real number belongs to Mahler
class `S`. -/
theorem mahler_1932_ae_isMahlerS : ∀ᵐ x : ℝ, IsMahlerS x := by
  refine (ae_not_isMahlerA.and mahler_1932_ae_mahlerExponentLE).mono fun x ⟨hxA, hxW⟩ => ?_
  exact ⟨hxA, 4, hxW⟩

/-- The exceptional set of real numbers outside Mahler class `S` has Lebesgue measure zero. -/
theorem mahler_1932_volume_not_isMahlerS :
    MeasureTheory.volume {x : ℝ | ¬ IsMahlerS x} = 0 := by
  simpa only [ae_iff, Classical.not_not] using mahler_1932_ae_isMahlerS

/-- The union of Mahler classes `T` and `U` has Lebesgue measure zero. -/
theorem mahler_1932_volume_isMahlerT_or_U :
    MeasureTheory.volume {x : ℝ | IsMahlerT x ∨ IsMahlerU x} = 0 := by
  have hsub : {x : ℝ | IsMahlerT x ∨ IsMahlerU x} ⊆ {x : ℝ | ¬ IsMahlerS x} := by
    intro x hx hS
    have hpart := mahler_classes_partition_real x
    rcases hx with hT | hU
    · exact hpart.2.2.2.2.1 ⟨hS, hT⟩
    · exact hpart.2.2.2.2.2.1 ⟨hS, hU⟩
  exact measure_mono_null hsub mahler_1932_volume_not_isMahlerS

/-- Non-vacuity witness: the measure-zero exceptional set `{x : ℝ | ¬ IsMahlerS x}` is
genuinely nonempty, witnessed by `0` (an algebraic real in Mahler class `A`). -/
theorem o3_not_isMahlerS_nonempty : ({x : ℝ | ¬ IsMahlerS x}).Nonempty := by
  refine ⟨0, fun hS => ?_⟩
  have hA : IsMahlerA (0 : ℝ) := (isMahlerA_iff_isAlgebraic 0).mpr isAlgebraic_zero
  exact hS.1 hA

/-- Non-vacuity witness: Mahler class `U` is genuinely nonempty, witnessed by
`superLiouville`. -/
theorem o3_isMahlerU_nonempty : ({x : ℝ | IsMahlerU x}).Nonempty :=
  ⟨superLiouville, isMahlerU_of_liouville superLiouville liouville_superLiouville⟩

end

end PiTower.Staging.W29M1Mahler1932AlmostEveryS
