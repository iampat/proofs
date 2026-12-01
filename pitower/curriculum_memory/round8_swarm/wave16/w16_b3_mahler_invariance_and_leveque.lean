import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import PiTower.Verified.Round8AlternatingLiouvilleBarrier
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8MahlerClassification
import PiTower.Verified.SylvesterResultantAndGelfond

/-
# Mahler Class Invariance and Base-2 LeVeque U_m Witness

Formalization of:
1. Resultant evaluation-transfer inequality for transcendental reals `ξ, η : ℝ` with `η`
   algebraic over `ℚ(ξ)` (`mahler_exponent_transfer_of_isAlgebraic_adjoin`).
2. Invariance of Mahler classes `S`, `T`, `U` under mutual algebraicity over `ℚ`
   (`mahler_classes_iff_of_isAlgebraic_adjoin`) and algebraic independence of any `S`-number
   and `U`-number (`algIndep_of_mahlerS_and_mahlerU`).
3. Explicit base-2 LeVeque witness `(2 * liouvilleNumber 2) ^ (1 / m)` lying in Mahler class
   `U_m` for every `m ≥ 1` (`leveque_mahler_Um_witness`), proved via consecutive-`k`
   Eisenstein irreducibility at prime `2`.
4. O3 controls for dual transcendence (`Real.exp 1` vs `Real.sqrt 2`) and the base-3 odd-`k`
   Eisenstein obstruction.
-/

namespace PiTower.Staging.W16B3MahlerInvarianceAndLeveque

open scoped Polynomial BigOperators
open Polynomial Finset
open PiTower.Round8AlternatingLiouvilleBarrier
open PiTower.Round8BivariateGelfondResultant
open PiTower.Round8MahlerClassification
open PiTower.SylvesterResultantAndGelfond

noncomputable section

/- ## Section 1: Real Bivariate Relation Extraction and Resultant Non-Vanishing -/

private theorem norm_aeval_complex_eq_abs (ξ : ℝ) (P : Polynomial ℤ) :
    ‖Polynomial.aeval (ξ : ℂ) P‖ = |Polynomial.aeval ξ P| := by
  have hcoe : Polynomial.aeval (ξ : ℂ) P = ((Polynomial.aeval ξ P : ℝ) : ℂ) := by
    simpa using Polynomial.aeval_algHom_apply ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) ξ P
  rw [hcoe, Complex.norm_real, Real.norm_eq_abs]

private theorem exists_int_poly_frac_real (ξ : ℝ) {c : ℝ}
    (hc : c ∈ IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) :
    ∃ Pn Qd : Polynomial ℤ,
      Polynomial.aeval ξ Qd ≠ 0 ∧ c * Polynomial.aeval ξ Qd = Polynomial.aeval ξ Pn := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ c).mp hc
  by_cases hs : Polynomial.aeval ξ s = 0
  · exact ⟨0, 1, by simp, by simp [hrs, hs]⟩
  · obtain ⟨nr, hnr, hr'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) r
    obtain ⟨ns, hns, hs'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) s
    have hnr0 : (nr : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hnr
    have hns0 : (ns : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hns
    have hR : Polynomial.aeval ξ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) r) =
        (nr : ℝ) * Polynomial.aeval ξ r := by
      rw [← Polynomial.aeval_map_algebraMap ℚ, hr', map_zsmul, zsmul_eq_mul]
    have hS : Polynomial.aeval ξ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) s) =
        (ns : ℝ) * Polynomial.aeval ξ s := by
      rw [← Polynomial.aeval_map_algebraMap ℚ, hs', map_zsmul, zsmul_eq_mul]
    refine ⟨Polynomial.C ns * IsLocalization.integerNormalization (nonZeroDivisors ℤ) r,
      Polynomial.C nr * IsLocalization.integerNormalization (nonZeroDivisors ℤ) s, ?_, ?_⟩
    · rw [map_mul, hS, Polynomial.aeval_C]; exact mul_ne_zero (by simpa using hnr0) (mul_ne_zero hns0 hs)
    · rw [map_mul, map_mul, hS, hR, Polynomial.aeval_C, Polynomial.aeval_C, hrs]
      simp only [eq_intCast]; field_simp

private def liftY (R : Polynomial ℤ) : Polynomial (Polynomial ℤ) :=
  R.map Polynomial.C

private theorem liftY_ne_zero {R : Polynomial ℤ} (hR : R ≠ 0) : liftY R ≠ 0 := fun h0 =>
  hR (Polynomial.map_injective Polynomial.C Polynomial.C_injective (by simpa [liftY] using h0))

private theorem degY_liftY (R : Polynomial ℤ) : degY (liftY R) = R.natDegree :=
  Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective R

private theorem degX_liftY (R : Polynomial ℤ) : degX (liftY R) = 0 :=
  Nat.le_zero.mp (degX_le_iff.mpr fun j => by
    rw [liftY, Polynomial.coeff_map]; exact Nat.le_zero.mpr (Polynomial.natDegree_C _))

private theorem bivarNorm_liftY (R : Polynomial ℤ) : bivarNorm (liftY R) = polyNorm R := by
  refine le_antisymm
    (bivarNorm_le_iff.mpr fun j => by
      rw [liftY, Polynomial.coeff_map, polyNorm_C]; exact natAbs_coeff_le_polyNorm R j)
    (polyNorm_le_iff.mpr fun j => by
      have h1 := polyNorm_coeff_le_bivarNorm (liftY R) j
      rwa [liftY, Polynomial.coeff_map, polyNorm_C] at h1)

private theorem bivarEvalReal_liftY (ξ η : ℝ) (R : Polynomial ℤ) :
    bivarEvalReal ξ η (liftY R) = Polynomial.aeval η R := by
  unfold bivarEvalReal bivarEvalRealHom liftY
  simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom, Polynomial.map_map]
  have hcomp : (evalIntRealHom ξ).comp Polynomial.C = Int.castRingHom ℝ := by
    ext n; simp [evalIntRealHom]
  rw [hcomp, Polynomial.eval_map, Polynomial.aeval_def]; rfl

private theorem bivarEvalReal_C_mul (ξ η : ℝ) (p : Polynomial ℤ) (P : Polynomial (Polynomial ℤ)) :
    bivarEvalReal ξ η (Polynomial.C p * P) = Polynomial.aeval ξ p * bivarEvalReal ξ η P := by
  rw [bivarEvalReal_mul, bivarEvalReal_C]
  simp [evalIntRealHom, Polynomial.aeval_def, Polynomial.eval_map]

private theorem exists_bivar_of_isAlgebraic_adjoin {ξ η : ℝ}
    (hξ : Transcendental ℚ ξ) (hη : Transcendental ℚ η)
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) η) :
    ∃ A : Polynomial (Polynomial ℤ),
      1 ≤ degX A ∧ 1 ≤ degY A ∧ bivarEvalReal ξ η A = 0 ∧
      ∀ B : Polynomial (Polynomial ℤ), B ≠ 0 → degY B < degY A → bivarEvalReal ξ η B ≠ 0 := by
  classical
  obtain ⟨q, hq_ne, hq_eval⟩ := halg
  have hfrac : ∀ j : Fin (q.natDegree + 1),
      ∃ Pn Qd : Polynomial ℤ, Polynomial.aeval ξ Qd ≠ 0 ∧
        ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) *
          Polynomial.aeval ξ Qd = Polynomial.aeval ξ Pn :=
    fun j => exists_int_poly_frac_real ξ (q.coeff (j : ℕ)).2
  choose Pn Qd hQd hPQ using hfrac
  let B₀ : Polynomial ℤ := ∏ j : Fin (q.natDegree + 1), Qd j
  let Num : Fin (q.natDegree + 1) → Polynomial ℤ :=
    fun j => Pn j * ∏ k ∈ Finset.univ.erase j, Qd k
  have hB₀_ne : Polynomial.aeval ξ B₀ ≠ 0 := by
    dsimp only [B₀]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hQd j
  have hNum_eq : ∀ j : Fin (q.natDegree + 1),
      ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) *
        Polynomial.aeval ξ B₀ = Polynomial.aeval ξ (Num j) := fun j => by
    have hsplit := (Finset.mul_prod_erase Finset.univ Qd (Finset.mem_univ j)).symm
    dsimp only [Num]
    rw [show B₀ = ∏ j : Fin (q.natDegree + 1), Qd j from rfl, hsplit, map_mul, map_mul,
      ← mul_assoc, hPQ j]
  let A₀ : Polynomial (Polynomial ℤ) :=
    ∑ j : Fin (q.natDegree + 1), Polynomial.C (Num j) * Polynomial.X ^ (j : ℕ)
  have hA₀_coeff : ∀ k : ℕ, A₀.coeff k = if hk : k < q.natDegree + 1 then Num ⟨k, hk⟩ else 0 := fun k => by
    dsimp only [A₀]; rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb; simp [show k ≠ (b : ℕ) from fun heq => hb (Fin.ext heq.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact Finset.sum_eq_zero fun b _ =>
        by simp [show k ≠ (b : ℕ) from fun heq => hk (heq ▸ b.isLt)]
  have hA₀_ne : A₀ ≠ 0 := fun h0 => by
    apply hq_ne; ext k
    by_cases hk : k < q.natDegree + 1
    · have hAk := congrArg (fun r : Polynomial (Polynomial ℤ) => r.coeff k) h0
      rw [hA₀_coeff, dite_eq_left hk, Polynomial.coeff_zero] at hAk
      have hNum0 : Polynomial.aeval ξ (Num ⟨k, hk⟩) = 0 := by rw [hAk, map_zero]
      rw [← hNum_eq ⟨k, hk⟩] at hNum0
      simpa using Subtype.ext ((mul_eq_zero.mp hNum0).resolve_right hB₀_ne)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]
  have hA₀_eval : bivarEvalReal ξ η A₀ = 0 := by
    have hev_A₀ : bivarEvalReal ξ η A₀ =
        ∑ j : Fin (q.natDegree + 1), Polynomial.aeval ξ (Num j) * η ^ (j : ℕ) := by
      simp only [A₀, bivarEvalReal_sum, bivarEvalReal_mul, bivarEvalReal_pow, bivarEvalReal_C,
        bivarEvalReal_X]
      exact Finset.sum_congr rfl fun j _ => by
        simp [evalIntRealHom, Polynomial.aeval_def, Polynomial.eval_map]
    have hev_q : Polynomial.aeval η q =
        ∑ j : Fin (q.natDegree + 1),
          ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) * η ^ (j : ℕ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      have hsum_eq :
          q.sum (fun e a => algebraMap (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) ℝ a * η ^ e) =
            ∑ e ∈ Finset.range (q.natDegree + 1),
              ((q.coeff e : IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) * η ^ e := by
        unfold Polynomial.sum
        exact Finset.sum_subset
          (fun e he => Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp e he)))
          fun e _ he => by dsimp only; rw [Polynomial.notMem_support_iff.mp he, map_zero, zero_mul]
      rw [hsum_eq, ← Fin.sum_univ_eq_sum_range]
    rw [hev_A₀]
    calc ∑ j : Fin (q.natDegree + 1), Polynomial.aeval ξ (Num j) * η ^ (j : ℕ)
        = ∑ j : Fin (q.natDegree + 1),
            ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) *
              Polynomial.aeval ξ B₀ * η ^ (j : ℕ) :=
          Finset.sum_congr rfl fun j _ => by rw [hNum_eq j]
      _ = Polynomial.aeval ξ B₀ *
            ∑ j : Fin (q.natDegree + 1),
              ((q.coeff (j : ℕ) : IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) : ℝ) * η ^ (j : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = Polynomial.aeval ξ B₀ * Polynomial.aeval η q := by rw [← hev_q]
      _ = 0 := by rw [hq_eval, mul_zero]
  have hdegY_zero_ne : ∀ B : Polynomial (Polynomial ℤ), B ≠ 0 → degY B = 0 →
      bivarEvalReal ξ η B ≠ 0 := fun B hB hB0 hBev => by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (by unfold degY at hB0; omega : B.natDegree = 0)
    have hc0 : B.coeff 0 ≠ 0 := fun hc => hB (by rw [hC, hc, Polynomial.C_0])
    have hev0 : bivarEvalReal ξ η B = Polynomial.aeval ξ (B.coeff 0) := by
      conv_lhs => rw [hC, bivarEvalReal_C]
      simp [evalIntRealHom, Polynomial.aeval_def, Polynomial.eval_map]
    exact aeval_ne_zero_of_transcendental hξ hc0 (hev0 ▸ hBev)
  have hdegY_A₀ : 1 ≤ degY A₀ := by
    by_contra h0; exact hdegY_zero_ne A₀ hA₀_ne (by omega) hA₀_eval
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ A : Polynomial (Polynomial ℤ),
      A ≠ 0 ∧ degY A = d ∧ bivarEvalReal ξ η A = 0 :=
    ⟨degY A₀, hdegY_A₀, A₀, hA₀_ne, rfl, hA₀_eval⟩
  have hd_spec := Nat.find_spec hex
  obtain ⟨A, hA_ne, hA_degY_eq, hA_eval⟩ := hd_spec.2
  have hA_degY : 1 ≤ degY A := by rw [hA_degY_eq]; exact hd_spec.1
  have hA_min : ∀ B : Polynomial (Polynomial ℤ), B ≠ 0 → degY B < degY A →
      bivarEvalReal ξ η B ≠ 0 := fun B hB_ne hB_lt hB_eval => by
    by_cases hB0 : degY B = 0
    · exact hdegY_zero_ne B hB_ne hB0 hB_eval
    · exact Nat.find_min hex (by rw [← hA_degY_eq]; exact hB_lt) ⟨by omega, B, hB_ne, rfl, hB_eval⟩
  have hA_degX : 1 ≤ degX A := by
    by_contra h0
    let R_Y : Polynomial ℤ := A.map (Polynomial.evalRingHom (0 : ℤ))
    have hA_eq : A = liftY R_Y := by
      ext j; unfold liftY R_Y
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      have hCj := Polynomial.eq_C_of_natDegree_eq_zero
        (Nat.le_zero.mp ((natDegree_coeff_le_degX A j).trans (by omega)))
      rw [hCj]; simp
    have hRY_ne : R_Y ≠ 0 := fun hR0 => hA_ne (by rw [hA_eq, hR0, liftY, Polynomial.map_zero])
    exact aeval_ne_zero_of_transcendental hη hRY_ne
      (by rw [← bivarEvalReal_liftY ξ η R_Y, ← hA_eq, hA_eval])
  exact ⟨A, hA_degX, hA_degY, hA_eval, hA_min⟩

private theorem resY_ne_zero_of_min_degY {ξ η : ℝ}
    (hξ : Transcendental ℚ ξ) (hη : Transcendental ℚ η)
    {A : Polynomial (Polynomial ℤ)} (hA_degY : 1 ≤ degY A) (hA_eval : bivarEvalReal ξ η A = 0)
    (hA_min : ∀ B : Polynomial (Polynomial ℤ), B ≠ 0 → degY B < degY A → bivarEvalReal ξ η B ≠ 0)
    {R : Polynomial ℤ} (hR : R ≠ 0) :
    resY A (liftY R) ≠ 0 := by
  classical
  let K := FractionRing (Polynomial ℤ)
  let φ : Polynomial ℤ →+* K := algebraMap (Polynomial ℤ) K
  have hinj : Function.Injective φ := IsFractionRing.injective (Polynomial ℤ) K
  intro hres
  have hresK : (A.map φ).resultant ((liftY R).map φ) = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.resultant_map_map, ← resY, hres, map_zero]
  obtain ⟨hne, hnc⟩ := Polynomial.resultant_eq_zero_iff.mp hresK
  let g : K[X] := EuclideanDomain.gcd (A.map φ) ((liftY R).map φ)
  have hg_dvdA : g ∣ A.map φ := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvdR : g ∣ (liftY R).map φ := EuclideanDomain.gcd_dvd_right _ _
  have hg_nu : ¬ IsUnit g := fun hgu => by
    apply hnc; rcases hgu.exists_left_inv with ⟨u, hu⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (A.map φ) ((liftY R).map φ)
    refine ⟨u * EuclideanDomain.gcdA (A.map φ) ((liftY R).map φ),
      u * EuclideanDomain.gcdB (A.map φ) ((liftY R).map φ), ?_⟩
    calc (u * EuclideanDomain.gcdA (A.map φ) ((liftY R).map φ)) * (A.map φ) +
          (u * EuclideanDomain.gcdB (A.map φ) ((liftY R).map φ)) * ((liftY R).map φ)
        = u * ((A.map φ) * EuclideanDomain.gcdA (A.map φ) ((liftY R).map φ) +
            ((liftY R).map φ) * EuclideanDomain.gcdB (A.map φ) ((liftY R).map φ)) := by ring
      _ = u * g := by rw [← hbez]
      _ = 1 := hu
  have hg0 : g ≠ 0 := fun hz => by
    rw [hz] at hg_dvdA hg_dvdR
    exact hne.elim (fun h => h (zero_dvd_iff.mp hg_dvdA)) (fun h => h (zero_dvd_iff.mp hg_dvdR))
  have hg_deg : 1 ≤ g.natDegree := by
    by_contra h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)
    have hc0 : g.coeff 0 ≠ 0 := fun hc => hg0 (by rw [hC, hc, Polynomial.C_0])
    exact hg_nu (by rw [hC]; exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0))
  rcases hg_dvdA with ⟨h, hh⟩
  rcases hg_dvdR with ⟨q, hq⟩
  have hA_ne : A ≠ 0 := fun h0 => by rw [h0, degY_zero] at hA_degY; omega
  have hAφ_ne : A.map φ ≠ 0 := fun h0 => hA_ne (Polynomial.map_injective φ hinj (by simpa using h0))
  have hh0 : h ≠ 0 := fun h0 => hAφ_ne (by rw [hh, h0, mul_zero])
  let G := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℤ)) g
  let H := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℤ)) h
  let Q₁ := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℤ)) q
  obtain ⟨b₁, hb₁, hbg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℤ)) g
  obtain ⟨b₂, hb₂, hbh⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℤ)) h
  obtain ⟨b₃, hb₃, hbq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℤ)) q
  have hG_map : G.map φ = Polynomial.C (φ b₁) * g := by rwa [Algebra.smul_def, Polynomial.algebraMap_apply] at hbg
  have hH_map : H.map φ = Polynomial.C (φ b₂) * h := by rwa [Algebra.smul_def, Polynomial.algebraMap_apply] at hbh
  have hQ₁_map : Q₁.map φ = Polynomial.C (φ b₃) * q := by rwa [Algebra.smul_def, Polynomial.algebraMap_apply] at hbq
  have hGH_eq : G * H = Polynomial.C (b₁ * b₂) * A := by
    apply Polynomial.map_injective φ hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul, hG_map, hH_map]
    calc (Polynomial.C (φ b₁) * g) * (Polynomial.C (φ b₂) * h)
        = Polynomial.C (φ b₁ * φ b₂) * (g * h) := by rw [Polynomial.C_mul]; ring
      _ = Polynomial.C (φ b₁ * φ b₂) * A.map φ := by rw [← hh]
  have hGQ_eq : G * Q₁ = Polynomial.C (b₁ * b₃) * liftY R := by
    apply Polynomial.map_injective φ hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul, hG_map, hQ₁_map]
    calc (Polynomial.C (φ b₁) * g) * (Polynomial.C (φ b₃) * q)
        = Polynomial.C (φ b₁ * φ b₃) * (g * q) := by rw [Polynomial.C_mul]; ring
      _ = Polynomial.C (φ b₁ * φ b₃) * (liftY R).map φ := by rw [← hq]
  have hφb₂ : φ b₂ ≠ 0 := fun hz =>
    nonZeroDivisors.ne_zero hb₂ (hinj (hz.trans (map_zero φ).symm))
  have hH_ne : H ≠ 0 := fun h0 =>
    (mul_eq_zero.mp (by rw [← hH_map, h0, Polynomial.map_zero])).elim
      (fun hc => hφb₂ (Polynomial.C_eq_zero.mp hc)) hh0
  have hH_degY : degY H < degY A := by
    have h1 : H.natDegree = (H.map φ).natDegree := (Polynomial.natDegree_map_eq_of_injective hinj H).symm
    have h2 : (H.map φ).natDegree = h.natDegree := by rw [hH_map, Polynomial.natDegree_C_mul hφb₂]
    have h3 : (A.map φ).natDegree = A.natDegree := Polynomial.natDegree_map_eq_of_injective hinj A
    have h4 : (A.map φ).natDegree = g.natDegree + h.natDegree := by rw [hh, Polynomial.natDegree_mul hg0 hh0]
    unfold degY; omega
  have hG_eval : bivarEvalReal ξ η G ≠ 0 := fun hG0 => by
    have hLHS : bivarEvalReal ξ η (G * Q₁) = 0 := by rw [bivarEvalReal_mul, hG0, zero_mul]
    rw [hGQ_eq, bivarEvalReal_C_mul, bivarEvalReal_liftY] at hLHS
    exact (mul_eq_zero.mp hLHS).elim
      (aeval_ne_zero_of_transcendental hξ (mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₃)))
      (aeval_ne_zero_of_transcendental hη hR)
  have hH_eval : bivarEvalReal ξ η H = 0 := by
    have hLHS : bivarEvalReal ξ η (G * H) = 0 := by rw [hGH_eq, bivarEvalReal_C_mul, hA_eval, mul_zero]
    rw [bivarEvalReal_mul] at hLHS; exact (mul_eq_zero.mp hLHS).resolve_left hG_eval
  exact hA_min H hH_ne hH_degY hH_eval

/- ## Section 2: Resultant Transfer Inequality, Class Invariance, and Algebraic Independence -/

private theorem sylvEvalConst_liftY_le {A : Polynomial (Polynomial ℤ)} {R : Polynomial ℤ}
    (hA : A ≠ 0) (hR : R ≠ 0) {n : ℕ} (hdeg : R.natDegree ≤ n) (ξ η : ℝ) :
    let M := degX A; let N := degY A
    let K₁ : ℝ := ((N + n).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ n
    let Wξ : ℝ := max 1 |ξ|; let Wη : ℝ := max 1 |η|
    sylvEvalConst A (liftY R) (ξ : ℂ) (η : ℂ) ≤
      (((M * n : ℕ) + 1 : ℝ) * (n : ℝ) * K₁ * Wξ ^ (M * n) * Wη ^ n +
        ((M * n : ℕ) + 1 : ℝ) * (N : ℝ) * K₁ * Wξ ^ (M * n) * Wη ^ (N - 1)) *
        (polyNorm R : ℝ) ^ N := by
  intro M N K₁ Wξ Wη
  have hMA_ge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) * (bivarNorm A : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) M])
      (by exact_mod_cast one_le_bivarNorm_of_ne_zero hA)
  have hR_norm_ge1 : (1 : ℝ) ≤ (polyNorm R : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hR
  have hWξ_ge1 : (1 : ℝ) ≤ Wξ := le_max_left _ _
  have hWη_ge1 : (1 : ℝ) ≤ Wη := le_max_left _ _
  have hRn : (R.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdeg
  have hfact_le : ((N + R.natDegree).factorial : ℝ) ≤ ((N + n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.add_le_add_left hdeg N)
  have hpow1 := pow_le_pow_right₀ hMA_ge1 (by omega : R.natDegree - 1 ≤ n)
  have hpow2 := pow_le_pow_right₀ hMA_ge1 hdeg
  have hd1 : ((M * (R.natDegree - 1) + 0 * N : ℕ) : ℝ) + 1 ≤ ((M * n : ℕ) + 1 : ℝ) := by
    exact_mod_cast (by have := Nat.mul_le_mul_left M (by omega : R.natDegree - 1 ≤ n); omega :
      M * (R.natDegree - 1) + 0 * N + 1 ≤ M * n + 1)
  have hd2 : ((M * R.natDegree + 0 * (N - 1) : ℕ) : ℝ) + 1 ≤ ((M * n : ℕ) + 1 : ℝ) := by
    exact_mod_cast (by have := Nat.mul_le_mul_left M hdeg; omega :
      M * R.natDegree + 0 * (N - 1) + 1 ≤ M * n + 1)
  have hWξ1 := pow_le_pow_right₀ hWξ_ge1 (show M * (R.natDegree - 1) + 0 * N ≤ M * n by
    have := Nat.mul_le_mul_left M (by omega : R.natDegree - 1 ≤ n); omega)
  have hWξ2 := pow_le_pow_right₀ hWξ_ge1 (show M * R.natDegree + 0 * (N - 1) ≤ M * n by
    have := Nat.mul_le_mul_left M hdeg; omega)
  have hWη1 := pow_le_pow_right₀ hWη_ge1 (by omega : R.natDegree - 1 ≤ n)
  have hRN := pow_le_pow_right₀ hR_norm_ge1 (Nat.sub_le N 1)
  dsimp [sylvEvalConst]
  rw [degX_liftY, degY_liftY, bivarNorm_liftY,
    show ‖(ξ : ℂ)‖ = |ξ| from by rw [Complex.norm_real, Real.norm_eq_abs],
    show ‖(η : ℂ)‖ = |η| from by rw [Complex.norm_real, Real.norm_eq_abs]]
  change (((M * (R.natDegree - 1) + 0 * N : ℕ) : ℝ) + 1) * (R.natDegree : ℝ) *
        (((N + R.natDegree).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ (R.natDegree - 1) *
          (((0 : ℝ) + 1) * (polyNorm R : ℝ)) ^ N) *
        Wξ ^ (M * (R.natDegree - 1) + 0 * N) * Wη ^ (R.natDegree - 1) +
      (((M * R.natDegree + 0 * (N - 1) : ℕ) : ℝ) + 1) * (N : ℝ) *
        (((N + R.natDegree).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ R.natDegree *
          (((0 : ℝ) + 1) * (polyNorm R : ℝ)) ^ (N - 1)) *
        Wξ ^ (M * R.natDegree + 0 * (N - 1)) * Wη ^ (N - 1) ≤ _
  rw [show ((0 : ℝ) + 1) * (polyNorm R : ℝ) = (polyNorm R : ℝ) by ring]
  have hs1 : ((N + R.natDegree).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ (R.natDegree - 1) *
      (polyNorm R : ℝ) ^ N ≤ K₁ * (polyNorm R : ℝ) ^ N := by dsimp [K₁]; gcongr
  have hs2 : ((N + R.natDegree).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ R.natDegree *
      (polyNorm R : ℝ) ^ (N - 1) ≤ K₁ * (polyNorm R : ℝ) ^ N := by dsimp [K₁]; gcongr
  have ht1 : (((M * (R.natDegree - 1) + 0 * N : ℕ) : ℝ) + 1) * (R.natDegree : ℝ) *
        (((N + R.natDegree).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ (R.natDegree - 1) *
          (polyNorm R : ℝ) ^ N) * Wξ ^ (M * (R.natDegree - 1) + 0 * N) * Wη ^ (R.natDegree - 1) ≤
      ((M * n : ℕ) + 1 : ℝ) * (n : ℝ) * K₁ * Wξ ^ (M * n) * Wη ^ n * (polyNorm R : ℝ) ^ N :=
    (by gcongr : (((M * (R.natDegree - 1) + 0 * N : ℕ) : ℝ) + 1) * (R.natDegree : ℝ) *
        (((N + R.natDegree).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ (R.natDegree - 1) *
          (polyNorm R : ℝ) ^ N) * Wξ ^ (M * (R.natDegree - 1) + 0 * N) * Wη ^ (R.natDegree - 1) ≤
      (((M * n : ℕ) + 1 : ℝ) * (n : ℝ) * (K₁ * (polyNorm R : ℝ) ^ N)) * Wξ ^ (M * n) * Wη ^ n).trans_eq
      (by ring)
  have ht2 : (((M * R.natDegree + 0 * (N - 1) : ℕ) : ℝ) + 1) * (N : ℝ) *
        (((N + R.natDegree).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ R.natDegree *
          (polyNorm R : ℝ) ^ (N - 1)) * Wξ ^ (M * R.natDegree + 0 * (N - 1)) * Wη ^ (N - 1) ≤
      ((M * n : ℕ) + 1 : ℝ) * (N : ℝ) * K₁ * Wξ ^ (M * n) * Wη ^ (N - 1) * (polyNorm R : ℝ) ^ N :=
    (by gcongr : (((M * R.natDegree + 0 * (N - 1) : ℕ) : ℝ) + 1) * (N : ℝ) *
        (((N + R.natDegree).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ R.natDegree *
          (polyNorm R : ℝ) ^ (N - 1)) * Wξ ^ (M * R.natDegree + 0 * (N - 1)) * Wη ^ (N - 1) ≤
      (((M * n : ℕ) + 1 : ℝ) * (N : ℝ) * (K₁ * (polyNorm R : ℝ) ^ N)) * Wξ ^ (M * n) * Wη ^ (N - 1)).trans_eq
      (by ring)
  exact (add_le_add ht1 ht2).trans_eq (by ring)

/-- Guarded Mahler exponent transfer inequality under algebraicity over `ℚ(ξ)`. -/
theorem mahler_exponent_transfer_of_isAlgebraic_adjoin :
    ∀ ξ η : ℝ,
      Transcendental ℚ ξ →
      Transcendental ℚ η →
      IsAlgebraic (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) η →
      ∃ M N : ℕ, 1 ≤ M ∧ 1 ≤ N ∧
        ∀ n : ℕ, 1 ≤ n → ∀ w : ℝ,
          MahlerExponentLE (M * n) ξ w →
          MahlerExponentLE n η ((N : ℝ) * (w + 1)) := by
  intro ξ η hξ hη halg
  obtain ⟨A, hA_degX, hA_degY, hA_eval, hA_min⟩ :=
    exists_bivar_of_isAlgebraic_adjoin hξ hη halg
  let M : ℕ := degX A; let N : ℕ := degY A
  have hA_ne : A ≠ 0 := fun h0 => by rw [h0, degY_zero] at hA_degY; omega
  have hMA_ge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) * (bivarNorm A : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) M])
      (by exact_mod_cast one_le_bivarNorm_of_ne_zero hA_ne)
  refine ⟨M, N, hA_degX, hA_degY, fun n hn w hM => ?_⟩
  have hw_ge : ((M * n : ℕ) : ℝ) ≤ w := by
    by_contra hlt; push Not at hlt
    exact not_mahlerExponentLE_lt_of_transcendental ξ hξ (M * n) (Nat.mul_pos hA_degX hn) w hlt hM
  have hw_nn : 0 ≤ w := le_trans (Nat.cast_nonneg (M * n)) hw_ge
  intro ε hε
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hA_degY
  let ε' : ℝ := ε / (N : ℝ)
  have hε' : 0 < ε' := div_pos hε hN_pos
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hM ε' hε'
  let K₁ : ℝ := ((N + n).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ n
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (N + n)) (one_le_pow₀ hMA_ge1))
  let Wξ : ℝ := max 1 |ξ|; let Wη : ℝ := max 1 |η|
  let K₂ : ℝ :=
    ((M * n : ℕ) + 1 : ℝ) * (n : ℝ) * K₁ * Wξ ^ (M * n) * Wη ^ n +
    ((M * n : ℕ) + 1 : ℝ) * (N : ℝ) * K₁ * Wξ ^ (M * n) * Wη ^ (N - 1)
  have hK₂_pos : 0 < K₂ := by
    have h1 : 0 < ((M * n : ℕ) + 1 : ℝ) * (N : ℝ) * K₁ * Wξ ^ (M * n) * Wη ^ (N - 1) := by positivity
    have h2 : 0 ≤ ((M * n : ℕ) + 1 : ℝ) * (n : ℝ) * K₁ * Wξ ^ (M * n) * Wη ^ n := by positivity
    linarith
  let c : ℝ := c₁ * K₁ ^ (-(w + ε')) / K₂
  refine ⟨c, by have := Real.rpow_pos_of_pos hK₁_pos (-(w + ε')); positivity, fun R hdeg hne => ?_⟩
  have hR_ne : R ≠ 0 := fun h0 => hne (by simp [h0])
  have hR_norm_pos : (0 : ℝ) < (polyNorm R : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  let res : Polynomial ℤ := resY A (liftY R)
  have hres_ne : res ≠ 0 := resY_ne_zero_of_min_degY hξ hη hA_degY hA_eval hA_min hR_ne
  have hres_deg : res.natDegree ≤ M * n := (natDegree_resY_le A (liftY R)).trans (by
    rw [degX_liftY, degY_liftY, zero_mul, add_zero]; exact Nat.mul_le_mul_left M hdeg)
  have hres_norm_pos : (0 : ℝ) < (polyNorm res : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hres_ne
  have hres_norm_le : (polyNorm res : ℝ) ≤ K₁ * (polyNorm R : ℝ) ^ N := by
    have hpn := polyNorm_resY_le A (liftY R)
    rw [degX_liftY, degY_liftY, bivarNorm_liftY] at hpn
    have hpnR : (polyNorm res : ℝ) ≤
        ((N + R.natDegree).factorial : ℝ) * (((M : ℝ) + 1) * (bivarNorm A : ℝ)) ^ R.natDegree *
          (((0 : ℝ) + 1) * (polyNorm R : ℝ)) ^ N := by exact_mod_cast hpn
    rw [show (((0 : ℝ) + 1) * (polyNorm R : ℝ)) ^ N = (polyNorm R : ℝ) ^ N by simp] at hpnR
    have hfact_le : ((N + R.natDegree).factorial : ℝ) ≤ ((N + n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.add_le_add_left hdeg N)
    have hpow_le := pow_le_pow_right₀ hMA_ge1 hdeg
    exact hpnR.trans (by dsimp [K₁]; gcongr)
  have hpow_res_ge := Real.rpow_le_rpow_of_nonpos hres_norm_pos hres_norm_le (by linarith : -(w + ε') ≤ 0)
  have hsplit_rpow : (K₁ * (polyNorm R : ℝ) ^ N) ^ (-(w + ε')) =
      K₁ ^ (-(w + ε')) * (polyNorm R : ℝ) ^ (-((N : ℝ) * w + ε)) := by
    rw [Real.mul_rpow hK₁_pos.le (pow_nonneg hR_norm_pos.le N),
      ← Real.rpow_natCast (polyNorm R : ℝ) N, ← Real.rpow_mul hR_norm_pos.le]
    congr 2; dsimp [ε']; field_simp [hN_pos.ne']
  have heval_res : |Polynomial.aeval ξ res| ≤ K₂ * (polyNorm R : ℝ) ^ N * |Polynomial.aeval η R| := by
    have hC := abs_eval_resY_le A (liftY R) (by omega) (ξ : ℂ) (η : ℂ)
    have hAC : ‖bivarEval (ξ : ℂ) (η : ℂ) A‖ = 0 := by
      rw [← ofReal_bivarEvalReal, hA_eval, Complex.ofReal_zero, norm_zero]
    have hRC : ‖bivarEval (ξ : ℂ) (η : ℂ) (liftY R)‖ = |Polynomial.aeval η R| := by
      rw [← ofReal_bivarEvalReal, bivarEvalReal_liftY, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_aeval_complex_eq_abs, hAC, hRC, max_eq_right (abs_nonneg _)] at hC
    exact hC.trans (mul_le_mul_of_nonneg_right (sylvEvalConst_liftY_le hA_ne hR_ne hdeg ξ η) (abs_nonneg _))
  have hcomb : c₁ * K₁ ^ (-(w + ε')) * (polyNorm R : ℝ) ^ (-((N : ℝ) * w + ε)) ≤
      K₂ * (polyNorm R : ℝ) ^ N * |Polynomial.aeval η R| := calc
    c₁ * K₁ ^ (-(w + ε')) * (polyNorm R : ℝ) ^ (-((N : ℝ) * w + ε))
        = c₁ * (K₁ * (polyNorm R : ℝ) ^ N) ^ (-(w + ε')) := by rw [mul_assoc, ← hsplit_rpow]
    _ ≤ c₁ * (polyNorm res : ℝ) ^ (-(w + ε')) := mul_le_mul_of_nonneg_left hpow_res_ge hc₁_pos.le
    _ ≤ |Polynomial.aeval ξ res| := hc₁ res hres_deg (aeval_ne_zero_of_transcendental hξ hres_ne)
    _ ≤ K₂ * (polyNorm R : ℝ) ^ N * |Polynomial.aeval η R| := heval_res
  have hdiv : c₁ * K₁ ^ (-(w + ε')) * (polyNorm R : ℝ) ^ (-((N : ℝ) * w + ε)) /
      (K₂ * (polyNorm R : ℝ) ^ N) ≤ |Polynomial.aeval η R| :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine le_trans (le_of_eq ?_) hdiv
  have hrp_div : (polyNorm R : ℝ) ^ (-((N : ℝ) * w + ε)) / (polyNorm R : ℝ) ^ N =
      (polyNorm R : ℝ) ^ (-((N : ℝ) * (w + 1) + ε)) := by
    rw [← Real.rpow_natCast (polyNorm R : ℝ) N, ← Real.rpow_sub hR_norm_pos]; congr 1; ring
  dsimp [c]; rw [← hrp_div]; ring

private theorem isAlgebraic_adjoin_of_bivarEvalReal_eq_zero {ξ η : ℝ} (hξ : Transcendental ℚ ξ)
    {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) (heval : bivarEvalReal ξ η P = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) η := by
  let K := IntermediateField.adjoin ℚ ({ξ} : Set ℝ)
  let cK : ℕ → K := fun j =>
    ⟨Polynomial.aeval ξ (P.coeff j), by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      exact K.sum_mem fun e _ => K.mul_mem (K.algebraMap_mem _)
        (K.pow_mem (IntermediateField.subset_adjoin _ _ rfl) e)⟩
  let q : Polynomial K := ∑ j ∈ Finset.range (degY P + 1), Polynomial.C (cK j) * Polynomial.X ^ j
  have hq_coeff : ∀ j : ℕ, q.coeff j = if j < degY P + 1 then cK j else 0 := fun j => by
    dsimp [q]; rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · exact fun hmem => absurd (Finset.mem_range.mpr hj) hmem
    · exact Finset.sum_eq_zero fun b hb => by
        have hlt := Finset.mem_range.mp hb; simp [show j ≠ b by omega]
  have hq_ne : q ≠ 0 := fun hq0 => hP <| by
    have hcoeff0 : ∀ j : ℕ, P.coeff j = 0 := fun j => by
      by_cases hlt : j < degY P + 1
      · have hc := congrArg (fun r : Polynomial K => r.coeff j) hq0
        rw [hq_coeff, ite_eq_left hlt, Polynomial.coeff_zero] at hc
        by_contra hPj; exact aeval_ne_zero_of_transcendental hξ hPj (congrArg Subtype.val hc)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by unfold degY at hlt; omega)
    rw [P.as_sum_range_C_mul_X_pow]; exact Finset.sum_eq_zero fun j _ => by simp [hcoeff0 j]
  refine ⟨q, hq_ne, ?_⟩
  have hq_ev : Polynomial.aeval η q = bivarEvalReal ξ η P := by
    dsimp [q]; rw [map_sum]
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow, bivarEvalReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      bivarEvalReal_mul, bivarEvalReal_C, bivarEvalReal_pow, bivarEvalReal_X]
    simp [cK, evalIntRealHom, Polynomial.aeval_def, Polynomial.eval_map]
  rw [hq_ev, heval]

private def swapXY (P : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  ∑ j ∈ Finset.range (degY P + 1),
    ∑ i ∈ Finset.range (degX P + 1),
      Polynomial.C (Polynomial.C ((P.coeff j).coeff i) * Polynomial.X ^ j) * Polynomial.X ^ i

private theorem coeff_coeff_swapXY (P : Polynomial (Polynomial ℤ)) (i j : ℕ) :
    ((swapXY P).coeff i).coeff j = (P.coeff j).coeff i := by
  dsimp [swapXY]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have houter : ∀ b ∈ Finset.range (degY P + 1),
      ((∑ a ∈ Finset.range (degX P + 1),
          Polynomial.C (Polynomial.C ((P.coeff b).coeff a) * Polynomial.X ^ b) *
            Polynomial.X ^ a).coeff i).coeff j =
        if b = j ∧ i < degX P + 1 then (P.coeff b).coeff i else 0 := fun b _ => by
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < degX P + 1
    · rw [Finset.sum_eq_single i]
      · simp_rw [ite_true, Polynomial.coeff_C_mul_X_pow]
        by_cases hbj : b = j
        · subst hbj; simp [hi]
        · simp [hbj, Ne.symm hbj]
      · intro a _ ha; simp [Ne.symm ha]
      · exact fun hmem => absurd (Finset.mem_range.mpr hi) hmem
    · rw [Finset.sum_eq_zero fun a ha => by
        have := Finset.mem_range.mp ha; simp [show i ≠ a by omega]]
      simp [hi]
  rw [Finset.sum_congr rfl houter]
  by_cases hj : j < degY P + 1
  · by_cases hi : i < degX P + 1
    · rw [Finset.sum_eq_single j]
      · simp [hi]
      · intro b _ hbj; simp [hbj]
      · exact fun hmem => absurd (Finset.mem_range.mpr hj) hmem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_coeff_le_degX P j).trans_lt (by omega))]
      exact Finset.sum_eq_zero fun b _ => by simp [hi]
  · have hPj : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by unfold degY at hj; omega)
    rw [hPj, Polynomial.coeff_zero]
    exact Finset.sum_eq_zero fun b hb => by have := Finset.mem_range.mp hb; simp [show b ≠ j by omega]

private theorem swapXY_ne_zero {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) : swapXY P ≠ 0 := fun h0 => by
  apply hP; ext j i
  have hc := congrArg (fun Q : Polynomial (Polynomial ℤ) => (Q.coeff i).coeff j) h0
  rw [coeff_coeff_swapXY] at hc
  simpa using hc

private theorem bivarEvalReal_swapXY (ξ η : ℝ) (P : Polynomial (Polynomial ℤ)) :
    bivarEvalReal η ξ (swapXY P) = bivarEvalReal ξ η P := by
  rw [bivarEvalReal_eq_sum ξ η P le_rfl le_rfl]
  dsimp [swapXY]; rw [bivarEvalReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bivarEvalReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bivarEvalReal_mul, bivarEvalReal_C, bivarEvalReal_pow, bivarEvalReal_X,
    map_mul, map_pow, evalIntRealHom_C, evalIntRealHom_X]
  ring

private theorem isAlgebraic_adjoin_symm {ξ η : ℝ}
    (hξ : Transcendental ℚ ξ) (hη : Transcendental ℚ η)
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) η) :
    IsAlgebraic (IntermediateField.adjoin ℚ ({η} : Set ℝ)) ξ := by
  obtain ⟨A, _, hA_degY, hA_eval, _⟩ := exists_bivar_of_isAlgebraic_adjoin hξ hη halg
  have hA_ne : A ≠ 0 := fun h0 => by rw [h0, degY_zero] at hA_degY; omega
  exact isAlgebraic_adjoin_of_bivarEvalReal_eq_zero hη (swapXY_ne_zero hA_ne)
    (by rw [bivarEvalReal_swapXY, hA_eval])

private theorem linear_bound_transfer {ξ η : ℝ}
    (hξ : Transcendental ℚ ξ) (hη : Transcendental ℚ η)
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) η)
    (hS : ∃ C : ℝ, ∀ n ≥ 1, MahlerExponentLE n ξ (C * (n : ℝ))) :
    ∃ C' : ℝ, ∀ n ≥ 1, MahlerExponentLE n η (C' * (n : ℝ)) := by
  obtain ⟨M, N, hM_ge1, _, htr⟩ := mahler_exponent_transfer_of_isAlgebraic_adjoin ξ η hξ hη halg
  obtain ⟨C, hC⟩ := hS
  have hC_nn : 0 ≤ C := by
    by_contra hlt; push Not at hlt
    exact not_mahlerExponentLE_lt_of_transcendental ξ hξ 1 le_rfl (C * 1) (by linarith)
      (by simpa using hC 1 le_rfl)
  refine ⟨(N : ℝ) * (C * (M : ℝ) + 1), fun n hn => mahlerExponentLE_mono_w ?_
    (htr n hn (C * ((M * n : ℕ) : ℝ)) (hC (M * n) (Nat.mul_pos hM_ge1 hn)))⟩
  push_cast
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private theorem finite_exponent_transfer {ξ η : ℝ}
    (hξ : Transcendental ℚ ξ) (hη : Transcendental ℚ η)
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) η)
    (hW : ∀ n ≥ 1, ∃ w : ℝ, MahlerExponentLE n ξ w) :
    ∀ n ≥ 1, ∃ w' : ℝ, MahlerExponentLE n η w' := by
  obtain ⟨M, N, hM_ge1, _, htr⟩ := mahler_exponent_transfer_of_isAlgebraic_adjoin ξ η hξ hη halg
  intro n hn
  obtain ⟨w, hw⟩ := hW (M * n) (Nat.mul_pos hM_ge1 hn)
  exact ⟨(N : ℝ) * (w + 1), htr n hn w hw⟩

/-- Invariance of Mahler classes `S`, `T`, and `U` for mutually algebraic transcendental reals. -/
theorem mahler_classes_iff_of_isAlgebraic_adjoin :
    ∀ ξ η : ℝ,
      Transcendental ℚ ξ →
      Transcendental ℚ η →
      IsAlgebraic (IntermediateField.adjoin ℚ ({ξ} : Set ℝ)) η →
      (IsMahlerS ξ ↔ IsMahlerS η) ∧
        (IsMahlerT ξ ↔ IsMahlerT η) ∧
        (IsMahlerU ξ ↔ IsMahlerU η) := by
  intro ξ η hξ hη halg
  have halg_sym := isAlgebraic_adjoin_symm hξ hη halg
  have hnotA_ξ : ¬ IsMahlerA ξ := not_isMahlerA_of_transcendental hξ
  have hnotA_η : ¬ IsMahlerA η := not_isMahlerA_of_transcendental hη
  have hlin_iff : (∃ C : ℝ, ∀ n ≥ 1, MahlerExponentLE n ξ (C * (n : ℝ))) ↔
      (∃ C : ℝ, ∀ n ≥ 1, MahlerExponentLE n η (C * (n : ℝ))) :=
    ⟨linear_bound_transfer hξ hη halg, linear_bound_transfer hη hξ halg_sym⟩
  have hfin_iff : (∀ n ≥ 1, ∃ w : ℝ, MahlerExponentLE n ξ w) ↔
      (∀ n ≥ 1, ∃ w : ℝ, MahlerExponentLE n η w) :=
    ⟨finite_exponent_transfer hξ hη halg, finite_exponent_transfer hη hξ halg_sym⟩
  refine ⟨⟨fun hS => ⟨hnotA_η, hlin_iff.mp hS.2⟩, fun hS => ⟨hnotA_ξ, hlin_iff.mpr hS.2⟩⟩,
    ⟨fun hT => ⟨hfin_iff.mp hT.1, fun h => hT.2 (hlin_iff.mpr h)⟩,
      fun hT => ⟨hfin_iff.mpr hT.1, fun h => hT.2 (hlin_iff.mp h)⟩⟩,
    ⟨fun hU => by
      by_contra hnot
      have hfin_η : ∀ n ≥ 1, ∃ w : ℝ, MahlerExponentLE n η w :=
        fun n hn => by by_contra hnone; exact hnot ⟨n, hn, fun w hw => hnone ⟨w, hw⟩⟩
      obtain ⟨n, hn, hUn⟩ := hU
      obtain ⟨w, hw⟩ := hfin_iff.mpr hfin_η n hn
      exact hUn w hw,
    fun hU => by
      by_contra hnot
      have hfin_ξ : ∀ n ≥ 1, ∃ w : ℝ, MahlerExponentLE n ξ w :=
        fun n hn => by by_contra hnone; exact hnot ⟨n, hn, fun w hw => hnone ⟨w, hw⟩⟩
      obtain ⟨n, hn, hUn⟩ := hU
      obtain ⟨w, hw⟩ := hfin_iff.mp hfin_ξ n hn
      exact hUn w hw⟩⟩

/-- Any Mahler `S`-number and Mahler `U`-number are algebraically independent over `ℚ`. -/
theorem algIndep_of_mahlerS_and_mahlerU :
    ∀ ξ η : ℝ,
      IsMahlerS ξ →
      IsMahlerU η →
      AlgebraicIndependent ℚ (fun i : Fin 2 => if i = 0 then ξ else η) := by
  intro ξ η hS hU
  have hpart_η := mahler_classes_partition_real η
  have hξ : Transcendental ℚ ξ := fun halg => hS.1 ((isMahlerA_iff_isAlgebraic ξ).mpr halg)
  have hη : Transcendental ℚ η :=
    fun halg => hpart_η.2.2.2.1 ⟨(isMahlerA_iff_isAlgebraic η).mpr halg, hU⟩
  have hind : AlgebraicIndependent ℚ ![ξ, η] := by
    refine algebraicIndependent_of_bivarEval_ne_zero fun P hP h0 => ?_
    have hevR : bivarEvalReal ξ η P = 0 :=
      Complex.ofReal_injective (by rw [ofReal_bivarEvalReal, h0, Complex.ofReal_zero])
    have halg := isAlgebraic_adjoin_of_bivarEvalReal_eq_zero hξ hP hevR
    have hS_η := (mahler_classes_iff_of_isAlgebraic_adjoin ξ η hξ hη halg).1.mp hS
    exact hpart_η.2.2.2.2.2.1 ⟨hS_η, hU⟩
  convert hind using 1
  funext i; fin_cases i <;> rfl

/- ## Section 3: Consecutive-k Base-2 LeVeque U_m Witness -/

private def levequeNum (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), 2 ^ (k.factorial - i.factorial)

private theorem partialSum_two_eq (k : ℕ) :
    LiouvilleNumber.partialSum 2 k = (levequeNum k : ℝ) / (2 : ℝ) ^ k.factorial := by
  unfold LiouvilleNumber.partialSum levequeNum
  push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hfact := Nat.factorial_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hpow : (2 : ℝ) ^ k.factorial = (2 : ℝ) ^ (k.factorial - i.factorial) * (2 : ℝ) ^ i.factorial := by
    rw [← pow_add, Nat.sub_add_cancel hfact]
  rw [hpow]; field_simp

private theorem levequeNum_le (k : ℕ) : levequeNum k ≤ 2 * 2 ^ k.factorial := by
  have hreal : (levequeNum k : ℝ) ≤ 2 * (2 : ℝ) ^ k.factorial := by
    have h1 : LiouvilleNumber.partialSum 2 k ≤ 2 := by
      unfold LiouvilleNumber.partialSum
      have hdom : ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (2 : ℝ) ^ i.factorial ≤
          ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i := Finset.sum_le_sum fun i _ => by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.self_le_factorial i))
      have hg : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
        rw [geom_sum_eq (by norm_num)]; ring
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith
    rw [partialSum_two_eq] at h1
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k.factorial)).mp h1
  exact_mod_cast hreal

private theorem not_two_dvd_levequeNum {k : ℕ} (hk : 2 ≤ k) :
    ¬ ((2 : ℤ) ∣ (levequeNum k : ℤ)) := by
  have hodd : levequeNum k % 2 = 1 := by
    unfold levequeNum
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have heven : 2 ∣ ∑ i ∈ Finset.range k, 2 ^ (k.factorial - i.factorial) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hlt : i.factorial < k.factorial := by
        have := Finset.mem_range.mp hi
        calc i.factorial ≤ (k - 1).factorial := Nat.factorial_le (by omega)
          _ < 2 * (k - 1).factorial := by have := Nat.factorial_pos (k - 1); omega
          _ ≤ k * (k - 1).factorial := Nat.mul_le_mul_right _ hk
          _ = k.factorial := Nat.mul_factorial_pred (by omega)
      exact dvd_pow_self 2 (by omega)
    rcases heven with ⟨t, ht⟩
    rw [ht]; omega
  intro hdvd
  have h2nat : 2 ∣ levequeNum k := Int.ofNat_dvd.mp hdvd
  omega

private def levequePoly (m k : ℕ) : Polynomial ℤ :=
  Polynomial.C ((2 ^ (k.factorial - 1) : ℕ) : ℤ) * Polynomial.X ^ m -
    Polynomial.C (levequeNum k : ℤ)

private theorem natDegree_levequePoly {m k : ℕ} (hm : 1 ≤ m) :
    (levequePoly m k).natDegree = m := by
  unfold levequePoly
  have hlc : ((2 ^ (k.factorial - 1) : ℕ) : ℤ) ≠ 0 := by positivity
  have hdeg1 := Polynomial.natDegree_C_mul_X_pow m _ hlc
  have hdeg2 := Polynomial.natDegree_C (levequeNum k : ℤ)
  exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans hdeg1

private theorem levequePoly_ne_zero {m k : ℕ} (hm : 1 ≤ m) : levequePoly m k ≠ 0 := fun h0 => by
  have hd := natDegree_levequePoly (k := k) hm
  rw [h0, Polynomial.natDegree_zero] at hd; omega

private theorem polyNorm_levequePoly_le {m k : ℕ} (hm : 1 ≤ m) :
    polyNorm (levequePoly m k) ≤ 2 * 2 ^ k.factorial := by
  refine polyNorm_le_iff.mpr fun i => ?_
  unfold levequePoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  split_ifs with h1 h2
  · subst h1; omega
  · simp only [sub_zero, Int.natAbs_natCast]
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.sub_le k.factorial 1)
    omega
  · simp only [zero_sub, Int.natAbs_neg, Int.natAbs_natCast]; exact levequeNum_le k
  · simp

private theorem aeval_levequePoly {m k : ℕ} (hm : 1 ≤ m) :
    Polynomial.aeval ((2 * liouvilleNumber 2) ^ ((1 : ℝ) / (m : ℝ))) (levequePoly m k) =
      (2 : ℝ) ^ k.factorial * LiouvilleNumber.remainder 2 k := by
  have hL_pos : 0 < 2 * liouvilleNumber 2 := by
    have h1 := LiouvilleNumber.remainder_pos (by norm_num : (1 : ℝ) < 2) 0
    have h2 : 0 ≤ LiouvilleNumber.partialSum 2 0 := by unfold LiouvilleNumber.partialSum; positivity
    rw [← LiouvilleNumber.partialSum_add_remainder (by norm_num : (1 : ℝ) < 2) 0]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow_m : (((2 * liouvilleNumber 2) ^ ((1 : ℝ) / (m : ℝ))) ^ m) = 2 * liouvilleNumber 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hpow_k : (2 : ℝ) ^ (k.factorial - 1) * 2 = (2 : ℝ) ^ k.factorial := by
    have heq : k.factorial = (k.factorial - 1) + 1 := (Nat.sub_add_cancel (Nat.factorial_pos k)).symm
    conv_rhs => rw [heq, pow_succ]
  have hsplit := LiouvilleNumber.partialSum_add_remainder (by norm_num : (1 : ℝ) < 2) k
  rw [partialSum_two_eq] at hsplit
  unfold levequePoly
  rw [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
  simp only [eq_intCast, Int.cast_natCast]
  rw [hpow_m]; push_cast
  have hmul_div : (2 : ℝ) ^ k.factorial * ((levequeNum k : ℝ) / (2 : ℝ) ^ k.factorial) =
      (levequeNum k : ℝ) := by field_simp
  calc (2 : ℝ) ^ (k.factorial - 1) * (2 * liouvilleNumber 2) - (levequeNum k : ℝ)
      = ((2 : ℝ) ^ (k.factorial - 1) * 2) * liouvilleNumber 2 - (levequeNum k : ℝ) := by ring
    _ = (2 : ℝ) ^ k.factorial * liouvilleNumber 2 - (levequeNum k : ℝ) := by rw [hpow_k]
    _ = (2 : ℝ) ^ k.factorial * ((levequeNum k : ℝ) / (2 : ℝ) ^ k.factorial +
          LiouvilleNumber.remainder 2 k) - (levequeNum k : ℝ) := by rw [hsplit]
    _ = (2 : ℝ) ^ k.factorial * LiouvilleNumber.remainder 2 k := by rw [mul_add, hmul_div]; ring

private theorem abs_aeval_levequePoly_lt {m k : ℕ} (hm : 1 ≤ m) :
    0 < Polynomial.aeval ((2 * liouvilleNumber 2) ^ ((1 : ℝ) / (m : ℝ))) (levequePoly m k) ∧
    |Polynomial.aeval ((2 * liouvilleNumber 2) ^ ((1 : ℝ) / (m : ℝ))) (levequePoly m k)| <
      2 / ((2 : ℝ) ^ k.factorial) ^ k := by
  rw [aeval_levequePoly hm]
  have hrem_pos := LiouvilleNumber.remainder_pos (by norm_num : (1 : ℝ) < 2) k
  have hrem_lt : LiouvilleNumber.remainder 2 k < 2 / (2 : ℝ) ^ (k + 1).factorial := by
    have hlt' := LiouvilleNumber.remainder_lt' k (by norm_num : (1 : ℝ) < 2)
    rwa [show (1 - 1 / (2 : ℝ))⁻¹ = 2 by norm_num, mul_one_div] at hlt'
  have hpow_split : (2 : ℝ) ^ (k + 1).factorial =
      ((2 : ℝ) ^ k.factorial) ^ k * (2 : ℝ) ^ k.factorial := by
    rw [show (k + 1).factorial = k * k.factorial + k.factorial by rw [Nat.factorial_succ]; ring,
      pow_add, ← pow_mul, mul_comm k.factorial k]
  refine ⟨by positivity, ?_⟩
  rw [abs_of_pos (by positivity)]
  calc (2 : ℝ) ^ k.factorial * LiouvilleNumber.remainder 2 k
      < (2 : ℝ) ^ k.factorial * (2 / (2 : ℝ) ^ (k + 1).factorial) :=
        mul_lt_mul_of_pos_left hrem_lt (by positivity)
    _ = 2 / ((2 : ℝ) ^ k.factorial) ^ k := by rw [hpow_split]; field_simp

private def eisensteinAux (m k : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ m - Polynomial.C (2 * (levequeNum k : ℤ))

private theorem irreducible_eisensteinAux {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    Irreducible (eisensteinAux m k) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  have hmonic : (eisensteinAux m k).Monic := Polynomial.monic_X_pow_sub_C _ (by omega : m ≠ 0)
  have hdeg : (eisensteinAux m k).natDegree = m := by
    unfold eisensteinAux
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hm)).trans (by simp)
  have hlc : (eisensteinAux m k).leadingCoeff ∉ P := by
    rw [hmonic.leadingCoeff, Ideal.mem_span_singleton]; norm_num
  have hmem : ∀ i : ℕ, (i : WithBot ℕ) < (eisensteinAux m k).degree →
      (eisensteinAux m k).coeff i ∈ P := fun i hi => by
    have hi_lt : i < m := by rw [← hdeg]; exact Polynomial.coe_lt_degree.mp hi
    unfold eisensteinAux
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, Ideal.mem_span_singleton,
      ite_eq_right (by omega)]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [ite_eq_left rfl]; exact ⟨-(levequeNum k : ℤ), by ring⟩
    · rw [ite_eq_right hi0]; simp
  have hpos_deg : 0 < (eisensteinAux m k).degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, hdeg]; exact hm
  have hnot_mem : (eisensteinAux m k).coeff 0 ∉ P ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    unfold eisensteinAux
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      ite_eq_right (by omega), ite_eq_left rfl, zero_sub, dvd_neg]
    intro ⟨t, ht⟩
    exact not_two_dvd_levequeNum hk ⟨t, by linarith⟩
  exact Polynomial.irreducible_of_eisenstein_criterion hP_prime hlc hmem hpos_deg hnot_mem
    hmonic.isPrimitive

private theorem irreducible_levequePoly_map_rat {m k : ℕ} (hm : 1 ≤ m) (hk2 : 2 ≤ k) (hmk : m ≤ k) :
    Irreducible ((levequePoly m k).map (Int.castRingHom ℚ)) := by
  have hirr_aux : Irreducible ((eisensteinAux m k).map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (Polynomial.monic_X_pow_sub_C _ (by omega : m ≠ 0)).isPrimitive).mp
      (irreducible_eisensteinAux hm hk2)
  let e : ℕ := k.factorial / m
  have he : m * e = k.factorial := Nat.mul_div_cancel' (Nat.dvd_factorial hm hmk)
  let u : ℚ := (2 : ℚ) ^ e
  have hu_ne : u ≠ 0 := by positivity
  let φ₁ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval (Polynomial.C u⁻¹ * Polynomial.X)
  let φ₂ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval (Polynomial.C u * Polynomial.X)
  have h12 : φ₁.comp φ₂ = AlgHom.id ℚ (Polynomial ℚ) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, φ₁, φ₂,
      Polynomial.aeval_X, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hu_ne, Polynomial.C_1, one_mul]
  have h21 : φ₂.comp φ₁ = AlgHom.id ℚ (Polynomial ℚ) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, φ₁, φ₂,
      Polynomial.aeval_X, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hu_ne, Polynomial.C_1, one_mul]
  let eqv : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ := AlgEquiv.ofAlgHom φ₁ φ₂ h12 h21
  have heq_img : eqv ((levequePoly m k).map (Int.castRingHom ℚ)) =
      Polynomial.C (2 : ℚ)⁻¹ * (eisensteinAux m k).map (Int.castRingHom ℚ) := by
    change φ₁ ((levequePoly m k).map (Int.castRingHom ℚ)) = _
    dsimp only [φ₁]; unfold levequePoly eisensteinAux
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    simp only [eq_intCast, Int.cast_ofNat, Int.cast_natCast, map_sub, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq]
    have hpow_u : (Polynomial.C u⁻¹ * Polynomial.X) ^ m =
        Polynomial.C ((2 : ℚ) ^ k.factorial)⁻¹ * Polynomial.X ^ m := by
      rw [mul_pow, ← Polynomial.C_pow, inv_pow, ← pow_mul, mul_comm e m, he]
    have hcoeff : Polynomial.C ((2 ^ (k.factorial - 1) : ℕ) : ℚ) *
        Polynomial.C ((2 : ℚ) ^ k.factorial)⁻¹ = Polynomial.C (2 : ℚ)⁻¹ := by
      rw [← Polynomial.C_mul]; congr 1
      have hsplit : (2 : ℚ) ^ k.factorial = (2 : ℚ) ^ (k.factorial - 1) * 2 := by
        have hsucc : k.factorial = (k.factorial - 1) + 1 :=
          (Nat.sub_add_cancel (Nat.factorial_pos k)).symm
        conv_lhs => rw [hsucc, pow_succ]
      push_cast; rw [hsplit]; field_simp
    rw [hpow_u, ← mul_assoc, hcoeff, mul_sub]; simp only [← Polynomial.C_mul]; congr 2; ring
  have hirr_img : Irreducible (eqv ((levequePoly m k).map (Int.castRingHom ℚ))) := by
    rw [heq_img]
    exact (associated_unit_mul_left _ _
      (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (by norm_num)))).symm.irreducible hirr_aux
  exact (MulEquiv.irreducible_iff eqv.toMulEquiv).mp hirr_img

/-- Explicit base-2 LeVeque witness in Mahler class `U_m` for every `m ≥ 1`. -/
theorem leveque_mahler_Um_witness :
    ∀ m : ℕ, 1 ≤ m →
      (∀ w : ℝ, ¬ MahlerExponentLE m ((2 * liouvilleNumber 2) ^ ((1 : ℝ) / (m : ℝ))) w) ∧
      ∀ n : ℕ, 1 ≤ n → n < m →
        MahlerExponentLE n ((2 * liouvilleNumber 2) ^ ((1 : ℝ) / (m : ℝ)))
          ((m : ℝ) * n * (n + 1) + m - 1) := by
  intro m hm
  let ξ : ℝ := (2 * liouvilleNumber 2) ^ ((1 : ℝ) / (m : ℝ))
  constructor
  · intro w hM
    let w' : ℝ := max 0 w
    have hw'_nn : 0 ≤ w' := le_max_left 0 w
    obtain ⟨c, hc_pos, hc⟩ := (mahlerExponentLE_mono_w (le_max_right 0 w) hM) 1 zero_lt_one
    let W : ℕ := Nat.ceil (2 * (w' + 1)) + 1
    let k : ℕ := max 1 (W + Nat.ceil (2 / c) + 1)
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk_W : W + Nat.ceil (2 / c) + 1 ≤ k := le_max_right _ _
    let Q := levequePoly m k
    have hQ_eval := abs_aeval_levequePoly_lt (k := k) hm
    have hQ_norm_pos : (0 : ℝ) < (polyNorm Q : ℝ) := by
      exact_mod_cast one_le_polyNorm_of_ne_zero (levequePoly_ne_zero (k := k) hm)
    have htwo_pow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k.factorial := by
      exact_mod_cast (by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.factorial_pos k) : 2 ≤ 2 ^ k.factorial)
    have hnorm_sq : (polyNorm Q : ℝ) ≤ ((2 : ℝ) ^ k.factorial) ^ 2 :=
      (by exact_mod_cast polyNorm_levequePoly_le (k := k) hm : (polyNorm Q : ℝ) ≤ 2 * (2 : ℝ) ^ k.factorial).trans
        (by nlinarith)
    have hW_ge : 2 * (w' + 1) ≤ (W : ℝ) := by
      have := Nat.le_ceil (2 * (w' + 1))
      have hcast : (Nat.ceil (2 * (w' + 1)) : ℝ) + 1 = (W : ℝ) := by dsimp [W]; push_cast; rfl
      linarith
    have hrpow_step : ((2 : ℝ) ^ k.factorial) ^ (-(W : ℝ)) ≤ (polyNorm Q : ℝ) ^ (-(w' + 1)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hQ_norm_pos hnorm_sq (by linarith : -(w' + 1) ≤ 0)
      have h2 : (((2 : ℝ) ^ k.factorial) ^ 2) ^ (-(w' + 1)) = ((2 : ℝ) ^ k.factorial) ^ (-(2 * (w' + 1))) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ k.factorial) 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans (h2.symm.le.trans h1)
    have hlt_comb : c * ((2 : ℝ) ^ k.factorial) ^ (-(W : ℝ)) < 2 / ((2 : ℝ) ^ k.factorial) ^ k :=
      (mul_le_mul_of_nonneg_left hrpow_step hc_pos.le).trans_lt
        ((hc Q (natDegree_levequePoly hm).le hQ_eval.1.ne').trans_lt hQ_eval.2)
    have hmul_lt : c * ((2 : ℝ) ^ k.factorial) ^ (k - W) < 2 := by
      have hmul := mul_lt_mul_of_pos_right hlt_comb (by positivity : 0 < ((2 : ℝ) ^ k.factorial) ^ k)
      have hpow_eq : ((2 : ℝ) ^ k.factorial) ^ k =
          ((2 : ℝ) ^ k.factorial) ^ (k - W) * ((2 : ℝ) ^ k.factorial) ^ W := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hLHS : c * ((2 : ℝ) ^ k.factorial) ^ (-(W : ℝ)) * ((2 : ℝ) ^ k.factorial) ^ k =
          c * ((2 : ℝ) ^ k.factorial) ^ (k - W) := by
        rw [mul_assoc, Real.rpow_neg (by positivity), Real.rpow_natCast, hpow_eq]; field_simp
      have hRHS : 2 / ((2 : ℝ) ^ k.factorial) ^ k * ((2 : ℝ) ^ k.factorial) ^ k = 2 := by field_simp
      rw [hLHS, hRHS] at hmul; exact hmul
    have hpow_gt_div : 2 / c < ((2 : ℝ) ^ k.factorial) ^ (k - W) := by
      have hk_ge_ceil : (Nat.ceil (2 / c) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (2 / c) + 1 ≤ k)
      have hk_gt_div : 2 / c < (k : ℝ) := by linarith [Nat.le_ceil (2 / c)]
      have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ k.factorial := by
        exact_mod_cast (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.self_le_factorial k)))
      have hsub_ge1 := le_self_pow₀ (by linarith : (1 : ℝ) ≤ (2 : ℝ) ^ k.factorial) (by omega : k - W ≠ 0)
      linarith
    have hcontra : 2 < c * ((2 : ℝ) ^ k.factorial) ^ (k - W) := by
      have := mul_lt_mul_of_pos_left hpow_gt_div hc_pos
      rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
    linarith
  · intro n hn hnm ε _hε
    let k₀ : ℕ := max 2 (m + 1)
    have hk₀_ge2 : 2 ≤ k₀ := le_max_left _ _
    have hk₀_ge_m1 : m + 1 ≤ k₀ := le_max_right _ _
    let Wξ : ℝ := max 1 |ξ|
    have hWξ_ge1 : (1 : ℝ) ≤ Wξ := le_max_left _ _
    let KQ : ℝ := 2 * Real.sqrt ((m : ℝ) + 1)
    let KR : ℝ := Real.sqrt ((n : ℝ) + 1)
    have hKQ_ge1 : (1 : ℝ) ≤ KQ := by
      have hs : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
      dsimp [KQ]; linarith
    have hKR_ge1 : (1 : ℝ) ≤ KR := calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let C₃ : ℝ := max 1 (2 * (n : ℝ) * Wξ ^ n * KQ ^ (n - 1) * KR ^ m)
    let C₆ : ℝ := max 1 ((m : ℝ) * Wξ ^ (m - 1) * KQ ^ n * KR ^ (m - 1))
    have hC₃_ge1 : (1 : ℝ) ≤ C₃ := le_max_left _ _
    have hC₆_ge1 : (1 : ℝ) ≤ C₆ := le_max_left _ _
    let KH : ℝ := max ((2 : ℝ) ^ k₀.factorial) ((2 * C₃) ^ (n + 1))
    have hKH_ge1 : (1 : ℝ) ≤ KH := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_max_left _ _)
    let c₀ : ℝ := (2 * C₆ * KH ^ n)⁻¹
    have hc₀_pos : 0 < c₀ := by positivity
    refine ⟨c₀, hc₀_pos, fun R hdeg hne => ?_⟩
    have hR_ne : R ≠ 0 := fun h0 => hne (by simp [h0])
    let H : ℝ := (polyNorm R : ℝ)
    have hH_ge1 : (1 : ℝ) ≤ H := by dsimp [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
    have hH_pos : 0 < H := by linarith
    have hex_k : ∃ k : ℕ, k₀ ≤ k ∧ 2 * C₃ * H ^ m ≤ ((2 : ℝ) ^ k.factorial) ^ (k + 1 - n) := by
      let kbig : ℕ := max k₀ (Nat.ceil (2 * C₃ * H ^ m) + 1)
      have hkbig_k0 : k₀ ≤ kbig := le_max_left _ _
      have hexp_ne0 : kbig + 1 - n ≠ 0 := by
        have hm1_le : m + 1 ≤ kbig := hk₀_ge_m1.trans hkbig_k0
        omega
      refine ⟨kbig, hkbig_k0, ?_⟩
      have hceil : 2 * C₃ * H ^ m ≤ (kbig : ℝ) := by
        have := Nat.le_ceil (2 * C₃ * H ^ m)
        have hcast : (Nat.ceil (2 * C₃ * H ^ m) : ℝ) ≤ (kbig : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right k₀ _))
        linarith
      have hle_pow : (kbig : ℝ) ≤ (2 : ℝ) ^ kbig.factorial := by
        exact_mod_cast (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.self_le_factorial kbig)))
      have hpow_ge := le_self_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) :
        (1 : ℝ) ≤ (2 : ℝ) ^ kbig.factorial) hexp_ne0
      linarith
    let k : ℕ := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hk_ge : k₀ ≤ k := hk_spec.1
    have hk_thr : 2 * C₃ * H ^ m ≤ ((2 : ℝ) ^ k.factorial) ^ (k + 1 - n) := hk_spec.2
    let Q := levequePoly m k
    have hQ_deg : Q.natDegree = m := natDegree_levequePoly (k := k) hm
    have hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)) :=
      irreducible_levequePoly_map_rat hm (by omega) (by omega)
    have hnot_dvd : ¬ (Q.map (Int.castRingHom ℚ)) ∣ (R.map (Int.castRingHom ℚ)) := by
      rintro ⟨S, hS⟩
      have hRmap_ne : R.map (Int.castRingHom ℚ) ≠ 0 := fun h0 =>
        hR_ne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
      have hS_ne : S ≠ 0 := fun h0 => hRmap_ne (by rw [hS, h0, mul_zero])
      have hdeg_mul := congrArg Polynomial.natDegree hS
      rw [Polynomial.natDegree_mul hQ_irr.ne_zero hS_ne,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective R, hQ_deg] at hdeg_mul
      omega
    have hres_ge1 : (1 : ℝ) ≤ ‖((Q.resultant R : ℤ) : ℂ)‖ :=
      one_le_norm_resultant_int_of_isCoprime (hQ_irr.coprime_iff_not_dvd.mpr hnot_dvd)
    have hres_le := norm_resultant_int_le_eval Q R le_rfl le_rfl (by omega : 0 < Q.natDegree + R.natDegree) (ξ : ℂ)
    rw [show ‖(ξ : ℂ)‖ = |ξ| from by rw [Complex.norm_real, Real.norm_eq_abs],
      norm_aeval_complex_eq_abs, norm_aeval_complex_eq_abs] at hres_le
    have hQ_l2 : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ KQ * (2 : ℝ) ^ k.factorial := by
      have h1 := polyL2_le_sqrt_mul_supNorm (Q.map (Int.castRingHom ℂ)) Q.natDegree
      have hsup : (Q.map (Int.castRingHom ℂ)).supNorm = (polyNorm Q : ℝ) := by
        simpa [polySupNormInt] using polySupNormInt_eq_polyNorm Q
      have hsqrt : Real.sqrt ((Q.natDegree : ℝ) + 1) ≤ Real.sqrt ((m : ℝ) + 1) := by rw [hQ_deg]
      have hQn : (polyNorm Q : ℝ) ≤ 2 * (2 : ℝ) ^ k.factorial := by
        exact_mod_cast polyNorm_levequePoly_le (k := k) hm
      rw [hsup] at h1
      exact (h1.trans (mul_le_mul hsqrt hQn (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).trans_eq
        (by dsimp [KQ]; ring)
    have hR_l2 : polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree ≤ KR * H := by
      have h1 := polyL2_le_sqrt_mul_supNorm (R.map (Int.castRingHom ℂ)) R.natDegree
      have hsup : (R.map (Int.castRingHom ℂ)).supNorm = H := by
        simpa [polySupNormInt, H] using polySupNormInt_eq_polyNorm R
      rw [hsup] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hdeg 1)) hH_pos.le)
    have hQ_l2_nn := polyL2_nonneg (Q.map (Int.castRingHom ℂ)) Q.natDegree
    have hR_l2_nn := polyL2_nonneg (R.map (Int.castRingHom ℂ)) R.natDegree
    have hQ_l2_ge1 : (1 : ℝ) ≤ KQ * (2 : ℝ) ^ k.factorial :=
      one_le_mul_of_one_le_of_one_le hKQ_ge1 (one_le_pow₀ (by norm_num))
    have hTerm1 : (R.natDegree : ℝ) * Wξ ^ (R.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (R.natDegree - 1) *
          (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ Q.natDegree *
          |Polynomial.aeval ξ Q| ≤ C₃ * H ^ m / ((2 : ℝ) ^ k.factorial) ^ (k + 1 - n) := by
      have hRn : (R.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdeg
      have hW := pow_le_pow_right₀ hWξ_ge1 (by omega : R.natDegree - 1 ≤ n)
      have hQl := (pow_le_pow_left₀ hQ_l2_nn hQ_l2 (R.natDegree - 1)).trans
        (pow_le_pow_right₀ hQ_l2_ge1 (Nat.sub_le_sub_right hdeg 1))
      have hRl : (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ Q.natDegree ≤ (KR * H) ^ m := by
        rw [hQ_deg]; exact pow_le_pow_left₀ hR_l2_nn hR_l2 m
      have hQev := (abs_aeval_levequePoly_lt (k := k) hm).2.le
      have hmul : (R.natDegree : ℝ) * Wξ ^ (R.natDegree - 1) *
            (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (R.natDegree - 1) *
            (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ Q.natDegree *
            |Polynomial.aeval ξ Q| ≤
          (n : ℝ) * Wξ ^ n * (KQ * (2 : ℝ) ^ k.factorial) ^ (n - 1) * (KR * H) ^ m *
            (2 / ((2 : ℝ) ^ k.factorial) ^ k) := by gcongr
      refine hmul.trans ?_
      have hpow_cancel : ((2 : ℝ) ^ k.factorial) ^ (n - 1) / ((2 : ℝ) ^ k.factorial) ^ k =
          1 / ((2 : ℝ) ^ k.factorial) ^ (k + 1 - n) := by
        have hpow_eq : ((2 : ℝ) ^ k.factorial) ^ k =
            ((2 : ℝ) ^ k.factorial) ^ (k + 1 - n) * ((2 : ℝ) ^ k.factorial) ^ (n - 1) := by
          rw [← pow_add, show (k + 1 - n) + (n - 1) = k by omega]
        rw [hpow_eq]; field_simp
      have hC₃_ge : 2 * (n : ℝ) * Wξ ^ n * KQ ^ (n - 1) * KR ^ m ≤ C₃ := le_max_right _ _
      calc (n : ℝ) * Wξ ^ n * (KQ * (2 : ℝ) ^ k.factorial) ^ (n - 1) * (KR * H) ^ m *
              (2 / ((2 : ℝ) ^ k.factorial) ^ k)
          = (2 * (n : ℝ) * Wξ ^ n * KQ ^ (n - 1) * KR ^ m) * H ^ m *
              (((2 : ℝ) ^ k.factorial) ^ (n - 1) / ((2 : ℝ) ^ k.factorial) ^ k) := by
            rw [mul_pow, mul_pow]; ring
        _ = (2 * (n : ℝ) * Wξ ^ n * KQ ^ (n - 1) * KR ^ m) * H ^ m /
              ((2 : ℝ) ^ k.factorial) ^ (k + 1 - n) := by rw [hpow_cancel]; ring
        _ ≤ C₃ * H ^ m / ((2 : ℝ) ^ k.factorial) ^ (k + 1 - n) := by gcongr
    have hTerm2 : (Q.natDegree : ℝ) * Wξ ^ (Q.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ R.natDegree *
          (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ (Q.natDegree - 1) *
          |Polynomial.aeval ξ R| ≤ C₆ * ((2 : ℝ) ^ k.factorial) ^ n * H ^ (m - 1) * |Polynomial.aeval ξ R| := by
      have hQl := (pow_le_pow_left₀ hQ_l2_nn hQ_l2 R.natDegree).trans (pow_le_pow_right₀ hQ_l2_ge1 hdeg)
      have hRl : (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ (Q.natDegree - 1) ≤ (KR * H) ^ (m - 1) := by
        rw [hQ_deg]; exact pow_le_pow_left₀ hR_l2_nn hR_l2 _
      have hm1 : (Q.natDegree : ℝ) = (m : ℝ) := by rw [hQ_deg]
      have hm2 : Q.natDegree - 1 = m - 1 := by rw [hQ_deg]
      have hmul : (Q.natDegree : ℝ) * Wξ ^ (Q.natDegree - 1) *
            (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ R.natDegree *
            (polyL2 (R.map (Int.castRingHom ℂ)) R.natDegree) ^ (Q.natDegree - 1) ≤
          (m : ℝ) * Wξ ^ (m - 1) * (KQ * (2 : ℝ) ^ k.factorial) ^ n * (KR * H) ^ (m - 1) := by
        rw [hm1, hm2]; gcongr
      have hC₆_ge : (m : ℝ) * Wξ ^ (m - 1) * KQ ^ n * KR ^ (m - 1) ≤ C₆ := le_max_right _ _
      calc _ ≤ ((m : ℝ) * Wξ ^ (m - 1) * (KQ * (2 : ℝ) ^ k.factorial) ^ n * (KR * H) ^ (m - 1)) *
              |Polynomial.aeval ξ R| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
        _ = ((m : ℝ) * Wξ ^ (m - 1) * KQ ^ n * KR ^ (m - 1)) * ((2 : ℝ) ^ k.factorial) ^ n *
              H ^ (m - 1) * |Polynomial.aeval ξ R| := by rw [mul_pow, mul_pow]; ring
        _ ≤ C₆ * ((2 : ℝ) ^ k.factorial) ^ n * H ^ (m - 1) * |Polynomial.aeval ξ R| := by gcongr
    have hTerm1_half : C₃ * H ^ m / ((2 : ℝ) ^ k.factorial) ^ (k + 1 - n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hTerm2_ge_half : 1 / 2 ≤ C₆ * ((2 : ℝ) ^ k.factorial) ^ n * H ^ (m - 1) * |Polynomial.aeval ξ R| := by
      have h1 := hres_ge1.trans (hres_le.trans (add_le_add hTerm1 hTerm2)); linarith
    have h2fact_le : (2 : ℝ) ^ k.factorial ≤ KH * H ^ (m * (n + 1)) := by
      rcases eq_or_lt_of_le hk_ge with hk_eq | hk_gt
      · rw [← hk_eq]
        simpa using mul_le_mul (le_max_left ((2 : ℝ) ^ k₀.factorial) ((2 * C₃) ^ (n + 1)))
          (one_le_pow₀ hH_ge1) zero_le_one (by positivity)
      · have hk_ne0 : k ≠ 0 := by have : 2 ≤ k := hk₀_ge2.trans hk_ge; omega
        have hkn : 1 ≤ k - n := by omega
        have hk_ge_n : n ≤ k := by omega
        have hfail : ((2 : ℝ) ^ (k - 1).factorial) ^ (k - n) < 2 * C₃ * H ^ m := by
          by_contra hle; push Not at hle
          apply Nat.find_min hex_k (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne0) one_pos)
          refine ⟨by omega, ?_⟩
          rw [show Nat.find hex_k - 1 + 1 - n = k - n by dsimp [k]; omega]; exact hle
        have hpow_k := pow_le_pow_left₀ (by positivity) hfail.le k
        have hLHS_eq : (((2 : ℝ) ^ (k - 1).factorial) ^ (k - n)) ^ k =
            ((2 : ℝ) ^ k.factorial) ^ (k - n) := by
          have hfp := (Nat.mul_factorial_pred hk_ne0).symm
          calc (((2 : ℝ) ^ (k - 1).factorial) ^ (k - n)) ^ k
              = (2 : ℝ) ^ ((k - 1).factorial * ((k - n) * k)) := by rw [← pow_mul, ← pow_mul]
            _ = (2 : ℝ) ^ (k * (k - 1).factorial * (k - n)) := by congr 1; ring
            _ = ((2 : ℝ) ^ k.factorial) ^ (k - n) := by rw [← hfp, pow_mul]
        have hk_le_prod : k ≤ (n + 1) * (k - n) := calc
          k = n + (k - n) := (Nat.add_sub_cancel' hk_ge_n).symm
          _ ≤ n * (k - n) + (k - n) := Nat.add_le_add_right (Nat.le_mul_of_pos_right n hkn) _
          _ = (n + 1) * (k - n) := by ring
        have hRHS_le : (2 * C₃ * H ^ m) ^ k ≤ ((2 * C₃ * H ^ m) ^ (n + 1)) ^ (k - n) :=
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hH_ge1))
            hk_le_prod).trans_eq (pow_mul _ _ _)
        rw [hLHS_eq] at hpow_k
        have hcancel := le_of_pow_le_pow_left₀ (by omega : k - n ≠ 0) (by positivity)
          (hpow_k.trans hRHS_le)
        rw [mul_pow, ← pow_mul] at hcancel
        exact hcancel.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hcoeff_bd : C₆ * ((2 : ℝ) ^ k.factorial) ^ n * H ^ (m - 1) ≤
        C₆ * KH ^ n * H ^ (m * n * (n + 1) + (m - 1)) := by
      have hpow_n : ((2 : ℝ) ^ k.factorial) ^ n ≤ KH ^ n * H ^ (m * (n + 1) * n) := by
        have h1 := pow_le_pow_left₀ (by positivity) h2fact_le n
        conv_rhs at h1 => rw [mul_pow, ← pow_mul]
        exact h1
      calc C₆ * ((2 : ℝ) ^ k.factorial) ^ n * H ^ (m - 1)
          ≤ C₆ * (KH ^ n * H ^ (m * (n + 1) * n)) * H ^ (m - 1) := by gcongr
        _ = C₆ * KH ^ n * (H ^ (m * (n + 1) * n) * H ^ (m - 1)) := by ring
        _ = C₆ * KH ^ n * H ^ (m * n * (n + 1) + (m - 1)) := by
            rw [← pow_add, show m * (n + 1) * n + (m - 1) = m * n * (n + 1) + (m - 1) by ring]
    have hhalf_le := hTerm2_ge_half.trans (mul_le_mul_of_nonneg_right hcoeff_bd (abs_nonneg _))
    have hinv_le : (2 * C₆ * KH ^ n * H ^ (m * n * (n + 1) + (m - 1)))⁻¹ ≤ |Polynomial.aeval ξ R| := by
      rw [← one_div, div_le_iff₀ (by positivity)]; linarith
    have hpow_exp : H ^ (-(((m : ℝ) * n * (n + 1) + m - 1) + ε)) ≤
        (H ^ (m * n * (n + 1) + (m - 1)))⁻¹ := by
      rw [← Real.rpow_natCast H (m * n * (n + 1) + (m - 1)), ← Real.rpow_neg hH_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hH_ge1 ?_
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
      push_cast; rw [hm_sub]; linarith
    calc c₀ * H ^ (-(((m : ℝ) * n * (n + 1) + m - 1) + ε))
        ≤ c₀ * (H ^ (m * n * (n + 1) + (m - 1)))⁻¹ := mul_le_mul_of_nonneg_left hpow_exp hc₀_pos.le
      _ = (2 * C₆ * KH ^ n * H ^ (m * n * (n + 1) + (m - 1)))⁻¹ := by
          dsimp [c₀]; rw [← mul_inv_rev]; ring
      _ ≤ |Polynomial.aeval ξ R| := hinv_le

/- ## Section 4: O3 Hypothesis-Necessity and Obstruction Controls -/

/-- O3 dual-transcendence control: `Real.sqrt 2` is algebraic over `ℚ(Real.exp 1)`, with
`Real.exp 1` in Mahler class `S` and `Real.sqrt 2` in Mahler class `A`. -/
theorem o3_mahler_invariance_requires_both_transcendental :
    IsAlgebraic (IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ)) (Real.sqrt 2) ∧
      IsMahlerS (Real.exp 1) ∧ IsMahlerA (Real.sqrt 2) := by
  refine ⟨?_, isMahlerS_exp_one, o3_isMahlerA_sqrt_two⟩
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
  · intro h0
    have hc2 : (Polynomial.X ^ 2 - Polynomial.C (2 : IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ))).coeff 2 = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]; simp
    rw [h0, Polynomial.coeff_zero] at hc2; norm_num at hc2
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat]
    norm_num [Real.sq_sqrt]

/-- O3 base-3 odd-`k` Eisenstein obstruction at `k = 3`. -/
theorem o3_base_three_odd_k_eisenstein_obstruction :
    let A₃ : ℕ := ∑ i ∈ Finset.range 4, 3 ^ (Nat.factorial 3 - i.factorial)
    Even A₃ ∧ 4 ∣ 2 * A₃ := by
  dsimp only; decide

private theorem sum_mod_two_eq_card_mod_two (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i % 2 = 1) : (∑ i ∈ s, f i) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mod,
      hf a (Finset.mem_insert_self a t),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    omega

/-- O3 general base-3 odd-`k` Eisenstein obstruction: for every odd `k`, the partial-sum
numerator `∑ i ∈ range (k + 1), 3 ^ (k.factorial - i.factorial)` is even, so `4 ∣ 2 * A_k`. -/
theorem o3_base_three_all_odd_k_eisenstein_obstruction (k : ℕ) (hk : Odd k) :
    let A_k : ℕ := ∑ i ∈ Finset.range (k + 1), 3 ^ (k.factorial - i.factorial)
    Even A_k ∧ 4 ∣ 2 * A_k := by
  intro A_k
  have heven : 2 ∣ A_k := by
    apply Nat.dvd_of_mod_eq_zero
    have hsum := sum_mod_two_eq_card_mod_two (Finset.range (k + 1))
      (fun i => 3 ^ (k.factorial - i.factorial)) fun i _ => by rw [Nat.pow_mod]; norm_num
    rw [Finset.card_range] at hsum
    rcases hk with ⟨m, rfl⟩
    rw [hsum, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, Nat.mul_mod_right]
  refine ⟨even_iff_two_dvd.mpr heven, ?_⟩
  rcases heven with ⟨t, ht⟩
  exact ⟨t, by linarith⟩

end

end PiTower.Staging.W16B3MahlerInvarianceAndLeveque
