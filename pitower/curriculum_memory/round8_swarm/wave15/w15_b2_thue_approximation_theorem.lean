import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.Round8ExpRatIrrationalityExponent

/-
# Thue's Approximation Theorem

This module proves Thue's 1909 approximation bound for real algebraic numbers of degree
at least three: `mu(alpha) <= d / 2 + 1`. It first establishes four stage-gate lemmas
covering the Siegel auxiliary polynomial pair, Wronskian nonvanishing, Wronskian root
multiplicity bounds, and a nonvanishing derivative at a rational pair, then deduces
`¬ LiouvilleWith mu alpha` for `d / 2 + 1 < mu`, together with control examples.
-/

namespace PiTower.Staging.W15B2ThueApproximation

noncomputable section

open Polynomial

/-- Degree parameter `floor ((1 / 2 + delta) * d * m)` for the auxiliary polynomials. -/
def thueDeg (d : ℕ) (δ : ℚ) (m : ℕ) : ℕ :=
  Nat.floor (((1 / 2 : ℚ) + δ) * (d : ℚ) * (m : ℚ))

/-- Wronskian determinant `A * B' - A' * B` of two integer polynomials. -/
def thueWronskian (A B : ℤ[X]) : ℤ[X] :=
  A * Polynomial.derivative B - Polynomial.derivative A * B

/- Section 1: Denominator clearing and power-reduction basis over Q(alpha) -/

private lemma clear_rat_poly_denoms (p : ℚ[X]) :
    ∃ (D : ℕ) (pZ : ℤ[X]), 1 ≤ D ∧ pZ.map (algebraMap ℤ ℚ) = C (D : ℚ) * p := by
  let D : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).den
  refine ⟨D, ∑ i ∈ Finset.range (p.natDegree + 1), C ((p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ)) * X ^ i,
    Finset.prod_pos fun i _ => (p.coeff i).pos, ?_⟩
  ext n; rw [coeff_map, eq_intCast, coeff_C_mul, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · have hdvd : (p.coeff n).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hn)
    have hden_ne : ((p.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff n).den_nz
    have hmul : ((D / (p.coeff n).den : ℕ) : ℚ) * ((p.coeff n).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    let q := p.coeff n
    have hq : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden_ne).mp q.num_div_den
    change (((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * q)
    rw [Int.cast_mul, Int.cast_natCast, hq, mul_assoc]; dsimp [q]
    rw [mul_comm ((p.coeff n).den : ℚ), hmul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n), mul_zero, Int.cast_zero]

private lemma aeval_rat_map_int (P : ℤ[X]) (α : ℝ) :
    (P.map (algebraMap ℤ ℚ)).aeval α = P.aeval α := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ,
    ← Polynomial.aeval_def]

private lemma isAlgebraic_int_of_isAlgebraic_rat {α : ℝ} (hα : IsAlgebraic ℚ α) :
    IsAlgebraic ℤ α := by
  obtain ⟨D, fZ, hD, hfZ⟩ := clear_rat_poly_denoms (minpoly ℚ α)
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fZ, fun h0 => ?_, ?_⟩
  · rw [h0, Polynomial.map_zero] at hfZ
    have := congrArg (fun p : ℚ[X] => C ((D : ℚ)⁻¹) * p) hfZ.symm
    simp only [mul_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hD0, C_1, one_mul] at this
    exact minpoly.ne_zero hα.isIntegral this
  · rw [← aeval_rat_map_int fZ α, hfZ, map_mul, minpoly.aeval, mul_zero]

private def powCoeff (d c₀ : ℕ) (hd : 0 < d) (a : ℕ → ℤ) : ℕ → Fin d → ℤ
  | 0, l => if l.val = 0 then 1 else 0
  | n + 1, l =>
      (if h : 0 < l.val then (c₀ : ℤ) * powCoeff d c₀ hd a n ⟨l.val - 1, by omega⟩ else 0) -
        a l.val * powCoeff d c₀ hd a n ⟨d - 1, by omega⟩

private lemma powCoeff_eval (d c₀ : ℕ) (hd : 0 < d) (a : ℕ → ℤ) (α : ℝ)
    (hrel : (c₀ : ℝ) * α ^ d = - ∑ i ∈ Finset.range d, (a i : ℝ) * α ^ i) (n : ℕ) :
    (c₀ : ℝ) ^ n * α ^ n = ∑ l : Fin d, (powCoeff d c₀ hd a n l : ℝ) * α ^ (l : ℕ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [Finset.sum_eq_single (0 : Fin (d' + 1))]
    · simp [powCoeff]
    · intro l _ hl
      have hl0 : l.val ≠ 0 := fun h => hl (Fin.ext h)
      simp [powCoeff, hl0]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  | succ n ih =>
    have hstep : (c₀ : ℝ) ^ (n + 1) * α ^ (n + 1) =
        ∑ l : Fin (d' + 1), (c₀ : ℝ) * (powCoeff (d' + 1) c₀ hd a n l : ℝ) * α ^ (l.val + 1) := by
      calc (c₀ : ℝ) ^ (n + 1) * α ^ (n + 1) = (c₀ : ℝ) * α * ((c₀ : ℝ) ^ n * α ^ n) := by ring
        _ = (c₀ : ℝ) * α * ∑ l : Fin (d' + 1), (powCoeff (d' + 1) c₀ hd a n l : ℝ) * α ^ l.val := by rw [ih]
        _ = ∑ l : Fin (d' + 1), (c₀ : ℝ) * (powCoeff (d' + 1) c₀ hd a n l : ℝ) * α ^ (l.val + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hstep, Fin.sum_univ_castSucc]
    have hsplit : ∑ l : Fin (d' + 1), (powCoeff (d' + 1) c₀ hd a (n + 1) l : ℝ) * α ^ l.val =
        (∑ l : Fin (d' + 1), if h : 0 < l.val then
          (c₀ : ℝ) * (powCoeff (d' + 1) c₀ hd a n ⟨l.val - 1, by omega⟩ : ℝ) * α ^ l.val else 0) -
          (powCoeff (d' + 1) c₀ hd a n ⟨d' + 1 - 1, by omega⟩ : ℝ) * ∑ l : Fin (d' + 1), (a l.val : ℝ) * α ^ l.val := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_; simp only [powCoeff]; split_ifs <;> push_cast <;> ring
    have hfirst : (∑ l : Fin (d' + 1), if h : 0 < l.val then
          (c₀ : ℝ) * (powCoeff (d' + 1) c₀ hd a n ⟨l.val - 1, by omega⟩ : ℝ) * α ^ l.val else 0) =
        ∑ k : Fin d', (c₀ : ℝ) * (powCoeff (d' + 1) c₀ hd a n k.castSucc : ℝ) * α ^ (k.val + 1) := by
      rw [Fin.sum_univ_succ]
      have h0 : ¬ (0 : ℕ) < (0 : Fin (d' + 1)).val := by simp
      simp only [h0, dite_false, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · simp only [Fin.val_succ, Nat.add_sub_cancel]; rfl
      · exact False.elim (hk (Nat.succ_pos k.val))
    have hrel' : ∑ l : Fin (d' + 1), (a l.val : ℝ) * α ^ l.val = -((c₀ : ℝ) * α ^ (d' + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (a i : ℝ) * α ^ i) (d' + 1), hrel]; ring
    have hlast1 : (Fin.last d').val + 1 = d' + 1 := rfl
    have hlast2 : (⟨d' + 1 - 1, by omega⟩ : Fin (d' + 1)) = Fin.last d' := by ext; simp
    rw [hsplit, hfirst, hrel', hlast1, hlast2]
    simp only [Fin.val_castSucc]
    have hsum_eq : (∑ k : Fin d', (c₀ : ℝ) * (powCoeff (d' + 1) c₀ hd a n k.castSucc : ℝ) * α ^ (k.val + 1)) =
        ∑ x : Fin d', (c₀ : ℝ) * (powCoeff (d' + 1) c₀ hd a n x.castSucc : ℝ) * α * α ^ x.val :=
      Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
    rw [hsum_eq]; ring

private lemma powCoeff_abs_le (d c₀ Mf : ℕ) (hd : 0 < d) (a : ℕ → ℤ)
    (hMf : ∀ l : Fin d, (c₀ : ℤ) + |a l.val| ≤ (Mf : ℤ)) :
    ∀ n l, |powCoeff d c₀ hd a n l| ≤ (Mf : ℤ) ^ n := by
  intro n; induction n with
  | zero => intro l; simp only [powCoeff, pow_zero]; split_ifs <;> norm_num
  | succ n ih =>
    intro l; simp only [powCoeff]
    have h1 : |if h : 0 < l.val then (c₀ : ℤ) * powCoeff d c₀ hd a n ⟨l.val - 1, by omega⟩ else 0| ≤
        (c₀ : ℤ) * (Mf : ℤ) ^ n := by
      split_ifs with h
      · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg c₀)]
        exact mul_le_mul_of_nonneg_left (ih _) (Int.natCast_nonneg c₀)
      · rw [abs_zero]; positivity
    have h2 : |a l.val * powCoeff d c₀ hd a n ⟨d - 1, by omega⟩| ≤ |a l.val| * (Mf : ℤ) ^ n := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)
    calc |((if h : 0 < l.val then (c₀ : ℤ) * powCoeff d c₀ hd a n ⟨l.val - 1, by omega⟩ else 0) -
            a l.val * powCoeff d c₀ hd a n ⟨d - 1, by omega⟩)|
        ≤ _ + _ := abs_sub _ _
      _ ≤ (c₀ : ℤ) * (Mf : ℤ) ^ n + |a l.val| * (Mf : ℤ) ^ n := add_le_add h1 h2
      _ = ((c₀ : ℤ) + |a l.val|) * (Mf : ℤ) ^ n := by ring
      _ ≤ (Mf : ℤ) * (Mf : ℤ) ^ n := mul_le_mul_of_nonneg_right (hMf l) (by positivity)
      _ = (Mf : ℤ) ^ (n + 1) := by ring

private lemma two_mul_succ_le_two_pow_succ (r : ℕ) : 2 * (r + 1) ≤ 2 ^ (r + 1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ']; omega

private lemma finSum_monomial_coeff (r : ℕ) (c : Fin (r + 1) → ℤ) (k : ℕ) :
    (∑ i : Fin (r + 1), monomial i.val (c i)).coeff k = if h : k < r + 1 then c ⟨k, h⟩ else 0 := by
  rw [finsetSum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (r + 1))]
    · simp [coeff_monomial]
    · intro i _ hi; rw [coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]; exact fun h => absurd (Fin.ext (by omega)) hi
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun i _ => by rw [coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]; intro h; have := i.isLt; omega

private lemma finSum_monomial_aeval_hasseDeriv (r j : ℕ) (c : Fin (r + 1) → ℤ) (α : ℝ) :
    Polynomial.aeval α (Polynomial.hasseDeriv j (∑ i : Fin (r + 1), monomial i.val (c i))) =
      ∑ i : Fin (r + 1), (c i : ℝ) * ((i.val.choose j : ℕ) : ℝ) * α ^ (i.val - j) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hasseDeriv_monomial, aeval_monomial, eq_intCast]; push_cast; ring

/- Section 2: Stage-Gate 1 (Siegel Auxiliary Polynomial Pair) -/

/-- Auxiliary integer polynomial pair vanishing to order at least `m` at `alpha`. -/
theorem exists_thue_aux_pair (α : ℝ) (hα : IsAlgebraic ℚ α)
    (hd : 3 ≤ (minpoly ℚ α).natDegree) (δ : ℚ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      let r := thueDeg (minpoly ℚ α).natDegree δ m
      ∃ A B : ℤ[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ r ∧ B.natDegree ≤ r ∧
        (∀ i, |A.coeff i| ≤ (C : ℤ) ^ m) ∧ (∀ i, |B.coeff i| ≤ (C : ℤ) ^ m) ∧
        ∀ j < m, Polynomial.aeval α (Polynomial.hasseDeriv j A) =
          α * Polynomial.aeval α (Polynomial.hasseDeriv j B) := by
  let f := minpoly ℚ α; let d := f.natDegree
  have hd_ge3 : 3 ≤ d := hd; have hd0 : 0 < d := by omega
  obtain ⟨c₀, fZ, hc₀, hfZ⟩ := clear_rat_poly_denoms f
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hfZ_coeff : ∀ i, (fZ.coeff i : ℚ) = (c₀ : ℚ) * f.coeff i := fun i => by
    simpa [coeff_map, eq_intCast, coeff_C_mul] using congrArg (fun p : ℚ[X] => p.coeff i) hfZ
  have hfZ_d : fZ.coeff d = (c₀ : ℤ) := by
    have hmon : f.coeff d = 1 := (minpoly.monic hα.isIntegral).leadingCoeff
    have h := hfZ_coeff d; rw [hmon, mul_one] at h; exact_mod_cast h
  have hfZ_gt : ∀ i, d < i → fZ.coeff i = 0 := fun i hi => by
    have h := hfZ_coeff i; rw [coeff_eq_zero_of_natDegree_lt hi, mul_zero] at h; exact_mod_cast h
  have hfZ_deg : fZ.natDegree < d + 1 :=
    lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr hfZ_gt) (Nat.lt_succ_self d)
  have hfZ_aeval : fZ.aeval α = 0 := by rw [← aeval_rat_map_int fZ α, hfZ, map_mul, minpoly.aeval, mul_zero]
  let a : ℕ → ℤ := fun i => fZ.coeff i
  have hrel : (c₀ : ℝ) * α ^ d = - ∑ i ∈ Finset.range d, (a i : ℝ) * α ^ i := by
    have hsum : fZ.aeval α = ∑ i ∈ Finset.range (d + 1), (fZ.coeff i : ℝ) * α ^ i := by
      rw [Polynomial.aeval_def, eval₂_eq_sum_range' _ hfZ_deg]; rfl
    rw [hfZ_aeval, Finset.sum_range_succ, hfZ_d, Int.cast_natCast] at hsum; linarith
  let Mf : ℕ := c₀ + ∑ i ∈ Finset.range d, (a i).natAbs
  have hMf_pos : 1 ≤ Mf := by omega
  have hc₀_le_Mf : c₀ ≤ Mf := Nat.le_add_right _ _
  have hMf_bound : ∀ l : Fin d, (c₀ : ℤ) + |a l.val| ≤ (Mf : ℤ) := fun l => by
    have h1 : |a l.val| ≤ ((∑ i ∈ Finset.range d, (a i).natAbs : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr l.isLt)
    have h2 : (Mf : ℤ) = (c₀ : ℤ) + ((∑ i ∈ Finset.range d, (a i).natAbs : ℕ) : ℤ) := Nat.cast_add c₀ _
    omega
  let E : ℕ := Nat.ceil ((1 : ℚ) / (2 * δ)); let C : ℕ := (4 * Mf) ^ (d * E)
  refine ⟨C, Nat.one_le_pow _ _ (by omega), fun m hm => ?_⟩
  let r : ℕ := thueDeg d δ m; let M : ℕ := d * m; let N : ℕ := 2 * (r + 1)
  have hdm_pos : (0 : ℚ) < (d : ℚ) * (m : ℚ) := by exact_mod_cast Nat.mul_pos hd0 hm
  have hr_lt_Q : (r : ℚ) < (d : ℚ) * (m : ℚ) := by
    have hfl : (r : ℚ) ≤ ((1 / 2 : ℚ) + δ) * (d : ℚ) * (m : ℚ) := Nat.floor_le (by nlinarith)
    nlinarith
  have hr1_le : r + 1 ≤ M := by exact_mod_cast hr_lt_Q
  have hN_gt_Q : (M : ℚ) + 2 * δ * (M : ℚ) < (N : ℚ) := by
    have hlt_fl : ((1 / 2 : ℚ) + δ) * (d : ℚ) * (m : ℚ) < (r : ℚ) + 1 := Nat.lt_floor_add_one _
    have hMcast : (M : ℚ) = (d : ℚ) * (m : ℚ) := by dsimp [M]; push_cast; ring
    have hNcast : (N : ℚ) = 2 * ((r : ℚ) + 1) := by dsimp [N]; push_cast; ring
    rw [hMcast, hNcast]; linarith
  have hMN : M < N := by
    have : (M : ℚ) < (N : ℚ) := by nlinarith [show (0 : ℚ) < 2 * δ * (M : ℚ) by dsimp [M]; positivity]
    exact_mod_cast this
  have hM_le_E : M ≤ E * (N - M) := by
    have hE_mul : 1 ≤ (E : ℚ) * (2 * δ) := (div_le_iff₀ (by linarith)).mp (Nat.le_ceil _)
    have hNM_cast : ((N - M : ℕ) : ℚ) = (N : ℚ) - (M : ℚ) := by exact_mod_cast Nat.cast_sub hMN.le
    have hM_le_Q : (M : ℚ) ≤ (E : ℚ) * ((N - M : ℕ) : ℚ) := by
      calc (M : ℚ) ≤ ((E : ℚ) * (2 * δ)) * (M : ℚ) := by nlinarith
        _ = (E : ℚ) * (2 * δ * (M : ℚ)) := by ring
        _ ≤ (E : ℚ) * ((N - M : ℕ) : ℚ) := mul_le_mul_of_nonneg_left (by rw [hNM_cast]; linarith) (Nat.cast_nonneg E)
    exact_mod_cast hM_le_Q
  have hexp_le_E : (M + (N - M) - 1) / (N - M) ≤ E := by
    have hlt : M + (N - M) - 1 < (E + 1) * (N - M) := by rw [Nat.add_mul, one_mul]; omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
  let mat : (Fin m × Fin d) → (Bool × Fin (r + 1)) → ℤ := fun jl qi =>
    match qi with
    | (false, i) =>
        if jl.1.val ≤ i.val then
          ((i.val.choose jl.1.val : ℕ) : ℤ) * (c₀ : ℤ) ^ (r + 1 - (i.val - jl.1.val)) *
            powCoeff d c₀ hd0 a (i.val - jl.1.val) jl.2
        else 0
    | (true, i) =>
        if jl.1.val ≤ i.val then
          -(((i.val.choose jl.1.val : ℕ) : ℤ) * (c₀ : ℤ) ^ (r - (i.val - jl.1.val)) *
            powCoeff d c₀ hd0 a (i.val - jl.1.val + 1) jl.2)
        else 0
  let Bnd : ℕ := (2 * Mf) ^ (r + 1); have hBnd_pos : 1 ≤ Bnd := Nat.one_le_pow _ _ (by omega)
  have hmat_bound : ∀ jl qi, |mat jl qi| ≤ (Bnd : ℤ) := by
    rintro ⟨j, l⟩ ⟨b, i⟩
    have hc₀_le_Z : (c₀ : ℤ) ≤ (Mf : ℤ) := by exact_mod_cast hc₀_le_Mf
    have hch_le : ((i.val.choose j.val : ℕ) : ℤ) ≤ (2 : ℤ) ^ (r + 1) := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega : i.val ≤ r + 1))
    have hBnd_eq : (Bnd : ℤ) = (2 : ℤ) ^ (r + 1) * (Mf : ℤ) ^ (r + 1) := by dsimp [Bnd]; exact_mod_cast mul_pow 2 Mf (r + 1)
    cases b <;> dsimp [mat] <;> split_ifs with hij
    · have h3 := mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg c₀) hc₀_le_Z (r + 1 - (i.val - j.val)))
        (powCoeff_abs_le d c₀ Mf hd0 a hMf_bound (i.val - j.val) l) (abs_nonneg _) (pow_nonneg (Int.natCast_nonneg Mf) _)
      rw [← pow_add, Nat.sub_add_cancel (by omega : i.val - j.val ≤ r + 1)] at h3
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (pow_nonneg (Int.natCast_nonneg c₀) _), mul_assoc, hBnd_eq]
      exact mul_le_mul hch_le h3 (by positivity) (by positivity)
    · rw [abs_zero]; exact Int.natCast_nonneg Bnd
    · have h3 := mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg c₀) hc₀_le_Z (r - (i.val - j.val)))
        (powCoeff_abs_le d c₀ Mf hd0 a hMf_bound (i.val - j.val + 1) l) (abs_nonneg _) (pow_nonneg (Int.natCast_nonneg Mf) _)
      rw [← pow_add, show r - (i.val - j.val) + (i.val - j.val + 1) = r + 1 by omega] at h3
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (pow_nonneg (Int.natCast_nonneg c₀) _), mul_assoc, hBnd_eq]
      exact mul_le_mul hch_le h3 (by positivity) (by positivity)
    · rw [abs_zero]; exact Int.natCast_nonneg Bnd
  let H : ℕ := (N * Bnd) ^ ((M + (N - M) - 1) / (N - M))
  have hcard : (Fintype.card (Bool × Fin (r + 1)) * Bnd * H + 1) ^ Fintype.card (Fin m × Fin d) <
      (H + 1) ^ Fintype.card (Bool × Fin (r + 1)) := by
    rw [show Fintype.card (Fin m × Fin d) = M by simp [Fintype.card_prod, M, Nat.mul_comm],
      show Fintype.card (Bool × Fin (r + 1)) = N by simp [Fintype.card_prod, N]]
    exact PiTower.SiegelAndSubharmonicBounds.siegel_sharp_height_ok hMN hBnd_pos
  obtain ⟨x, hx_nz, hx_H, hx_eq⟩ := PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int mat Bnd H hmat_bound hcard
  have hH_le_Cm : H ≤ C ^ m := by
    have hNB_le : N * Bnd ≤ (4 * Mf) ^ (d * m) := by
      calc N * Bnd ≤ 2 ^ (r + 1) * (2 * Mf) ^ (r + 1) := Nat.mul_le_mul_right Bnd (two_mul_succ_le_two_pow_succ r)
        _ = (4 * Mf) ^ (r + 1) := by rw [← mul_pow]; ring_nf
        _ ≤ (4 * Mf) ^ (d * m) := Nat.pow_le_pow_right (by omega) hr1_le
    calc H ≤ ((4 * Mf) ^ (d * m)) ^ ((M + (N - M) - 1) / (N - M)) := Nat.pow_le_pow_left hNB_le _
      _ ≤ ((4 * Mf) ^ (d * m)) ^ E := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hexp_le_E
      _ = C ^ m := by dsimp [C]; rw [← pow_mul, ← pow_mul]; ring_nf
  let A : ℤ[X] := ∑ i : Fin (r + 1), monomial i.val (x (false, i))
  let B : ℤ[X] := ∑ i : Fin (r + 1), monomial i.val (x (true, i))
  have hcoeffA := finSum_monomial_coeff r (fun i => x (false, i))
  have hcoeffB := finSum_monomial_coeff r (fun i => x (true, i))
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨b, i⟩, hxi⟩ := hx_nz
    cases b
    · left; intro h0; have := hcoeffA i.val; rw [show (∑ k, monomial k.val (x (false, k))) = A from rfl, h0, coeff_zero] at this
      split_ifs at this with hlt
      · exact hxi this.symm
      · exact hlt i.isLt
    · right; intro h0; have := hcoeffB i.val; rw [show (∑ k, monomial k.val (x (true, k))) = B from rfl, h0, coeff_zero] at this
      split_ifs at this with hlt
      · exact hxi this.symm
      · exact hlt i.isLt
  · rw [natDegree_le_iff_coeff_eq_zero]; intro k hk; change r < k at hk
    rw [show A = ∑ i, monomial i.val (x (false, i)) from rfl, hcoeffA k]
    split_ifs
    · exact False.elim (by omega)
    · rfl
  · rw [natDegree_le_iff_coeff_eq_zero]; intro k hk; change r < k at hk
    rw [show B = ∑ i, monomial i.val (x (true, i)) from rfl, hcoeffB k]
    split_ifs
    · exact False.elim (by omega)
    · rfl
  · intro k; rw [show A = ∑ i, monomial i.val (x (false, i)) from rfl, hcoeffA k]
    split_ifs
    · exact (hx_H _).trans (by exact_mod_cast hH_le_Cm)
    · rw [abs_zero]; exact pow_nonneg (Int.natCast_nonneg C) m
  · intro k; rw [show B = ∑ i, monomial i.val (x (true, i)) from rfl, hcoeffB k]
    split_ifs
    · exact (hx_H _).trans (by exact_mod_cast hH_le_Cm)
    · rw [abs_zero]; exact pow_nonneg (Int.natCast_nonneg C) m
  · intro j hj
    have hsum_mat : ∑ l : Fin d, (∑ qi : Bool × Fin (r + 1), (mat (⟨j, hj⟩, l) qi : ℝ) * (x qi : ℝ)) * α ^ l.val = 0 :=
      Finset.sum_eq_zero fun l _ => by
        have hrowR : ∑ qi : Bool × Fin (r + 1), (mat (⟨j, hj⟩, l) qi : ℝ) * (x qi : ℝ) = 0 := by exact_mod_cast hx_eq (⟨j, hj⟩, l)
        rw [hrowR, zero_mul]
    have hcolA : ∀ i : Fin (r + 1),
        (∑ l : Fin d, (mat (⟨j, hj⟩, l) (false, i) : ℝ) * α ^ l.val) * (x (false, i) : ℝ) =
          (c₀ : ℝ) ^ (r + 1) * ((x (false, i) : ℝ) * ((i.val.choose j : ℕ) : ℝ) * α ^ (i.val - j)) := fun i => by
      simp only [mat]; split_ifs with hji
      · simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        have hmul : ∑ l : Fin d, (((i.val.choose j : ℕ) : ℝ) * (c₀ : ℝ) ^ (r + 1 - (i.val - j)) *
            (powCoeff d c₀ hd0 a (i.val - j) l : ℝ)) * α ^ l.val = ((i.val.choose j : ℕ) : ℝ) *
            (c₀ : ℝ) ^ (r + 1 - (i.val - j)) * ∑ l : Fin d, (powCoeff d c₀ hd0 a (i.val - j) l : ℝ) * α ^ l.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [hmul, ← powCoeff_eval d c₀ hd0 a α hrel (i.val - j)]
        calc (((i.val.choose j : ℕ) : ℝ) * (c₀ : ℝ) ^ (r + 1 - (i.val - j)) * ((c₀ : ℝ) ^ (i.val - j) * α ^ (i.val - j))) * (x (false, i) : ℝ)
            = (x (false, i) : ℝ) * ((i.val.choose j : ℕ) : ℝ) * ((c₀ : ℝ) ^ (r + 1 - (i.val - j)) * (c₀ : ℝ) ^ (i.val - j)) * α ^ (i.val - j) := by ring
          _ = (c₀ : ℝ) ^ (r + 1) * ((x (false, i) : ℝ) * ((i.val.choose j : ℕ) : ℝ) * α ^ (i.val - j)) := by rw [← pow_add, Nat.sub_add_cancel (by omega : i.val - j ≤ r + 1)]; ring
      · simp [Nat.choose_eq_zero_of_lt (by omega : i.val < j)]
    have hcolB : ∀ i : Fin (r + 1),
        (∑ l : Fin d, (mat (⟨j, hj⟩, l) (true, i) : ℝ) * α ^ l.val) * (x (true, i) : ℝ) =
          -(c₀ : ℝ) ^ (r + 1) * (α * ((x (true, i) : ℝ) * ((i.val.choose j : ℕ) : ℝ) * α ^ (i.val - j))) := fun i => by
      simp only [mat]; split_ifs with hji
      · simp only [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        have hmul : ∑ l : Fin d, (-(((i.val.choose j : ℕ) : ℝ) * (c₀ : ℝ) ^ (r - (i.val - j)) *
            (powCoeff d c₀ hd0 a (i.val - j + 1) l : ℝ))) * α ^ l.val = -(((i.val.choose j : ℕ) : ℝ) *
            (c₀ : ℝ) ^ (r - (i.val - j)) * ∑ l : Fin d, (powCoeff d c₀ hd0 a (i.val - j + 1) l : ℝ) * α ^ l.val) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [hmul, ← powCoeff_eval d c₀ hd0 a α hrel (i.val - j + 1)]
        calc -(((i.val.choose j : ℕ) : ℝ) * (c₀ : ℝ) ^ (r - (i.val - j)) * ((c₀ : ℝ) ^ (i.val - j + 1) * α ^ (i.val - j + 1))) * (x (true, i) : ℝ)
            = -(x (true, i) : ℝ) * ((i.val.choose j : ℕ) : ℝ) * ((c₀ : ℝ) ^ (r - (i.val - j)) * (c₀ : ℝ) ^ (i.val - j + 1)) * (α * α ^ (i.val - j)) := by rw [pow_succ']; ring
          _ = -(c₀ : ℝ) ^ (r + 1) * (α * ((x (true, i) : ℝ) * ((i.val.choose j : ℕ) : ℝ) * α ^ (i.val - j))) := by rw [← pow_add, show r - (i.val - j) + (i.val - j + 1) = r + 1 by omega]; ring
      · simp [Nat.choose_eq_zero_of_lt (by omega : i.val < j)]
    have hreassoc : ∀ b : Bool, ∀ i : Fin (r + 1),
        ∑ l : Fin d, (mat (⟨j, hj⟩, l) (b, i) : ℝ) * (x (b, i) : ℝ) * α ^ l.val =
          (∑ l : Fin d, (mat (⟨j, hj⟩, l) (b, i) : ℝ) * α ^ l.val) * (x (b, i) : ℝ) := fun b i => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    have hswap : ∑ l : Fin d, (∑ qi : Bool × Fin (r + 1), (mat (⟨j, hj⟩, l) qi : ℝ) * (x qi : ℝ)) * α ^ l.val =
        (c₀ : ℝ) ^ (r + 1) * (Polynomial.aeval α (Polynomial.hasseDeriv j A) - α * Polynomial.aeval α (Polynomial.hasseDeriv j B)) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
      simp_rw [hreassoc, hcolA, hcolB, show ∀ i : Fin (r + 1), -(c₀ : ℝ) ^ (r + 1) * (α * ((x (true, i) : ℝ) * ((i.val.choose j : ℕ) : ℝ) * α ^ (i.val - j))) =
        (c₀ : ℝ) ^ (r + 1) * -(α * ((x (true, i) : ℝ) * ((i.val.choose j : ℕ) : ℝ) * α ^ (i.val - j))) from fun i => by ring]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum,
        ← finSum_monomial_aeval_hasseDeriv r j (fun i => x (false, i)) α,
        ← finSum_monomial_aeval_hasseDeriv r j (fun i => x (true, i)) α]; ring
    rw [hswap] at hsum_mat
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsum_mat).resolve_left (pow_ne_zero _ hc₀_pos.ne'))

/- Section 3: Stage-Gates 2, 3, and 4 (Wronskian Identity and Multiplicity Bounds) -/

private lemma wronskian_sub_C_mul {R : Type*} [CommRing R] (P Q : R[X]) (c : R) :
    (P - C c * Q) * Polynomial.derivative Q - Polynomial.derivative (P - C c * Q) * Q =
      P * Polynomial.derivative Q - Polynomial.derivative P * Q := by
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]; ring

private lemma X_pow_sub_one_dvd_derivative {R : Type*} [CommRing R] {T : R[X]} {n : ℕ}
    (h : X ^ n ∣ T) : X ^ (n - 1) ∣ Polynomial.derivative T := by
  cases n with
  | zero => simp
  | succ k =>
    rcases h with ⟨Q, rfl⟩
    rw [Nat.add_sub_cancel, derivative_mul, derivative_X_pow]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow X (Nat.le_succ k)) _)

private lemma X_pow_dvd_taylor_iff {R : Type*} [CommRing R] (P : R[X]) (a : R) (n : ℕ) :
    X ^ n ∣ taylor a P ↔ ∀ j < n, (Polynomial.hasseDeriv j P).eval a = 0 := by
  rw [X_pow_dvd_iff]; simp_rw [taylor_coeff]

private lemma X_sub_C_pow_dvd_iff_hasseDeriv {R : Type*} [CommRing R] (P : R[X]) (a : R) (n : ℕ) :
    (X - C a) ^ n ∣ P ↔ ∀ j < n, (Polynomial.hasseDeriv j P).eval a = 0 := by
  rw [← X_pow_dvd_taylor_iff]; constructor
  · rintro ⟨Q, hQ⟩; refine ⟨taylor a Q, ?_⟩; rw [hQ, taylor_mul, taylor_pow, taylor_X_sub_C]
  · rintro ⟨Q, hQ⟩; refine ⟨taylor (-a) Q, ?_⟩
    have h1 : taylor (-a) (taylor a P) = taylor (-a) (X ^ n * Q) := congrArg (taylor (-a)) hQ
    rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, taylor_X] at h1
    simpa [C_neg, sub_eq_add_neg] using h1

private lemma hasseDeriv_C_mul {R : Type*} [CommRing R] (k : ℕ) (c : R) (P : R[X]) :
    Polynomial.hasseDeriv k (C c * P) = C c * Polynomial.hasseDeriv k P := by
  simpa [smul_eq_C_mul] using (Polynomial.hasseDeriv k).map_smul c P

private lemma rat_map_int_eq_real_map (P : ℤ[X]) :
    (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ) = P.map (algebraMap ℤ ℝ) := by
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ]

private lemma minpoly_derivative_aeval_ne_zero (α : ℝ) (hα : IsAlgebraic ℚ α) :
    Polynomial.aeval α (Polynomial.derivative (minpoly ℚ α)) ≠ 0 := by
  let f := minpoly ℚ α
  have hf_pos : 0 < f.natDegree := minpoly.natDegree_pos hα.isIntegral
  have hf_mon : f.Monic := minpoly.monic hα.isIntegral
  have hf_deriv_ne : Polynomial.derivative f ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℚ[X] => p.coeff (f.natDegree - 1)) h0
    rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel hf_pos, ← Polynomial.leadingCoeff,
      hf_mon.leadingCoeff, one_mul, show ((f.natDegree - 1 : ℕ) : ℚ) + 1 = (f.natDegree : ℚ) by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hf_pos]] at hc
    exact Nat.cast_ne_zero.mpr hf_pos.ne' hc
  intro haev
  have hdvd : f ∣ Polynomial.derivative f := minpoly.dvd ℚ α haev
  have hle : f.natDegree ≤ (Polynomial.derivative f).natDegree := natDegree_le_of_dvd hdvd hf_deriv_ne
  have hlt := (natDegree_derivative_le f).trans_lt (Nat.sub_lt hf_pos Nat.one_pos)
  omega

private lemma minpoly_pow_dvd_of_hasseDeriv_aeval_eq_zero (α : ℝ) (hα : IsAlgebraic ℚ α) :
    ∀ (m : ℕ) (P : ℚ[X]),
      (∀ j < m, Polynomial.aeval α (Polynomial.hasseDeriv j P) = 0) →
      (minpoly ℚ α) ^ m ∣ P := by
  let f := minpoly ℚ α; let fR : ℝ[X] := f.map (algebraMap ℚ ℝ)
  have hfR_root : fR.IsRoot α := by dsimp [fR]; rw [IsRoot.def, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hfR_root
  have hg_eval_ne : g.eval α ≠ 0 := by
    have hderiv := congrArg Polynomial.derivative hg
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hderiv
    have hev := congrArg (Polynomial.eval α) hderiv
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
    rw [show fR.derivative.eval α = Polynomial.aeval α f.derivative by dsimp [fR]; rw [derivative_map, eval_map_algebraMap]] at hev
    rw [← hev]; exact minpoly_derivative_aeval_ne_zero α hα
  intro m; induction m with
  | zero => intro P _; simp
  | succ m ih =>
    intro P hvan
    obtain ⟨Q, rfl⟩ := ih P fun j hj => hvan j (Nat.lt_succ_of_lt hj)
    have hQ_dvd : f ∣ Q := by
      have hPR : (f ^ m * Q).map (algebraMap ℚ ℝ) = (X - C α) ^ m * (g ^ m * Q.map (algebraMap ℚ ℝ)) := by
        rw [Polynomial.map_mul, Polynomial.map_pow]; change fR ^ m * Q.map (algebraMap ℚ ℝ) = _; rw [hg, mul_pow]; ring
      have htay : Polynomial.taylor α ((f ^ m * Q).map (algebraMap ℚ ℝ)) =
          X ^ m * Polynomial.taylor α (g ^ m * Q.map (algebraMap ℚ ℝ)) := by
        rw [hPR, taylor_mul, taylor_pow, taylor_X_sub_C]
      have hcoeff_m : (Polynomial.taylor α ((f ^ m * Q).map (algebraMap ℚ ℝ))).coeff m = 0 := by
        rw [taylor_coeff, hasseDeriv_map, eval_map_algebraMap]; exact hvan m (Nat.lt_succ_self m)
      have hcm := coeff_X_pow_mul (Polynomial.taylor α (g ^ m * Q.map (algebraMap ℚ ℝ))) m 0
      rw [zero_add, ← htay, hcoeff_m] at hcm
      have hcoeff_m' : (Polynomial.taylor α (g ^ m * Q.map (algebraMap ℚ ℝ))).coeff 0 = 0 := hcm.symm
      rw [taylor_coeff_zero, eval_mul, eval_pow, eval_map_algebraMap] at hcoeff_m'
      exact minpoly.dvd ℚ α ((mul_eq_zero.mp hcoeff_m').resolve_left (pow_ne_zero m hg_eval_ne))
    rcases hQ_dvd with ⟨R, rfl⟩; exact ⟨R, by rw [pow_succ]; ring⟩

private lemma eq_C_of_derivative_eq_zero_rat {P : ℚ[X]} (h : Polynomial.derivative P = 0) :
    P = C (P.coeff 0) := by
  ext n; cases n with
  | zero => simp
  | succ k =>
    have hc := congrArg (fun p : ℚ[X] => p.coeff k) h; rw [coeff_zero, coeff_derivative] at hc
    rw [(mul_eq_zero.mp hc).resolve_right (by positivity : ((k : ℚ) + 1) ≠ 0), coeff_C_succ]

private lemma exists_C_mul_of_wronskian_eq_zero {P Q : ℚ[X]} (hQ : Q ≠ 0)
    (hW : P * Polynomial.derivative Q = Polynomial.derivative P * Q) :
    ∃ c : ℚ, P = C c * Q := by
  let G := EuclideanDomain.gcd P Q
  have hG_ne : G ≠ 0 := fun h0 => by
    have hd : G ∣ Q := EuclideanDomain.gcd_dvd_right P Q
    rw [h0, zero_dvd_iff] at hd; exact hQ hd
  obtain ⟨P₀, hP⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q₀, hQ₀⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 => hQ (by rw [hQ₀, h0, mul_zero])
  have hcop : IsCoprime P₀ Q₀ := by
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, mul_left_cancel₀ hG_ne ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P Q
    calc G * (EuclideanDomain.gcdA P Q * P₀ + EuclideanDomain.gcdB P Q * Q₀)
        = (G * P₀) * EuclideanDomain.gcdA P Q + (G * Q₀) * EuclideanDomain.gcdB P Q := by ring
      _ = G * 1 := by rw [← hP, ← hQ₀, ← hbez, mul_one]
  have hW₀ : P₀ * Polynomial.derivative Q₀ = Polynomial.derivative P₀ * Q₀ := by
    have hsub : (G * P₀) * Polynomial.derivative (G * Q₀) = Polynomial.derivative (G * P₀) * (G * Q₀) := by
      conv_lhs => rw [← hP, ← hQ₀]
      conv_rhs => rw [← hP, ← hQ₀]
      exact hW
    rw [derivative_mul, derivative_mul] at hsub
    exact mul_left_cancel₀ (pow_ne_zero 2 hG_ne) (by linear_combination hsub)
  have hQ₀_dvd : Q₀ ∣ Polynomial.derivative Q₀ :=
    hcop.symm.dvd_of_dvd_mul_left ⟨Polynomial.derivative P₀, by rw [hW₀]; ring⟩
  have hQ₀_deriv : Polynomial.derivative Q₀ = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hQ₀_dvd hne
    have hpos : 0 < Q₀.natDegree := by
      by_contra h0
      have hdeg0 : Q₀.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C] at hne; exact hne rfl
    have hlt := (natDegree_derivative_le Q₀).trans_lt (Nat.sub_lt hpos Nat.one_pos); omega
  have hP₀_deriv : Polynomial.derivative P₀ = 0 := by
    rw [hQ₀_deriv, mul_zero] at hW₀; exact (mul_eq_zero.mp hW₀.symm).resolve_right hQ₀_ne
  let p₀ := P₀.coeff 0; let q₀ := Q₀.coeff 0
  have hQ₀_C : Q₀ = C q₀ := eq_C_of_derivative_eq_zero_rat hQ₀_deriv
  have hP₀_C : P₀ = C p₀ := eq_C_of_derivative_eq_zero_rat hP₀_deriv
  have hq0_ne : q₀ ≠ 0 := fun h0 => hQ₀_ne (by rw [hQ₀_C, h0, C_0])
  refine ⟨p₀ * q₀⁻¹, ?_⟩
  calc P = G * P₀ := hP
    _ = G * C p₀ := by rw [hP₀_C]
    _ = C (p₀ * q₀⁻¹) * (G * C q₀) := by
        rw [mul_comm G (C p₀), mul_comm G (C q₀), ← mul_assoc, ← C_mul, mul_assoc, inv_mul_cancel₀ hq0_ne, mul_one]
    _ = C (p₀ * q₀⁻¹) * Q := by rw [← hQ₀_C, ← hQ₀]

private lemma isCoprime_minpoly_X_sub_C (α : ℝ) (hα : IsAlgebraic ℚ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) (x₁ : ℚ) :
    IsCoprime (minpoly ℚ α) (X - C x₁) := by
  let f := minpoly ℚ α
  have hfev : f.eval x₁ ≠ 0 := fun h0 => by
    rcases dvd_iff_isRoot.mpr h0 with ⟨q, hq⟩
    rcases (minpoly.irreducible hα.isIntegral).isUnit_or_isUnit hq with hu | hu
    · have hdeg := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at hdeg; change 2 ≤ f.natDegree at hd; omega
    · have hdeg : f.natDegree = (X - C x₁).natDegree := by
        rw [hq, natDegree_mul (X_sub_C_ne_zero x₁) hu.ne_zero, natDegree_eq_zero_of_isUnit hu, add_zero]
      rw [natDegree_X_sub_C] at hdeg; change 2 ≤ f.natDegree at hd; omega
  have hsub : X - C x₁ ∣ f - C (f.eval x₁) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  rcases hsub with ⟨q, hq⟩
  refine ⟨C (f.eval x₁)⁻¹, -C (f.eval x₁)⁻¹ * q, ?_⟩
  calc C (f.eval x₁)⁻¹ * f + -C (f.eval x₁)⁻¹ * q * (X - C x₁)
      = C (f.eval x₁)⁻¹ * (f - (X - C x₁) * q) := by ring
    _ = 1 := by rw [← hq, sub_sub_cancel, ← C_mul, inv_mul_cancel₀ hfev, C_1]

private lemma wronskian_one_le_deg {A B : ℤ[X]} {r : ℕ}
    (hW : thueWronskian A B ≠ 0) (hA : A.natDegree ≤ r) (hB : B.natDegree ≤ r) : 1 ≤ r := by
  by_contra hr0
  have hr_eq : r = 0 := by omega
  rw [hr_eq] at hA hB; apply hW; dsimp [thueWronskian]
  rw [eq_C_of_natDegree_le_zero hA, eq_C_of_natDegree_le_zero hB,
    derivative_C, derivative_C, mul_zero, zero_mul, sub_zero]

/-- Nonvanishing of the Wronskian when `r < d * m` and `(A, B)` is nonzero. -/
theorem thue_wronskian_ne_zero (α : ℝ) (hα : IsAlgebraic ℚ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) {r m : ℕ} (hr : r < (minpoly ℚ α).natDegree * m)
    {A B : ℤ[X]} (hne : A ≠ 0 ∨ B ≠ 0) (hA : A.natDegree ≤ r) (hB : B.natDegree ≤ r)
    (hvan : ∀ j < m, Polynomial.aeval α (Polynomial.hasseDeriv j A) =
      α * Polynomial.aeval α (Polynomial.hasseDeriv j B)) :
    thueWronskian A B ≠ 0 := by
  intro hW0
  let f := minpoly ℚ α
  let d := f.natDegree
  let Aq : ℚ[X] := A.map (algebraMap ℤ ℚ)
  let Bq : ℚ[X] := B.map (algebraMap ℤ ℚ)
  have hWq0 : Aq * Polynomial.derivative Bq = Polynomial.derivative Aq * Bq := by
    have hm := congrArg (Polynomial.map (algebraMap ℤ ℚ)) hW0
    rw [thueWronskian, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      ← derivative_map, ← derivative_map, Polynomial.map_zero] at hm
    exact sub_eq_zero.mp hm
  have hmap_ne : ∀ P : ℤ[X], P ≠ 0 → P.map (algebraMap ℤ ℚ) ≠ 0 := fun P hP hm =>
    hP ((map_injective (algebraMap ℤ ℚ) Int.cast_injective).eq_iff.mp
      (hm.trans (Polynomial.map_zero _).symm))
  have haev_eq : ∀ (P : ℤ[X]) (j : ℕ),
      Polynomial.aeval α (Polynomial.hasseDeriv j (P.map (algebraMap ℤ ℚ))) =
        Polynomial.aeval α (Polynomial.hasseDeriv j P) := fun P j => by
    rw [hasseDeriv_map, aeval_rat_map_int]
  by_cases hBq : Bq = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      exact hmap_ne B hBne hBq
    have hA0 : A ≠ 0 := hne.elim id (fun h => absurd hB0 h)
    have hAq_ne : Aq ≠ 0 := hmap_ne A hA0
    have hvanA : ∀ j < m, Polynomial.aeval α (Polynomial.hasseDeriv j Aq) = 0 := by
      intro j hj
      rw [haev_eq, hvan j hj, hB0, map_zero, map_zero, mul_zero]
    have hdvd : f ^ m ∣ Aq := minpoly_pow_dvd_of_hasseDeriv_aeval_eq_zero α hα m Aq hvanA
    have hdeg_le : d * m ≤ Aq.natDegree := by
      have h1 := natDegree_le_of_dvd hdvd hAq_ne
      rwa [(minpoly.monic hα.isIntegral).natDegree_pow, mul_comm] at h1
    have hAq_deg : Aq.natDegree ≤ r := (natDegree_map_le).trans hA
    change r < d * m at hr
    omega
  · obtain ⟨c, hc⟩ := exists_C_mul_of_wronskian_eq_zero hBq hWq0
    have hca : (c : ℝ) - α ≠ 0 := by
      intro h0
      have hca' : α = (c : ℝ) := (sub_eq_zero.mp h0).symm
      have hroot : Polynomial.aeval α (X - C c) = 0 := by
        rw [map_sub, aeval_X, aeval_C, eq_ratCast, hca', sub_self]
      have hdvd : f ∣ X - C c := minpoly.dvd ℚ α hroot
      have hle : d ≤ (X - C c).natDegree := natDegree_le_of_dvd hdvd (X_sub_C_ne_zero c)
      rw [natDegree_X_sub_C] at hle
      change 2 ≤ d at hd
      omega
    have hvanB : ∀ j < m, Polynomial.aeval α (Polynomial.hasseDeriv j Bq) = 0 := by
      intro j hj
      have hA_eq : Polynomial.aeval α (Polynomial.hasseDeriv j Aq) =
          (c : ℝ) * Polynomial.aeval α (Polynomial.hasseDeriv j Bq) := by
        rw [hc, hasseDeriv_C_mul, map_mul, aeval_C, eq_ratCast]
      have hj' := hvan j hj
      rw [← haev_eq A j, ← haev_eq B j, hA_eq] at hj'
      have hmul0 : ((c : ℝ) - α) * Polynomial.aeval α (Polynomial.hasseDeriv j Bq) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hca
    have hdvd : f ^ m ∣ Bq := minpoly_pow_dvd_of_hasseDeriv_aeval_eq_zero α hα m Bq hvanB
    have hdeg_le : d * m ≤ Bq.natDegree := by
      have h1 := natDegree_le_of_dvd hdvd hBq
      rwa [(minpoly.monic hα.isIntegral).natDegree_pow, mul_comm] at h1
    have hBq_deg : Bq.natDegree ≤ r := (natDegree_map_le).trans hB
    change r < d * m at hr
    omega

/-- Divisibility and root multiplicity bound for the Wronskian at any rational `x1`. -/
theorem thue_wronskian_rootMultiplicity_le (α : ℝ) (hα : IsAlgebraic ℚ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) {r m : ℕ} (hr : r < (minpoly ℚ α).natDegree * m)
    {A B : ℤ[X]} (hne : A ≠ 0 ∨ B ≠ 0) (hA : A.natDegree ≤ r) (hB : B.natDegree ≤ r)
    (hvan : ∀ j < m, Polynomial.aeval α (Polynomial.hasseDeriv j A) =
      α * Polynomial.aeval α (Polynomial.hasseDeriv j B))
    (x₁ : ℚ) :
    let Wq := (thueWronskian A B).map (algebraMap ℤ ℚ)
    (minpoly ℚ α) ^ (m - 1) ∣ Wq ∧
      (minpoly ℚ α).natDegree * (m - 1) + Wq.rootMultiplicity x₁ ≤ Wq.natDegree ∧
      Wq.natDegree ≤ 2 * r - 1 := by
  let W := thueWronskian A B
  let Wq := W.map (algebraMap ℤ ℚ)
  have hW_ne : W ≠ 0 := thue_wronskian_ne_zero α hα hd hr hne hA hB hvan
  have hWq_ne : Wq ≠ 0 := fun hm =>
    hW_ne ((map_injective (algebraMap ℤ ℚ) Int.cast_injective).eq_iff.mp
      (hm.trans (Polynomial.map_zero _).symm))
  have hr_pos : 1 ≤ r := wronskian_one_le_deg hW_ne hA hB
  have hdvd_minpoly : (minpoly ℚ α) ^ (m - 1) ∣ Wq := by
    let AR : ℝ[X] := A.map (algebraMap ℤ ℝ)
    let BR : ℝ[X] := B.map (algebraMap ℤ ℝ)
    let WR : ℝ[X] := W.map (algebraMap ℤ ℝ)
    have hWR_eq : WR = AR * Polynomial.derivative BR - Polynomial.derivative AR * BR := by
      dsimp [WR, W, thueWronskian, AR, BR]
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, derivative_map, derivative_map]
    let F : ℝ[X] := AR - C α * BR
    have hF_van : ∀ j < m, (Polynomial.hasseDeriv j F).eval α = 0 := by
      intro j hj
      dsimp [F]
      rw [map_sub, hasseDeriv_C_mul, eval_sub, eval_mul, eval_C]
      dsimp [AR, BR]
      rw [hasseDeriv_map, hasseDeriv_map]
      simp only [eval_map]
      exact sub_eq_zero.mpr (hvan j hj)
    have hXF : X ^ m ∣ Polynomial.taylor α F := (X_pow_dvd_taylor_iff F α m).mpr hF_van
    have hXdF : X ^ (m - 1) ∣ Polynomial.taylor α (Polynomial.derivative F) := by
      rw [taylor_derivative]
      exact X_pow_sub_one_dvd_derivative hXF
    have hXWR : X ^ (m - 1) ∣ Polynomial.taylor α WR := by
      have hW_F : WR = F * Polynomial.derivative BR - Polynomial.derivative F * BR := by
        rw [hWR_eq]
        exact (wronskian_sub_C_mul AR BR α).symm
      rw [hW_F, map_sub, taylor_mul, taylor_mul]
      exact dvd_sub
        (dvd_mul_of_dvd_left ((pow_dvd_pow X (Nat.sub_le m 1)).trans hXF) _)
        (dvd_mul_of_dvd_left hXdF _)
    have hWR_van : ∀ j < m - 1, (Polynomial.hasseDeriv j WR).eval α = 0 :=
      (X_pow_dvd_taylor_iff WR α (m - 1)).mp hXWR
    have hWq_van : ∀ j < m - 1, Polynomial.aeval α (Polynomial.hasseDeriv j Wq) = 0 := by
      intro j hj
      have hjR := hWR_van j hj
      have hWR_map : WR = Wq.map (algebraMap ℚ ℝ) := (rat_map_int_eq_real_map W).symm
      rw [hWR_map, hasseDeriv_map, eval_map_algebraMap] at hjR
      exact hjR
    exact minpoly_pow_dvd_of_hasseDeriv_aeval_eq_zero α hα (m - 1) Wq hWq_van
  have hmult_le : (minpoly ℚ α).natDegree * (m - 1) + Wq.rootMultiplicity x₁ ≤ Wq.natDegree := by
    have hcop : IsCoprime ((minpoly ℚ α) ^ (m - 1)) ((X - C x₁) ^ Wq.rootMultiplicity x₁) :=
      ((isCoprime_minpoly_X_sub_C α hα hd x₁).pow_left).pow_right
    have hdvd_prod : (minpoly ℚ α) ^ (m - 1) * (X - C x₁) ^ Wq.rootMultiplicity x₁ ∣ Wq :=
      hcop.mul_dvd hdvd_minpoly (Wq.pow_rootMultiplicity_dvd x₁)
    have hdeg := natDegree_le_of_dvd hdvd_prod hWq_ne
    have hmon1 : ((minpoly ℚ α) ^ (m - 1)).Monic := (minpoly.monic hα.isIntegral).pow _
    have hmon2 : ((X - C x₁) ^ Wq.rootMultiplicity x₁).Monic := (monic_X_sub_C x₁).pow _
    rw [hmon1.natDegree_mul hmon2, (minpoly.monic hα.isIntegral).natDegree_pow,
      (monic_X_sub_C x₁).natDegree_pow, natDegree_X_sub_C, mul_one, mul_comm (m - 1)] at hdeg
    exact hdeg
  have hdeg_le : Wq.natDegree ≤ 2 * r - 1 := by
    have h1 : Wq.natDegree ≤ W.natDegree := natDegree_map_le
    have h2 : W.natDegree ≤ max (A * Polynomial.derivative B).natDegree
        (Polynomial.derivative A * B).natDegree := natDegree_sub_le _ _
    have h3 : (A * Polynomial.derivative B).natDegree ≤ 2 * r - 1 := by
      calc (A * Polynomial.derivative B).natDegree
          ≤ A.natDegree + (Polynomial.derivative B).natDegree := natDegree_mul_le
        _ ≤ r + (B.natDegree - 1) := Nat.add_le_add hA (natDegree_derivative_le B)
        _ ≤ r + (r - 1) := Nat.add_le_add_left (Nat.sub_le_sub_right hB 1) r
        _ = 2 * r - 1 := by omega
    have h4 : (Polynomial.derivative A * B).natDegree ≤ 2 * r - 1 := by
      calc (Polynomial.derivative A * B).natDegree
          ≤ (Polynomial.derivative A).natDegree + B.natDegree := natDegree_mul_le
        _ ≤ (A.natDegree - 1) + r := Nat.add_le_add (natDegree_derivative_le A) hB
        _ ≤ (r - 1) + r := Nat.add_le_add_right (Nat.sub_le_sub_right hA 1) r
        _ = 2 * r - 1 := by omega
    exact h1.trans (h2.trans (max_le h3 h4))
  exact ⟨hdvd_minpoly, hmult_le, hdeg_le⟩

/-- Existence of a small-order derivative nonvanishing at a rational pair `(x1, x2)`. -/
theorem exists_thue_nonvanishing_deriv_at_rat_pair (α : ℝ) (hα : IsAlgebraic ℚ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) {r m : ℕ} (hr : r < (minpoly ℚ α).natDegree * m)
    {A B : ℤ[X]} (hne : A ≠ 0 ∨ B ≠ 0) (hA : A.natDegree ≤ r) (hB : B.natDegree ≤ r)
    (hvan : ∀ j < m, Polynomial.aeval α (Polynomial.hasseDeriv j A) =
      α * Polynomial.aeval α (Polynomial.hasseDeriv j B))
    (x₁ x₂ : ℚ) :
    ∃ j ≤ 2 * r - (minpoly ℚ α).natDegree * (m - 1),
      Polynomial.aeval x₁ (Polynomial.hasseDeriv j A) -
        x₂ * Polynomial.aeval x₁ (Polynomial.hasseDeriv j B) ≠ 0 := by
  by_contra h_all
  push Not at h_all
  let W := thueWronskian A B
  let Wq := W.map (algebraMap ℤ ℚ)
  have hW_ne : W ≠ 0 := thue_wronskian_ne_zero α hα hd hr hne hA hB hvan
  have hWq_ne : Wq ≠ 0 := fun hm =>
    hW_ne ((map_injective (algebraMap ℤ ℚ) Int.cast_injective).eq_iff.mp
      (hm.trans (Polynomial.map_zero _).symm))
  have hgate3 := thue_wronskian_rootMultiplicity_le α hα hd hr hne hA hB hvan x₁
  have hmult_bd : (minpoly ℚ α).natDegree * (m - 1) + Wq.rootMultiplicity x₁ ≤ 2 * r - 1 :=
    hgate3.2.1.trans hgate3.2.2
  have hr_pos : 1 ≤ r := wronskian_one_le_deg hW_ne hA hB
  let k : ℕ := 2 * r - (minpoly ℚ α).natDegree * (m - 1) + 1
  let Aq : ℚ[X] := A.map (algebraMap ℤ ℚ)
  let Bq : ℚ[X] := B.map (algebraMap ℤ ℚ)
  let G : ℚ[X] := Aq - C x₂ * Bq
  have hWq_eq : Wq = Aq * Polynomial.derivative Bq - Polynomial.derivative Aq * Bq := by
    dsimp [Wq, W, thueWronskian, Aq, Bq]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, derivative_map, derivative_map]
  have hG_van : ∀ j < k, (Polynomial.hasseDeriv j G).eval x₁ = 0 := by
    intro j hj
    have hj_le : j ≤ 2 * r - (minpoly ℚ α).natDegree * (m - 1) := by omega
    have hj0 := h_all j hj_le
    dsimp [G, Aq, Bq]
    rw [map_sub, hasseDeriv_C_mul, eval_sub, eval_mul, eval_C, hasseDeriv_map, hasseDeriv_map]
    simp only [eval_map]
    exact hj0
  have hXG : X ^ k ∣ Polynomial.taylor x₁ G := (X_pow_dvd_taylor_iff G x₁ k).mpr hG_van
  have hXdG : X ^ (k - 1) ∣ Polynomial.taylor x₁ (Polynomial.derivative G) := by
    rw [taylor_derivative]
    exact X_pow_sub_one_dvd_derivative hXG
  have hXWq : X ^ (k - 1) ∣ Polynomial.taylor x₁ Wq := by
    have hW_G : Wq = G * Polynomial.derivative Bq - Polynomial.derivative G * Bq := by
      rw [hWq_eq]
      exact (wronskian_sub_C_mul Aq Bq x₂).symm
    rw [hW_G, map_sub, taylor_mul, taylor_mul]
    exact dvd_sub
      (dvd_mul_of_dvd_left ((pow_dvd_pow X (Nat.sub_le k 1)).trans hXG) _)
      (dvd_mul_of_dvd_left hXdG _)
  have hdvd_Wq : (X - C x₁) ^ (k - 1) ∣ Wq :=
    (X_sub_C_pow_dvd_iff_hasseDeriv Wq x₁ (k - 1)).mpr
      ((X_pow_dvd_taylor_iff Wq x₁ (k - 1)).mp hXWq)
  have hk_le_mult : k - 1 ≤ Wq.rootMultiplicity x₁ :=
    (le_rootMultiplicity_iff hWq_ne).mpr hdvd_Wq
  change 2 * r - (minpoly ℚ α).natDegree * (m - 1) ≤ Wq.rootMultiplicity x₁ at hk_le_mult
  omega

/- Section 4: Archimedean Bounds and Thue's Approximation Theorem -/

private lemma ratCast_aeval_int (P : ℤ[X]) (x : ℚ) :
    ((Polynomial.aeval x P : ℚ) : ℝ) = Polynomial.aeval (x : ℝ) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  change (Rat.castHom ℝ) (Polynomial.eval₂ (algebraMap ℤ ℚ) x P) = _
  rw [Polynomial.hom_eval₂]
  congr 1

private lemma abs_aeval_hasseDeriv_le {P : ℤ[X]} {r H : ℕ} {Mα x : ℝ} (j : ℕ)
    (hdeg : P.natDegree ≤ r) (hcoeff : ∀ i, |P.coeff i| ≤ (H : ℤ))
    (hM : 1 ≤ Mα) (hx : |x| ≤ Mα) :
    |Polynomial.aeval x (Polynomial.hasseDeriv j P)| ≤ (4 * Mα) ^ r * (H : ℝ) := by
  have hdegj : (Polynomial.hasseDeriv j P).natDegree < r + 1 :=
    (natDegree_hasseDeriv_le P j).trans_lt (by omega)
  rw [Polynomial.aeval_def, eval₂_eq_sum_range' _ hdegj]
  have hterm : ∀ i ∈ Finset.range (r + 1),
      |((algebraMap ℤ ℝ) ((Polynomial.hasseDeriv j P).coeff i)) * x ^ i| ≤
        (2 : ℝ) ^ r * Mα ^ r * (H : ℝ) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [abs_mul, eq_intCast, abs_pow]
    have hcoeff_bd : |((Polynomial.hasseDeriv j P).coeff i : ℝ)| ≤ (2 : ℝ) ^ r * (H : ℝ) := by
      rw [hasseDeriv_coeff, Int.cast_mul, Int.cast_natCast, abs_mul]
      by_cases hij : i + j ≤ r
      · have hch : ((i + j).choose j : ℝ) ≤ (2 : ℝ) ^ r := by
          exact_mod_cast (Nat.choose_le_two_pow (i + j) j).trans
            (Nat.pow_le_pow_right (by omega) hij)
        have hP : |(P.coeff (i + j) : ℝ)| ≤ (H : ℝ) := by
          exact_mod_cast hcoeff (i + j)
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hch hP (abs_nonneg _) (by positivity)
      · have hgt : P.natDegree < i + j := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, Int.cast_zero, abs_zero, mul_zero]
        positivity
    have hx_bd : |x| ^ i ≤ Mα ^ r :=
      (pow_le_pow_left₀ (abs_nonneg x) hx i).trans (pow_le_pow_right₀ hM hir)
    calc |((Polynomial.hasseDeriv j P).coeff i : ℝ)| * |x| ^ i
        ≤ ((2 : ℝ) ^ r * (H : ℝ)) * Mα ^ r :=
          mul_le_mul hcoeff_bd hx_bd (by positivity) (by positivity)
      _ = (2 : ℝ) ^ r * Mα ^ r * (H : ℝ) := by ring
  calc |∑ i ∈ Finset.range (r + 1), algebraMap ℤ ℝ ((Polynomial.hasseDeriv j P).coeff i) * x ^ i|
      ≤ ∑ i ∈ Finset.range (r + 1), |algebraMap ℤ ℝ ((Polynomial.hasseDeriv j P).coeff i) * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (r + 1), (2 : ℝ) ^ r * Mα ^ r * (H : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((r + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * Mα ^ r * (H : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r * Mα ^ r * (H : ℝ)) := by
        gcongr; exact_mod_cast Nat.lt_two_pow_self
    _ = (4 * Mα) ^ r * (H : ℝ) := by
        rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

private lemma abs_thue_taylor_bound {A B : ℤ[X]} {r m j H : ℕ} {α x₁ Mα : ℝ}
    (hA : A.natDegree ≤ r) (hB : B.natDegree ≤ r)
    (hHA : ∀ i, |A.coeff i| ≤ (H : ℤ)) (hHB : ∀ i, |B.coeff i| ≤ (H : ℤ))
    (hM : 1 ≤ Mα) (hα_le : |α| ≤ Mα) (hx_close : |x₁ - α| ≤ 1) (hj : j < m)
    (hvan : ∀ k < m, Polynomial.aeval α (Polynomial.hasseDeriv k A) =
      α * Polynomial.aeval α (Polynomial.hasseDeriv k B)) :
    |Polynomial.aeval x₁ (Polynomial.hasseDeriv j A) -
        α * Polynomial.aeval x₁ (Polynomial.hasseDeriv j B)| ≤
      2 * Mα * (16 * Mα) ^ r * (H : ℝ) * |x₁ - α| ^ (m - j) := by
  let F : ℝ[X] := (Polynomial.hasseDeriv j A).map (algebraMap ℤ ℝ) -
    C α * (Polynomial.hasseDeriv j B).map (algebraMap ℤ ℝ)
  have hFeval : F.eval x₁ = Polynomial.aeval x₁ (Polynomial.hasseDeriv j A) -
      α * Polynomial.aeval x₁ (Polynomial.hasseDeriv j B) := by
    dsimp [F]; simp [eval_map, Polynomial.aeval_def]
  have hFdeg : (Polynomial.taylor α F).natDegree < r + 1 := by
    rw [natDegree_taylor]
    have h1 : ((Polynomial.hasseDeriv j A).map (algebraMap ℤ ℝ)).natDegree ≤ r :=
      natDegree_map_le.trans ((natDegree_hasseDeriv_le A j).trans (by omega))
    have h2 : (C α * (Polynomial.hasseDeriv j B).map (algebraMap ℤ ℝ)).natDegree ≤ r :=
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ((natDegree_hasseDeriv_le B j).trans (by omega)))
    exact (natDegree_sub_le _ _).trans_lt (by omega)
  have hF_tay : F.eval x₁ = ∑ k ∈ Finset.range (r + 1),
      (Polynomial.taylor α F).coeff k * (x₁ - α) ^ k := by
    have h1 : (Polynomial.taylor α F).eval (x₁ - α) = F.eval x₁ := by
      rw [taylor_eval, sub_add_cancel]
    rw [← h1, eval_eq_sum_range' hFdeg]
  have hcoeff_F : ∀ k, (Polynomial.taylor α F).coeff k =
      (((k + j).choose k : ℕ) : ℝ) *
        (Polynomial.aeval α (Polynomial.hasseDeriv (k + j) A) -
          α * Polynomial.aeval α (Polynomial.hasseDeriv (k + j) B)) := by
    intro k
    rw [taylor_coeff]
    dsimp [F]
    rw [map_sub, hasseDeriv_C_mul, hasseDeriv_map, hasseDeriv_map, eval_sub, eval_mul, eval_C,
      eval_map, eval_map]
    have hcA := LinearMap.congr_fun (Polynomial.hasseDeriv_comp k j) A
    have hcB := LinearMap.congr_fun (Polynomial.hasseDeriv_comp k j) B
    rw [LinearMap.comp_apply, LinearMap.smul_apply] at hcA hcB
    change Polynomial.aeval α (Polynomial.hasseDeriv k (Polynomial.hasseDeriv j A)) -
        α * Polynomial.aeval α (Polynomial.hasseDeriv k (Polynomial.hasseDeriv j B)) = _
    rw [hcA, hcB, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hterm : ∀ k ∈ Finset.range (r + 1),
      |(Polynomial.taylor α F).coeff k * (x₁ - α) ^ k| ≤
        2 * Mα * (8 * Mα) ^ r * (H : ℝ) * |x₁ - α| ^ (m - j) := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [abs_mul, abs_pow, hcoeff_F k]
    by_cases hkm : k < m - j
    · have hkj : k + j < m := by omega
      rw [hvan (k + j) hkj, sub_self, mul_zero, abs_zero, zero_mul]
      positivity
    · have hmj_le : m - j ≤ k := by omega
      have hxpow : |x₁ - α| ^ k ≤ |x₁ - α| ^ (m - j) :=
        pow_le_pow_of_le_one (abs_nonneg _) hx_close hmj_le
      by_cases hkjr : k + j ≤ r
      · have hch : |(((k + j).choose k : ℕ) : ℝ)| ≤ (2 : ℝ) ^ r := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (Nat.choose_le_two_pow (k + j) k).trans
            (Nat.pow_le_pow_right (by omega) hkjr)
        have hA_bd : |Polynomial.aeval α (Polynomial.hasseDeriv (k + j) A)| ≤ (4 * Mα) ^ r * (H : ℝ) :=
          abs_aeval_hasseDeriv_le (k + j) hA hHA hM hα_le
        have hB_bd : |Polynomial.aeval α (Polynomial.hasseDeriv (k + j) B)| ≤ (4 * Mα) ^ r * (H : ℝ) :=
          abs_aeval_hasseDeriv_le (k + j) hB hHB hM hα_le
        have hdiff_bd : |Polynomial.aeval α (Polynomial.hasseDeriv (k + j) A) -
            α * Polynomial.aeval α (Polynomial.hasseDeriv (k + j) B)| ≤
            2 * Mα * (4 * Mα) ^ r * (H : ℝ) := by
          calc |Polynomial.aeval α (Polynomial.hasseDeriv (k + j) A) -
                α * Polynomial.aeval α (Polynomial.hasseDeriv (k + j) B)|
              ≤ |Polynomial.aeval α (Polynomial.hasseDeriv (k + j) A)| +
                  |α| * |Polynomial.aeval α (Polynomial.hasseDeriv (k + j) B)| :=
                (abs_sub _ _).trans_eq (by rw [abs_mul])
            _ ≤ (4 * Mα) ^ r * (H : ℝ) + Mα * ((4 * Mα) ^ r * (H : ℝ)) :=
                add_le_add hA_bd (mul_le_mul hα_le hB_bd (abs_nonneg _) (by positivity))
            _ = 1 * ((4 * Mα) ^ r * (H : ℝ)) + Mα * ((4 * Mα) ^ r * (H : ℝ)) := by ring
            _ ≤ Mα * ((4 * Mα) ^ r * (H : ℝ)) + Mα * ((4 * Mα) ^ r * (H : ℝ)) := by gcongr
            _ = 2 * Mα * (4 * Mα) ^ r * (H : ℝ) := by ring
        rw [abs_mul]
        calc |(((k + j).choose k : ℕ) : ℝ)| *
              |Polynomial.aeval α (Polynomial.hasseDeriv (k + j) A) -
                α * Polynomial.aeval α (Polynomial.hasseDeriv (k + j) B)| * |x₁ - α| ^ k
            ≤ (2 : ℝ) ^ r * (2 * Mα * (4 * Mα) ^ r * (H : ℝ)) * |x₁ - α| ^ (m - j) :=
              mul_le_mul (mul_le_mul hch hdiff_bd (abs_nonneg _) (by positivity))
                hxpow (by positivity) (by positivity)
          _ = 2 * Mα * (8 * Mα) ^ r * (H : ℝ) * |x₁ - α| ^ (m - j) := by
              rw [mul_pow, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, mul_pow]; ring
      · have hA0 : Polynomial.hasseDeriv (k + j) A = 0 :=
          hasseDeriv_eq_zero_of_lt_natDegree A (k + j) (by omega)
        have hB0 : Polynomial.hasseDeriv (k + j) B = 0 :=
          hasseDeriv_eq_zero_of_lt_natDegree B (k + j) (by omega)
        simp [hA0, hB0]
        positivity
  rw [← hFeval, hF_tay]
  calc |∑ k ∈ Finset.range (r + 1), (Polynomial.taylor α F).coeff k * (x₁ - α) ^ k|
      ≤ ∑ k ∈ Finset.range (r + 1), |(Polynomial.taylor α F).coeff k * (x₁ - α) ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (r + 1), 2 * Mα * (8 * Mα) ^ r * (H : ℝ) * |x₁ - α| ^ (m - j) :=
        Finset.sum_le_sum hterm
    _ = ((r + 1 : ℕ) : ℝ) * (2 * Mα * (8 * Mα) ^ r * (H : ℝ) * |x₁ - α| ^ (m - j)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ r * (2 * Mα * (8 * Mα) ^ r * (H : ℝ) * |x₁ - α| ^ (m - j)) := by
        gcongr; exact_mod_cast Nat.lt_two_pow_self
    _ = 2 * Mα * (16 * Mα) ^ r * (H : ℝ) * |x₁ - α| ^ (m - j) := by
        rw [mul_pow, show (16 : ℝ) = 2 * 8 by norm_num, mul_pow, mul_pow]; ring

private lemma rat_pair_lower_bound {Aj Bj : ℤ[X]} {r : ℕ} (hAj : Aj.natDegree ≤ r)
    (hBj : Bj.natDegree ≤ r) {p₁ p₂ : ℤ} {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hne : Polynomial.aeval ((p₁ : ℚ) / q₁) Aj -
      ((p₂ : ℚ) / q₂) * Polynomial.aeval ((p₁ : ℚ) / q₁) Bj ≠ 0) :
    1 / ((q₁ : ℝ) ^ r * (q₂ : ℝ)) ≤
      |Polynomial.aeval ((p₁ : ℝ) / q₁) Aj -
        ((p₂ : ℝ) / q₂) * Polynomial.aeval ((p₁ : ℝ) / q₁) Bj| := by
  let numOf : ℤ[X] → ℤ := fun P =>
    ∑ k ∈ Finset.range (r + 1), P.coeff k * p₁ ^ k * (q₁ : ℤ) ^ (r - k)
  have hnumOf : ∀ P : ℤ[X], P.natDegree ≤ r →
      (numOf P : ℚ) = (q₁ : ℚ) ^ r * Polynomial.aeval ((p₁ : ℚ) / q₁) P := by
    intro P hP
    have hq₁_ne : (q₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdegP : P.natDegree < r + 1 := by omega
    rw [Polynomial.aeval_def, eval₂_eq_sum_range' _ hdegP, Finset.mul_sum]
    dsimp [numOf]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [div_pow]
    have hpow : (q₁ : ℚ) ^ r = (q₁ : ℚ) ^ k * (q₁ : ℚ) ^ (r - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkr]
    rw [hpow]
    field_simp [hq₁_ne]
  let N : ℤ := (q₂ : ℤ) * numOf Aj - p₂ * numOf Bj
  have hN_Q : (N : ℚ) = (q₁ : ℚ) ^ r * (q₂ : ℚ) *
      (Polynomial.aeval ((p₁ : ℚ) / q₁) Aj -
        ((p₂ : ℚ) / q₂) * Polynomial.aeval ((p₁ : ℚ) / q₁) Bj) := by
    have hq₂_ne : (q₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [N]
    push_cast
    rw [hnumOf Aj hAj, hnumOf Bj hBj]
    field_simp [hq₂_ne]
  have hq₁_posQ : (0 : ℚ) < (q₁ : ℚ) := by exact_mod_cast hq₁
  have hq₂_posQ : (0 : ℚ) < (q₂ : ℚ) := by exact_mod_cast hq₂
  have hN_ne : N ≠ 0 := by
    intro h0
    have h0Q : (N : ℚ) = 0 := by exact_mod_cast h0
    rw [hN_Q] at h0Q
    have hprod_ne : (q₁ : ℚ) ^ r * (q₂ : ℚ) ≠ 0 := by positivity
    exact hne ((mul_eq_zero.mp h0Q).resolve_left hprod_ne)
  have hN_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN_ne
  have hN_R : (N : ℝ) = (q₁ : ℝ) ^ r * (q₂ : ℝ) *
      (Polynomial.aeval ((p₁ : ℝ) / q₁) Aj -
        ((p₂ : ℝ) / q₂) * Polynomial.aeval ((p₁ : ℝ) / q₁) Bj) := by
    have h1 := congrArg (fun t : ℚ => (t : ℝ)) hN_Q
    push_cast at h1
    rw [ratCast_aeval_int, ratCast_aeval_int] at h1
    simpa using h1
  have hden_pos : (0 : ℝ) < (q₁ : ℝ) ^ r * (q₂ : ℝ) := by positivity
  rw [hN_R, abs_mul, abs_of_pos hden_pos] at hN_ge1
  rwa [div_le_iff₀' hden_pos]

private lemma thue_exp_gap_one {dR mR jR δR η μ' : ℝ}
    (hμ' : μ' = dR / 2 + 1 + η) (hμ'0 : 0 ≤ μ')
    (hj : jR ≤ 2 * δR * dR * mR + dR)
    (h1 : (2 * μ' + 1) * δR * dR * mR ≤ (η / 4) * mR)
    (h2 : μ' * dR + 1 ≤ (η / 2) * mR) :
    (η / 4 + dR / 2 + δR * dR + 1) * mR + 1 ≤ μ' * (mR - jR) := by
  have hmul_j : μ' * jR ≤ μ' * (2 * δR * dR * mR + dR) := mul_le_mul_of_nonneg_left hj hμ'0
  rw [hμ'] at hmul_j h1 h2 ⊢
  linarith

private lemma thue_exp_gap_two {dR δR η : ℝ} (h1 : δR * dR ≤ η / 4) (h2 : 0 < η) :
    η / 4 + dR / 2 + δR * dR ≤ dR / 2 + η := by
  linarith

private lemma thue_rat_contradiction {α η μ' Mα K : ℝ} {δ : ℚ}
    {d r m j C q₁ q₂ : ℕ} {p₁ p₂ : ℤ} {x₁ x₂ : ℚ} {A B : ℤ[X]}
    (hη : 0 < η) (hμ' : μ' = (d : ℝ) / 2 + 1 + η) (hμ'_gt2 : 2 < μ')
    (hδ_eta : (2 * μ' + 1) * (δ : ℝ) * (d : ℝ) ≤ η / 4)
    (hδd_eta : (δ : ℝ) * (d : ℝ) ≤ η / 4)
    (hMα : 1 ≤ Mα) (hα_le : |α| ≤ Mα) (hK_ge2 : 2 ≤ K)
    (hKm_bound : 2 * Mα * (16 * Mα) ^ r * ((C ^ m : ℕ) : ℝ) ≤ K ^ m)
    (h4Km_bound : (4 * Mα) ^ r * ((C ^ m : ℕ) : ℝ) ≤ K ^ m)
    (hq₁_ge2 : 2 ≤ q₁) (hq₂_pos_nat : 1 ≤ q₂) (hm_pos : 1 ≤ m) (hj_lt_m : j < m)
    (h2K_lt : 2 * K < (q₁ : ℝ) ^ (η / 4))
    (hx₁_eq : (x₁ : ℝ) = (p₁ : ℝ) / (q₁ : ℝ)) (hx₂_eq : (x₂ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ))
    (hx₁_Q : x₁ = (p₁ : ℚ) / (q₁ : ℚ)) (hx₂_Q : x₂ = (p₂ : ℚ) / (q₂ : ℚ))
    (hx₁_dist : |(x₁ : ℝ) - α| < (q₁ : ℝ) ^ (-μ'))
    (hx₁_close : |(x₁ : ℝ) - α| ≤ 1)
    (hx₁_le : |(x₁ : ℝ)| ≤ Mα)
    (hx₂_dist : |α - (x₂ : ℝ)| < (q₂ : ℝ) ^ (-μ'))
    (hm_eta : μ' * (d : ℝ) + 1 ≤ (η / 2) * (m : ℝ))
    (hq₁m_le_q₂ : (q₁ : ℝ) ^ m ≤ (q₂ : ℝ))
    (hq₂_lt_q₁m1 : (q₂ : ℝ) < (q₁ : ℝ) ^ (m + 1))
    (hr_le_R : (r : ℝ) ≤ (1 / 2 + (δ : ℝ)) * (d : ℝ) * (m : ℝ))
    (hj_le_R : (j : ℝ) ≤ 2 * (δ : ℝ) * (d : ℝ) * (m : ℝ) + (d : ℝ))
    (hA_deg : A.natDegree ≤ r) (hB_deg : B.natDegree ≤ r)
    (hA_bd : ∀ i, |A.coeff i| ≤ (C : ℤ) ^ m) (hB_bd : ∀ i, |B.coeff i| ≤ (C : ℤ) ^ m)
    (hvan : ∀ k < m, Polynomial.aeval α (Polynomial.hasseDeriv k A) =
      α * Polynomial.aeval α (Polynomial.hasseDeriv k B))
    (hj_ne : Polynomial.aeval x₁ (Polynomial.hasseDeriv j A) -
      x₂ * Polynomial.aeval x₁ (Polynomial.hasseDeriv j B) ≠ 0) :
    False := by
  have hμ'_pos : 0 < μ' := by linarith
  have hq₁_gt1 : (1 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 1 < q₁)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂_pos_nat
  have hK_pos : 0 ≤ K := le_trans (by norm_num) hK_ge2
  let Aj := Polynomial.hasseDeriv j A
  let Bj := Polynomial.hasseDeriv j B
  have hAj_deg : Aj.natDegree ≤ r := (natDegree_hasseDeriv_le A j).trans (by omega)
  have hBj_deg : Bj.natDegree ≤ r := (natDegree_hasseDeriv_le B j).trans (by omega)
  have hj_ne' : Polynomial.aeval ((p₁ : ℚ) / (q₁ : ℚ)) Aj -
      ((p₂ : ℚ) / (q₂ : ℚ)) * Polynomial.aeval ((p₁ : ℚ) / (q₁ : ℚ)) Bj ≠ 0 := by
    rwa [← hx₁_Q, ← hx₂_Q]
  have hlow := rat_pair_lower_bound hAj_deg hBj_deg (by omega : 1 ≤ q₁) hq₂_pos_nat hj_ne'
  let T₁ : ℝ := Polynomial.aeval (x₁ : ℝ) Aj - α * Polynomial.aeval (x₁ : ℝ) Bj
  let T₂ : ℝ := (α - (x₂ : ℝ)) * Polynomial.aeval (x₁ : ℝ) Bj
  have hT_eq : Polynomial.aeval ((p₁ : ℝ) / q₁) Aj -
      ((p₂ : ℝ) / q₂) * Polynomial.aeval ((p₁ : ℝ) / q₁) Bj = T₁ + T₂ := by
    dsimp [T₁, T₂]; rw [← hx₁_eq, ← hx₂_eq]; ring
  have h2Km_lt : 2 * K ^ m < (q₁ : ℝ) ^ ((η / 4) * (m : ℝ)) := by
    have h2K_pow : (2 * K) ^ m < ((q₁ : ℝ) ^ (η / 4)) ^ m :=
      pow_lt_pow_left₀ h2K_lt (by linarith) (by omega)
    have h2_le_2m : (2 : ℝ) * K ^ m ≤ (2 * K) ^ m := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
        (pow_nonneg hK_pos m)
    rw [← Real.rpow_natCast ((q₁ : ℝ) ^ (η / 4)) m, ← Real.rpow_mul hq₁_pos.le] at h2K_pow
    exact h2_le_2m.trans_lt h2K_pow
  have hr_pow : (q₁ : ℝ) ^ r ≤ (q₁ : ℝ) ^ (((d : ℝ) / 2 + (δ : ℝ) * (d : ℝ)) * (m : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq₁_gt1.le (hr_le_R.trans_eq (by ring))
  have hT₁_lt : |T₁| < 1 / (2 * (q₁ : ℝ) ^ r * (q₂ : ℝ)) := by
    have htb : |T₁| ≤ K ^ m * |(x₁ : ℝ) - α| ^ (m - j) :=
      (abs_thue_taylor_bound hA_deg hB_deg hA_bd hB_bd hMα hα_le hx₁_close hj_lt_m hvan).trans
        (mul_le_mul_of_nonneg_right hKm_bound (by positivity))
    have hpow_lt : |(x₁ : ℝ) - α| ^ (m - j) < ((q₁ : ℝ) ^ (-μ')) ^ (m - j) :=
      pow_lt_pow_left₀ hx₁_dist (abs_nonneg _) (by omega)
    have hT₁_strict : |T₁| < K ^ m * (q₁ : ℝ) ^ (-μ' * ((m - j : ℕ) : ℝ)) := by
      calc |T₁| ≤ K ^ m * |(x₁ : ℝ) - α| ^ (m - j) := htb
        _ < K ^ m * ((q₁ : ℝ) ^ (-μ')) ^ (m - j) := mul_lt_mul_of_pos_left hpow_lt (by positivity)
        _ = K ^ m * (q₁ : ℝ) ^ (-μ' * ((m - j : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast ((q₁ : ℝ) ^ (-μ')) (m - j), ← Real.rpow_mul hq₁_pos.le]
    have hq₂_pow : (q₂ : ℝ) < (q₁ : ℝ) ^ ((m : ℝ) + 1) := by
      rw [← Real.rpow_natCast (q₁ : ℝ) (m + 1), Nat.cast_add_one] at hq₂_lt_q₁m1
      exact hq₂_lt_q₁m1
    have hprod_lt : 2 * K ^ m * (q₁ : ℝ) ^ r * (q₂ : ℝ) <
        (q₁ : ℝ) ^ ((η / 4 + (d : ℝ) / 2 + (δ : ℝ) * (d : ℝ) + 1) * (m : ℝ) + 1) := by
      have hmul1 : 2 * K ^ m * (q₁ : ℝ) ^ r <
          (q₁ : ℝ) ^ ((η / 4) * (m : ℝ)) * (q₁ : ℝ) ^ (((d : ℝ) / 2 + (δ : ℝ) * (d : ℝ)) * (m : ℝ)) :=
        mul_lt_mul h2Km_lt hr_pow (by positivity) (by positivity)
      have hmul2 : 2 * K ^ m * (q₁ : ℝ) ^ r * (q₂ : ℝ) <
          ((q₁ : ℝ) ^ ((η / 4) * (m : ℝ)) * (q₁ : ℝ) ^ (((d : ℝ) / 2 + (δ : ℝ) * (d : ℝ)) * (m : ℝ))) *
            (q₁ : ℝ) ^ ((m : ℝ) + 1) :=
        mul_lt_mul hmul1 hq₂_pow.le hq₂_pos (by positivity)
      rw [← Real.rpow_add hq₁_pos, ← Real.rpow_add hq₁_pos] at hmul2
      convert hmul2 using 2; ring
    have hexp_le : (η / 4 + (d : ℝ) / 2 + (δ : ℝ) * (d : ℝ) + 1) * (m : ℝ) + 1 ≤
        μ' * ((m - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (R := ℝ) hj_lt_m.le]
      exact thue_exp_gap_one hμ' hμ'_pos.le hj_le_R
        (mul_le_mul_of_nonneg_right hδ_eta (Nat.cast_nonneg m)) hm_eta
    have hq_exp : 2 * K ^ m * (q₁ : ℝ) ^ r * (q₂ : ℝ) < (q₁ : ℝ) ^ (μ' * ((m - j : ℕ) : ℝ)) :=
      hprod_lt.trans_le (Real.rpow_le_rpow_of_exponent_le hq₁_gt1.le hexp_le)
    calc |T₁| < K ^ m * (q₁ : ℝ) ^ (-μ' * ((m - j : ℕ) : ℝ)) := hT₁_strict
      _ = K ^ m / (q₁ : ℝ) ^ (μ' * ((m - j : ℕ) : ℝ)) := by
          rw [show -μ' * ((m - j : ℕ) : ℝ) = -(μ' * ((m - j : ℕ) : ℝ)) by ring,
            Real.rpow_neg hq₁_pos.le, div_eq_mul_inv]
      _ < 1 / (2 * (q₁ : ℝ) ^ r * (q₂ : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
          linarith
  have hT₂_lt : |T₂| < 1 / (2 * (q₁ : ℝ) ^ r * (q₂ : ℝ)) := by
    have hBj_bd : |Polynomial.aeval (x₁ : ℝ) Bj| ≤ K ^ m :=
      (abs_aeval_hasseDeriv_le j hB_deg hB_bd hMα hx₁_le).trans h4Km_bound
    have hT₂_strict : |T₂| < K ^ m * (q₂ : ℝ) ^ (-μ') := by
      dsimp [T₂]; rw [abs_mul]
      calc |α - (x₂ : ℝ)| * |Polynomial.aeval (x₁ : ℝ) Bj|
          ≤ |α - (x₂ : ℝ)| * K ^ m := mul_le_mul_of_nonneg_left hBj_bd (abs_nonneg _)
        _ < (q₂ : ℝ) ^ (-μ') * K ^ m := mul_lt_mul_of_pos_right hx₂_dist (by positivity)
        _ = K ^ m * (q₂ : ℝ) ^ (-μ') := mul_comm _ _
    have hmul : 2 * K ^ m * (q₁ : ℝ) ^ r <
        (q₁ : ℝ) ^ ((η / 4 + (d : ℝ) / 2 + (δ : ℝ) * (d : ℝ)) * (m : ℝ)) := by
      have h1 := mul_lt_mul h2Km_lt hr_pow (by positivity) (by positivity)
      rw [← Real.rpow_add hq₁_pos] at h1
      convert h1 using 2; ring
    have hexp_le : (η / 4 + (d : ℝ) / 2 + (δ : ℝ) * (d : ℝ)) * (m : ℝ) ≤ (μ' - 1) * (m : ℝ) := by
      have hle1 : η / 4 + (d : ℝ) / 2 + (δ : ℝ) * (d : ℝ) ≤ μ' - 1 := by
        rw [hμ', show (d : ℝ) / 2 + 1 + η - 1 = (d : ℝ) / 2 + η by ring]
        exact thue_exp_gap_two hδd_eta hη
      exact mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg m)
    have hq₁_to_q₂ : (q₁ : ℝ) ^ ((μ' - 1) * (m : ℝ)) ≤ (q₂ : ℝ) ^ (μ' - 1) := by
      rw [mul_comm, Real.rpow_mul hq₁_pos.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hq₁m_le_q₂ (by linarith)
    have hq₂_exp : 2 * K ^ m * (q₁ : ℝ) ^ r < (q₂ : ℝ) ^ (μ' - 1) :=
      hmul.trans_le ((Real.rpow_le_rpow_of_exponent_le hq₁_gt1.le hexp_le).trans hq₁_to_q₂)
    calc |T₂| < K ^ m * (q₂ : ℝ) ^ (-μ') := hT₂_strict
      _ = K ^ m / ((q₂ : ℝ) ^ (μ' - 1) * (q₂ : ℝ)) := by
          rw [Real.rpow_neg hq₂_pos.le, div_eq_mul_inv]
          have hadd : (q₂ : ℝ) ^ (μ' - 1) * (q₂ : ℝ) = (q₂ : ℝ) ^ μ' := by
            conv_rhs => rw [← sub_add_cancel μ' 1, Real.rpow_add hq₂_pos, Real.rpow_one]
          rw [hadd]
      _ < 1 / (2 * (q₁ : ℝ) ^ r * (q₂ : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
          calc K ^ m * (2 * (q₁ : ℝ) ^ r * (q₂ : ℝ))
              = (2 * K ^ m * (q₁ : ℝ) ^ r) * (q₂ : ℝ) := by ring
            _ < (q₂ : ℝ) ^ (μ' - 1) * (q₂ : ℝ) := mul_lt_mul_of_pos_right hq₂_exp hq₂_pos
  have hsum_lt : |T₁ + T₂| < 1 / ((q₁ : ℝ) ^ r * (q₂ : ℝ)) := by
    calc |T₁ + T₂| ≤ |T₁| + |T₂| := abs_add_le T₁ T₂
      _ < 1 / (2 * (q₁ : ℝ) ^ r * (q₂ : ℝ)) + 1 / (2 * (q₁ : ℝ) ^ r * (q₂ : ℝ)) :=
          add_lt_add hT₁_lt hT₂_lt
      _ = 1 / ((q₁ : ℝ) ^ r * (q₂ : ℝ)) := by ring
  rw [hT_eq] at hlow
  exact absurd (hlow.trans_lt hsum_lt) (lt_irrefl _)

private lemma thue_choose_params {d : ℕ} (hd : 3 ≤ d) {μ : ℝ} (hμ : (d : ℝ) / 2 + 1 < μ) :
    ∃ (η μ' : ℝ) (δ : ℚ),
      0 < η ∧ μ' = (d : ℝ) / 2 + 1 + η ∧ μ' < μ ∧ 2 < μ' ∧ 0 < δ ∧ δ < 1 / 2 ∧
        2 * (δ : ℝ) * (d : ℝ) ≤ 1 / 2 ∧
        (2 * μ' + 1) * (δ : ℝ) * (d : ℝ) ≤ η / 4 ∧
        (δ : ℝ) * (d : ℝ) ≤ η / 4 := by
  let η : ℝ := (μ - ((d : ℝ) / 2 + 1)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let μ' : ℝ := (d : ℝ) / 2 + 1 + η
  have hμ'_lt : μ' < μ := by dsimp [μ', η]; linarith
  have hμ'_gt2 : 2 < μ' := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [μ']; linarith
  let Nδ : ℕ := Nat.ceil (4 * (2 * μ' + 1) * (d : ℝ) / η) + 4 * d + 4
  have hNδ_pos : 0 < Nδ := by omega
  let δ : ℚ := 1 / (Nδ : ℚ)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 2 := by
    have h16 : (16 : ℚ) ≤ (Nδ : ℚ) := by exact_mod_cast (by omega : 16 ≤ Nδ)
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2δd : 2 * (δ : ℝ) * (d : ℝ) ≤ 1 / 2 := by
    have h4d : 4 * (d : ℝ) ≤ (Nδ : ℝ) := by exact_mod_cast (by omega : 4 * d ≤ Nδ)
    have hNδ_posR : (0 : ℝ) < (Nδ : ℝ) := by exact_mod_cast hNδ_pos
    have hδR : (δ : ℝ) = 1 / (Nδ : ℝ) := by dsimp [δ]; push_cast; rfl
    rw [hδR, show 2 * (1 / (Nδ : ℝ)) * (d : ℝ) = 2 * (d : ℝ) / (Nδ : ℝ) by ring,
      div_le_div_iff₀ hNδ_posR (by norm_num)]
    linarith
  have hδ_eta : (2 * μ' + 1) * (δ : ℝ) * (d : ℝ) ≤ η / 4 := by
    have hceil : 4 * (2 * μ' + 1) * (d : ℝ) / η ≤ (Nδ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * (2 * μ' + 1) * (d : ℝ) / η) ≤ Nδ))
    have hNδ_posR : (0 : ℝ) < (Nδ : ℝ) := by exact_mod_cast hNδ_pos
    have hδR : (δ : ℝ) = 1 / (Nδ : ℝ) := by dsimp [δ]; push_cast; rfl
    rw [div_le_iff₀ hη] at hceil
    rw [hδR, show (2 * μ' + 1) * (1 / (Nδ : ℝ)) * (d : ℝ) = (2 * μ' + 1) * (d : ℝ) / (Nδ : ℝ) by ring,
      div_le_div_iff₀ hNδ_posR (by norm_num)]
    linarith
  have hδd_eta : (δ : ℝ) * (d : ℝ) ≤ η / 4 := by
    have h1 : (δ : ℝ) * (d : ℝ) ≤ (2 * μ' + 1) * (δ : ℝ) * (d : ℝ) := by
      have : 1 ≤ 2 * μ' + 1 := by linarith
      nlinarith [show 0 ≤ (δ : ℝ) * (d : ℝ) by positivity]
    exact h1.trans hδ_eta
  exact ⟨η, μ', δ, hη, rfl, hμ'_lt, hμ'_gt2, hδ0, hδ1, h2δd, hδ_eta, hδd_eta⟩

/-- Thue's 1909 approximation theorem: `LiouvilleWith mu alpha` fails for `d / 2 + 1 < mu`. -/
theorem thue_not_liouvilleWith_of_natDegree_ge_three :
    ∀ α : ℝ, IsAlgebraic ℚ α → 3 ≤ (minpoly ℚ α).natDegree →
      ∀ μ : ℝ, ((minpoly ℚ α).natDegree : ℝ) / 2 + 1 < μ → ¬ LiouvilleWith μ α := by
  intro α hα hd₀ μ hμ₀ hL
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, (minpoly ℚ α).natDegree = d := ⟨_, rfl⟩
  have hd : 3 ≤ d := hd_eq ▸ hd₀
  have hμ : (d : ℝ) / 2 + 1 < μ := hd_eq ▸ hμ₀
  obtain ⟨η, μ', δ, hη, hμ'_def, hμ'_lt, hμ'_gt2, hδ0, hδ1, h2δd, hδ_eta, hδd_eta⟩ :=
    thue_choose_params hd hμ
  obtain ⟨C, hC_pos, haux⟩ := exists_thue_aux_pair α hα hd₀ δ hδ0 hδ1
  obtain ⟨Mα, hMα_def, hMα, hα_le⟩ : ∃ Mα : ℝ, Mα = |α| + 1 ∧ 1 ≤ Mα ∧ |α| ≤ Mα :=
    ⟨|α| + 1, rfl, le_add_of_nonneg_left (abs_nonneg α), le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨K, hK_ge2, hK_def⟩ : ∃ K : ℝ, 2 ≤ K ∧ K = 2 * Mα * (16 * Mα) ^ d * (C : ℝ) := by
    refine ⟨2 * Mα * (16 * Mα) ^ d * (C : ℝ), ?_, rfl⟩
    have h1 : 1 ≤ (16 * Mα) ^ d := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (C : ℝ) := by exact_mod_cast hC_pos
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Mα)]
  have hfreq := Filter.frequently_atTop.mp (hL.frequently_lt_rpow_neg hμ'_lt)
  obtain ⟨q₁, hq₁_min, p₁, _, happrox₁⟩ := hfreq (max 2 (Nat.ceil ((2 * K) ^ (4 / η)) + 1))
  have hq₁_ge2 : 2 ≤ q₁ := (le_max_left _ _).trans hq₁_min
  have hq₁_gt1 : (1 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 1 < q₁)
  have h2K_lt : 2 * K < (q₁ : ℝ) ^ (η / 4) := by
    have hceil : (2 * K) ^ (4 / η) < (q₁ : ℝ) := by
      have h1 : Nat.ceil ((2 * K) ^ (4 / η)) < q₁ :=
        lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hq₁_min)
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
    have hrpow := Real.rpow_lt_rpow (by positivity) hceil (by positivity : 0 < η / 4)
    rw [← Real.rpow_mul (by positivity), show (4 / η) * (η / 4) = 1 by field_simp [hη.ne'],
      Real.rpow_one] at hrpow
    exact hrpow
  let x₁ : ℚ := (p₁ : ℚ) / (q₁ : ℚ)
  have hx₁_eq : (x₁ : ℝ) = (p₁ : ℝ) / (q₁ : ℝ) := by dsimp [x₁]; push_cast; rfl
  have hx₁_dist : |(x₁ : ℝ) - α| < (q₁ : ℝ) ^ (-μ') := by
    rw [hx₁_eq, abs_sub_comm]; exact happrox₁
  have hx₁_close : |(x₁ : ℝ) - α| ≤ 1 :=
    hx₁_dist.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hq₁_gt1.le (by linarith))
  have hx₁_le : |(x₁ : ℝ)| ≤ Mα := by
    have h1 := abs_sub_abs_le_abs_sub (x₁ : ℝ) α; rw [hMα_def]; linarith
  let M₀ : ℕ := Nat.ceil (2 * (μ' * (d : ℝ) + 1) / η) + 2 * d + 2
  obtain ⟨q₂, hq₂_ge, p₂, _, happrox₂⟩ := hfreq (q₁ ^ M₀)
  have hq₂_pos_nat : 1 ≤ q₂ := (Nat.one_le_pow M₀ q₁ (by omega)).trans hq₂_ge
  obtain ⟨m, hm_ge_M₀, hm_eta, hq₁m_le_q₂, hq₂_lt_q₁m1⟩ :
      ∃ m : ℕ, M₀ ≤ m ∧ μ' * (d : ℝ) + 1 ≤ (η / 2) * (m : ℝ) ∧
        (q₁ : ℝ) ^ m ≤ (q₂ : ℝ) ∧ (q₂ : ℝ) < (q₁ : ℝ) ^ (m + 1) := by
    refine ⟨Nat.log q₁ q₂, Nat.le_log_of_pow_le hq₁_ge2 hq₂_ge, ?_,
      by exact_mod_cast Nat.pow_log_le_self q₁ (by omega),
      by exact_mod_cast Nat.lt_pow_succ_log_self hq₁_ge2 q₂⟩
    have hm' : M₀ ≤ Nat.log q₁ q₂ := Nat.le_log_of_pow_le hq₁_ge2 hq₂_ge
    have h1 : 2 * (μ' * (d : ℝ) + 1) / η ≤ (Nat.log q₁ q₂ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * (μ' * (d : ℝ) + 1) / η) ≤ Nat.log q₁ q₂))
    rw [div_le_iff₀ hη] at h1; linarith
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨r, hr_lt_dm, hr_le_R, A, B, hAB_nz, hA_deg, hB_deg, hA_bd, hB_bd, hvan⟩ :
      ∃ r : ℕ, r < d * m ∧ (r : ℝ) ≤ (1 / 2 + (δ : ℝ)) * (d : ℝ) * (m : ℝ) ∧
        ∃ A B : ℤ[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ r ∧ B.natDegree ≤ r ∧
          (∀ i, |A.coeff i| ≤ (C : ℤ) ^ m) ∧ (∀ i, |B.coeff i| ≤ (C : ℤ) ^ m) ∧
          ∀ k < m, Polynomial.aeval α (Polynomial.hasseDeriv k A) =
            α * Polynomial.aeval α (Polynomial.hasseDeriv k B) := by
    obtain ⟨A, B, hAB_nz, hA_deg, hB_deg, hA_bd, hB_bd, hvan⟩ := haux m hm_pos
    have hfl : (thueDeg d δ m : ℚ) ≤ ((1 / 2 : ℚ) + δ) * (d : ℚ) * (m : ℚ) := by
      apply Nat.floor_le
      have : (0 : ℚ) < (d : ℚ) * (m : ℚ) := by exact_mod_cast Nat.mul_pos (by omega) hm_pos
      nlinarith [hδ0]
    have hdm_pos : (0 : ℚ) < (d : ℚ) * (m : ℚ) := by exact_mod_cast Nat.mul_pos (by omega) hm_pos
    have hlt : (thueDeg d δ m : ℚ) < (d : ℚ) * (m : ℚ) := by nlinarith [hδ1]
    have hflR : ((thueDeg d δ m : ℚ) : ℝ) ≤ (((1 / 2 : ℚ) + δ) * (d : ℚ) * (m : ℚ) : ℝ) := by
      exact_mod_cast hfl
    refine ⟨thueDeg d δ m, by exact_mod_cast hlt, by simpa using hflR, A, B, hAB_nz, ?_, ?_, hA_bd, hB_bd, hvan⟩
    · simpa [hd_eq] using hA_deg
    · simpa [hd_eq] using hB_deg
  let x₂ : ℚ := (p₂ : ℚ) / (q₂ : ℚ)
  have hx₂_eq : (x₂ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ) := by dsimp [x₂]; push_cast; rfl
  have hx₂_dist : |α - (x₂ : ℝ)| < (q₂ : ℝ) ^ (-μ') := by rw [hx₂_eq]; exact happrox₂
  have h2_d : 2 ≤ (minpoly ℚ α).natDegree := by omega
  have hr_lt_mp : r < (minpoly ℚ α).natDegree * m := hd_eq ▸ hr_lt_dm
  obtain ⟨j, hj_le, hj_ne⟩ :=
    exists_thue_nonvanishing_deriv_at_rat_pair α hα h2_d hr_lt_mp
      hAB_nz hA_deg hB_deg hvan x₁ x₂
  have hj_le' : j ≤ 2 * r - d * (m - 1) := hd_eq ▸ hj_le
  have hj_le_R : (j : ℝ) ≤ 2 * (δ : ℝ) * (d : ℝ) * (m : ℝ) + (d : ℝ) := by
    by_cases hcmp : d * (m - 1) ≤ 2 * r
    · have h1 : j + d * (m - 1) ≤ 2 * r := by omega
      have h2 : (j : ℝ) + (d : ℝ) * ((m : ℝ) - 1) ≤ 2 * (r : ℝ) := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm_pos]
        exact_mod_cast h1
      linarith
    · have hj0 : j = 0 := by omega
      rw [hj0, Nat.cast_zero]; positivity
  have hj_lt_m : j < m := by
    have hm_ge2d2 : 2 * (d : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * d + 2 ≤ m)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : 2 * (δ : ℝ) * (d : ℝ) * (m : ℝ) ≤ (1 / 2) * (m : ℝ) := by nlinarith [h2δd]
    have hj_lt_R : (j : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast hj_lt_R
  have hKm_bound : 2 * Mα * (16 * Mα) ^ r * ((C ^ m : ℕ) : ℝ) ≤ K ^ m := by
    have h1 : 2 * Mα ≤ (2 * Mα) ^ m := le_self_pow₀ (by linarith) (by omega)
    have h2 : (16 * Mα) ^ r ≤ ((16 * Mα) ^ d) ^ m := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hr_lt_dm.le
    calc 2 * Mα * (16 * Mα) ^ r * ((C ^ m : ℕ) : ℝ)
        ≤ (2 * Mα) ^ m * ((16 * Mα) ^ d) ^ m * (C : ℝ) ^ m := by push_cast; gcongr
      _ = K ^ m := by rw [hK_def, mul_pow, mul_pow]; ring
  have h4Km_bound : (4 * Mα) ^ r * ((C ^ m : ℕ) : ℝ) ≤ K ^ m := by
    have h4_16 : (4 * Mα) ^ r ≤ 2 * Mα * (16 * Mα) ^ r := by
      have h4_le : (4 * Mα) ^ r ≤ (16 * Mα) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) r
      calc (4 * Mα) ^ r ≤ (16 * Mα) ^ r := h4_le
        _ = 1 * (16 * Mα) ^ r := (one_mul _).symm
        _ ≤ (2 * Mα) * (16 * Mα) ^ r := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_right h4_16 (by positivity)).trans hKm_bound
  exact thue_rat_contradiction hη hμ'_def hμ'_gt2 hδ_eta hδd_eta hMα hα_le hK_ge2 hKm_bound
    h4Km_bound hq₁_ge2 hq₂_pos_nat hm_pos hj_lt_m h2K_lt hx₁_eq hx₂_eq rfl rfl hx₁_dist
    hx₁_close hx₁_le hx₂_dist hm_eta hq₁m_le_q₂ hq₂_lt_q₁m1 hr_le_R hj_le_R hA_deg hB_deg
    hA_bd hB_bd hvan hj_ne

/- Section 5: Controls for Degree 2 and Non-Algebraic Numbers -/

/-- Positive degree-2 control: `sqrt 2` satisfies `LiouvilleWith 2`. -/
theorem o3_liouvilleWith_two_sqrt_two : LiouvilleWith 2 (Real.sqrt 2) :=
  PiTower.Round8ExpRatIrrationalityExponent.liouvilleWith_two_of_irrational irrational_sqrt_two

/-- Non-algebraic control: `liouvilleNumber 2` is non-algebraic and `LiouvilleWith mu` for all `mu`. -/
theorem o3_thue_needs_algebraic :
    ¬ IsAlgebraic ℚ (liouvilleNumber 2) ∧ ∀ μ : ℝ, LiouvilleWith μ (liouvilleNumber 2) := by
  refine ⟨fun halg => ?_, fun μ => ?_⟩
  · have htr : Transcendental ℤ (liouvilleNumber 2) := by
      simpa using transcendental_liouvilleNumber (m := 2) (by norm_num)
    exact htr (isAlgebraic_int_of_isAlgebraic_rat halg)
  · have hl : Liouville (liouvilleNumber 2) := by
      simpa using liouville_liouvilleNumber (m := 2) (by norm_num)
    exact hl.liouvilleWith μ

end

end PiTower.Staging.W15B2ThueApproximation
