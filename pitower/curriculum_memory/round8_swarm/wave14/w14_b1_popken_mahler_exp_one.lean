import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.Round8BivariateGelfondResultant

/-
# Popken-Mahler Fixed-Degree Transcendence Measure for `e` and Algebraic Independence Against `Liouville` Numbers

Formalization in Lean 4 via the composite-`m` Hermite Type-II determinant route (`Nat.Coprime m (Nat.factorial n)`):
1. Hermite Type-II polynomials `hermitePoly`, `hermiteSum`, integer matrix `hermiteMatrix`, mod-`m` diagonalization, and non-vanishing determinant (`hermiteMatrix_det_ne_zero`).
2. Analytic remainder bound via real integration by parts (`real_hermite_ibp`) and `(m - 1) factorial` coefficient bound at zero.
3. Fixed-degree transcendence measure `popken_mahler_exp_one` with exponent `n + eps` along `m_r = r * Nat.factorial n + 1`.
4. Algebraic independence `algIndep_exp_one_of_liouville` and `algIndep_exp_one_root_liouville`, plus O3 controls.
-/

namespace PiTower.Staging.W14B1PopkenMahlerExpOne

open scoped Polynomial BigOperators Matrix
open Polynomial Finset
open PiTower.Round8BivariateGelfondResultant
open PiTower.PiTowerTrdegTwo

/- ## Section 1: Hermite Type-II Matrix, Divisibility, and Mod-`m` Determinant -/

/-- Hermite auxiliary polynomial `(X - j) ^ (m - 1) * prod_{l ≠ j} (X - l) ^ m`. -/
noncomputable def hermitePoly (n m : ℕ) (j : Fin (n + 1)) : Polynomial ℤ :=
  (X - C (j.1 : ℤ)) ^ (m - 1) * ∏ l ∈ Finset.univ.erase j, (X - C (l.1 : ℤ)) ^ m

/-- Sum of iterated derivatives `sumIDeriv (hermitePoly n m j)`. -/
noncomputable def hermiteSum (n m : ℕ) (j : Fin (n + 1)) : Polynomial ℤ :=
  Polynomial.sumIDeriv (hermitePoly n m j)

/-- Diagonal entries modulo `m`: `prod_{l ≠ j} (j - l) ^ m`. -/
def hermiteDiagEntry (n m : ℕ) (j : Fin (n + 1)) : ℤ :=
  ∏ l ∈ Finset.univ.erase j, ((j.1 : ℤ) - (l.1 : ℤ)) ^ m

/-- Integer Hermite matrix with entries `hermiteSum(k) / (m - 1) factorial`. -/
noncomputable def hermiteMatrix (n m : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun j k => (hermiteSum n m j).eval (k.1 : ℤ) / ((Nat.factorial (m - 1) : ℕ) : ℤ)

private theorem hermiteSum_eval_self (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (j : Fin (n + 1)) :
    ∃ q : ℤ, (hermiteSum n m j).eval (j.1 : ℤ) =
      (Nat.factorial (m - 1) : ℤ) * (hermiteDiagEntry n m j + (m : ℤ) * q) := by
  have hm_pos : 0 < m := Nat.succ_le_iff.mp hm
  obtain ⟨gp, -, hgp⟩ := Polynomial.eval_sumIDeriv_of_pos (hermitePoly n m j) hm_pos
  have hspec := hgp (j.1 : ℤ) (p' := ∏ l ∈ Finset.univ.erase j, (X - C (l.1 : ℤ)) ^ m) rfl
  refine ⟨gp.eval (j.1 : ℤ), ?_⟩
  rw [hermiteSum, hspec]
  have hfact : Nat.factorial m = m * Nat.factorial (m - 1) :=
    (Nat.mul_factorial_pred hm_pos.ne').symm
  have heval_p' : (∏ l ∈ Finset.univ.erase j, (X - C (l.1 : ℤ)) ^ m).eval (j.1 : ℤ) =
      hermiteDiagEntry n m j := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
  rw [heval_p', nsmul_eq_mul, nsmul_eq_mul, hfact]
  push_cast
  ring

private theorem hermiteSum_eval_ne (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {j k : Fin (n + 1)} (hjk : k ≠ j) :
    ∃ q : ℤ, (hermiteSum n m j).eval (k.1 : ℤ) =
      (Nat.factorial (m - 1) : ℤ) * ((m : ℤ) * q) := by
  have hm_pos : 0 < m := Nat.succ_le_iff.mp hm
  obtain ⟨gp, -, hgp⟩ := Polynomial.aeval_sumIDeriv ℤ (hermitePoly n m j) m
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩
  have hdvd : (X - C (k.1 : ℤ)) ^ m ∣ (hermitePoly n m j).map (algebraMap ℤ ℤ) := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hk_mem) _
  have hspec := hgp (k.1 : ℤ) hdvd
  refine ⟨gp.eval (k.1 : ℤ), ?_⟩
  have hae : ∀ p : Polynomial ℤ, Polynomial.aeval (k.1 : ℤ) p = p.eval (k.1 : ℤ) := fun p => by
    simp [Polynomial.aeval_def]
  rw [hermiteSum, ← hae, hspec, nsmul_eq_mul, hae]
  have hfact : Nat.factorial m = m * Nat.factorial (m - 1) :=
    (Nat.mul_factorial_pred hm_pos.ne').symm
  rw [hfact]
  push_cast
  ring

theorem hermiteMatrix_mul_factorial (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (j k : Fin (n + 1)) :
    (Nat.factorial (m - 1) : ℤ) * hermiteMatrix n m j k = (hermiteSum n m j).eval (k.1 : ℤ) := by
  have hpos : (Nat.factorial (m - 1) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (m - 1)).ne'
  by_cases hjk : k = j
  · subst hjk
    obtain ⟨q, hq⟩ := hermiteSum_eval_self n hm k
    rw [hermiteMatrix, hq, Int.mul_ediv_cancel_left _ hpos]
  · obtain ⟨q, hq⟩ := hermiteSum_eval_ne n hm hjk
    rw [hermiteMatrix, hq, Int.mul_ediv_cancel_left _ hpos]

theorem hermiteMatrix_map_zmod (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (hermiteMatrix n m).map (fun x : ℤ => (x : ZMod m)) =
      Matrix.diagonal (fun j => (hermiteDiagEntry n m j : ZMod m)) := by
  have hfact_ne : (Nat.factorial (m - 1) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (m - 1)).ne'
  ext j k
  simp only [Matrix.map_apply, Matrix.diagonal_apply]
  by_cases hjk : j = k
  · subst hjk
    obtain ⟨q, hq⟩ := hermiteSum_eval_self n hm j
    have hmul := hermiteMatrix_mul_factorial n hm j j
    rw [hq] at hmul
    have hM : hermiteMatrix n m j j = hermiteDiagEntry n m j + (m : ℤ) * q :=
      mul_left_cancel₀ hfact_ne hmul
    simp [hM]
  · have hkj : k ≠ j := Ne.symm hjk
    obtain ⟨q, hq⟩ := hermiteSum_eval_ne n hm hkj
    have hmul := hermiteMatrix_mul_factorial n hm j k
    rw [hq] at hmul
    have hM : hermiteMatrix n m j k = (m : ℤ) * q :=
      mul_left_cancel₀ hfact_ne hmul
    simp [hM, hjk]

theorem hermiteMatrix_det_zmod (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((hermiteMatrix n m).det : ZMod m) = ∏ j : Fin (n + 1), (hermiteDiagEntry n m j : ZMod m) := by
  rw [Int.cast_det, hermiteMatrix_map_zmod n hm, Matrix.det_diagonal]

theorem hermiteMatrix_det_ne_zero (n : ℕ) {m : ℕ} (hm : 2 ≤ m)
    (hcop : Nat.Coprime m (Nat.factorial n)) : (hermiteMatrix n m).det ≠ 0 := by
  have hunit_det : IsUnit ((hermiteMatrix n m).det : ZMod m) := by
    rw [hermiteMatrix_det_zmod n (by omega)]
    refine Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ hx hy => hx.mul hy) isUnit_one ?_
    intro j _
    rw [hermiteDiagEntry, Int.cast_prod]
    refine Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ hx hy => hx.mul hy) isUnit_one ?_
    intro l hl
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    let d : ℕ := ((j.1 : ℤ) - (l.1 : ℤ)).natAbs
    have hd_pos : 0 < d := by
      rw [Int.natAbs_pos]
      intro hsub
      apply hlj
      ext
      omega
    have hd_le : d ≤ n := by
      have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      have hl_le : l.1 ≤ n := Nat.lt_succ_iff.mp l.2
      dsimp [d]
      omega
    have hdvd : d ∣ Nat.factorial n := Nat.dvd_factorial hd_pos hd_le
    have hcop_d : Nat.Coprime d m := (hcop.coprime_dvd_right hdvd).symm
    have hunit_d : IsUnit (d : ZMod m) := (ZMod.isUnit_iff_coprime d m).mpr hcop_d
    have hunit_diff : IsUnit ((((j.1 : ℤ) - (l.1 : ℤ)) : ℤ) : ZMod m) := by
      rcases Int.natAbs_eq ((j.1 : ℤ) - (l.1 : ℤ)) with hpos | hneg
      · have hcast : ((((j.1 : ℤ) - (l.1 : ℤ)) : ℤ) : ZMod m) = (d : ZMod m) := by
          rw [hpos]
          simp [d]
        rw [hcast]
        exact hunit_d
      · have hcast : ((((j.1 : ℤ) - (l.1 : ℤ)) : ℤ) : ZMod m) = -(d : ZMod m) := by
          rw [hneg]
          simp [d]
        rw [hcast]
        exact hunit_d.neg
    rw [Int.cast_pow]
    exact hunit_diff.pow m
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  intro hdet0
  rw [hdet0, Int.cast_zero] at hunit_det
  exact not_isUnit_zero hunit_det

theorem exists_hermite_row_lower_bound (n : ℕ) {m : ℕ} (hm : 2 ≤ m)
    (hcop : Nat.Coprime m (Nat.factorial n)) (R : Polynomial ℤ) (hR : R ≠ 0) (hdeg : R.natDegree ≤ n) :
    ∃ j : Fin (n + 1), (Nat.factorial (m - 1) : ℝ) ≤
      |∑ k : Fin (n + 1), (R.coeff k.1 : ℝ) * (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ)| := by
  let M := hermiteMatrix n m
  let v : Fin (n + 1) → ℤ := fun k => R.coeff k.1
  have hv_ne : M *ᵥ v ≠ 0 := by
    intro h0
    have hadj : M.adjugate *ᵥ (M *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have hcoord := congrFun hadj ⟨R.natDegree, Nat.lt_succ_of_le hdeg⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    have hdet_ne : M.det ≠ 0 := hermiteMatrix_det_ne_zero n hm hcop
    have hlead_ne : v ⟨R.natDegree, Nat.lt_succ_of_le hdeg⟩ ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hR
    exact (mul_ne_zero hdet_ne hlead_ne) hcoord
  have hex : ∃ j : Fin (n + 1), (M *ᵥ v) j ≠ 0 := Function.ne_iff.mp hv_ne
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  have h1 : (1 : ℤ) ≤ |(M *ᵥ v) j| := Int.one_le_abs hj
  have h1R : (1 : ℝ) ≤ |((M *ᵥ v) j : ℝ)| := by exact_mod_cast h1
  have hfact_pos : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m - 1)
  have hmul : (Nat.factorial (m - 1) : ℝ) ≤
      |(Nat.factorial (m - 1) : ℝ) * ((M *ᵥ v) j : ℝ)| := by
    rw [abs_mul, abs_of_pos hfact_pos]
    exact le_mul_of_one_le_right hfact_pos.le h1R
  refine hmul.trans_eq ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, v, M, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfk : ((Nat.factorial (m - 1) : ℤ) * hermiteMatrix n m j k : ℤ) =
      (hermiteSum n m j).eval (k.1 : ℤ) := hermiteMatrix_mul_factorial n (by omega) j k
  have hfkR : (Nat.factorial (m - 1) : ℝ) * (hermiteMatrix n m j k : ℝ) =
      (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ) := by exact_mod_cast hfk
  calc (Nat.factorial (m - 1) : ℝ) * ((hermiteMatrix n m j k : ℝ) * (R.coeff k.1 : ℝ))
      = (R.coeff k.1 : ℝ) * ((Nat.factorial (m - 1) : ℝ) * (hermiteMatrix n m j k : ℝ)) := by ring
    _ = (R.coeff k.1 : ℝ) * (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ) := by rw [hfkR]

/- ## Section 2: Analytic Remainder, Coefficient Bounds, and Single-`m` Lower Bound -/

private theorem natDegree_hermitePoly_le (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (j : Fin (n + 1)) :
    (hermitePoly n m j).natDegree ≤ (n + 1) * m - 1 := by
  rw [hermitePoly]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : ((X - C (j.1 : ℤ)) ^ (m - 1)).natDegree ≤ m - 1 :=
    Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
  have h2 : (∏ l ∈ Finset.univ.erase j, (X - C (l.1 : ℤ)) ^ m).natDegree ≤ n * m := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ l ∈ Finset.univ.erase j, ((X - C (l.1 : ℤ)) ^ m).natDegree
        ≤ ∑ _l ∈ Finset.univ.erase j, m := by
          refine Finset.sum_le_sum fun l _ => ?_
          exact Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
      _ = n * m := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hmul : (n + 1) * m = m + n * m := by ring
  omega

private theorem polyLen_hermitePoly_le (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (j : Fin (n + 1)) :
    polyLen (hermitePoly n m j) ≤ ((n + 1) ^ (n + 1)) ^ m := by
  have hlin : ∀ l : Fin (n + 1), polyLen (X - C (l.1 : ℤ)) ≤ n + 1 := fun l => by
    have hsub : X - C (l.1 : ℤ) = C 1 * X ^ 1 + C (-(l.1 : ℤ)) := by
      rw [C_1, one_mul, pow_one, map_neg, sub_eq_add_neg]
    rw [hsub]
    refine (polyLen_add_le _ _).trans ?_
    rw [polyLen_C_mul_X_pow, polyLen_C]
    have hl : l.1 ≤ n := Nat.lt_succ_iff.mp l.2
    simp only [Int.natAbs_one, Int.natAbs_neg, Int.natAbs_natCast]; omega
  rw [hermitePoly]
  refine (polyLen_mul_le _ _).trans ?_
  have h1 : polyLen ((X - C (j.1 : ℤ)) ^ (m - 1)) ≤ (n + 1) ^ (m - 1) :=
    (polyLen_pow_le _ _).trans (Nat.pow_le_pow_left (hlin j) (m - 1))
  have h2 : polyLen (∏ l ∈ Finset.univ.erase j, (X - C (l.1 : ℤ)) ^ m) ≤ (n + 1) ^ (n * m) := by
    refine (polyLen_prod_le _ _).trans ?_
    calc ∏ l ∈ Finset.univ.erase j, polyLen ((X - C (l.1 : ℤ)) ^ m)
        ≤ ∏ _l ∈ Finset.univ.erase j, (n + 1) ^ m := Finset.prod_le_prod fun l _ =>
          (polyLen_pow_le _ _).trans (Nat.pow_le_pow_left (hlin l) m)
      _ = (n + 1) ^ (n * m) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ j), ← pow_mul, mul_comm m n]
  calc polyLen ((X - C (j.1 : ℤ)) ^ (m - 1)) * polyLen (∏ l ∈ Finset.univ.erase j, (X - C (l.1 : ℤ)) ^ m)
      ≤ (n + 1) ^ (m - 1) * (n + 1) ^ (n * m) := Nat.mul_le_mul h1 h2
    _ = (n + 1) ^ ((m - 1) + n * m) := by rw [← pow_add]
    _ ≤ (n + 1) ^ ((n + 1) * m) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hmul : (n + 1) * m = m + n * m := by ring
        omega
    _ = ((n + 1) ^ (n + 1)) ^ m := by rw [pow_mul]

private theorem factorial_add_le (a k : ℕ) :
    Nat.factorial (a + k) ≤ Nat.factorial a * (a + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ]
    have hmul : Nat.factorial (a + k) ≤ Nat.factorial a * (a + (k + 1)) ^ k :=
      ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
    calc (a + k + 1) * Nat.factorial (a + k)
        ≤ (a + (k + 1)) * (Nat.factorial a * (a + (k + 1)) ^ k) := Nat.mul_le_mul (by omega) hmul
      _ = Nat.factorial a * (a + (k + 1)) ^ (k + 1) := by rw [pow_succ']; ring

private theorem pow_sub_le_factorial (A k : ℕ) : A ^ (k - A) ≤ Nat.factorial k := by
  by_cases hk : k ≤ A
  · rw [Nat.sub_eq_zero_of_le hk, pow_zero]; exact Nat.factorial_pos k
  · have hk' : A ≤ k := Nat.le_of_not_ge hk
    clear hk; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk'; clear hk'
    rw [add_tsub_cancel_left]
    induction t with
    | zero => exact Nat.factorial_pos A
    | succ t ih => rw [← add_assoc, Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul (by omega) ih

private theorem pow_self_le_six_pow_mul_factorial_pred {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ m ≤ (6 : ℝ) ^ m * (Nat.factorial (m - 1) : ℝ) := by
  have hterm : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (m : ℝ) :=
    (Finset.single_le_sum (f := fun i : ℕ => (m : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hmul : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (Nat.factorial m : ℝ) := (div_le_iff₀ hfact_pos).mp hterm
  have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [show (m : ℝ) = (m : ℝ) * 1 from (mul_one _).symm, Real.exp_nat_mul]
  have he_le3 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2) (n := m)).le
  have hfact : Nat.factorial m = m * Nat.factorial (m - 1) := (Nat.mul_factorial_pred (by omega)).symm
  rw [hfact, Nat.cast_mul, hexp_m] at hmul
  calc (m : ℝ) ^ m ≤ ((Real.exp 1) ^ m * (m : ℝ)) * (Nat.factorial (m - 1) : ℝ) := by linarith
    _ ≤ ((3 : ℝ) ^ m * (2 : ℝ) ^ m) * (Nat.factorial (m - 1) : ℝ) := by gcongr
    _ = (6 : ℝ) ^ m * (Nat.factorial (m - 1) : ℝ) := by rw [← mul_pow]; norm_num

/-- Explicit constant `hermiteC1 n` for the analytic remainder bound. -/
noncomputable def hermiteC1 (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1) * (n : ℝ) * Real.exp (n : ℝ) * ((n : ℝ) ^ (n + 1))

/-- Explicit constant `hermiteC2 n` for the zero-evaluation bound. -/
noncomputable def hermiteC2 (n : ℕ) : ℝ :=
  (6 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 * n + 1)

private theorem real_hermite_ibp (p : Polynomial ℝ) (s : ℝ) :
    Real.exp s * p.sumIDeriv.eval 0 - p.sumIDeriv.eval s =
      Real.exp s * (s * ∫ x in (0 : ℝ)..1, Real.exp (-(x * s)) * p.eval (x * s)) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun x : ℝ => -(Real.exp (-(x * s)) * p.sumIDeriv.eval (x * s)))
        (s * (Real.exp (-(x * s)) * p.eval (x * s))) x := by
    intro x
    have h0 : HasDerivAt (fun x : ℝ => x * s) s x := by
      simpa using (hasDerivAt_id' x).mul_const s
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(x * s)))
        (Real.exp (-(x * s)) * (-s)) x := h0.neg.exp
    have h2 : HasDerivAt (fun x : ℝ => p.sumIDeriv.eval (x * s))
        (p.sumIDeriv.derivative.eval (x * s) * s) x := by
      simpa only [Function.comp_def] using (p.sumIDeriv.hasDerivAt (x * s)).comp x h0
    have hmul := (h1.mul h2).fun_neg
    convert hmul using 1
    nth_rw 1 [Polynomial.sumIDeriv_eq_self_add p]
    simp only [Polynomial.eval_add]
    ring
  have hint : s * ∫ x in (0 : ℝ)..1, Real.exp (-(x * s)) * p.eval (x * s) =
      -(Real.exp (-s) * p.sumIDeriv.eval s) + p.sumIDeriv.eval 0 := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hderiv x) (ContinuousOn.intervalIntegrable (by fun_prop))]
    simp
  rw [hint, mul_add, mul_neg, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_ne_zero s)]
  ring

private theorem abs_hermite_remainder_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (j k : Fin (n + 1)) :
    |(((hermiteSum n m j).eval 0 : ℤ) : ℝ) * (Real.exp 1) ^ k.1 -
        (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ)| ≤
      (n : ℝ) * Real.exp (n : ℝ) * (((n : ℝ) ^ (n + 1)) ^ m) := by
  let fR : Polynomial ℝ := (hermitePoly n m j).map (Int.castRingHom ℝ)
  let s : ℝ := (k.1 : ℝ)
  have hsum_map : fR.sumIDeriv = (hermiteSum n m j).map (Int.castRingHom ℝ) :=
    Polynomial.sumIDeriv_map _ _
  have heval0 : fR.sumIDeriv.eval 0 = (((hermiteSum n m j).eval 0 : ℤ) : ℝ) := by
    rw [hsum_map, Polynomial.eval_zero_map]; simp
  have hevalk : fR.sumIDeriv.eval s = (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ) := by
    rw [hsum_map]; simp [s, Polynomial.eval_map]
  have hexp_k : Real.exp s = (Real.exp 1) ^ k.1 := by
    rw [show s = (k.1 : ℝ) * 1 from (mul_one _).symm, Real.exp_nat_mul]
  have hid : (((hermiteSum n m j).eval 0 : ℤ) : ℝ) * (Real.exp 1) ^ k.1 -
      (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ) =
      Real.exp s * (s * ∫ x in (0 : ℝ)..1, Real.exp (-(x * s)) * fR.eval (x * s)) := by
    rw [← real_hermite_ibp fR s, heval0, hevalk, hexp_k, mul_comm (Real.exp 1 ^ k.1)]
  rw [hid, abs_mul, abs_mul, abs_of_pos (Real.exp_pos s)]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_le_n : (k.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.2
  have hexp_s : Real.exp s ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr hk_le_n
  have hs_abs : |s| ≤ (n : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hk_le_n
  have hint : |∫ x in (0 : ℝ)..1, Real.exp (-(x * s)) * fR.eval (x * s)| ≤ ((n : ℝ) ^ (n + 1)) ^ m := by
    have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
        ‖Real.exp (-(x * s)) * fR.eval (x * s)‖ ≤ ((n : ℝ) ^ (n + 1)) ^ m := by
      intro x hx; rw [Set.uIoc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs, abs_mul]
      have hexp_neg : |Real.exp (-(x * s))| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hx.1.le, Nat.cast_nonneg (α := ℝ) k.1])
      have hlin_bd : ∀ l : Fin (n + 1), |x * s - (l.1 : ℝ)| ≤ (n : ℝ) := fun l => by
        have hxs0 : 0 ≤ x * s := mul_nonneg hx.1.le (Nat.cast_nonneg _)
        have htn : x * s ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg _)).trans (by simpa [s] using hk_le_n)
        have hl0 : (0 : ℝ) ≤ (l.1 : ℝ) := Nat.cast_nonneg _
        have hln : (l.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp l.2
        rw [abs_le]; constructor <;> linarith
      have hfR_eval : fR.eval (x * s) = (x * s - (j.1 : ℝ)) ^ (m - 1) *
          ∏ l ∈ Finset.univ.erase j, (x * s - (l.1 : ℝ)) ^ m := by
        dsimp only [fR]
        rw [hermitePoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod]
        simp [Polynomial.eval_sub]
      have hfR_bd : |fR.eval (x * s)| ≤ ((n : ℝ) ^ (n + 1)) ^ m := by
        rw [hfR_eval, abs_mul, abs_pow, abs_prod]
        have h1 : |x * s - (j.1 : ℝ)| ^ (m - 1) ≤ (n : ℝ) ^ (m - 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (hlin_bd j) _
        have h2 : ∏ l ∈ Finset.univ.erase j, |(x * s - (l.1 : ℝ)) ^ m| ≤ (n : ℝ) ^ (n * m) := by
          calc ∏ l ∈ Finset.univ.erase j, |(x * s - (l.1 : ℝ)) ^ m|
              ≤ ∏ _l ∈ Finset.univ.erase j, (n : ℝ) ^ m :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => by
                  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hlin_bd l) m
            _ = (n : ℝ) ^ (n * m) := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ j), ← pow_mul, mul_comm m n]
        calc |x * s - (j.1 : ℝ)| ^ (m - 1) * ∏ l ∈ Finset.univ.erase j, |(x * s - (l.1 : ℝ)) ^ m|
            ≤ (n : ℝ) ^ (m - 1) * (n : ℝ) ^ (n * m) := by gcongr
          _ = (n : ℝ) ^ ((m - 1) + n * m) := by rw [← pow_add]
          _ ≤ (n : ℝ) ^ ((n + 1) * m) := by
              refine pow_le_pow_right₀ hn_ge1 ?_
              have hmul : (n + 1) * m = m + n * m := by ring
              rw [hmul]; omega
          _ = ((n : ℝ) ^ (n + 1)) ^ m := by rw [pow_mul]
      calc |Real.exp (-(x * s))| * |fR.eval (x * s)| ≤ 1 * ((n : ℝ) ^ (n + 1)) ^ m := by gcongr
        _ = ((n : ℝ) ^ (n + 1)) ^ m := one_mul _
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc Real.exp s * (|s| * |∫ x in (0 : ℝ)..1, Real.exp (-(x * s)) * fR.eval (x * s)|)
      ≤ Real.exp (n : ℝ) * ((n : ℝ) * ((n : ℝ) ^ (n + 1)) ^ m) := by gcongr
    _ = (n : ℝ) * Real.exp (n : ℝ) * (((n : ℝ) ^ (n + 1)) ^ m) := by ring

private theorem abs_hermiteSum_eval_zero_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (j : Fin (n + 1)) :
    |(((hermiteSum n m j).eval 0 : ℤ) : ℝ)| ≤
      (hermiteC2 n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ (n + 1) := by
  let f := hermitePoly n m j
  have hdeg_le : f.natDegree ≤ (n + 1) * m - 1 := natDegree_hermitePoly_le n hm j
  have hm_pos : 1 ≤ (n + 1) * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt_nm : f.natDegree < (n + 1) * m := by omega
  have hsum : hermiteSum n m j = ∑ i ∈ Finset.range ((n + 1) * m), Polynomial.derivative^[i] f :=
    Polynomial.sumIDeriv_apply_of_lt hlt_nm
  have heval0 : (hermiteSum n m j).eval 0 =
      ∑ i ∈ Finset.range ((n + 1) * m), (Nat.factorial i : ℤ) * f.coeff i := by
    rw [hsum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  have hnat_bd : ((hermiteSum n m j).eval 0).natAbs ≤
      Nat.factorial ((n + 1) * m - 1) * polyLen f := by
    rw [heval0]
    refine (Int.natAbs_sum_le _ _).trans ?_
    have hsupp : f.support ⊆ Finset.range ((n + 1) * m) := by
      intro i hi
      exact Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt hlt_nm)
    rw [polyLen_eq_sum_of_support_subset f hsupp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hi_le : i ≤ (n + 1) * m - 1 := by
      have hi' := Finset.mem_range.mp hi
      omega
    exact Nat.mul_le_mul_right _ (Nat.factorial_le hi_le)
  have hfact_split : Nat.factorial ((n + 1) * m - 1) ≤
      Nat.factorial (m - 1) * ((n + 1) * m) ^ (n * m) := by
    have heq : (n + 1) * m - 1 = (m - 1) + n * m := by
      have hmul : (n + 1) * m = m + n * m := by ring
      omega
    rw [heq]
    refine (factorial_add_le (m - 1) (n * m)).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hnat_full : ((hermiteSum n m j).eval 0).natAbs ≤
      Nat.factorial (m - 1) * ((n + 1) * m) ^ (n * m) * ((n + 1) ^ (n + 1)) ^ m :=
    hnat_bd.trans (Nat.mul_le_mul hfact_split (polyLen_hermitePoly_le n hm j))
  have hR_full : |(((hermiteSum n m j).eval 0 : ℤ) : ℝ)| ≤
      (Nat.factorial (m - 1) : ℝ) * (((n : ℝ) + 1) * (m : ℝ)) ^ (n * m) *
        (((n : ℝ) + 1) ^ (n + 1)) ^ m := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hnat_full
  have hm_pow : ((m : ℝ) ^ m) ^ n ≤ ((6 : ℝ) ^ n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ n := by
    calc ((m : ℝ) ^ m) ^ n
        ≤ ((6 : ℝ) ^ m * (Nat.factorial (m - 1) : ℝ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (pow_self_le_six_pow_mul_factorial_pred hm) n
      _ = ((6 : ℝ) ^ m) ^ n * (Nat.factorial (m - 1) : ℝ) ^ n := mul_pow _ _ _
      _ = ((6 : ℝ) ^ n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ n := by
          rw [← pow_mul, ← pow_mul, mul_comm m n]
  calc |(((hermiteSum n m j).eval 0 : ℤ) : ℝ)|
      ≤ (Nat.factorial (m - 1) : ℝ) * (((n : ℝ) + 1) * (m : ℝ)) ^ (n * m) *
          (((n : ℝ) + 1) ^ (n + 1)) ^ m := hR_full
    _ = (Nat.factorial (m - 1) : ℝ) * (((n : ℝ) + 1) ^ n) ^ m *
          ((m : ℝ) ^ m) ^ n * (((n : ℝ) + 1) ^ (n + 1)) ^ m := by
        rw [mul_pow, pow_mul, pow_mul, show ((m : ℝ) ^ n) ^ m = ((m : ℝ) ^ m) ^ n by
          rw [← pow_mul, ← pow_mul, mul_comm n m]]
        ring
    _ ≤ (Nat.factorial (m - 1) : ℝ) * (((n : ℝ) + 1) ^ n) ^ m *
          (((6 : ℝ) ^ n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ n) *
          (((n : ℝ) + 1) ^ (n + 1)) ^ m := by
        gcongr
    _ = ((6 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 * n + 1)) ^ m *
          (Nat.factorial (m - 1) : ℝ) ^ (n + 1) := by
        have hnp : ((n : ℝ) + 1) ^ (2 * n + 1) =
            ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ (n + 1) := by
          rw [← pow_add]
          ring_nf
        rw [hnp, mul_pow, mul_pow, pow_succ]
        ring
    _ = (hermiteC2 n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ (n + 1) := by
        rw [hermiteC2]

private theorem abs_aeval_exp_one_ge_of_m {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hcop : Nat.Coprime m (Nat.factorial n)) (R : Polynomial ℤ) (hR : R ≠ 0) (hdeg : R.natDegree ≤ n)
    (hthr : (polyNorm R : ℝ) * (hermiteC1 n) ^ m ≤ (Nat.factorial (m - 1) : ℝ)) :
    (2 * (hermiteC2 n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ n)⁻¹ ≤
      |Polynomial.aeval (Real.exp 1) R| := by
  obtain ⟨j, hj⟩ := exists_hermite_row_lower_bound n hm hcop R hR hdeg
  let F0 : ℝ := (((hermiteSum n m j).eval 0 : ℤ) : ℝ)
  have hR_eval : Polynomial.aeval (Real.exp 1) R =
      ∑ k : Fin (n + 1), (R.coeff k.1 : ℝ) * (Real.exp 1) ^ k.1 := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hdiff_sum : F0 * Polynomial.aeval (Real.exp 1) R -
      ∑ k : Fin (n + 1), (R.coeff k.1 : ℝ) * (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ) =
      ∑ k : Fin (n + 1), (R.coeff k.1 : ℝ) *
        (F0 * (Real.exp 1) ^ k.1 - (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ)) := by
    rw [hR_eval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp1 : (1 : ℝ) ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
  have h2n1 : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) * (n : ℝ) := by nlinarith
  have hbase_ge1 : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) * (n : ℝ) * Real.exp (n : ℝ) :=
    one_le_mul_of_one_le_of_one_le h2n1 hexp1
  have hC1_bound : 2 * ((n : ℝ) + 1) * (n : ℝ) * Real.exp (n : ℝ) * ((n : ℝ) ^ (n + 1)) ^ m ≤
      (hermiteC1 n) ^ m := by
    rw [hermiteC1, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hbase_ge1 (by omega : m ≠ 0)) (by positivity)
  have hdiff_bd : |F0 * Polynomial.aeval (Real.exp 1) R -
      ∑ k : Fin (n + 1), (R.coeff k.1 : ℝ) * (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ)| ≤
      (Nat.factorial (m - 1) : ℝ) / 2 := by
    rw [hdiff_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin (n + 1), |(R.coeff k.1 : ℝ) *
          (F0 * (Real.exp 1) ^ k.1 - (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ))|
        ≤ ∑ _k : Fin (n + 1), (polyNorm R : ℝ) *
            ((n : ℝ) * Real.exp (n : ℝ) * (((n : ℝ) ^ (n + 1)) ^ m)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have hc : |(R.coeff k.1 : ℝ)| ≤ (polyNorm R : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact_mod_cast natAbs_coeff_le_polyNorm R k.1
          exact mul_le_mul hc (abs_hermite_remainder_le hn (by omega) j k)
            (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (polyNorm R : ℝ) * (((n : ℝ) + 1) * (n : ℝ) * Real.exp (n : ℝ) *
            (((n : ℝ) ^ (n + 1)) ^ m)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (polyNorm R : ℝ) * ((hermiteC1 n) ^ m / 2) := by
          gcongr
          linarith
      _ = ((polyNorm R : ℝ) * (hermiteC1 n) ^ m) / 2 := by ring
      _ ≤ (Nat.factorial (m - 1) : ℝ) / 2 := by linarith
  have htri : |∑ k : Fin (n + 1), (R.coeff k.1 : ℝ) *
        (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ)| -
      |F0 * Polynomial.aeval (Real.exp 1) R| ≤
      |F0 * Polynomial.aeval (Real.exp 1) R -
        ∑ k : Fin (n + 1), (R.coeff k.1 : ℝ) * (((hermiteSum n m j).eval (k.1 : ℤ) : ℤ) : ℝ)| := by
    rw [abs_sub_comm (F0 * Polynomial.aeval (Real.exp 1) R)]
    exact abs_sub_abs_le_abs_sub _ _
  have hF0_prod : (Nat.factorial (m - 1) : ℝ) / 2 ≤ |F0| * |Polynomial.aeval (Real.exp 1) R| := by
    rw [← abs_mul]
    linarith
  have hF0_bd : |F0| ≤ (hermiteC2 n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ (n + 1) :=
    abs_hermiteSum_eval_zero_le hn (by omega) j
  have hstep : (Nat.factorial (m - 1) : ℝ) / 2 ≤
      ((hermiteC2 n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ (n + 1)) *
        |Polynomial.aeval (Real.exp 1) R| :=
    hF0_prod.trans (mul_le_mul_of_nonneg_right hF0_bd (abs_nonneg _))
  have hfact_pos : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m - 1)
  have hcancel : (Nat.factorial (m - 1) : ℝ) ≤
      (Nat.factorial (m - 1) : ℝ) *
        ((2 * (hermiteC2 n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ n) *
          |Polynomial.aeval (Real.exp 1) R|) := by
    rw [pow_succ'] at hstep
    linarith
  have hdiv1 : 1 ≤ (2 * (hermiteC2 n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ n) *
      |Polynomial.aeval (Real.exp 1) R| :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hcancel) hfact_pos
  have hC2_pos : 0 < hermiteC2 n := by rw [hermiteC2]; positivity
  have hden_pos : 0 < 2 * (hermiteC2 n) ^ m * (Nat.factorial (m - 1) : ℝ) ^ n := by positivity
  rw [← one_div, div_le_iff₀ hden_pos]
  linarith

/- ## Section 3: Popken-Mahler Fixed-Degree Transcendence Measure for `e` -/

/-- Fixed-degree transcendence measure for `Real.exp 1` with exponent `n + eps`. -/
theorem popken_mahler_exp_one :
    ∀ n ≥ 1, ∀ ε > 0, ∃ c > 0, ∀ R : Polynomial ℤ, R ≠ 0 → R.natDegree ≤ n →
      c * (polyNorm R : ℝ) ^ (-((n : ℝ) + ε)) ≤ |Polynomial.aeval (Real.exp 1) R| := by
  classical
  intro n hn ε hε
  let D : ℕ := Nat.factorial n
  have hD_pos : 1 ≤ D := Nat.factorial_pos n
  let C1 : ℝ := hermiteC1 n; let C2 : ℝ := hermiteC2 n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp1 : (1 : ℝ) ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
  have hC1_ge2 : (2 : ℝ) ≤ C1 := by
    have h2 : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) * (n : ℝ) := by nlinarith
    have h3 : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) * (n : ℝ) * Real.exp (n : ℝ) := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ _ := mul_le_mul h2 hexp1 zero_le_one (by positivity)
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (n + 1) := one_le_pow₀ hn1
    dsimp [C1, hermiteC1]
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ _ := mul_le_mul h3 hpow1 zero_le_one (by positivity)
  have hC2_ge6 : (6 : ℝ) ≤ C2 := by
    have h6n : (6 : ℝ) ≤ (6 : ℝ) ^ n := by
      simpa using le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 6) (by omega : n ≠ 0)
    have hnpow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * n + 1) := one_le_pow₀ (by linarith)
    dsimp [C2, hermiteC2]
    calc (6 : ℝ) = 6 * 1 := by ring
      _ ≤ _ := mul_le_mul h6n hnpow zero_le_one (by positivity)
  let G : ℕ := Nat.ceil (2 * C2 ^ 2 * C1 ^ n * (C1 * (2 : ℝ) ^ D) ^ n) + 2
  have hG_ge2 : 2 ≤ G := by dsimp [G]; omega
  have hG_bound : 2 * C2 ^ 2 * C1 ^ n * (C1 * (2 : ℝ) ^ D) ^ n ≤ (G : ℝ) := by
    dsimp [G]
    push_cast
    linarith [Nat.le_ceil (2 * C2 ^ 2 * C1 ^ n * (C1 * (2 : ℝ) ^ D) ^ n)]
  let q : ℕ := Nat.ceil (1 / ε) + 1
  have hq_pos : 1 ≤ q := by dsimp [q]; omega
  have h_inv_q : (1 : ℝ) / (q : ℝ) ≤ ε := by
    have hq_ge : 1 / ε ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [q]; omega : Nat.ceil _ ≤ q))
    rw [div_le_iff₀ (by exact_mod_cast hq_pos)]
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (q : ℝ) := mul_le_mul_of_nonneg_left hq_ge hε.le
  let C1_nat : ℕ := Nat.ceil C1 + 1
  have hC1_nat_pos : 1 ≤ C1_nat := by dsimp [C1_nat]; omega
  have hC1_le_nat : C1 ≤ (C1_nat : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [C1_nat]; omega : Nat.ceil _ ≤ C1_nat))
  let M_base : ℕ := G ^ (2 * q) * C1_nat ^ 2
  have hM_base_pos : 1 ≤ M_base := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hC1_nat_pos)
  let A : ℕ := M_base ^ 2
  let r₀ : ℕ := 2 * A + 2
  have hr₀_ge2 : 2 ≤ r₀ := by dsimp [r₀]; omega
  let c₀ : ℝ := (2 * C2 ^ (r₀ * D + 1) * (Nat.factorial (r₀ * D) : ℝ) ^ n)⁻¹
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    have : 0 < C2 := by linarith
    positivity
  have hc₀_le1 : c₀ ≤ 1 := by
    dsimp [c₀]
    have hden_ge1 : (1 : ℝ) ≤ 2 * C2 ^ (r₀ * D + 1) * (Nat.factorial (r₀ * D) : ℝ) ^ n := by
      have hC2p : (1 : ℝ) ≤ C2 ^ (r₀ * D + 1) := one_le_pow₀ (by linarith)
      have hfp : (1 : ℝ) ≤ (Nat.factorial (r₀ * D) : ℝ) ^ n :=
        one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (r₀ * D))
      nlinarith [mul_le_mul hC2p hfp zero_le_one (by positivity)]
    rw [← one_div, div_le_one (by linarith)]; exact hden_ge1
  refine ⟨c₀, hc₀_pos, fun R hR hdeg => ?_⟩
  let H : ℝ := (polyNorm R : ℝ)
  have hH1 : (1 : ℝ) ≤ H := by dsimp [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR
  have hH_pos : 0 < H := by linarith
  have hex : ∃ r : ℕ, r₀ ≤ r ∧ H * C1 ^ (r * D + 1) ≤ (Nat.factorial (r * D) : ℝ) := by
    let H_nat : ℕ := Nat.ceil H + 1
    have hH_nat_pos : 1 ≤ H_nat := by dsimp [H_nat]; omega
    have hH_le_nat : H ≤ (H_nat : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [H_nat]; omega : Nat.ceil _ ≤ H_nat))
    let B_H : ℕ := H_nat * C1_nat ^ 2
    have hB_H_pos : 1 ≤ B_H := Nat.mul_pos hH_nat_pos (Nat.pow_pos hC1_nat_pos)
    let A_H : ℕ := B_H ^ 2; let r_big : ℕ := 2 * A_H + r₀; let k_big : ℕ := r_big * D
    have hr_big_ge : r₀ ≤ r_big := by dsimp [r_big]; omega
    have hk_big_ge1 : 1 ≤ k_big := Nat.mul_pos (by dsimp [r_big]; omega) hD_pos
    have hk_big_ge2A : 2 * A_H ≤ k_big :=
      (by dsimp [r_big]; omega : 2 * A_H ≤ r_big).trans
        (by simpa using Nat.mul_le_mul_left r_big hD_pos)
    have hnat_big : H_nat * C1_nat ^ (k_big + 1) ≤ Nat.factorial k_big := by
      have hpow1 : C1_nat ^ (k_big + 1) ≤ C1_nat ^ (2 * k_big) :=
        Nat.pow_le_pow_right hC1_nat_pos (by omega)
      have hpow2 : H_nat * C1_nat ^ (2 * k_big) ≤ B_H ^ k_big := by
        have hHpow : H_nat ≤ H_nat ^ k_big := le_self_pow₀ hH_nat_pos (by omega : k_big ≠ 0)
        calc H_nat * C1_nat ^ (2 * k_big) ≤ H_nat ^ k_big * C1_nat ^ (2 * k_big) :=
              Nat.mul_le_mul_right _ hHpow
          _ = B_H ^ k_big := by dsimp [B_H]; rw [mul_pow, ← pow_mul C1_nat 2 k_big, mul_comm 2 k_big]
      have hpow3 : B_H ^ k_big ≤ A_H ^ (k_big - A_H) := by
        calc B_H ^ k_big ≤ B_H ^ (2 * (k_big - A_H)) := Nat.pow_le_pow_right hB_H_pos (by omega)
          _ = A_H ^ (k_big - A_H) := by rw [pow_mul]
      exact (Nat.mul_le_mul_left _ hpow1).trans (hpow2.trans (hpow3.trans (pow_sub_le_factorial A_H k_big)))
    refine ⟨r_big, hr_big_ge, ?_⟩
    have hR_big : (H_nat : ℝ) * (C1_nat : ℝ) ^ (k_big + 1) ≤ (Nat.factorial k_big : ℝ) := by
      exact_mod_cast hnat_big
    exact (by gcongr : H * C1 ^ (k_big + 1) ≤ (H_nat : ℝ) * (C1_nat : ℝ) ^ (k_big + 1)).trans hR_big
  let r : ℕ := Nat.find hex
  have hr_spec : r₀ ≤ r ∧ H * C1 ^ (r * D + 1) ≤ (Nat.factorial (r * D) : ℝ) := Nat.find_spec hex
  have hr_ge : r₀ ≤ r := hr_spec.1
  have hthr : H * C1 ^ (r * D + 1) ≤ (Nat.factorial (r * D) : ℝ) := hr_spec.2
  let k : ℕ := r * D
  let m : ℕ := k + 1
  have hm_ge2 : 2 ≤ m := by
    have hk_ge2 : 2 ≤ k := by
      calc 2 ≤ r₀ := hr₀_ge2
        _ ≤ r := hr_ge
        _ = r * 1 := (mul_one _).symm
        _ ≤ r * D := Nat.mul_le_mul_left r hD_pos
    dsimp [m]
    omega
  have hm_sub : m - 1 = k := Nat.add_sub_cancel k 1
  have hcop : Nat.Coprime m D := by
    dsimp [m, k]
    exact (Nat.coprime_mul_right_add_left 1 D r).mpr (Nat.coprime_one_left D)
  have hsingle := abs_aeval_exp_one_ge_of_m hn hm_ge2 hcop R hR hdeg (by simpa [m, k, hm_sub, H] using hthr)
  rw [hm_sub] at hsingle
  rcases eq_or_lt_of_le hr_ge with hr_eq | hr_gt
  · have hrpow_le1 : H ^ (-((n : ℝ) + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hH1 (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    calc c₀ * H ^ (-((n : ℝ) + ε))
        ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hrpow_le1 hc₀_pos.le
      _ = c₀ := mul_one _
      _ = (2 * C2 ^ (r₀ * D + 1) * (Nat.factorial (r₀ * D) : ℝ) ^ n)⁻¹ := rfl
      _ = (2 * C2 ^ m * (Nat.factorial k : ℝ) ^ n)⁻¹ := by
          dsimp [m, k, C2]
          rw [hr_eq]
      _ ≤ |Polynomial.aeval (Real.exp 1) R| := hsingle
  · have hr_pred_lt : r - 1 < r := Nat.sub_lt (by omega) one_pos
    have hnot := Nat.find_min hex hr_pred_lt
    have hr_pred_ge : r₀ ≤ r - 1 := by omega
    have hfail : (Nat.factorial ((r - 1) * D) : ℝ) < H * C1 ^ ((r - 1) * D + 1) := by
      by_contra hle
      push Not at hle
      exact hnot ⟨hr_pred_ge, hle⟩
    let k' : ℕ := (r - 1) * D; let m' : ℕ := k' + 1
    have hk_eq : k = k' + D := by
      have hr1 : r = (r - 1) + 1 := by omega
      dsimp [k, k']; conv_lhs => rw [hr1]; rw [add_mul, one_mul]
    have hk'_ge2A : 2 * A ≤ k' :=
      (by dsimp [r₀]; omega : 2 * A ≤ r₀).trans <|
        hr_pred_ge.trans (by simpa using Nat.mul_le_mul_left (r - 1) hD_pos)
    have hk'_ge2 : 2 ≤ k' :=
      hr₀_ge2.trans <| hr_pred_ge.trans (by simpa using Nat.mul_le_mul_left (r - 1) hD_pos)
    have hk_le_2k' : k ≤ 2 * k' := by
      have hDk' : D ≤ k' := by simpa using Nat.mul_le_mul_right D (by omega : 1 ≤ r - 1)
      omega
    have hm'_le_2k' : m' ≤ 2 * k' := by dsimp [m']; omega
    have hfact_step : Nat.factorial k ≤ Nat.factorial k' * (2 ^ D) ^ k := by
      conv_lhs => rw [hk_eq]
      refine (factorial_add_le k' D).trans ?_
      have hk_pow : k' + D ≤ 2 ^ k := by rw [← hk_eq]; exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      have hpowD : (k' + D) ^ D ≤ (2 ^ D) ^ k :=
        (Nat.pow_le_pow_left hk_pow D).trans_eq (by rw [← pow_mul, ← pow_mul, mul_comm k D])
      exact Nat.mul_le_mul_left _ hpowD
    have hfact_R : (Nat.factorial k : ℝ) ≤ H * C1 * (C1 * (2 : ℝ) ^ D) ^ k := by
      have h1 : (Nat.factorial k : ℝ) ≤ (Nat.factorial k' : ℝ) * ((2 : ℝ) ^ D) ^ k := by exact_mod_cast hfact_step
      have hC1_pow : C1 ^ k' ≤ C1 ^ k := pow_le_pow_right₀ (by linarith) (by omega)
      calc (Nat.factorial k : ℝ) ≤ (Nat.factorial k' : ℝ) * ((2 : ℝ) ^ D) ^ k := h1
        _ ≤ (H * C1 ^ (k' + 1)) * ((2 : ℝ) ^ D) ^ k := by gcongr
        _ = H * C1 * C1 ^ k' * ((2 : ℝ) ^ D) ^ k := by rw [pow_succ]; ring
        _ ≤ H * C1 * C1 ^ k * ((2 : ℝ) ^ D) ^ k := by gcongr
        _ = H * C1 * (C1 * (2 : ℝ) ^ D) ^ k := by rw [mul_pow]; ring
    have hden_G : 2 * C2 ^ m * (Nat.factorial k : ℝ) ^ n ≤ H ^ n * (G : ℝ) ^ k := by
      have h1 : (Nat.factorial k : ℝ) ^ n ≤ H ^ n * C1 ^ n * ((C1 * (2 : ℝ) ^ D) ^ n) ^ k := by
        calc (Nat.factorial k : ℝ) ^ n ≤ (H * C1 * (C1 * (2 : ℝ) ^ D) ^ k) ^ n :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hfact_R n
          _ = H ^ n * C1 ^ n * ((C1 * (2 : ℝ) ^ D) ^ n) ^ k := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k n]
      have hcoeff_le_pow : 2 * C2 * C1 ^ n ≤ (2 * C2 * C1 ^ n) ^ k := by
        have hC1p : (1 : ℝ) ≤ C1 ^ n := one_le_pow₀ (by linarith)
        exact le_self_pow₀ (by nlinarith [mul_le_mul (by linarith : (1 : ℝ) ≤ C2) hC1p zero_le_one (by positivity)])
          (by omega)
      calc 2 * C2 ^ m * (Nat.factorial k : ℝ) ^ n
          = (2 * C2) * C2 ^ k * (Nat.factorial k : ℝ) ^ n := by dsimp [m]; rw [pow_succ]; ring
        _ ≤ (2 * C2) * C2 ^ k * (H ^ n * C1 ^ n * ((C1 * (2 : ℝ) ^ D) ^ n) ^ k) := by gcongr
        _ = H ^ n * ((2 * C2 * C1 ^ n) * (C2 ^ k * ((C1 * (2 : ℝ) ^ D) ^ n) ^ k)) := by ring
        _ ≤ H ^ n * ((2 * C2 * C1 ^ n) ^ k * (C2 ^ k * ((C1 * (2 : ℝ) ^ D) ^ n) ^ k)) := by gcongr
        _ = H ^ n * (2 * C2 ^ 2 * C1 ^ n * (C1 * (2 : ℝ) ^ D) ^ n) ^ k := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring_nf
        _ ≤ H ^ n * (G : ℝ) ^ k := by gcongr
    have hM_le_fact : M_base ^ k' ≤ Nat.factorial k' := by
      calc M_base ^ k' ≤ M_base ^ (2 * (k' - A)) := Nat.pow_le_pow_right hM_base_pos (by omega)
        _ = A ^ (k' - A) := by rw [pow_mul]
        _ ≤ Nat.factorial k' := pow_sub_le_factorial A k'
    have hGkq_lt_H : ((G : ℝ) ^ k) ^ q < H := by
      have hM_R : (G : ℝ) ^ (q * (2 * k')) * (C1_nat : ℝ) ^ (2 * k') ≤ (Nat.factorial k' : ℝ) := by
        calc (G : ℝ) ^ (q * (2 * k')) * (C1_nat : ℝ) ^ (2 * k')
            = (((G : ℝ) ^ (2 * q) * (C1_nat : ℝ) ^ 2) ^ k') := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; congr 1; ring_nf
          _ = (M_base ^ k' : ℝ) := by dsimp [M_base]; push_cast; rfl
          _ ≤ (Nat.factorial k' : ℝ) := by exact_mod_cast hM_le_fact
      have hG_pow : ((G : ℝ) ^ k) ^ q ≤ (G : ℝ) ^ (q * (2 * k')) := by
        rw [← pow_mul, mul_comm k q]
        exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ G)) (Nat.mul_le_mul_left q hk_le_2k')
      have hC_pow : C1 ^ m' ≤ (C1_nat : ℝ) ^ (2 * k') :=
        (pow_le_pow_left₀ (by linarith) hC1_le_nat m').trans (pow_le_pow_right₀ (by linarith) hm'_le_2k')
      have hprod_lt : ((G : ℝ) ^ k) ^ q * C1 ^ m' < H * C1 ^ m' :=
        (mul_le_mul hG_pow hC_pow (by positivity) (by positivity)).trans_lt (hM_R.trans_lt hfail)
      exact lt_of_mul_lt_mul_right hprod_lt (by positivity)
    have hGk_le_Heps : (G : ℝ) ^ k ≤ H ^ ε := by
      have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      rw [show (G : ℝ) ^ k = (((G : ℝ) ^ k) ^ q) ^ ((1 : ℝ) / (q : ℝ)) by
        rw [← Real.rpow_natCast ((G : ℝ) ^ k) q, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hq_posR.ne', Real.rpow_one]]
      exact (Real.rpow_le_rpow (by positivity) hGkq_lt_H.le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hH1 h_inv_q)
    have hden_le : 2 * C2 ^ m * (Nat.factorial k : ℝ) ^ n ≤ H ^ ((n : ℝ) + ε) := by
      calc 2 * C2 ^ m * (Nat.factorial k : ℝ) ^ n ≤ H ^ n * (G : ℝ) ^ k := hden_G
        _ ≤ H ^ n * H ^ ε := mul_le_mul_of_nonneg_left hGk_le_Heps (by positivity)
        _ = H ^ ((n : ℝ) + ε) := by rw [← Real.rpow_natCast H n, ← Real.rpow_add hH_pos]
    have hden_pos : 0 < 2 * C2 ^ m * (Nat.factorial k : ℝ) ^ n := by
      have : 0 < C2 := by linarith
      positivity
    have hinv_le : H ^ (-((n : ℝ) + ε)) ≤ (2 * C2 ^ m * (Nat.factorial k : ℝ) ^ n)⁻¹ := by
      rw [Real.rpow_neg hH_pos.le, ← one_div, ← one_div]; exact one_div_le_one_div_of_le hden_pos hden_le
    calc c₀ * H ^ (-((n : ℝ) + ε)) ≤ 1 * H ^ (-((n : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_right hc₀_le1 (Real.rpow_nonneg hH_pos.le _)
      _ ≤ (2 * C2 ^ m * (Nat.factorial k : ℝ) ^ n)⁻¹ := by simpa using hinv_le
      _ ≤ |Polynomial.aeval (Real.exp 1) R| := hsingle

/- ## Section 4: Algebraic Independence of `e` and All Mathlib `Liouville` Numbers -/

private theorem bivar_poly_of_not_algIndep {ξ x : ℝ} (hdep : ¬ AlgebraicIndependent ℚ ![ξ, x]) :
    ∃ P : Polynomial (Polynomial ℤ),
      P ≠ 0 ∧ Polynomial.eval x (P.map (Polynomial.aeval ξ).toRingHom) = 0 := by
  rw [algebraicIndependent_iff_injective_aeval] at hdep
  have hker : ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ MvPolynomial.aeval ![ξ, x] Q = 0 := by
    by_contra hnone
    push Not at hnone
    apply hdep
    intro a b hab
    by_contra hne
    exact hnone (a - b) (sub_ne_zero.mpr hne) (by rw [map_sub, hab, sub_self])
  rcases hker with ⟨Q, hQ_ne, hQ_eval⟩
  let D : ℕ := ∏ m ∈ Q.support, (Q.coeff m).den
  have hD_pos : 0 < D := Finset.prod_pos fun m _ => (Q.coeff m).pos
  let cZ : (Fin 2 →₀ ℕ) → ℤ := fun m => (Q.coeff m).num * ((D / (Q.coeff m).den : ℕ) : ℤ)
  let P : Polynomial (Polynomial ℤ) :=
    ∑ m ∈ Q.support, Polynomial.C (Polynomial.C (cZ m) * Polynomial.X ^ (m 0)) * Polynomial.X ^ (m 1)
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
  have hcZ_ne : cZ m₀ ≠ 0 := by
    refine mul_ne_zero (Rat.num_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm₀)) ?_
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hD_pos (Finset.dvd_prod_of_mem _ hm₀)) (Q.coeff m₀).pos).ne'
  refine ⟨P, ?_, ?_⟩
  · intro h0
    have hcoeff : ((P.coeff (m₀ 1)).coeff (m₀ 0)) = cZ m₀ := by
      dsimp [P]
      rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.sum_eq_single m₀]
      · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
      · intro m _ hm_ne
        by_cases h1 : m 1 = m₀ 1
        · have h0_ne : m 0 ≠ m₀ 0 := fun h0_eq => hm_ne (by ext i; fin_cases i <;> assumption)
          simp only [Polynomial.coeff_C_mul_X_pow, h1, ite_true, h0_ne.symm, ite_false]
        · simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm h1, ite_false, Polynomial.coeff_zero]
      · exact fun hnot => absurd hm₀ hnot
    rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hcoeff
    exact hcZ_ne hcoeff.symm
  · have hev_Q : MvPolynomial.aeval ![ξ, x] Q =
        ∑ m ∈ Q.support, ((Q.coeff m : ℚ) : ℝ) * ξ ^ (m 0) * x ^ (m 1) := by
      conv_lhs => rw [MvPolynomial.as_sum Q, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.aeval_monomial,
        Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => by simp),
        Fin.prod_univ_two]
      simp [Rat.cast_def]
      ring
    have hev_P : Polynomial.eval x (P.map (Polynomial.aeval ξ).toRingHom) =
        ∑ m ∈ Q.support, (cZ m : ℝ) * ξ ^ (m 0) * x ^ (m 1) := by
      dsimp [P]
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Polynomial.aeval_def]
    rw [hev_P]
    have hterm : ∀ m ∈ Q.support,
        (cZ m : ℝ) * ξ ^ (m 0) * x ^ (m 1) = (D : ℝ) * (((Q.coeff m : ℚ) : ℝ) * ξ ^ (m 0) * x ^ (m 1)) := by
      intro m hm
      have hcZ_R : (cZ m : ℝ) * ((Q.coeff m).den : ℝ) = ((Q.coeff m).num : ℝ) * (D : ℝ) := by
        have hZ : cZ m * ((Q.coeff m).den : ℤ) = (Q.coeff m).num * (D : ℤ) := by
          dsimp [cZ]
          rw [mul_assoc]
          congr 1
          exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hm)
        exact_mod_cast hZ
      have hden_ne : ((Q.coeff m).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.coeff m).pos.ne'
      rw [Rat.cast_def]
      field_simp [hden_ne]
      linear_combination (ξ ^ m 0 * x ^ m 1) * hcZ_R
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hev_Q, hQ_eval, mul_zero]

private theorem abs_pow_sub_pow_le {u v L : ℝ} (j : ℕ) (hL : 1 ≤ L) (hu : |u| ≤ L) (hv : |v| ≤ L) :
    |u ^ j - v ^ j| ≤ |u - v| * (j : ℝ) * L ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [show u ^ (k + 1) - v ^ (k + 1) = u * (u ^ k - v ^ k) + (u - v) * v ^ k by ring]
    have htri := abs_add_le (u * (u ^ k - v ^ k)) ((u - v) * v ^ k)
    rw [abs_mul, abs_mul, abs_pow] at htri
    have h1 : |u| * |u ^ k - v ^ k| ≤ L * (|u - v| * (k : ℝ) * L ^ k) := by gcongr
    have h2 : |u - v| * |v| ^ k ≤ |u - v| * L ^ k := by gcongr
    have h3 : |u - v| * L ^ k ≤ |u - v| * L ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) k) hL) (abs_nonneg _)
    have h4 : L * (|u - v| * (k : ℝ) * L ^ k) = |u - v| * (k : ℝ) * L ^ (k + 1) := by rw [pow_succ]; ring
    push_cast
    linarith

/-- Every Mathlib `Liouville` real is algebraically independent of `Real.exp 1` over `ℚ`. -/
theorem algIndep_exp_one_of_liouville :
    ∀ x : ℝ, Liouville x → AlgebraicIndependent ℚ ![Real.exp 1, x] := by
  intro x hx
  by_contra hdep
  obtain ⟨P, hP_ne, hP_eval⟩ := bivar_poly_of_not_algIndep hdep
  let M : ℕ := P.natDegree
  let n : ℕ := max 1 (degX P)
  have hPM_ne : P.coeff M ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hPM_ne
  have hi₀_ne : (P.coeff M).coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
  let Q₀ : Polynomial ℤ := ∑ j ∈ Finset.range (M + 1), C ((P.coeff j).coeff i₀) * X ^ j
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    have hcM : Q₀.coeff M = (P.coeff M).coeff i₀ := by
      dsimp [Q₀]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single M]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · exact fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self M)) h
    rw [h0, Polynomial.coeff_zero] at hcM
    exact hi₀_ne hcM.symm
  have hQ₀_x_ne : Polynomial.aeval x Q₀ ≠ 0 := by
    intro h0
    exact hx.transcendental ⟨Q₀, hQ₀_ne, h0⟩
  have hcont : Continuous (fun y : ℝ => Polynomial.aeval y Q₀) := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Q₀.map (Int.castRingHom ℝ)).continuous_aeval
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    |Polynomial.aeval x Q₀| (abs_pos.mpr hQ₀_x_ne)
  have hQ₀_near : ∀ y : ℝ, |y - x| < δ → Polynomial.aeval y Q₀ ≠ 0 := by
    intro y hy h0
    have hdist : dist (Polynomial.aeval y Q₀) (Polynomial.aeval x Q₀) < |Polynomial.aeval x Q₀| :=
      hδ (by simpa [Real.dist_eq] using hy)
    rw [h0, Real.dist_eq, zero_sub, abs_neg] at hdist
    exact lt_irrefl _ hdist
  obtain ⟨c, hc_pos, hc⟩ := popken_mahler_exp_one n (le_max_left 1 _) 1 zero_lt_one
  let L : ℝ := max 1 (|x| + 1)
  have hL1 : (1 : ℝ) ≤ L := le_max_left _ _
  have hxL : |x| ≤ L := le_trans (by linarith [abs_nonneg x]) (le_max_right 1 _)
  let K₁ : ℝ := ((M : ℝ) + 1) * (bivarNorm P : ℝ) * L ^ M + 1
  have hK₁_ge1 : (1 : ℝ) ≤ K₁ := by
    dsimp [K₁]
    linarith [show (0 : ℝ) ≤ ((M : ℝ) + 1) * (bivarNorm P : ℝ) * L ^ M from by positivity]
  let S_P : ℝ := ∑ j ∈ Finset.range (M + 1), |Polynomial.aeval (Real.exp 1) (P.coeff j)|
  let K₂ : ℝ := S_P * (M : ℝ) * L ^ M + 1
  have hK₂_ge1 : (1 : ℝ) ≤ K₂ := by
    dsimp [K₂]
    linarith [show (0 : ℝ) ≤ S_P * (M : ℝ) * L ^ M from by positivity]
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (max (max (1 / δ) 1) (K₂ * K₁ ^ (n + 1) / c))
    (by norm_num : (1 : ℝ) < 2)
  have h2_N₀_pos : (0 : ℝ) < (2 : ℝ) ^ N₀ := by positivity
  have h2_inv_delta : 1 / (2 : ℝ) ^ N₀ < δ := by
    have h1 : 1 / δ < (2 : ℝ) ^ N₀ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN₀
    rw [div_lt_iff₀ h2_N₀_pos]; rw [div_lt_iff₀ hδ_pos] at h1; linarith
  have h2_inv_one : 1 / (2 : ℝ) ^ N₀ < 1 := by
    rw [div_lt_one h2_N₀_pos]
    exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN₀
  have h2_K : K₂ * K₁ ^ (n + 1) / c < (2 : ℝ) ^ N₀ := lt_of_le_of_lt (le_max_right _ _) hN₀
  obtain ⟨a, b, hb1, -, hab_lt⟩ := hx (N₀ + M * (n + 2))
  have hb_ge2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hdiff_small : |x - (a : ℝ) / (b : ℝ)| < 1 / (2 : ℝ) ^ N₀ := by
    have hb_pow_ge : (2 : ℝ) ^ N₀ ≤ (b : ℝ) ^ (N₀ + M * (n + 2)) :=
      (pow_le_pow_left₀ zero_le_two hb_ge2R N₀).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    exact hab_lt.trans_le (one_div_le_one_div_of_le h2_N₀_pos hb_pow_ge)
  let Rq : Polynomial ℤ := ∑ j ∈ Finset.range (M + 1), P.coeff j * C (a ^ j * b ^ (M - j))
  have hRq_ne : Rq ≠ 0 := by
    have hQ₀_ab : Polynomial.aeval ((a : ℝ) / (b : ℝ)) Q₀ ≠ 0 :=
      hQ₀_near _ (by rw [abs_sub_comm]; exact hdiff_small.trans h2_inv_delta)
    intro h0
    have hcoeff_eq : ((Rq.coeff i₀ : ℤ) : ℝ) = (b : ℝ) ^ M * Polynomial.aeval ((a : ℝ) / (b : ℝ)) Q₀ := by
      have hRq_i₀ : Rq.coeff i₀ =
          ∑ j ∈ Finset.range (M + 1), (P.coeff j).coeff i₀ * (a ^ j * b ^ (M - j)) := by
        dsimp [Rq]; rw [Polynomial.finsetSum_coeff]
        exact Finset.sum_congr rfl fun j _ => Polynomial.coeff_mul_C _ _ _
      have hQ₀_eval : Polynomial.aeval ((a : ℝ) / (b : ℝ)) Q₀ =
          ∑ j ∈ Finset.range (M + 1), ((P.coeff j).coeff i₀ : ℝ) * ((a : ℝ) / (b : ℝ)) ^ j := by
        dsimp [Q₀]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by simp [eq_intCast]
      rw [hRq_i₀, hQ₀_eval, Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      have hbM : (b : ℝ) ^ M = (b : ℝ) ^ j * (b : ℝ) ^ (M - j) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [div_pow, hbM]; field_simp [hb_pos.ne']
    rw [h0, Polynomial.coeff_zero, Int.cast_zero] at hcoeff_eq
    exact (mul_ne_zero (pow_ne_zero M hb_pos.ne') hQ₀_ab) hcoeff_eq.symm
  have hRq_deg : Rq.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, add_zero]
    by_cases hj : j ∈ P.support
    · exact (Finset.le_sup (f := fun k => (P.coeff k).natDegree) hj).trans (le_max_right 1 _)
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.natDegree_zero]; exact Nat.zero_le n
  have habL : |(a : ℝ) / (b : ℝ)| ≤ L := by
    have hlt1 : |x - (a : ℝ) / (b : ℝ)| < 1 := hdiff_small.trans h2_inv_one
    have htri : |(a : ℝ) / (b : ℝ)| ≤ |x| + |x - (a : ℝ) / (b : ℝ)| := by
      calc |(a : ℝ) / (b : ℝ)| = |x - (x - (a : ℝ) / (b : ℝ))| := by ring_nf
        _ ≤ |x| + |x - (a : ℝ) / (b : ℝ)| := abs_sub x _
    linarith [le_max_right (1 : ℝ) (|x| + 1)]
  have ha_bd : |(a : ℝ)| ≤ L * (b : ℝ) := by
    rwa [abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos] at habL
  have hRq_norm : (polyNorm Rq : ℝ) ≤ K₁ * (b : ℝ) ^ M := by
    have hcoeff_bd : ∀ i : ℕ, ((Rq.coeff i).natAbs : ℝ) ≤ K₁ * (b : ℝ) ^ M := fun i => by
      rw [show ((Rq.coeff i).natAbs : ℝ) = |(Rq.coeff i : ℝ)| by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      have hRq_i : (Rq.coeff i : ℝ) =
          ∑ j ∈ Finset.range (M + 1), ((P.coeff j).coeff i : ℝ) * ((a : ℝ) ^ j * (b : ℝ) ^ (M - j)) := by
        dsimp [Rq]; rw [Polynomial.finsetSum_coeff]; push_cast
        exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_mul_C]; push_cast; rfl
      rw [hRq_i]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ Finset.range (M + 1),
          |((P.coeff j).coeff i : ℝ) * ((a : ℝ) ^ j * (b : ℝ) ^ (M - j))| ≤
            (bivarNorm P : ℝ) * L ^ M * (b : ℝ) ^ M := fun j hj => by
        have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hPji : |((P.coeff j).coeff i : ℝ)| ≤ (bivarNorm P : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          by_cases hjs : j ∈ P.support
          · by_cases his : i ∈ (P.coeff j).support
            · exact_mod_cast le_trans (Finset.le_sup (f := fun k => ((P.coeff j).coeff k).natAbs) his)
                (Finset.le_sup (f := fun m => (P.coeff m).support.sup (fun k => ((P.coeff m).coeff k).natAbs)) hjs)
            · rw [Polynomial.notMem_support_iff.mp his, Int.natAbs_zero]; exact Nat.cast_nonneg _
          · rw [Polynomial.notMem_support_iff.mp hjs, Polynomial.coeff_zero, Int.natAbs_zero]; exact Nat.cast_nonneg _
        have hpow_bd : |(a : ℝ) ^ j * (b : ℝ) ^ (M - j)| ≤ L ^ M * (b : ℝ) ^ M := by
          rw [abs_mul, abs_pow, abs_pow, abs_of_pos hb_pos]
          have hbM : (b : ℝ) ^ j * (b : ℝ) ^ (M - j) = (b : ℝ) ^ M := by
            rw [← pow_add, Nat.add_sub_of_le hjM]
          calc |(a : ℝ)| ^ j * (b : ℝ) ^ (M - j) ≤ (L * (b : ℝ)) ^ j * (b : ℝ) ^ (M - j) := by gcongr
            _ = L ^ j * (b : ℝ) ^ M := by rw [mul_pow, mul_assoc, hbM]
            _ ≤ L ^ M * (b : ℝ) ^ M := by gcongr
        rw [abs_mul]
        exact (mul_le_mul hPji hpow_bd (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
      calc ∑ j ∈ Finset.range (M + 1), |((P.coeff j).coeff i : ℝ) * ((a : ℝ) ^ j * (b : ℝ) ^ (M - j))|
          ≤ ∑ _j ∈ Finset.range (M + 1), (bivarNorm P : ℝ) * L ^ M * (b : ℝ) ^ M := Finset.sum_le_sum hterm
        _ = ((M : ℝ) + 1) * (bivarNorm P : ℝ) * L ^ M * (b : ℝ) ^ M := by simp; ring
        _ ≤ K₁ * (b : ℝ) ^ M := by dsimp [K₁]; nlinarith [pow_nonneg hb_pos.le M]
    exact (Nat.cast_le.mpr (polyNorm_le_iff.mpr fun i => Nat.le_floor (hcoeff_bd i))).trans
      (Nat.floor_le (by positivity))
  have hRq_upper : |Polynomial.aeval (Real.exp 1) Rq| ≤ K₂ * (b : ℝ) ^ M * |x - (a : ℝ) / (b : ℝ)| := by
    have hP_sum : Polynomial.eval x (P.map (Polynomial.aeval (Real.exp 1)).toRingHom) =
        ∑ j ∈ Finset.range (M + 1), Polynomial.aeval (Real.exp 1) (P.coeff j) * x ^ j := by
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Polynomial.map_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hRq_eval : Polynomial.aeval (Real.exp 1) Rq = (b : ℝ) ^ M * ∑ j ∈ Finset.range (M + 1),
        Polynomial.aeval (Real.exp 1) (P.coeff j) * (((a : ℝ) / (b : ℝ)) ^ j - x ^ j) := by
      have h1 : Polynomial.aeval (Real.exp 1) Rq = ∑ j ∈ Finset.range (M + 1),
          Polynomial.aeval (Real.exp 1) (P.coeff j) * (a : ℝ) ^ j * (b : ℝ) ^ (M - j) := by
        dsimp [Rq]; rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_mul, Polynomial.aeval_C]; simp only [eq_intCast]; push_cast; ring
      have h0 : ∑ j ∈ Finset.range (M + 1), Polynomial.aeval (Real.exp 1) (P.coeff j) * x ^ j = 0 := by
        rw [← hP_sum, hP_eval]
      rw [h1]
      calc ∑ j ∈ Finset.range (M + 1), Polynomial.aeval (Real.exp 1) (P.coeff j) * (a : ℝ) ^ j * (b : ℝ) ^ (M - j)
          = (b : ℝ) ^ M * ∑ j ∈ Finset.range (M + 1), Polynomial.aeval (Real.exp 1) (P.coeff j) * ((a : ℝ) / (b : ℝ)) ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
            have hbM : (b : ℝ) ^ M = (b : ℝ) ^ j * (b : ℝ) ^ (M - j) := by
              rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            rw [div_pow, hbM]; field_simp [hb_pos.ne']
        _ = (b : ℝ) ^ M * (∑ j ∈ Finset.range (M + 1), Polynomial.aeval (Real.exp 1) (P.coeff j) * ((a : ℝ) / (b : ℝ)) ^ j -
              ∑ j ∈ Finset.range (M + 1), Polynomial.aeval (Real.exp 1) (P.coeff j) * x ^ j) := by rw [h0, sub_zero]
        _ = (b : ℝ) ^ M * ∑ j ∈ Finset.range (M + 1),
              Polynomial.aeval (Real.exp 1) (P.coeff j) * (((a : ℝ) / (b : ℝ)) ^ j - x ^ j) := by
            rw [← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hRq_eval, abs_mul, abs_of_pos (pow_pos hb_pos M)]
    have hsum_bd : |∑ j ∈ Finset.range (M + 1),
          Polynomial.aeval (Real.exp 1) (P.coeff j) * (((a : ℝ) / (b : ℝ)) ^ j - x ^ j)| ≤
        K₂ * |x - (a : ℝ) / (b : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ Finset.range (M + 1), |Polynomial.aeval (Real.exp 1) (P.coeff j) * (((a : ℝ) / (b : ℝ)) ^ j - x ^ j)|
          ≤ ∑ j ∈ Finset.range (M + 1), |Polynomial.aeval (Real.exp 1) (P.coeff j)| * (|x - (a : ℝ) / (b : ℝ)| * (M : ℝ) * L ^ M) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hp := abs_pow_sub_pow_le j hL1 habL hxL
            rw [abs_sub_comm ((a : ℝ) / (b : ℝ)) x] at hp
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp.trans (by gcongr)) (abs_nonneg _)
        _ = S_P * (M : ℝ) * L ^ M * |x - (a : ℝ) / (b : ℝ)| := by rw [← Finset.sum_mul]; dsimp [S_P]; ring
        _ ≤ K₂ * |x - (a : ℝ) / (b : ℝ)| := by dsimp [K₂]; nlinarith [abs_nonneg (x - (a : ℝ) / (b : ℝ))]
    calc (b : ℝ) ^ M * |∑ j ∈ Finset.range (M + 1), Polynomial.aeval (Real.exp 1) (P.coeff j) * (((a : ℝ) / (b : ℝ)) ^ j - x ^ j)|
        ≤ (b : ℝ) ^ M * (K₂ * |x - (a : ℝ) / (b : ℝ)|) := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = K₂ * (b : ℝ) ^ M * |x - (a : ℝ) / (b : ℝ)| := by ring
  have hRq_lower : c / (K₁ * (b : ℝ) ^ M) ^ (n + 1) ≤ |Polynomial.aeval (Real.exp 1) Rq| := by
    have hpm := hc Rq hRq_ne hRq_deg
    have hpn_pos : (0 : ℝ) < (polyNorm Rq : ℝ) := by
      exact_mod_cast one_le_polyNorm_of_ne_zero hRq_ne
    have hrpow_eq : (polyNorm Rq : ℝ) ^ (-((n : ℝ) + 1)) = ((polyNorm Rq : ℝ) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg hpn_pos.le, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast]
    have hinv : ((K₁ * (b : ℝ) ^ M) ^ (n + 1))⁻¹ ≤ ((polyNorm Rq : ℝ) ^ (n + 1))⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (pow_pos hpn_pos _) (pow_le_pow_left₀ hpn_pos.le hRq_norm _)
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hinv hc_pos.le).trans (by rwa [hrpow_eq] at hpm)
  have hlt_comb : c / (K₁ * (b : ℝ) ^ M) ^ (n + 1) <
      K₂ * (b : ℝ) ^ M / (b : ℝ) ^ (N₀ + M * (n + 2)) := by
    have hup : K₂ * (b : ℝ) ^ M * |x - (a : ℝ) / (b : ℝ)| <
        K₂ * (b : ℝ) ^ M / (b : ℝ) ^ (N₀ + M * (n + 2)) := by
      rw [div_eq_mul_inv, one_div] at hab_lt
      rw [div_eq_mul_inv]
      exact mul_lt_mul_of_pos_left hab_lt (by positivity)
    exact lt_of_le_of_lt (hRq_lower.trans hRq_upper) hup
  have hpow_split : (b : ℝ) ^ (N₀ + M * (n + 2)) =
      (b : ℝ) ^ N₀ * (b : ℝ) ^ M * (b : ℝ) ^ (M * (n + 1)) := by
    have hexp : N₀ + M * (n + 2) = N₀ + M + M * (n + 1) := by ring
    rw [hexp, pow_add, pow_add]
  have hpow_den : (K₁ * (b : ℝ) ^ M) ^ (n + 1) = K₁ ^ (n + 1) * (b : ℝ) ^ (M * (n + 1)) := by
    rw [mul_pow, ← pow_mul]
  rw [hpow_split, hpow_den] at hlt_comb
  have hb_N₀_lt : (b : ℝ) ^ N₀ < K₂ * K₁ ^ (n + 1) / c := by
    have h1 : c * ((b : ℝ) ^ N₀ * (b : ℝ) ^ M * (b : ℝ) ^ (M * (n + 1))) <
        K₂ * (b : ℝ) ^ M * (K₁ ^ (n + 1) * (b : ℝ) ^ (M * (n + 1))) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mp hlt_comb
    have h2 : (c * (b : ℝ) ^ N₀) * ((b : ℝ) ^ M * (b : ℝ) ^ (M * (n + 1))) <
        (K₂ * K₁ ^ (n + 1)) * ((b : ℝ) ^ M * (b : ℝ) ^ (M * (n + 1))) := by linarith
    have h3 : c * (b : ℝ) ^ N₀ < K₂ * K₁ ^ (n + 1) :=
      lt_of_mul_lt_mul_right h2 (by positivity)
    exact (lt_div_iff₀ hc_pos).mpr (by linarith)
  have hb_N₀_ge : (2 : ℝ) ^ N₀ ≤ (b : ℝ) ^ N₀ := pow_le_pow_left₀ zero_le_two hb_ge2R N₀
  linarith

private theorem algIndep_exp_one_pair_iff (z : ℝ) :
    AlgebraicIndependent ℚ ![Real.exp 1, z] ↔
      Transcendental ℚ z ∧ Transcendental (Algebra.adjoin ℚ ({z} : Set ℝ)) (Real.exp 1) := by
  have himg : ![Real.exp 1, z] '' {(0 : Fin 2)}ᶜ = ({z} : Set ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · exact absurd rfl hi
      · rfl
    · rintro rfl
      exact ⟨1, by decide, rfl⟩
  have hsub : Subsingleton {j : Fin 2 // j ≠ 0} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      ext
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl ha | exact absurd rfl hb | rfl⟩
  have h1 : AlgebraicIndependent ℚ (fun j : {j : Fin 2 // j ≠ 0} => ![Real.exp 1, z] j) ↔
      Transcendental ℚ z := by
    rw [algebraicIndependent_singleton_iff (⟨1, by decide⟩ : {j : Fin 2 // j ≠ 0})]
    rfl
  have hiff := AlgebraicIndependent.iff_transcendental_adjoin_image (R := ℚ)
    (x := ![Real.exp 1, z]) (i := (0 : Fin 2))
  rw [himg, h1] at hiff
  exact hiff

/-- If `y ^ m` is `Liouville` for some `m ≥ 1`, then `Real.exp 1` and `y` are algebraically independent. -/
theorem algIndep_exp_one_root_liouville :
    ∀ m ≥ 1, ∀ y : ℝ, Liouville (y ^ m) → AlgebraicIndependent ℚ ![Real.exp 1, y] := by
  intro m hm y hy
  have h_ind := algIndep_exp_one_of_liouville (y ^ m) hy
  obtain ⟨h_tr_ym, h_tr_e⟩ := (algIndep_exp_one_pair_iff (y ^ m)).mp h_ind
  have h_tr_y : Transcendental ℚ y := by
    intro h_alg
    rw [isAlgebraic_iff_isIntegral] at h_alg
    exact h_tr_ym ((isAlgebraic_iff_isIntegral).mpr (h_alg.pow m))
  let S := Algebra.adjoin ℚ ({y ^ m} : Set ℝ)
  let T := Algebra.adjoin ℚ ({y} : Set ℝ)
  have hST : S ≤ T := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) m
  let _ : Algebra S T := (Subalgebra.inclusion hST).toAlgebra
  have _ : IsScalarTower S T ℝ := .of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsIntegral S T := ⟨fun ⟨w, hw⟩ => by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom S T ℝ) Subtype.val_injective]
    change IsIntegral S w
    refine Algebra.adjoin_induction ?_ ?_ (fun _ _ _ _ ha hb => ha.add hb)
      (fun _ _ _ _ ha hb => ha.mul hb) hw
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      refine ⟨Polynomial.X ^ m - Polynomial.C ⟨y ^ m, Algebra.subset_adjoin rfl⟩,
        Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
      simp
    · intro q
      change IsIntegral S (algebraMap ℚ ℝ q)
      rw [IsScalarTower.algebraMap_apply ℚ S ℝ q]
      exact isIntegral_algebraMap⟩
  exact (algIndep_exp_one_pair_iff y).mpr ⟨h_tr_y, h_tr_e.extendScalars_of_isIntegral T⟩

/- ## Section 5: O3 Controls -/

/-- O3 negative control: the fixed-degree measure fails at the quadratic algebraic number `Real.sqrt 2`. -/
theorem o3_popken_mahler_fails_at_sqrt_two (ε : ℝ) :
    ¬ (∃ c > 0, ∀ R : Polynomial ℤ, R ≠ 0 → R.natDegree ≤ 2 →
      c * (polyNorm R : ℝ) ^ (-((2 : ℝ) + ε)) ≤ |Polynomial.aeval (Real.sqrt 2) R|) := by
  rintro ⟨c, hc_pos, hc⟩
  let R : Polynomial ℤ := X ^ 2 - C 2
  have hR_ne : R ≠ 0 := by
    intro h0
    have hc2 : R.coeff 2 = 1 := by simp [R]
    rw [h0, Polynomial.coeff_zero] at hc2
    omega
  have hR_deg : R.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le 2
    · rw [Polynomial.natDegree_C]
      exact Nat.zero_le 2
  have hbound := hc R hR_ne hR_deg
  have haev : Polynomial.aeval (Real.sqrt 2) R = 0 := by
    dsimp [R]
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnorm_pos : (0 : ℝ) < (polyNorm R : ℝ) := by
    exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hrpow_pos : (0 : ℝ) < (polyNorm R : ℝ) ^ (-((2 : ℝ) + ε)) := Real.rpow_pos_of_pos hnorm_pos _
  rw [haev, abs_zero] at hbound
  linarith [mul_pos hc_pos hrpow_pos]

/-- O3 congruence control: at `n = 2` and `m = 4` (`¬ Nat.Coprime 4 2`), `det M = 0 mod 4`. -/
theorem o3_congruence_diag_fails_at_m_four :
    ¬ Nat.Coprime 4 (Nat.factorial 2) ∧ ((hermiteMatrix 2 4).det : ZMod 4) = 0 := by
  refine ⟨by decide, ?_⟩
  rw [hermiteMatrix_det_zmod 2 (by omega)]
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
  rw [hermiteDiagEntry, Int.cast_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (2 : Fin 3)⟩) ?_
  decide

end PiTower.Staging.W14B1PopkenMahlerExpOne
