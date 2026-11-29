import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PiTower.Verified.HolonomyCauchyAndVandermonde

/-!
# Hadamard's Determinant Inequality & Tightened CDT `S5` Evaluation-Determinant Bounds
(`PiTower.Verified.HadamardDeterminantBound`)

Clean-room Lean 4 module strengthening the Leibniz factorial determinant bound
(`HolonomyCauchyAndVandermonde.norm_det_le_factorial_mul_pow`, `‖det A‖ ≤ m! * B ^ m`) to
Hadamard's determinant inequality (`‖det A‖ ≤ √(m ^ m) * B ^ m = m ^ (m / 2) * B ^ m`), cutting
the archimedean determinant constant in Calegari–Dimitrov–Tang (`arXiv:2510.04156` Thm 2.1 / `S5`)
from `log (m!) ~ m log m` to `(1 / 2) m log m`.

## O5 Novelty & Prior-Art Accounting
Mathlib already provides `InnerProductSpace.gramSchmidtOrthonormalBasis_det` (for any `[RCLike 𝕜]`),
`OrthonormalBasis.det_to_matrix_orthonormalBasis` (`‖a.toBasis.det b‖ = 1`), and the real
oriented volume-form inequality `Orientation.abs_volumeForm_apply_le` (`|o.volumeForm v| ≤ ∏ ‖v i‖`
over `ℝ`). The matrix Hadamard inequality over `ℂ` and `ℝ` proved here is a direct corollary of
those Mathlib Gram–Schmidt / unitary change-of-basis lemmas (O5 tag: `routine`), combined with the
elementary pairing proof of `m ^ m < (m!) ^ 2` for `m ≥ 3` and the tightened CDT `S5` evaluation-
determinant vanishing criteria and O3 sharpness witnesses.

## Main Results
1. **Hadamard's Determinant Inequality (`[RCLike 𝕜]`, `ℂ`, `ℝ`):**
   - `hadamard_det_norm_sq_le_prod_row_sum_sq_rclike` and `hadamard_det_norm_sq_le_prod_row_sum_sq`:
     `‖A.det‖ ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2`.
   - `hadamard_det_norm_sq_le_prod_col_sum_sq` (column form) and
     `hadamard_det_sq_le_prod_row_sum_sq_real` / `hadamard_det_sq_le_prod_col_sum_sq_real` (`ℝ`).
   - `hadamard_det_norm_sq_eq_of_orthogonal_rows`: exact equality for matrices with pairwise
     orthogonal rows.
   - `hadamard_det_norm_sq_le_entry_bound`, `hadamard_det_norm_le_entry_bound`,
     `hadamard_det_norm_le_entry_bound_rpow`, and `hadamard_det_norm_le_row_entry_bounds`:
     uniform entry bound `‖A i j‖ ≤ B` implies `‖A.det‖ ^ 2 ≤ ((m : ℝ) * B ^ 2) ^ m` and
     `‖A.det‖ ≤ Real.sqrt ((m : ℝ) ^ m) * B ^ m = (m : ℝ) ^ ((m : ℝ) / 2) * B ^ m`.
2. **Strict Sharpening Over Leibniz (`m ≥ 3`):**
   - `pow_self_le_factorial_sq`, `pow_self_lt_factorial_sq`,
     `hadamard_strictly_sharpens_leibniz` (`Real.sqrt ((m : ℝ) ^ m) < (m.factorial : ℝ)`),
     `hadamard_strictly_sharpens_leibniz_rpow`, and `hadamard_log_strictly_lt_leibniz_log`.
3. **Tightened CDT `S5` Evaluation-Determinant Vanishing Criteria:**
   - `det_eq_zero_of_int_clear_norm_lt_one`, `det_eq_zero_of_int_clear_hadamard_lt_one`.
   - `holonomy_eval_matrix_det_lt_one_hadamard`, `holonomy_eval_matrix_det_eq_zero_hadamard`,
     `S5_hadamard_evaluation_determinant_contradiction`,
     `holonomy_eval_roots_of_unity_det_eq_zero_hadamard`, and the heterogeneous row-bound form
     `holonomy_eval_matrix_det_eq_zero_hadamard_row_bounds`.
4. **Sharpness & O3 Witnesses:**
   - `o3_hadamard_bound_sharp_2x2` (scaled `2×2` Walsh–Hadamard matrix `!![1, 1; 1, -1]`).
   - `o3_hadamard_bound_sharp_scaled_id` (scaled identity `B • 1` in every dimension `m`).
   - `o3_hadamard_bound_sharp_roots_of_unity` (`m × m` DFT / roots-of-unity Vandermonde matrix
     achieving exact equality `‖det‖ = √(m ^ m) * B ^ m` in every dimension `m ≥ 1`).
   - `o3_hadamard_strictly_improves_leibniz_threshold` (`∀ m ≥ 3`, explicit entry bound where
     Hadamard is `< 1` and Leibniz is `> 1`) and `o3_hadamard_beats_leibniz_m3` (`m = 3, B = 4/7`).
   - `o3_hadamard_s5_strict_lt_one_necessary`: refutes weakening `< 1` to `≤ 1` in
     `holonomy_eval_matrix_det_eq_zero_hadamard` via the `2×2` Walsh–Hadamard evaluation witness.
-/

namespace PiTower.HadamardDeterminantBound

open Complex Metric Finset InnerProductSpace
open scoped Matrix
open PiTower.HolonomyCauchyAndVandermonde

/-! ## Section 1: Hadamard's Determinant Inequality over `RCLike 𝕜`, `ℂ`, and `ℝ` -/

section RCLikeHadamard

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem euclidean_basisFun_det_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) :
    (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis.det (fun i => WithLp.toLp 2 (A i)) = A.det := by
  rw [Module.Basis.det_apply]
  have hmat : (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis.toMatrix
      (fun i => WithLp.toLp 2 (A i)) = Aᵀ := by
    ext j i
    simp [Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  rw [hmat, Matrix.det_transpose]

/-- General Hadamard inequality over any `[RCLike 𝕜]` in product-of-row-norms form:
`‖A.det‖ ≤ ∏ i, ‖WithLp.toLp 2 (A i)‖`. -/
theorem hadamard_det_norm_le_prod_row_norm_rclike {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) :
    ‖A.det‖ ≤ ∏ i : Fin m, ‖WithLp.toLp 2 (A i)‖ := by
  let e : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) 𝕜
  let v : Fin m → EuclideanSpace 𝕜 (Fin m) := fun i => WithLp.toLp 2 (A i)
  have hdim : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  let b : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 (Fin m)) :=
    gramSchmidtOrthonormalBasis hdim v
  have hdet_eq : e.toBasis.det v = (e.toBasis.det b) * (b.toBasis.det v) := by
    have h := e.toBasis.det.eq_smul_basis_det b.toBasis
    simpa [smul_eq_mul] using congrArg (fun f => f v) h
  have hdet_norm : ‖A.det‖ = ∏ i : Fin m, ‖inner 𝕜 (b i) (v i)‖ := by
    rw [← euclidean_basisFun_det_rows A, hdet_eq, norm_mul,
      e.det_to_matrix_orthonormalBasis b, one_mul,
      gramSchmidtOrthonormalBasis_det hdim v, norm_prod]
  rw [hdet_norm]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  calc ‖inner 𝕜 (b i) (v i)‖ ≤ ‖b i‖ * ‖v i‖ := norm_inner_le_norm (b i) (v i)
    _ = ‖v i‖ := by rw [b.orthonormal.1 i, one_mul]

/-- General Hadamard determinant inequality over any `[RCLike 𝕜]`:
`‖A.det‖ ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2`. -/
theorem hadamard_det_norm_sq_le_prod_row_sum_sq_rclike {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) :
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 := by
  have h := hadamard_det_norm_le_prod_row_norm_rclike A
  have hsq : ‖A.det‖ ^ 2 ≤ (∏ i : Fin m, ‖WithLp.toLp 2 (A i)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← Finset.prod_pow] at hsq
  refine hsq.trans_eq ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A i))

/-- Column-wise Hadamard determinant inequality over any `[RCLike 𝕜]`. -/
theorem hadamard_det_norm_sq_le_prod_col_sum_sq_rclike {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) :
    ‖A.det‖ ^ 2 ≤ ∏ j : Fin m, ∑ i : Fin m, ‖A i j‖ ^ 2 := by
  simpa [Matrix.det_transpose] using hadamard_det_norm_sq_le_prod_row_sum_sq_rclike Aᵀ

/-- Equality in Hadamard's determinant inequality holds whenever the rows of `A` are pairwise
orthogonal (`∑ j, star (A i j) * A k j = 0` for `i ≠ k`). -/
theorem hadamard_det_norm_sq_eq_of_orthogonal_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜)
    (horth : Pairwise fun i k : Fin m => ∑ j : Fin m, star (A i j) * A k j = 0) :
    ‖A.det‖ ^ 2 = ∏ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 := by
  let e : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) 𝕜
  let v : Fin m → EuclideanSpace 𝕜 (Fin m) := fun i => WithLp.toLp 2 (A i)
  have hdim : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  let b : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 (Fin m)) :=
    gramSchmidtOrthonormalBasis hdim v
  have hdet_eq : e.toBasis.det v = (e.toBasis.det b) * (b.toBasis.det v) := by
    have h := e.toBasis.det.eq_smul_basis_det b.toBasis
    simpa [smul_eq_mul] using congrArg (fun f => f v) h
  have hdet_norm : ‖A.det‖ = ∏ i : Fin m, ‖inner 𝕜 (b i) (v i)‖ := by
    rw [← euclidean_basisFun_det_rows A, hdet_eq, norm_mul,
      e.det_to_matrix_orthonormalBasis b, one_mul,
      gramSchmidtOrthonormalBasis_det hdim v, norm_prod]
  have hv_orth : Pairwise fun i k : Fin m => inner 𝕜 (v i) (v k) = 0 := by
    intro i k hik
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ j : Fin m, A k j * star (A i j) = 0
    simpa [mul_comm] using horth hik
  have hnorm_eq : ‖A.det‖ = ∏ i : Fin m, ‖v i‖ := by
    rw [hdet_norm]
    by_cases hzero : ∃ i : Fin m, v i = 0
    · obtain ⟨i, hi⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ i), Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp [hi]
      · simp [hi]
    · push Not at hzero
      refine Finset.prod_congr rfl fun i _ => ?_
      have hbi := gramSchmidtOrthonormalBasis_apply_of_orthogonal hdim hv_orth (hzero i)
      rw [hbi, inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul,
        RCLike.norm_conj, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero i)), one_mul]
  rw [hnorm_eq, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa using EuclideanSpace.norm_sq_eq (v i)

end RCLikeHadamard

/-- **Hadamard's Determinant Inequality over `ℂ` (row form):**
for any `A : Matrix (Fin m) (Fin m) ℂ`, `‖A.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem hadamard_det_norm_sq_le_prod_row_sum_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 :=
  hadamard_det_norm_sq_le_prod_row_sum_sq_rclike A

/-- **Hadamard's Determinant Inequality over `ℂ` (column form):**
`‖A.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖A i j‖ ^ 2`. -/
theorem hadamard_det_norm_sq_le_prod_col_sum_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ j : Fin m, ∑ i : Fin m, ‖A i j‖ ^ 2 :=
  hadamard_det_norm_sq_le_prod_col_sum_sq_rclike A

/-- Square-root product form of Hadamard's inequality over `ℂ`:
`‖A.det‖ ≤ ∏ i, √(∑ j, ‖A i j‖ ^ 2)`. -/
theorem hadamard_det_norm_le_prod_row_sqrt_sum_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A.det‖ ≤ ∏ i : Fin m, Real.sqrt (∑ j : Fin m, ‖A i j‖ ^ 2) := by
  have h := hadamard_det_norm_le_prod_row_norm_rclike A
  refine h.trans_eq ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (A i)))]
  congr 1
  simpa using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A i))

/-- **Hadamard's Determinant Inequality over `ℝ` (row form):**
`A.det ^ 2 ≤ ∏ i, ∑ j, A i j ^ 2`. -/
theorem hadamard_det_sq_le_prod_row_sum_sq_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    A.det ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, A i j ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using hadamard_det_norm_sq_le_prod_row_sum_sq_rclike A

/-- **Hadamard's Determinant Inequality over `ℝ` (column form):**
`A.det ^ 2 ≤ ∏ j, ∑ i, A i j ^ 2`. -/
theorem hadamard_det_sq_le_prod_col_sum_sq_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    A.det ^ 2 ≤ ∏ j : Fin m, ∑ i : Fin m, A i j ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using hadamard_det_norm_sq_le_prod_col_sum_sq_rclike A

/-- Identification `Real.sqrt ((m : ℝ) ^ m) = (m : ℝ) ^ ((m : ℝ) / 2)` for all `m : ℕ`. -/
theorem sqrt_nat_pow_eq_rpow_half (m : ℕ) :
    Real.sqrt ((m : ℝ) ^ m) = (m : ℝ) ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) m,
    ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1
  ring

/-- Entry-bounded Hadamard inequality in squared form over `ℂ`:
if `∀ i j, ‖A i j‖ ≤ B`, then `‖A.det‖ ^ 2 ≤ ((m : ℝ) * B ^ 2) ^ m`. -/
theorem hadamard_det_norm_sq_le_entry_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {B : ℝ}
    (hB : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ^ 2 ≤ ((m : ℝ) * B ^ 2) ^ m := by
  calc ‖A.det‖ ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 :=
        hadamard_det_norm_sq_le_prod_row_sum_sq A
    _ ≤ ∏ _i : Fin m, ((m : ℝ) * B ^ 2) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) ?_
        intro i _
        calc ∑ j : Fin m, ‖A i j‖ ^ 2 ≤ ∑ _j : Fin m, B ^ 2 :=
              Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hB i j) 2
          _ = (m : ℝ) * B ^ 2 := by simp
    _ = ((m : ℝ) * B ^ 2) ^ m := by simp

/-- Entry-bounded Hadamard inequality over `ℂ`:
if `∀ i j, ‖A i j‖ ≤ B`, then `‖A.det‖ ≤ Real.sqrt ((m : ℝ) ^ m) * B ^ m`. -/
theorem hadamard_det_norm_le_entry_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {B : ℝ}
    (hB : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ Real.sqrt ((m : ℝ) ^ m) * B ^ m := by
  rcases m with _ | m
  · simp
  · have hB0 : 0 ≤ B := (norm_nonneg (A 0 0)).trans (hB 0 0)
    have hsq := hadamard_det_norm_sq_le_entry_bound A hB
    have hrhs : (Real.sqrt ((m.succ : ℝ) ^ m.succ) * B ^ m.succ) ^ 2 =
        ((m.succ : ℝ) * B ^ 2) ^ m.succ := by
      rw [mul_pow, Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg _) _), mul_pow, ← pow_mul, ← pow_mul,
        mul_comm m.succ 2]
    rw [← hrhs] at hsq
    have hnonneg : 0 ≤ Real.sqrt ((m.succ : ℝ) ^ m.succ) * B ^ m.succ :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hB0 _)
    exact le_of_sq_le_sq hsq hnonneg

/-- `Real.rpow` form of the entry-bounded Hadamard inequality over `ℂ`:
`‖A.det‖ ≤ (m : ℝ) ^ ((m : ℝ) / 2) * B ^ m`. -/
theorem hadamard_det_norm_le_entry_bound_rpow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {B : ℝ}
    (hB : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (m : ℝ) ^ ((m : ℝ) / 2) * B ^ m := by
  rw [← sqrt_nat_pow_eq_rpow_half]
  exact hadamard_det_norm_le_entry_bound A hB

/-- Real entry-bounded Hadamard inequality:
if `∀ i j, |A i j| ≤ B`, then `|A.det| ≤ Real.sqrt ((m : ℝ) ^ m) * B ^ m`. -/
theorem hadamard_det_abs_le_entry_bound_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {B : ℝ}
    (hB : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ Real.sqrt ((m : ℝ) ^ m) * B ^ m := by
  let AC : Matrix (Fin m) (Fin m) ℂ := Complex.ofRealHom.mapMatrix A
  have hdet : ‖AC.det‖ = |A.det| := by
    dsimp only [AC]
    rw [← Complex.ofRealHom.map_det A]
    simp [Complex.norm_real]
  have hBC : ∀ i j, ‖AC i j‖ ≤ B := by
    intro i j
    simpa [AC, Complex.norm_real] using hB i j
  rw [← hdet]
  exact hadamard_det_norm_le_entry_bound AC hBC

/-- Heterogeneous row-entry Hadamard bound over `ℂ`:
if `∀ i j, ‖A i j‖ ≤ B i`, then `‖A.det‖ ≤ Real.sqrt ((m : ℝ) ^ m) * ∏ i, B i`. -/
theorem hadamard_det_norm_le_row_entry_bounds {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    {B : Fin m → ℝ} (hB : ∀ i j, ‖A i j‖ ≤ B i) :
    ‖A.det‖ ≤ Real.sqrt ((m : ℝ) ^ m) * ∏ i : Fin m, B i := by
  rcases m with _ | m
  · simp
  · have hBi0 : ∀ i : Fin m.succ, 0 ≤ B i := fun i => (norm_nonneg (A i 0)).trans (hB i 0)
    have hsq : ‖A.det‖ ^ 2 ≤ (Real.sqrt ((m.succ : ℝ) ^ m.succ) * ∏ i : Fin m.succ, B i) ^ 2 := by
      calc ‖A.det‖ ^ 2 ≤ ∏ i : Fin m.succ, ∑ j : Fin m.succ, ‖A i j‖ ^ 2 :=
            hadamard_det_norm_sq_le_prod_row_sum_sq A
        _ ≤ ∏ i : Fin m.succ, ((m.succ : ℝ) * B i ^ 2) := by
            refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) ?_
            intro i _
            calc ∑ j : Fin m.succ, ‖A i j‖ ^ 2 ≤ ∑ _j : Fin m.succ, B i ^ 2 :=
                  Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hB i j) 2
              _ = (m.succ : ℝ) * B i ^ 2 := by simp
        _ = (m.succ : ℝ) ^ m.succ * ∏ i : Fin m.succ, B i ^ 2 := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (Real.sqrt ((m.succ : ℝ) ^ m.succ) * ∏ i : Fin m.succ, B i) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg _) _), Finset.prod_pow]
    have hnonneg : 0 ≤ Real.sqrt ((m.succ : ℝ) ^ m.succ) * ∏ i : Fin m.succ, B i :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun i _ => hBi0 i)
    exact le_of_sq_le_sq hsq hnonneg

/-! ## Section 2: Strict Sharpening Over Leibniz (`m ^ (m / 2) < m!` for `m ≥ 3`) -/

private theorem prod_fin_succ_eq_factorial (m : ℕ) :
    ∏ i : Fin m, ((i : ℕ) + 1) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, mul_comm]

private theorem prod_fin_sub_eq_factorial (m : ℕ) :
    ∏ i : Fin m, (m - (i : ℕ)) = m.factorial := by
  have hrev : ∏ i : Fin m, (m - (i : ℕ)) = ∏ i : Fin m, ((i : ℕ) + 1) := by
    refine Fintype.prod_equiv (Fin.revPerm) _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hrev, prod_fin_succ_eq_factorial]

private theorem factorial_sq_eq_prod_pairs (m : ℕ) :
    m.factorial ^ 2 = ∏ i : Fin m, (((i : ℕ) + 1) * (m - (i : ℕ))) := by
  calc m.factorial ^ 2 = m.factorial * m.factorial := sq _
    _ = (∏ i : Fin m, ((i : ℕ) + 1)) * (∏ i : Fin m, (m - (i : ℕ))) := by
        rw [prod_fin_succ_eq_factorial, prod_fin_sub_eq_factorial]
    _ = ∏ i : Fin m, (((i : ℕ) + 1) * (m - (i : ℕ))) := Finset.prod_mul_distrib.symm

private theorem le_pair_prod {m : ℕ} (i : Fin m) :
    m ≤ ((i : ℕ) + 1) * (m - (i : ℕ)) := by
  have hi : (i : ℕ) < m := i.isLt
  have h1 : m - (i : ℕ) = (m - 1 - (i : ℕ)) + 1 := by omega
  rw [h1]
  have h2 : ((i : ℕ) + 1) * ((m - 1 - (i : ℕ)) + 1) =
      (i : ℕ) * (m - 1 - (i : ℕ)) + m := by
    have : (i : ℕ) + (m - 1 - (i : ℕ)) + 1 = m := by omega
    nlinarith
  omega

/-- Elementary pairing inequality: `m ^ m ≤ (m!) ^ 2` for every `m : ℕ`. -/
theorem pow_self_le_factorial_sq (m : ℕ) : m ^ m ≤ m.factorial ^ 2 := by
  rw [factorial_sq_eq_prod_pairs]
  calc m ^ m = ∏ _i : Fin m, m := by simp
    _ ≤ ∏ i : Fin m, (((i : ℕ) + 1) * (m - (i : ℕ))) :=
        Finset.prod_le_prod fun i _ => le_pair_prod i

/-- Strict pairing inequality: `m ^ m < (m!) ^ 2` for every `m ≥ 3`. -/
theorem pow_self_lt_factorial_sq {m : ℕ} (hm : 3 ≤ m) : m ^ m < m.factorial ^ 2 := by
  rw [factorial_sq_eq_prod_pairs]
  let i1 : Fin m := ⟨1, by omega⟩
  have hlt1 : m < ((i1 : ℕ) + 1) * (m - (i1 : ℕ)) := by
    change m < (1 + 1) * (m - 1)
    omega
  have hprod_pos : 0 < ∏ i ∈ Finset.univ.erase i1, m :=
    Finset.prod_pos fun _ _ => by omega
  have hrest : ∏ i ∈ Finset.univ.erase i1, m ≤
      ∏ i ∈ Finset.univ.erase i1, (((i : ℕ) + 1) * (m - (i : ℕ))) :=
    Finset.prod_le_prod fun i _ => le_pair_prod i
  calc m ^ m = ∏ _i : Fin m, m := by simp
    _ = m * ∏ i ∈ Finset.univ.erase i1, m :=
        (Finset.mul_prod_erase Finset.univ (fun _ : Fin m => m) (Finset.mem_univ i1)).symm
    _ < (((i1 : ℕ) + 1) * (m - (i1 : ℕ))) * ∏ i ∈ Finset.univ.erase i1, m :=
        Nat.mul_lt_mul_of_pos_right hlt1 hprod_pos
    _ ≤ (((i1 : ℕ) + 1) * (m - (i1 : ℕ))) *
          ∏ i ∈ Finset.univ.erase i1, (((i : ℕ) + 1) * (m - (i : ℕ))) :=
        Nat.mul_le_mul_left _ hrest
    _ = ∏ i : Fin m, (((i : ℕ) + 1) * (m - (i : ℕ))) :=
        Finset.mul_prod_erase Finset.univ (fun i : Fin m => ((i : ℕ) + 1) * (m - (i : ℕ)))
          (Finset.mem_univ i1)

/-- Non-strict comparison for all `m : ℕ`: `Real.sqrt ((m : ℝ) ^ m) ≤ (m.factorial : ℝ)`. -/
theorem hadamard_le_leibniz (m : ℕ) : Real.sqrt ((m : ℝ) ^ m) ≤ (m.factorial : ℝ) := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact_mod_cast pow_self_le_factorial_sq m

/-- Strict sharpening over Leibniz for every `m ≥ 3`:
`Real.sqrt ((m : ℝ) ^ m) < (m.factorial : ℝ)`. -/
theorem hadamard_strictly_sharpens_leibniz {m : ℕ} (hm : 3 ≤ m) :
    Real.sqrt ((m : ℝ) ^ m) < (m.factorial : ℝ) := by
  rw [Real.sqrt_lt' (Nat.cast_pos.mpr (Nat.factorial_pos m))]
  exact_mod_cast pow_self_lt_factorial_sq hm

/-- `rpow` form of the strict sharpening over Leibniz for every `m ≥ 3`:
`(m : ℝ) ^ ((m : ℝ) / 2) < (m.factorial : ℝ)`. -/
theorem hadamard_strictly_sharpens_leibniz_rpow {m : ℕ} (hm : 3 ≤ m) :
    (m : ℝ) ^ ((m : ℝ) / 2) < (m.factorial : ℝ) := by
  rw [← sqrt_nat_pow_eq_rpow_half]
  exact hadamard_strictly_sharpens_leibniz hm

/-- Logarithmic form of the CDT archimedean determinant constant reduction:
for every `m ≥ 3`, `((m : ℝ) / 2) * Real.log (m : ℝ) < Real.log (m.factorial : ℝ)`. -/
theorem hadamard_log_strictly_lt_leibniz_log {m : ℕ} (hm : 3 ≤ m) :
    ((m : ℝ) / 2) * Real.log (m : ℝ) < Real.log (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt := hadamard_strictly_sharpens_leibniz_rpow hm
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hm_pos _) hlt
  rwa [Real.log_rpow hm_pos] at hlog

/-! ## Section 3: Tightened CDT `S5` Evaluation-Determinant Vanishing Criteria -/

/-- General integer-clearing vanishing criterion: if `Dc * A.det ∈ ℤ` (`0 < Dc`) and
`(Dc : ℝ) * ‖A.det‖ < 1`, then `A.det = 0`. -/
theorem det_eq_zero_of_int_clear_norm_lt_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {Dc : ℕ}
    (hDc : 0 < Dc) (hint : ∃ a : ℤ, (Dc : ℂ) * A.det = (a : ℂ))
    (hsmall : (Dc : ℝ) * ‖A.det‖ < 1) : A.det = 0 := by
  obtain ⟨a, ha⟩ := hint
  have hnorm : |(a : ℝ)| = (Dc : ℝ) * ‖A.det‖ := by
    have h := congrArg norm ha
    simpa [norm_mul, Complex.norm_natCast, Complex.norm_intCast] using h.symm
  have hle : |(a : ℝ)| < 1 := by linarith
  have ha0 : a = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  rw [ha0, Int.cast_zero] at ha
  exact (mul_eq_zero.mp ha).resolve_left (Nat.cast_ne_zero.mpr hDc.ne')

/-- Hadamard integer-clearing vanishing criterion: if `D_clear * det A ∈ ℤ` (`D_clear > 0`),
`∀ i j, ‖A i j‖ ≤ B`, and `Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) * B ^ m < 1`,
then `A.det = 0`. -/
theorem det_eq_zero_of_int_clear_hadamard_lt_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    {D_clear : ℕ} {B : ℝ} (hD : 0 < D_clear) (hB : ∀ i j, ‖A i j‖ ≤ B)
    (hint : ∃ a : ℤ, (D_clear : ℂ) * A.det = (a : ℂ))
    (hsmall : Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) * B ^ m < 1) : A.det = 0 := by
  refine det_eq_zero_of_int_clear_norm_lt_one A hD hint ?_
  have hdet := hadamard_det_norm_le_entry_bound A hB
  have hmul : (D_clear : ℝ) * ‖A.det‖ ≤ (D_clear : ℝ) * (Real.sqrt ((m : ℝ) ^ m) * B ^ m) :=
    mul_le_mul_of_nonneg_left hdet (Nat.cast_nonneg _)
  linarith

/-- Under the Hadamard smallness condition `√(m ^ m) * D_clear * (M * (r / R) ^ N) ^ m < 1`,
the cleared evaluation determinant has norm `< 1`. -/
theorem holonomy_eval_matrix_det_lt_one_hadamard {m N : ℕ} {G : Fin m → ℂ → ℂ} {pts : Fin m → ℂ}
    {R M r : ℝ} {D_clear : ℕ} (hR : 0 < R)
    (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R)
    (hpts : ∀ j, pts j ∈ Metric.closedBall (0 : ℂ) r)
    (hsmall : Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) * (M * (r / R) ^ N) ^ m < 1) :
    ‖(D_clear : ℂ) * (Matrix.of fun i j => G i (pts j)).det‖ < 1 := by
  rw [norm_mul, Complex.norm_natCast]
  have hdet := hadamard_det_norm_le_entry_bound (Matrix.of fun i j => G i (pts j))
    (holonomy_eval_matrix_entry_bound hR hG hM hvan hrR hpts)
  have hmul : (D_clear : ℝ) * ‖(Matrix.of fun i j => G i (pts j)).det‖ ≤
      (D_clear : ℝ) * (Real.sqrt ((m : ℝ) ^ m) * (M * (r / R) ^ N) ^ m) :=
    mul_le_mul_of_nonneg_left hdet (Nat.cast_nonneg _)
  linarith

/-- Tightened CDT `S5` evaluation-determinant vanishing criterion (Hadamard bound):
combines `schwarz_pow_bound_of_iteratedDeriv_eq_zero`, `hadamard_det_norm_le_entry_bound`, and
integer clearing to force `det (G i (pts j)) = 0` whenever
`Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) * (M * (r / R) ^ N) ^ m < 1`. -/
theorem holonomy_eval_matrix_det_eq_zero_hadamard {m N : ℕ} {G : Fin m → ℂ → ℂ} {pts : Fin m → ℂ}
    {R M r : ℝ} {D_clear : ℕ} (hR : 0 < R)
    (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R)
    (hpts : ∀ j, pts j ∈ Metric.closedBall (0 : ℂ) r) (hD : 0 < D_clear)
    (hint : ∃ a : ℤ, (D_clear : ℂ) * (Matrix.of fun i j => G i (pts j)).det = (a : ℂ))
    (hsmall : Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) * (M * (r / R) ^ N) ^ m < 1) :
    (Matrix.of fun i j => G i (pts j)).det = 0 :=
  det_eq_zero_of_int_clear_hadamard_lt_one (Matrix.of fun i j => G i (pts j)) hD
    (holonomy_eval_matrix_entry_bound hR hG hM hvan hrR hpts) hint hsmall

/-- `rpow` variant of `holonomy_eval_matrix_det_eq_zero_hadamard` with
`(m : ℝ) ^ ((m : ℝ) / 2)`. -/
theorem holonomy_eval_matrix_det_eq_zero_hadamard_rpow {m N : ℕ} {G : Fin m → ℂ → ℂ}
    {pts : Fin m → ℂ} {R M r : ℝ} {D_clear : ℕ} (hR : 0 < R)
    (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R)
    (hpts : ∀ j, pts j ∈ Metric.closedBall (0 : ℂ) r) (hD : 0 < D_clear)
    (hint : ∃ a : ℤ, (D_clear : ℂ) * (Matrix.of fun i j => G i (pts j)).det = (a : ℂ))
    (hsmall : (m : ℝ) ^ ((m : ℝ) / 2) * (D_clear : ℝ) * (M * (r / R) ^ N) ^ m < 1) :
    (Matrix.of fun i j => G i (pts j)).det = 0 := by
  rw [← sqrt_nat_pow_eq_rpow_half] at hsmall
  exact holonomy_eval_matrix_det_eq_zero_hadamard hR hG hM hvan hrR hpts hD hint hsmall

/-- Tightened CDT `S5` evaluation-determinant contradiction (contrapositive form):
a nonzero integral-cleared evaluation determinant forces
`1 ≤ Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) * (M * (r / R) ^ N) ^ m`, strictly improving
`HolonomyCauchyAndVandermonde.S5_evaluation_determinant_contradiction` for all `m ≥ 3`. -/
theorem S5_hadamard_evaluation_determinant_contradiction {m N : ℕ} {G : Fin m → ℂ → ℂ}
    {pts : Fin m → ℂ} {R M r : ℝ} {D_clear : ℕ} (hR : 0 < R)
    (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R)
    (hpts : ∀ j, pts j ∈ Metric.closedBall (0 : ℂ) r) (hD : 0 < D_clear)
    (hint : ∃ a : ℤ, (D_clear : ℂ) * (Matrix.of fun i j => G i (pts j)).det = (a : ℂ))
    (hdet : (Matrix.of fun i j => G i (pts j)).det ≠ 0) :
    1 ≤ Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) * (M * (r / R) ^ N) ^ m := by
  by_contra hlt
  exact hdet (holonomy_eval_matrix_det_eq_zero_hadamard hR hG hM hvan hrR hpts hD hint
    (not_le.mp hlt))

/-- Roots-of-unity specialization of `holonomy_eval_matrix_det_eq_zero_hadamard` at
`pts j = (r : ℂ) * ζ ^ (j : ℕ)`. -/
theorem holonomy_eval_roots_of_unity_det_eq_zero_hadamard {m N : ℕ} {G : Fin m → ℂ → ℂ} {ζ : ℂ}
    {R M r : ℝ} {D_clear : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m) (hr : 0 ≤ r)
    (hR : 0 < R) (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R) (hD : 0 < D_clear)
    (hint : ∃ a : ℤ,
      (D_clear : ℂ) * (Matrix.of fun i (j : Fin m) => G i ((r : ℂ) * ζ ^ (j : ℕ))).det = (a : ℂ))
    (hsmall : Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) * (M * (r / R) ^ N) ^ m < 1) :
    (Matrix.of fun i (j : Fin m) => G i ((r : ℂ) * ζ ^ (j : ℕ))).det = 0 := by
  refine holonomy_eval_matrix_det_eq_zero_hadamard hR hG hM hvan hrR (fun j => ?_) hD hint hsmall
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, norm_root_of_unity_pow hm hζ, mul_one]

/-- Heterogeneous per-row CDT `S5` evaluation-determinant vanishing criterion:
allows distinct sphere bounds `M i` and distinct vanishing orders `N i` for each row `G i`. -/
theorem holonomy_eval_matrix_det_eq_zero_hadamard_row_bounds {m : ℕ} {N : Fin m → ℕ}
    {G : Fin m → ℂ → ℂ} {pts : Fin m → ℂ} {R r : ℝ} {M : Fin m → ℝ} {D_clear : ℕ} (hR : 0 < R)
    (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M i)
    (hvan : ∀ i, ∀ k : ℕ, k < N i → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R)
    (hpts : ∀ j, pts j ∈ Metric.closedBall (0 : ℂ) r) (hD : 0 < D_clear)
    (hint : ∃ a : ℤ, (D_clear : ℂ) * (Matrix.of fun i j => G i (pts j)).det = (a : ℂ))
    (hsmall : Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) *
      (∏ i : Fin m, M i * (r / R) ^ (N i)) < 1) :
    (Matrix.of fun i j => G i (pts j)).det = 0 := by
  refine det_eq_zero_of_int_clear_norm_lt_one (Matrix.of fun i j => G i (pts j)) hD hint ?_
  have hentry : ∀ i j : Fin m,
      ‖(Matrix.of fun i j => G i (pts j)) i j‖ ≤ M i * (r / R) ^ (N i) := by
    intro i j
    rw [Matrix.of_apply]
    exact schwarz_pow_bound_of_iteratedDeriv_eq_zero hR (hG i) (hM i) (hvan i) hrR (pts j) (hpts j)
  have hdet := hadamard_det_norm_le_row_entry_bounds (Matrix.of fun i j => G i (pts j)) hentry
  have hmul : (D_clear : ℝ) * ‖(Matrix.of fun i j => G i (pts j)).det‖ ≤
      (D_clear : ℝ) * (Real.sqrt ((m : ℝ) ^ m) * ∏ i : Fin m, M i * (r / R) ^ (N i)) :=
    mul_le_mul_of_nonneg_left hdet (Nat.cast_nonneg _)
  linarith

/-! ## Section 4: Sharpness & O3 Witnesses -/

/-- The `2×2` Walsh–Hadamard matrix `!![1, 1; 1, -1]` over `ℂ`. -/
def walshHadamard2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 1; 1, -1]

/-- O3 sharpness witness: the scaled `2×2` Walsh–Hadamard matrix `B • !![1, 1; 1, -1]` (`0 ≤ B`)
has every entry of norm `≤ B` and achieves exact equality `‖det‖ = Real.sqrt (2 ^ 2) * B ^ 2`
in `hadamard_det_norm_le_entry_bound` (and exact equality in the row-norm Hadamard inequality). -/
theorem o3_hadamard_bound_sharp_2x2 {B : ℝ} (hB : 0 ≤ B) :
    (∀ i j : Fin 2, ‖((B : ℂ) • walshHadamard2) i j‖ ≤ B) ∧
    ‖((B : ℂ) • walshHadamard2).det‖ = Real.sqrt ((2 : ℝ) ^ 2) * B ^ 2 ∧
    ‖((B : ℂ) • walshHadamard2).det‖ ^ 2 =
      ∏ i : Fin 2, ∑ j : Fin 2, ‖((B : ℂ) • walshHadamard2) i j‖ ^ 2 := by
  have hdet : ((B : ℂ) • walshHadamard2).det = -(2 : ℂ) * (B : ℂ) ^ 2 := by
    simp [walshHadamard2, Matrix.det_fin_two]
    ring
  have hdet_norm : ‖((B : ℂ) • walshHadamard2).det‖ = 2 * B ^ 2 := by
    rw [hdet, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hB]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 2) = 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [walshHadamard2, Complex.norm_real, abs_of_nonneg hB]
  · rw [hdet_norm, hsqrt]
  · rw [hdet_norm, Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.smul_apply, smul_eq_mul, walshHadamard2, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_neg,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
    ring

/-- O3 sharpness witness for scaled identity matrices `B • 1` in every dimension `m`:
achieves exact equality in `hadamard_det_norm_sq_le_prod_row_sum_sq`. -/
theorem o3_hadamard_bound_sharp_scaled_id (m : ℕ) (B : ℂ) :
    ‖(B • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2 =
      ∏ i : Fin m, ∑ j : Fin m, ‖(B • (1 : Matrix (Fin m) (Fin m) ℂ)) i j‖ ^ 2 := by
  refine hadamard_det_norm_sq_eq_of_orthogonal_rows _ ?_
  intro i k hik
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply_ne (Ne.symm hik)]
  · simp [Matrix.one_apply_ne hij]

/-- O3 sharpness witness in EVERY dimension `m ≥ 1`: the `B`-scaled `m × m` roots-of-unity
Vandermonde / DFT matrix has all entries of norm `≤ B` and achieves exact equality
`‖det‖ = Real.sqrt ((m : ℝ) ^ m) * B ^ m` in `hadamard_det_norm_le_entry_bound`, proving that the
constant `√(m ^ m) = m ^ (m / 2)` cannot be improved in any dimension. -/
theorem o3_hadamard_bound_sharp_roots_of_unity {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {B : ℝ} (hB : 0 ≤ B) :
    let A : Matrix (Fin m) (Fin m) ℂ :=
      (B : ℂ) • Matrix.vandermonde (fun k : Fin m => ζ ^ (k : ℕ))
    (∀ i j : Fin m, ‖A i j‖ ≤ B) ∧
    ‖A.det‖ = Real.sqrt ((m : ℝ) ^ m) * B ^ m := by
  intro A
  have hm0 : 0 < m := hm
  constructor
  · intro i j
    simp only [A, Matrix.smul_apply, smul_eq_mul, Matrix.vandermonde_apply, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB, norm_pow,
      norm_root_of_unity_pow hm0 hζ, one_pow, mul_one, le_refl]
  · have hV : ‖(Matrix.vandermonde fun k : Fin m => ζ ^ (k : ℕ)).det‖ ^ 2 = (m : ℝ) ^ m := by
      have h1 := vandermonde_det_scaled_roots_norm_sq hm hζ one_pos
      simpa using h1
    have hVnorm : ‖(Matrix.vandermonde fun k : Fin m => ζ ^ (k : ℕ)).det‖ =
        Real.sqrt ((m : ℝ) ^ m) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hV]
    simp only [A, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hB, hVnorm, mul_comm]

/-- Concrete `m = 3` threshold separation witness (`B = 4 / 7`, `D_clear = 1`):
Hadamard certifies `√(3 ^ 3) * (4 / 7) ^ 3 < 1`, whereas Leibniz gives `3! * (4 / 7) ^ 3 > 1`. -/
theorem o3_hadamard_beats_leibniz_m3 :
    Real.sqrt ((3 : ℝ) ^ (3 : ℕ)) * (4 / 7 : ℝ) ^ (3 : ℕ) < 1 ∧
    1 < ((Nat.factorial 3 : ℕ) : ℝ) * (4 / 7 : ℝ) ^ (3 : ℕ) := by
  constructor
  · have hpos : (0 : ℝ) < (7 / 4 : ℝ) ^ (3 : ℕ) := by positivity
    rw [show (4 / 7 : ℝ) ^ (3 : ℕ) = ((7 / 4 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num]
    rw [mul_inv_lt_iff₀ hpos, one_mul, Real.sqrt_lt' hpos]
    norm_num
  · norm_num [Nat.factorial]

/-- Uniform `∀ m ≥ 3` threshold separation: in every dimension `m ≥ 3`, there exists a positive
entry bound `B > 0` for which the Hadamard determinant bound is `< 1` while the Leibniz factorial
bound is `> 1`. -/
theorem o3_hadamard_strictly_improves_leibniz_threshold {m : ℕ} (hm : 3 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ Real.sqrt ((m : ℝ) ^ m) * B ^ m < 1 ∧ 1 < (m.factorial : ℝ) * B ^ m := by
  have hlt := hadamard_strictly_sharpens_leibniz hm
  have hHpos : 0 < Real.sqrt ((m : ℝ) ^ m) :=
    Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (by omega)) m)
  have hLpos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  let t : ℝ := 2 / (Real.sqrt ((m : ℝ) ^ m) + (m.factorial : ℝ))
  have htpos : 0 < t := div_pos two_pos (add_pos hHpos hLpos)
  refine ⟨t ^ ((m : ℝ)⁻¹), Real.rpow_pos_of_pos htpos _, ?_, ?_⟩
  · have hpow : (t ^ ((m : ℝ)⁻¹)) ^ m = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hpow]
    dsimp only [t]
    rw [mul_div_assoc', div_lt_iff₀ (add_pos hHpos hLpos)]
    linarith
  · have hpow : (t ^ ((m : ℝ)⁻¹)) ^ m = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hpow]
    dsimp only [t]
    rw [mul_div_assoc', lt_div_iff₀ (add_pos hHpos hLpos)]
    linarith

/-- The statement of `holonomy_eval_matrix_det_eq_zero_hadamard` with strict `< 1` weakened to
`≤ 1`. -/
def HadamardEvalDetWeakThreshold : Prop :=
  ∀ (m N : ℕ) (G : Fin m → ℂ → ℂ) (pts : Fin m → ℂ) (R M r : ℝ) (D_clear : ℕ),
    0 < R →
    (∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R)) →
    (∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M) →
    (∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) →
    r ≤ R →
    (∀ j, pts j ∈ Metric.closedBall (0 : ℂ) r) →
    0 < D_clear →
    (∃ a : ℤ, (D_clear : ℂ) * (Matrix.of fun i j => G i (pts j)).det = (a : ℂ)) →
    Real.sqrt ((m : ℝ) ^ m) * (D_clear : ℝ) * (M * (r / R) ^ N) ^ m ≤ 1 →
    (Matrix.of fun i j => G i (pts j)).det = 0

/-- O3 hypothesis-necessity witness: weakening `< 1` to `≤ 1` in
`holonomy_eval_matrix_det_eq_zero_hadamard` is false, witnessed by the `2×2` scaled
Walsh–Hadamard analytic evaluation family `G 0 z = (√2)⁻¹`, `G 1 z = (√2)⁻¹ * z` at
`pts = ![1, -1]` on `closedBall 0 1` (`det = -1 ∈ ℤ`, threshold `= 1`). -/
theorem o3_hadamard_s5_strict_lt_one_necessary : ¬ HadamardEvalDetWeakThreshold := by
  intro h
  let c : ℝ := (Real.sqrt 2)⁻¹
  let G : Fin 2 → ℂ → ℂ := ![fun _ => (c : ℂ), fun z => (c : ℂ) * z]
  let pts : Fin 2 → ℂ := ![(1 : ℂ), -1]
  have hc0 : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  have hmat : (Matrix.of fun i j : Fin 2 => G i (pts j)) = (c : ℂ) • walshHadamard2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, pts, walshHadamard2]
  have hdet : (Matrix.of fun i j : Fin 2 => G i (pts j)).det = -1 := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    have hw : walshHadamard2.det = -2 := by
      simp [walshHadamard2, Matrix.det_fin_two]; ring
    rw [hw]
    have hcsq : ((c : ℂ)) ^ 2 = (2 : ℂ)⁻¹ := by
      have hr : c ^ 2 = (2 : ℝ)⁻¹ := by
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Complex.ofReal_pow, hr]
      norm_num
    rw [hcsq]
    norm_num
  have hzero := h 2 0 G pts 1 c 1 1 one_pos
    (by
      intro i
      fin_cases i
      · exact (differentiable_const _).diffContOnCl
      · exact ((differentiable_const _).mul differentiable_id).diffContOnCl)
    (by
      intro i w hw
      have hw1 : ‖w‖ = 1 := by simpa using hw
      fin_cases i
      · simp [G, Complex.norm_real, abs_of_nonneg hc0]
      · simp [G, Complex.norm_real, abs_of_nonneg hc0, hw1])
    (fun _ _ hk => absurd hk (Nat.not_lt_zero _))
    le_rfl
    (by
      intro j
      fin_cases j <;> simp [pts])
    one_pos
    ⟨-1, by rw [hdet]; norm_num⟩
    (by
      have hcsq : c ^ 2 = (2 : ℝ)⁻¹ := by
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [hcsq])
  rw [hdet] at hzero
  norm_num at hzero

end PiTower.HadamardDeterminantBound
