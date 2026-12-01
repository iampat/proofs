import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.TijdemanZeroEstimate
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.Round8PureGmTrdegTwo
import PiTower.Verified.HermiteLindemann

/-!
# Round 8 Wave 9 (`w9_a2_bivar_siegel_gm98_engine`): Bivariate `ℤ[X][Y]` Siegel/Norm/Schwarz Engine on `9 × 8` Pure `𝔾_m^8`

Module 2 of the Chow-free `trdeg ≥ 3` Lean 4 engine (`4σ` threshold: `9 * 8 = 72 > 68 = 4 * 17`).

## Main Formalized Components (`PiTower.Staging.W9A2BivarSiegelGm98`)

1. **Bivariate `ℤ[X][Y]` (`Polynomial (Polynomial ℤ)`) Infrastructure (Section 1–2):**
   - `degX`, `degY`, `bivarNorm`, `bivarMonomial`, `bivarEvalHom`, `bivarEval`
   - Subadditivity/submultiplicativity of `degX`, `degY`, `bivarNorm`, evaluation upper bound
     `norm_bivarEval_le_bivarNorm`, non-vanishing `bivarEval_ne_zero_of_algIndep` when
     `AlgebraicIndependent ℚ ![α, β]`, plus determinant & adjugate bounds.

2. **Bivariate Multiplication Tables & Norm-Elimination over `K / ℚ(α, β)` (Section 3–4):**
   - `BivarRep`, `exists_bivar_poly_frac`, `exists_bivar_package`
   - `bivar_norm_step` and `bivar_norm_elimination_of_coords` (producing nonzero
     `P : Polynomial (Polynomial ℤ)` with controlled `degX`, `degY`, `log (bivarNorm P)`,
     and `‖bivarEval α β P‖ ≤ C_eval * ‖z‖`).

3. **`9 × 8` Pure `𝔾_m^8` Siegel + Tijdeman + Schwarz Engine (Section 5–6):**
   - `bivar_gm98_siegel_step` with bivariate polynomial coefficients `c_λ ∈ ℤ[X][Y]`
     (canceling the `L_α^2` dimension factor on both sides of Siegel's lemma),
   - `gm98_exists_grid_ne_zero`, `gm98_schwarz_grid_bound`, `gm98_core_step`,
   - `bivar_gm98_core_seq`, `bivar_gm98_exists_small_poly_seq`,
     `bivar_gm98_exists_small_poly_seq_pow18`, and `bivar_gm98_exists_small_poly_seq_log`.

4. **O3 Hypothesis-Necessity Controls (Section 7):**
   - Rank-0 (`x = 0`, `y = 0`), rank-1 (`x_i = i + 1`, `y_j = j + 1`), rank-2 × rank-1,
     non-injectivity of rank-1 grid/frequency maps, and collapse of `bivarEval α α`.
-/

namespace PiTower.Staging.W9A2BivarSiegelGm98

open scoped Polynomial
open PiTower.PiTowerTrdegTwo

/-! ## Section 1: Bivariate `ℤ[X][Y]` (`Polynomial (Polynomial ℤ)`) Degrees, `ℓ¹`-Norm & Evaluation -/

section BivarPoly

/-- Degree in `Y` (the outer polynomial variable) of `P : Polynomial (Polynomial ℤ)`. -/
noncomputable def degY (P : Polynomial (Polynomial ℤ)) : ℕ := P.natDegree

/-- Degree in `X` (maximum `natDegree` of `Y`-coefficients) of `P : Polynomial (Polynomial ℤ)`. -/
noncomputable def degX (P : Polynomial (Polynomial ℤ)) : ℕ :=
  P.support.sup (fun j => (P.coeff j).natDegree)

/-- `ℓ¹` norm (sum of `polyLen` of all `Y`-coefficients) of `P : Polynomial (Polynomial ℤ)`. -/
noncomputable def bivarNorm (P : Polynomial (Polynomial ℤ)) : ℕ :=
  ∑ j ∈ P.support, polyLen (P.coeff j)

/-- Bivariate monomial `c * X^i * Y^j` in `Polynomial (Polynomial ℤ)`. -/
noncomputable def bivarMonomial (c : ℤ) (i j : ℕ) : Polynomial (Polynomial ℤ) :=
  Polynomial.monomial j (Polynomial.monomial i c)

/-- Evaluation ring homomorphism `Polynomial (Polynomial ℤ) →+* ℂ` sending `X ↦ α`, `Y ↦ β`. -/
noncomputable def bivarEvalHom (α β : ℂ) : Polynomial (Polynomial ℤ) →+* ℂ :=
  Polynomial.eval₂RingHom (Polynomial.aeval α).toRingHom β

/-- Evaluation of `P : Polynomial (Polynomial ℤ)` at `(X, Y) = (α, β)`. -/
noncomputable def bivarEval (α β : ℂ) (P : Polynomial (Polynomial ℤ)) : ℂ :=
  bivarEvalHom α β P

theorem intCast_eq_C_C (c : ℤ) :
    (c : Polynomial (Polynomial ℤ)) = Polynomial.C (Polynomial.C c) := by
  rw [← Polynomial.C_eq_intCast, ← Polynomial.C_eq_intCast, Int.cast_id]

theorem degX_le_iff {P : Polynomial (Polynomial ℤ)} {d : ℕ} :
    degX P ≤ d ↔ ∀ j, (P.coeff j).natDegree ≤ d := by
  unfold degX
  rw [Finset.sup_le_iff]
  constructor
  · intro h j
    by_cases hj : j ∈ P.support
    · exact h j hj
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.natDegree_zero]
      exact Nat.zero_le d
  · intro h j _
    exact h j

theorem degX_zero : degX 0 = 0 := by simp [degX]

theorem degX_one : degX 1 = 0 := by
  refine Nat.eq_zero_of_le_zero (degX_le_iff.mpr fun j => ?_)
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

theorem degX_C (p : ℤ[X]) : degX (Polynomial.C p) = p.natDegree := by
  refine le_antisymm (degX_le_iff.mpr fun j => ?_) ?_
  · rw [Polynomial.coeff_C]
    split_ifs <;> simp
  · simpa using degX_le_iff.mp (le_refl (degX (Polynomial.C p))) 0

theorem degX_intCast (c : ℤ) : degX (c : Polynomial (Polynomial ℤ)) = 0 := by
  rw [intCast_eq_C_C, degX_C, Polynomial.natDegree_C]

theorem degX_add_le (P Q : Polynomial (Polynomial ℤ)) :
    degX (P + Q) ≤ max (degX P) (degX Q) := by
  rw [degX_le_iff]
  intro j
  rw [Polynomial.coeff_add]
  have hP := degX_le_iff.mp (le_refl (degX P)) j
  have hQ := degX_le_iff.mp (le_refl (degX Q)) j
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hP.trans (le_max_left _ _))
    (hQ.trans (le_max_right _ _)))

theorem degX_sum_le_of_forall_le {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℤ)) (d : ℕ) (hf : ∀ a ∈ s, degX (f a) ≤ d) :
    degX (∑ a ∈ s, f a) ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp [degX_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (degX_add_le _ _).trans (max_le (hf a (Finset.mem_insert_self a t)) ?_)
    exact ih fun b hb => hf b (Finset.mem_insert_of_mem hb)

theorem degX_mul_le (P Q : Polynomial (Polynomial ℤ)) :
    degX (P * Q) ≤ degX P + degX Q := by
  rw [degX_le_iff]
  intro n
  rw [Polynomial.coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ij _ => ?_
  have hP := degX_le_iff.mp (le_refl (degX P)) ij.1
  have hQ := degX_le_iff.mp (le_refl (degX Q)) ij.2
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hQ)

theorem degX_pow_le (P : Polynomial (Polynomial ℤ)) (k : ℕ) :
    degX (P ^ k) ≤ k * degX P := by
  induction k with
  | zero => simp [degX_one]
  | succ k ih =>
    rw [pow_succ]
    calc degX (P ^ k * P) ≤ degX (P ^ k) + degX P := degX_mul_le _ _
      _ ≤ k * degX P + degX P := Nat.add_le_add_right ih _
      _ = (k + 1) * degX P := by ring

theorem degX_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℤ)) :
    degX (∏ a ∈ s, f a) ≤ ∑ a ∈ s, degX (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [degX_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degX_mul_le _ _).trans (Nat.add_le_add_left ih _)

theorem degX_bivarMonomial_le (c : ℤ) (i j : ℕ) :
    degX (bivarMonomial c i j) ≤ i := by
  rw [degX_le_iff]
  intro k
  rw [bivarMonomial]
  by_cases hjk : j = k
  · subst hjk
    simp [Polynomial.coeff_monomial]
    split_ifs <;> simp
  · simp [Polynomial.coeff_monomial, hjk]

theorem degY_zero : degY 0 = 0 := Polynomial.natDegree_zero

theorem degY_one : degY 1 = 0 := Polynomial.natDegree_one

theorem degY_C (p : ℤ[X]) : degY (Polynomial.C p) = 0 := Polynomial.natDegree_C p

theorem degY_intCast (c : ℤ) : degY (c : Polynomial (Polynomial ℤ)) = 0 := by
  rw [intCast_eq_C_C, degY_C]

theorem degY_add_le (P Q : Polynomial (Polynomial ℤ)) :
    degY (P + Q) ≤ max (degY P) (degY Q) :=
  Polynomial.natDegree_add_le P Q

theorem degY_sum_le_of_forall_le {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℤ)) (d : ℕ) (hf : ∀ a ∈ s, degY (f a) ≤ d) :
    degY (∑ a ∈ s, f a) ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le s f hf

theorem degY_mul_le (P Q : Polynomial (Polynomial ℤ)) :
    degY (P * Q) ≤ degY P + degY Q :=
  Polynomial.natDegree_mul_le

theorem degY_pow_le (P : Polynomial (Polynomial ℤ)) (k : ℕ) :
    degY (P ^ k) ≤ k * degY P := by
  induction k with
  | zero => simp [degY_one]
  | succ k ih =>
    rw [pow_succ]
    calc degY (P ^ k * P) ≤ degY (P ^ k) + degY P := degY_mul_le _ _
      _ ≤ k * degY P + degY P := Nat.add_le_add_right ih _
      _ = (k + 1) * degY P := by ring

theorem degY_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℤ)) :
    degY (∏ a ∈ s, f a) ≤ ∑ a ∈ s, degY (f a) :=
  Polynomial.natDegree_prod_le s f

theorem degY_bivarMonomial_le (c : ℤ) (i j : ℕ) :
    degY (bivarMonomial c i j) ≤ j :=
  Polynomial.natDegree_monomial_le (Polynomial.monomial i c)

theorem bivarNorm_eq_sum_of_support_subset (P : Polynomial (Polynomial ℤ)) {s : Finset ℕ}
    (hs : P.support ⊆ s) :
    bivarNorm P = ∑ j ∈ s, polyLen (P.coeff j) := by
  unfold bivarNorm
  refine Finset.sum_subset hs fun j _ hj => ?_
  rw [Polynomial.notMem_support_iff.mp hj, polyLen_zero]

theorem bivarNorm_zero : bivarNorm 0 = 0 := by simp [bivarNorm]

theorem bivarNorm_monomial (j : ℕ) (p : ℤ[X]) :
    bivarNorm (Polynomial.monomial j p) = polyLen p := by
  rw [bivarNorm_eq_sum_of_support_subset _ (Polynomial.support_monomial_subset j p)]
  simp [Polynomial.coeff_monomial]

theorem bivarNorm_C (p : ℤ[X]) : bivarNorm (Polynomial.C p) = polyLen p := by
  rw [← Polynomial.monomial_zero_left]
  exact bivarNorm_monomial 0 p

theorem bivarNorm_one : bivarNorm 1 = 1 := by
  rw [← Polynomial.C_1, bivarNorm_C, polyLen_one]

theorem bivarNorm_intCast (c : ℤ) : bivarNorm (c : Polynomial (Polynomial ℤ)) = c.natAbs := by
  rw [intCast_eq_C_C, bivarNorm_C, polyLen_C]

theorem bivarNorm_bivarMonomial (c : ℤ) (i j : ℕ) :
    bivarNorm (bivarMonomial c i j) = c.natAbs := by
  rw [bivarMonomial, bivarNorm_monomial, polyLen_monomial]

theorem bivarNorm_add_le (P Q : Polynomial (Polynomial ℤ)) :
    bivarNorm (P + Q) ≤ bivarNorm P + bivarNorm Q := by
  classical
  have hs : (P + Q).support ⊆ P.support ∪ Q.support := Polynomial.support_add
  rw [bivarNorm_eq_sum_of_support_subset _ hs,
    bivarNorm_eq_sum_of_support_subset P Finset.subset_union_left,
    bivarNorm_eq_sum_of_support_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Polynomial.coeff_add]
  exact polyLen_add_le _ _

theorem bivarNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℤ)) :
    bivarNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, bivarNorm (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bivarNorm_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (bivarNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem bivarNorm_mul_le (P Q : Polynomial (Polynomial ℤ)) :
    bivarNorm (P * Q) ≤ bivarNorm P * bivarNorm Q := by
  rw [Polynomial.mul_eq_sum_sum]
  refine (bivarNorm_sum_le _ _).trans ?_
  have hinner : ∀ i ∈ P.support,
      bivarNorm (Q.sum fun j a => Polynomial.monomial (i + j) (P.coeff i * a)) ≤
        polyLen (P.coeff i) * bivarNorm Q := by
    intro i _
    unfold Polynomial.sum
    refine (bivarNorm_sum_le _ _).trans ?_
    calc ∑ x ∈ Q.support, bivarNorm (Polynomial.monomial (i + x) (P.coeff i * Q.coeff x))
        = ∑ x ∈ Q.support, polyLen (P.coeff i * Q.coeff x) := by
          refine Finset.sum_congr rfl fun x _ => bivarNorm_monomial _ _
      _ ≤ ∑ x ∈ Q.support, polyLen (P.coeff i) * polyLen (Q.coeff x) := by
          refine Finset.sum_le_sum fun x _ => polyLen_mul_le _ _
      _ = polyLen (P.coeff i) * bivarNorm Q := by
          rw [← Finset.mul_sum]
          rfl
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.sum_mul]
  rfl

theorem bivarNorm_pow_le (P : Polynomial (Polynomial ℤ)) (k : ℕ) :
    bivarNorm (P ^ k) ≤ bivarNorm P ^ k := by
  induction k with
  | zero => simp [bivarNorm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (bivarNorm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem bivarNorm_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℤ)) :
    bivarNorm (∏ a ∈ s, f a) ≤ ∏ a ∈ s, bivarNorm (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bivarNorm_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (bivarNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem polyLen_coeff_le_bivarNorm (P : Polynomial (Polynomial ℤ)) (j : ℕ) :
    polyLen (P.coeff j) ≤ bivarNorm P := by
  by_cases hj : j ∈ P.support
  · exact Finset.single_le_sum (f := fun j => polyLen (P.coeff j))
      (fun _ _ => Nat.zero_le _) hj
  · rw [Polynomial.notMem_support_iff.mp hj, polyLen_zero]
    exact Nat.zero_le _

theorem natAbs_coeff_coeff_le_bivarNorm (P : Polynomial (Polynomial ℤ)) (nX nY : ℕ) :
    ((P.coeff nY).coeff nX).natAbs ≤ bivarNorm P :=
  (natAbs_coeff_le_polyLen (P.coeff nY) nX).trans (polyLen_coeff_le_bivarNorm P nY)

theorem one_le_bivarNorm_of_ne_zero {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) :
    1 ≤ bivarNorm P := by
  have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨j, hj⟩ := hsupp
  have hc : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hcsupp : (P.coeff j).support.Nonempty := Polynomial.support_nonempty.mpr hc
  obtain ⟨i, hi⟩ := hcsupp
  have hci : (P.coeff j).coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hpos : 1 ≤ ((P.coeff j).coeff i).natAbs := Int.natAbs_pos.mpr hci
  exact hpos.trans (natAbs_coeff_coeff_le_bivarNorm P i j)

theorem coeff_coeff_bivarMonomial_mul (c : ℤ) (i j : ℕ) (Q : Polynomial (Polynomial ℤ))
    (nX nY : ℕ) :
    ((bivarMonomial c i j * Q).coeff nY).coeff nX =
      c * (if i ≤ nX ∧ j ≤ nY then (Q.coeff (nY - j)).coeff (nX - i) else 0) := by
  have hb : bivarMonomial c i j =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ i) * Polynomial.X ^ j := by
    rw [bivarMonomial, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hb, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  by_cases hj : j ≤ nY
  · simp only [hj, ↓reduceIte, and_true]
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  · simp [hj]

theorem coeff_coeff_sum_bivarMonomial {d : ℕ} (a : Fin (d + 1) × Fin (d + 1) → ℤ)
    (u v : Fin (d + 1)) :
    ((∑ uv : Fin (d + 1) × Fin (d + 1),
      bivarMonomial (a uv) (uv.1 : ℕ) (uv.2 : ℕ)).coeff (v : ℕ)).coeff (u : ℕ) = a (u, v) := by
  simp only [Polynomial.finsetSum_coeff, bivarMonomial, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single (u, v)]
  · simp
  · intro uv _ huv
    by_cases hv : (uv.2 : ℕ) = (v : ℕ)
    · have hu : (uv.1 : ℕ) ≠ (u : ℕ) := by
        intro heq
        apply huv
        ext <;> simp [heq, hv]
      simp [hv, hu]
    · simp [hv]
  · intro hmem
    exact absurd (Finset.mem_univ (u, v)) hmem

theorem bivarEval_zero (α β : ℂ) : bivarEval α β 0 = 0 := map_zero _

theorem bivarEval_one (α β : ℂ) : bivarEval α β 1 = 1 := map_one _

theorem bivarEval_add (α β : ℂ) (P Q : Polynomial (Polynomial ℤ)) :
    bivarEval α β (P + Q) = bivarEval α β P + bivarEval α β Q := map_add _ _ _

theorem bivarEval_sub (α β : ℂ) (P Q : Polynomial (Polynomial ℤ)) :
    bivarEval α β (P - Q) = bivarEval α β P - bivarEval α β Q := map_sub _ _ _

theorem bivarEval_mul (α β : ℂ) (P Q : Polynomial (Polynomial ℤ)) :
    bivarEval α β (P * Q) = bivarEval α β P * bivarEval α β Q := map_mul _ _ _

theorem bivarEval_pow (α β : ℂ) (P : Polynomial (Polynomial ℤ)) (k : ℕ) :
    bivarEval α β (P ^ k) = bivarEval α β P ^ k := map_pow _ _ _

theorem bivarEval_sum {ι : Type*} (α β : ℂ) (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℤ)) :
    bivarEval α β (∑ a ∈ s, f a) = ∑ a ∈ s, bivarEval α β (f a) := map_sum _ _ _

theorem bivarEval_prod {ι : Type*} (α β : ℂ) (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℤ)) :
    bivarEval α β (∏ a ∈ s, f a) = ∏ a ∈ s, bivarEval α β (f a) := map_prod _ _ _

theorem bivarEval_C (α β : ℂ) (p : ℤ[X]) :
    bivarEval α β (Polynomial.C p) = Polynomial.aeval α p := by
  simp [bivarEval, bivarEvalHom]

theorem bivarEval_X (α β : ℂ) :
    bivarEval α β Polynomial.X = β := by
  simp [bivarEval, bivarEvalHom]

theorem bivarEval_intCast (α β : ℂ) (c : ℤ) :
    bivarEval α β (c : Polynomial (Polynomial ℤ)) = (c : ℂ) := by
  rw [intCast_eq_C_C, bivarEval_C]
  simp

theorem norm_bivarEval_le_bivarNorm (α β : ℂ) (P : Polynomial (Polynomial ℤ))
    {Θ : ℝ} (hΘ1 : 1 ≤ Θ) (hα : ‖α‖ ≤ Θ) (hβ : ‖β‖ ≤ Θ) {dX dY : ℕ}
    (hX : degX P ≤ dX) (hY : degY P ≤ dY) :
    ‖bivarEval α β P‖ ≤ (bivarNorm P : ℝ) * Θ ^ (dX + dY) := by
  have hsum : bivarEval α β P =
      ∑ j ∈ P.support, Polynomial.aeval α (P.coeff j) * β ^ j := by
    simp only [bivarEval, bivarEvalHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
    rfl
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  have hcast : (bivarNorm P : ℝ) * Θ ^ (dX + dY) =
      ∑ j ∈ P.support, (polyLen (P.coeff j) : ℝ) * Θ ^ dX * Θ ^ dY := by
    unfold bivarNorm
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hcast]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul, norm_pow]
  have hjdX : (P.coeff j).natDegree ≤ dX := degX_le_iff.mp hX j
  have hjdY : j ≤ dY := (Polynomial.le_natDegree_of_mem_supp j hj).trans hY
  have hae : ‖Polynomial.aeval α (P.coeff j)‖ ≤ (polyLen (P.coeff j) : ℝ) * Θ ^ dX :=
    norm_aeval_le_polyLen α (P.coeff j) hΘ1 hα hjdX
  have hpowβ : ‖β‖ ^ j ≤ Θ ^ dY :=
    (pow_le_pow_left₀ (norm_nonneg _) hβ j).trans (pow_le_pow_right₀ hΘ1 hjdY)
  exact mul_le_mul hae hpowβ (by positivity) (by positivity)

theorem bivarEval_ne_zero_of_algIndep {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) : bivarEval α β P ≠ 0 := by
  have hα : Transcendental ℚ α := hind.transcendental 0
  let e : Option Unit → Fin 2 := fun o => o.elim 1 (fun _ => 0)
  have he_inj : Function.Injective e := by
    intro a b hab
    cases a <;> cases b <;> simp [e] at hab ⊢
  have hopt : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim β (fun _ => α)) := by
    convert hind.comp e he_inj using 1
    funext o
    cases o <;> rfl
  have hα_ind : AlgebraicIndependent ℚ (fun _ : Unit => α) :=
    algebraicIndependent_unique_type_iff.mpr hα
  have hβ_tr : Transcendental (Algebra.adjoin ℚ (Set.range (fun _ : Unit => α))) β :=
    (hα_ind.option_iff_transcendental β).mp hopt
  let A := Algebra.adjoin ℚ (Set.range (fun _ : Unit => α))
  let αA : A := ⟨α, Algebra.subset_adjoin ⟨(), rfl⟩⟩
  let PA : Polynomial A := P.map (Polynomial.aeval αA).toRingHom
  have hPA_ne : PA ≠ 0 := by
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hP
    have hcoeff_ne : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    intro h0
    have hc0 := congrArg (fun q : Polynomial A => q.coeff j) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc0
    have hcC : ((Polynomial.aeval αA (P.coeff j) : A) : ℂ) = 0 := by
      simpa using congrArg Subtype.val hc0
    have hcoe : ((Polynomial.aeval αA (P.coeff j) : A) : ℂ) = Polynomial.aeval α (P.coeff j) := by
      have hhom : A.val.toRingHom.comp (Polynomial.aeval αA).toRingHom =
          (Polynomial.aeval (R := ℤ) α).toRingHom := by
        refine Polynomial.ringHom_ext' ?_ ?_
        · ext n; simp
        · simp [αA]
      exact RingHom.congr_fun hhom (P.coeff j)
    rw [hcoe] at hcC
    exact aeval_ne_zero_of_transcendental hα hcoeff_ne hcC
  have heval_eq : Polynomial.aeval β PA = bivarEval α β P := by
    have hhom : (Polynomial.aeval β).toRingHom.comp
        (Polynomial.mapRingHom (Polynomial.aeval αA).toRingHom) = bivarEvalHom α β := by
      refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
      · ext n; simp [bivarEvalHom]
      · simp [bivarEvalHom, αA]
      · simp [bivarEvalHom]
    exact RingHom.congr_fun hhom P
  intro h0
  rw [← heval_eq] at h0
  exact hβ_tr ⟨PA, hPA_ne, h0⟩

end BivarPoly

/-! ## Section 2: Degree and `ℓ¹`-Norm of Bivariate Determinants & Adjugates -/

section BivarDet

theorem degX_det_le {D : ℕ} (A : Matrix (Fin D) (Fin D) (Polynomial (Polynomial ℤ))) {d : ℕ}
    (hd : ∀ i j, degX (A i j) ≤ d) : degX A.det ≤ D * d := by
  rw [Matrix.det_apply']
  refine degX_sum_le_of_forall_le _ _ _ fun σ _ => ?_
  refine (degX_mul_le _ _).trans ?_
  have h1 : degX ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial (Polynomial ℤ))) = 0 :=
    degX_intCast _
  rw [h1, zero_add]
  refine (degX_prod_le _ _).trans ?_
  calc ∑ i : Fin D, degX (A (σ i) i) ≤ ∑ _i : Fin D, d :=
        Finset.sum_le_sum fun i _ => hd _ _
    _ = D * d := by simp

theorem degY_det_le {D : ℕ} (A : Matrix (Fin D) (Fin D) (Polynomial (Polynomial ℤ))) {d : ℕ}
    (hd : ∀ i j, degY (A i j) ≤ d) : degY A.det ≤ D * d := by
  rw [Matrix.det_apply']
  refine degY_sum_le_of_forall_le _ _ _ fun σ _ => ?_
  refine (degY_mul_le _ _).trans ?_
  have h1 : degY ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial (Polynomial ℤ))) = 0 :=
    degY_intCast _
  rw [h1, zero_add]
  refine (degY_prod_le _ _).trans ?_
  calc ∑ i : Fin D, degY (A (σ i) i) ≤ ∑ _i : Fin D, d :=
        Finset.sum_le_sum fun i _ => hd _ _
    _ = D * d := by simp

theorem bivarNorm_det_le {D : ℕ} (A : Matrix (Fin D) (Fin D) (Polynomial (Polynomial ℤ))) {h : ℕ}
    (hh : ∀ i j, bivarNorm (A i j) ≤ h) : bivarNorm A.det ≤ D.factorial * h ^ D := by
  rw [Matrix.det_apply']
  refine (bivarNorm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin D),
      bivarNorm ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial (Polynomial ℤ)) *
        ∏ i, A (σ i) i) ≤ h ^ D := by
    intro σ
    refine (bivarNorm_mul_le _ _).trans ?_
    have h1 : bivarNorm ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial (Polynomial ℤ))) = 1 := by
      rw [bivarNorm_intCast]
      exact Int.units_natAbs _
    rw [h1, one_mul]
    refine (bivarNorm_prod_le _ _).trans ?_
    calc ∏ i : Fin D, bivarNorm (A (σ i) i) ≤ ∏ _i : Fin D, h :=
          Finset.prod_le_prod fun i _ => hh _ _
      _ = h ^ D := by simp
  calc ∑ σ : Equiv.Perm (Fin D),
        bivarNorm ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial (Polynomial ℤ)) *
          ∏ i, A (σ i) i)
      ≤ ∑ _σ : Equiv.Perm (Fin D), h ^ D := Finset.sum_le_sum fun σ _ => hterm σ
    _ = D.factorial * h ^ D := by simp [Fintype.card_perm]

theorem bivar_adjugate_entry_bounds {D : ℕ}
    (M : Matrix (Fin D) (Fin D) (Polynomial (Polynomial ℤ))) {d h : ℕ}
    (hh : 1 ≤ h) (hMdx : ∀ i j, degX (M i j) ≤ d) (hMdy : ∀ i j, degY (M i j) ≤ d)
    (hMn : ∀ i j, bivarNorm (M i j) ≤ h) (j k : Fin D) :
    degX (M.adjugate j k) ≤ D * d ∧ degY (M.adjugate j k) ≤ D * d ∧
      bivarNorm (M.adjugate j k) ≤ D.factorial * h ^ D := by
  rw [Matrix.adjugate_apply]
  have hNdx : ∀ i' j', degX ((M.updateRow k (Pi.single j 1)) i' j') ≤ d := by
    intro i' j'
    rw [Matrix.updateRow_apply]
    split_ifs with hi
    · by_cases hj : j' = j
      · subst hj; simp [degX_one]
      · simp [Pi.single_eq_of_ne hj, degX_zero]
    · exact hMdx i' j'
  have hNdy : ∀ i' j', degY ((M.updateRow k (Pi.single j 1)) i' j') ≤ d := by
    intro i' j'
    rw [Matrix.updateRow_apply]
    split_ifs with hi
    · by_cases hj : j' = j
      · subst hj; simp [degY_one]
      · simp [Pi.single_eq_of_ne hj, degY_zero]
    · exact hMdy i' j'
  have hNn : ∀ i' j', bivarNorm ((M.updateRow k (Pi.single j 1)) i' j') ≤ h := by
    intro i' j'
    rw [Matrix.updateRow_apply]
    split_ifs with hi
    · by_cases hj : j' = j
      · subst hj; simpa [bivarNorm_one] using hh
      · simp [Pi.single_eq_of_ne hj, bivarNorm_zero]
    · exact hMn i' j'
  exact ⟨degX_det_le _ hNdx, degY_det_le _ hNdy, bivarNorm_det_le _ hNn⟩

end BivarDet

/-! ## Section 3: Bivariate Multiplication Tables (`BivarRep`) & Algebraic Package over `ℚ(α, β)` -/

section BivarRepSection

/-- `BivarRep α β ω b T d h u`: `b(α, β) ^ T * u` acts on `ω` via a `D × D` matrix over
`Polynomial (Polynomial ℤ)` of `degX, degY ≤ d` and `bivarNorm ≤ h`. -/
def BivarRep (α β : ℂ) {D : ℕ} (ω : Fin D → ℂ) (b : Polynomial (Polynomial ℤ))
    (T d h : ℕ) (u : ℂ) : Prop :=
  ∃ Q : Matrix (Fin D) (Fin D) (Polynomial (Polynomial ℤ)),
    (∀ i j, degX (Q i j) ≤ d) ∧ (∀ i j, degY (Q i j) ≤ d) ∧
    (∀ i j, bivarNorm (Q i j) ≤ h) ∧
    ∀ j, (bivarEval α β b) ^ T * u * ω j = ∑ i, bivarEval α β (Q i j) * ω i

section BivarRepCalculus

variable {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)}

theorem BivarRep.mono {T d h d' h' : ℕ} {u : ℂ} (hr : BivarRep α β ω b T d h u)
    (hd : d ≤ d') (hh : h ≤ h') : BivarRep α β ω b T d' h' u := by
  obtain ⟨Q, h1, h2, h3, h4⟩ := hr
  exact ⟨Q, fun i j => (h1 i j).trans hd, fun i j => (h2 i j).trans hd,
    fun i j => (h3 i j).trans hh, h4⟩

theorem bivarRep_one : BivarRep α β ω b 0 0 1 1 := by
  refine ⟨1, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun j => ?_⟩
  · by_cases hij : i = j
    · subst hij; simp [degX_one]
    · simp [Matrix.one_apply_ne hij, degX_zero]
  · by_cases hij : i = j
    · subst hij; simp [degY_one]
    · simp [Matrix.one_apply_ne hij, degY_zero]
  · by_cases hij : i = j
    · subst hij; simp [bivarNorm_one]
    · simp [Matrix.one_apply_ne hij, bivarNorm_zero]
  · rw [Finset.sum_eq_single j]
    · simp [bivarEval_one]
    · intro i _ hij
      simp [Matrix.one_apply_ne hij, bivarEval_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

theorem bivarRep_zero {T d : ℕ} : BivarRep α β ω b T d 0 0 :=
  ⟨0, by simp [degX_zero], by simp [degY_zero], by simp [bivarNorm_zero], by simp [bivarEval_zero]⟩

theorem BivarRep.mul {T d h T' d' h' : ℕ} {u u' : ℂ}
    (hr : BivarRep α β ω b T d h u) (hr' : BivarRep α β ω b T' d' h' u') :
    BivarRep α β ω b (T + T') (d + d') (D * (h * h')) (u * u') := by
  obtain ⟨Q, hQdx, hQdy, hQn, hQ⟩ := hr
  obtain ⟨Q', hQ'dx, hQ'dy, hQ'n, hQ'⟩ := hr'
  refine ⟨Q * Q', fun i j => ?_, fun i j => ?_, fun i j => ?_, fun j => ?_⟩
  · rw [Matrix.mul_apply]
    refine degX_sum_le_of_forall_le _ _ _ fun k _ => ?_
    exact (degX_mul_le _ _).trans (Nat.add_le_add (hQdx i k) (hQ'dx k j))
  · rw [Matrix.mul_apply]
    refine degY_sum_le_of_forall_le _ _ _ fun k _ => ?_
    exact (degY_mul_le _ _).trans (Nat.add_le_add (hQdy i k) (hQ'dy k j))
  · rw [Matrix.mul_apply]
    refine (bivarNorm_sum_le _ _).trans ?_
    calc ∑ k : Fin D, bivarNorm (Q i k * Q' k j) ≤ ∑ _k : Fin D, h * h' :=
          Finset.sum_le_sum fun k _ =>
            (bivarNorm_mul_le _ _).trans (Nat.mul_le_mul (hQn i k) (hQ'n k j))
      _ = D * (h * h') := by simp
  · calc (bivarEval α β b) ^ (T + T') * (u * u') * ω j
        = (bivarEval α β b) ^ T * u * ((bivarEval α β b) ^ T' * u' * ω j) := by ring
      _ = (bivarEval α β b) ^ T * u * ∑ i, bivarEval α β (Q' i j) * ω i := by rw [hQ' j]
      _ = ∑ i, bivarEval α β (Q' i j) * ((bivarEval α β b) ^ T * u * ω i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, bivarEval α β (Q' i j) * ∑ k, bivarEval α β (Q k i) * ω k := by
          exact Finset.sum_congr rfl fun i _ => by rw [hQ i]
      _ = ∑ k, bivarEval α β ((Q * Q') k j) * ω k := by
          simp_rw [Matrix.mul_apply, bivarEval_sum, bivarEval_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem BivarRep.pow {T d h : ℕ} {u : ℂ} (hr : BivarRep α β ω b T d h u) (k : ℕ) :
    BivarRep α β ω b (k * T) (k * d) ((D * h) ^ k) (u ^ k) := by
  induction k with
  | zero => simpa using (bivarRep_one : BivarRep α β ω b 0 0 1 1)
  | succ k ih =>
    have h1 := ih.mul hr
    have e1 : (k + 1) * T = k * T + T := by ring
    have e2 : (k + 1) * d = k * d + d := by ring
    have e3 : (D * h) ^ (k + 1) = D * ((D * h) ^ k * h) := by ring
    rw [e1, e2, e3, pow_succ]
    exact h1

theorem BivarRep.add {T d h h' : ℕ} {u u' : ℂ}
    (hr : BivarRep α β ω b T d h u) (hr' : BivarRep α β ω b T d h' u') :
    BivarRep α β ω b T d (h + h') (u + u') := by
  obtain ⟨Q, hQdx, hQdy, hQn, hQ⟩ := hr
  obtain ⟨Q', hQ'dx, hQ'dy, hQ'n, hQ'⟩ := hr'
  refine ⟨Q + Q', fun i j => ?_, fun i j => ?_, fun i j => ?_, fun j => ?_⟩
  · rw [Matrix.add_apply]
    exact (degX_add_le _ _).trans (max_le (hQdx i j) (hQ'dx i j))
  · rw [Matrix.add_apply]
    exact (degY_add_le _ _).trans (max_le (hQdy i j) (hQ'dy i j))
  · rw [Matrix.add_apply]
    exact (bivarNorm_add_le _ _).trans (Nat.add_le_add (hQn i j) (hQ'n i j))
  · simp only [Matrix.add_apply, bivarEval_add, add_mul, Finset.sum_add_distrib]
    rw [← hQ j, ← hQ' j]
    ring

theorem bivarRep_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ) {T d h : ℕ}
    (hr : ∀ a ∈ s, BivarRep α β ω b T d h (u a)) :
    BivarRep α β ω b T d (s.card * h) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (bivarRep_zero : BivarRep α β ω b T d 0 0)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := (hr a (Finset.mem_insert_self a t)).add
      (ih fun c hc => hr c (Finset.mem_insert_of_mem hc))
    have e : (t.card + 1) * h = h + t.card * h := by ring
    rw [e]
    exact h1

theorem BivarRep.poly_mul {T d h : ℕ} {u : ℂ} (p : Polynomial (Polynomial ℤ))
    (hr : BivarRep α β ω b T d h u) :
    BivarRep α β ω b T (max (degX p) (degY p) + d) (bivarNorm p * h)
      (bivarEval α β p * u) := by
  obtain ⟨Q, hQdx, hQdy, hQn, hQ⟩ := hr
  refine ⟨p • Q, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun j => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact (degX_mul_le _ _).trans (Nat.add_le_add (le_max_left _ _) (hQdx i j))
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact (degY_mul_le _ _).trans (Nat.add_le_add (le_max_right _ _) (hQdy i j))
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact (bivarNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ (hQn i j))
  · calc (bivarEval α β b) ^ T * (bivarEval α β p * u) * ω j
        = bivarEval α β p * ((bivarEval α β b) ^ T * u * ω j) := by ring
      _ = bivarEval α β p * ∑ i, bivarEval α β (Q i j) * ω i := by rw [hQ j]
      _ = ∑ i, bivarEval α β ((p • Q) i j) * ω i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul, bivarEval_mul]
          ring

theorem BivarRep.pad {T d h : ℕ} {u : ℂ} (k : ℕ) (hr : BivarRep α β ω b T d h u) :
    BivarRep α β ω b (T + k) (k * max (degX b) (degY b) + d) (bivarNorm b ^ k * h) u := by
  obtain ⟨Q, hQdx, hQdy, hQn, hQ⟩ := hr
  refine ⟨b ^ k • Q, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun j => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    refine (degX_mul_le _ _).trans (Nat.add_le_add ?_ (hQdx i j))
    exact (degX_pow_le b k).trans (Nat.mul_le_mul_left k (le_max_left _ _))
  · rw [Matrix.smul_apply, smul_eq_mul]
    refine (degY_mul_le _ _).trans (Nat.add_le_add ?_ (hQdy i j))
    exact (degY_pow_le b k).trans (Nat.mul_le_mul_left k (le_max_right _ _))
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact (bivarNorm_mul_le _ _).trans (Nat.mul_le_mul (bivarNorm_pow_le _ _) (hQn i j))
  · calc (bivarEval α β b) ^ (T + k) * u * ω j
        = (bivarEval α β b) ^ k * ((bivarEval α β b) ^ T * u * ω j) := by ring
      _ = (bivarEval α β b) ^ k * ∑ i, bivarEval α β (Q i j) * ω i := by rw [hQ j]
      _ = ∑ i, bivarEval α β ((b ^ k • Q) i j) * ω i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul, bivarEval_mul, bivarEval_pow]
          ring

theorem bivarRep_prod {ι : Type*} (s : Finset ι) (u : ι → ℂ) (e : ι → ℕ) {δ c : ℕ}
    (hr : ∀ a ∈ s, BivarRep α β ω b (e a) (e a * δ) (c ^ e a) (u a)) :
    BivarRep α β ω b (∑ a ∈ s, e a) ((∑ a ∈ s, e a) * δ)
      (D ^ s.card * c ^ (∑ a ∈ s, e a)) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (bivarRep_one : BivarRep α β ω b 0 0 1 1)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := (hr a (Finset.mem_insert_self a t)).mul
      (ih fun x hx => hr x (Finset.mem_insert_of_mem hx))
    have e1 : (e a + ∑ x ∈ t, e x) * δ = e a * δ + (∑ x ∈ t, e x) * δ := by ring
    have e2 : D ^ (t.card + 1) * c ^ (e a + ∑ x ∈ t, e x) =
        D * (c ^ e a * (D ^ t.card * c ^ ∑ x ∈ t, e x)) := by ring
    rw [e1, e2]
    exact h1

end BivarRepCalculus

/-- Every element of `ℚ(α, β)` is a quotient of two bivariate integer polynomials evaluated at
`(α, β)`. -/
theorem exists_bivar_poly_frac (α β : ℂ)
    {c : ℂ} (hc : c ∈ IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) :
    ∃ P Q : Polynomial (Polynomial ℤ),
      bivarEval α β Q ≠ 0 ∧ c * bivarEval α β Q = bivarEval α β P := by
  let S : IntermediateField ℚ ℂ :=
    { carrier := { x : ℂ | ∃ P Q : Polynomial (Polynomial ℤ),
        bivarEval α β Q ≠ 0 ∧ x * bivarEval α β Q = bivarEval α β P }
      zero_mem' := ⟨0, 1, by simp [bivarEval_one], by simp [bivarEval_zero]⟩
      one_mem' := ⟨1, 1, by simp [bivarEval_one], by simp [bivarEval_one]⟩
      add_mem' := by
        rintro x y ⟨Px, Qx, hQx, hxy⟩ ⟨Py, Qy, hQy, hyz⟩
        refine ⟨Px * Qy + Py * Qx, Qx * Qy, ?_, ?_⟩
        · rw [bivarEval_mul]
          exact mul_ne_zero hQx hQy
        · rw [bivarEval_add, bivarEval_mul, bivarEval_mul, bivarEval_mul]
          calc (x + y) * (bivarEval α β Qx * bivarEval α β Qy)
              = (x * bivarEval α β Qx) * bivarEval α β Qy +
                (y * bivarEval α β Qy) * bivarEval α β Qx := by ring
            _ = bivarEval α β Px * bivarEval α β Qy +
                bivarEval α β Py * bivarEval α β Qx := by rw [hxy, hyz]
      mul_mem' := by
        rintro x y ⟨Px, Qx, hQx, hx⟩ ⟨Py, Qy, hQy, hy⟩
        refine ⟨Px * Py, Qx * Qy, ?_, ?_⟩
        · rw [bivarEval_mul]
          exact mul_ne_zero hQx hQy
        · rw [bivarEval_mul, bivarEval_mul]
          calc (x * y) * (bivarEval α β Qx * bivarEval α β Qy)
              = (x * bivarEval α β Qx) * (y * bivarEval α β Qy) := by ring
            _ = bivarEval α β Px * bivarEval α β Py := by rw [hx, hy]
      inv_mem' := by
        rintro x ⟨P, Q, hQ, hx⟩
        by_cases hx0 : x = 0
        · subst hx0
          refine ⟨0, 1, by simp [bivarEval_one], by simp [bivarEval_zero]⟩
        · have hP : bivarEval α β P ≠ 0 := by
            rw [← hx]
            exact mul_ne_zero hx0 hQ
          refine ⟨Q, P, hP, ?_⟩
          calc x⁻¹ * bivarEval α β P = x⁻¹ * (x * bivarEval α β Q) := by rw [hx]
            _ = bivarEval α β Q := by field_simp
      algebraMap_mem' := fun q => by
        refine ⟨(q.num : Polynomial (Polynomial ℤ)), ((q.den : ℤ) : Polynomial (Polynomial ℤ)),
          ?_, ?_⟩
        · rw [bivarEval_intCast]
          exact_mod_cast q.den_nz
        · rw [bivarEval_intCast, bivarEval_intCast]
          have hq : (algebraMap ℚ ℂ) q = ((q.num : ℤ) : ℂ) / ((q.den : ℕ) : ℂ) := by
            simp [Rat.cast_def]
          have hden : ((q.den : ℕ) : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
          rw [hq]
          push_cast
          field_simp }
  have hadj : IntermediateField.adjoin ℚ ({α, β} : Set ℂ) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl
    · refine ⟨Polynomial.C Polynomial.X, 1, by simp [bivarEval_one], ?_⟩
      simp [bivarEval_one, bivarEval_C]
    · refine ⟨Polynomial.X, 1, by simp [bivarEval_one], ?_⟩
      simp [bivarEval_one, bivarEval_X]
  exact hadj hc

/-- Multiplication tables over `ℤ[α, β]` for any finite family algebraic over `ℚ(α, β)`. -/
theorem exists_bivar_package {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {ι : Type} [Fintype ι] (g : ι → ℂ)
    (hg : ∀ a, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (g a)) :
    ∃ (D : ℕ) (ω : Fin D → ℂ) (b : Polynomial (Polynomial ℤ)) (δ h : ℕ),
      1 ≤ D ∧ b ≠ 0 ∧
      (∀ q : Fin D → Polynomial (Polynomial ℤ), ∑ i, bivarEval α β (q i) * ω i = 0 → ∀ i, q i = 0) ∧
      ∀ a, BivarRep α β ω b 1 δ h (g a) := by
  classical
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, β} : Set ℂ)
  let L : IntermediateField F ℂ := IntermediateField.adjoin F (Set.range g)
  have hfin : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      obtain ⟨a, rfl⟩ := hx
      exact (hg a).isIntegral)
  let bs := Module.finBasis F L
  have hgL : ∀ a, g a ∈ L := fun a =>
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self a)
  have hcoord : ∀ a (j : Fin (Module.finrank F L)), g a * ((bs j : L) : ℂ) =
      ∑ i, ((bs.repr ((⟨g a, hgL a⟩ : L) * bs j) i : F) : ℂ) * ((bs i : L) : ℂ) := by
    intro a j
    have h1 := congrArg (fun z : L => (z : ℂ)) (bs.sum_repr ((⟨g a, hgL a⟩ : L) * bs j))
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul] at h1
    rw [← h1]
    rfl
  have hfrac : ∀ (a : ι) (i j : Fin (Module.finrank F L)),
      ∃ P Q : Polynomial (Polynomial ℤ), bivarEval α β Q ≠ 0 ∧
        ((bs.repr ((⟨g a, hgL a⟩ : L) * bs j) i : F) : ℂ) * bivarEval α β Q = bivarEval α β P :=
    fun a i j => exists_bivar_poly_frac α β (bs.repr ((⟨g a, hgL a⟩ : L) * bs j) i).2
  choose Pn Qd hQd hPQ using hfrac
  obtain ⟨b, hbdef⟩ : ∃ b : Polynomial (Polynomial ℤ),
      b = ∏ t : ι × Fin (Module.finrank F L) × Fin (Module.finrank F L), Qd t.1 t.2.1 t.2.2 :=
    ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ι → Fin (Module.finrank F L) → Fin (Module.finrank F L) →
      Polynomial (Polynomial ℤ),
      N = fun a i j => Pn a i j * ∏ t ∈ (Finset.univ.erase (a, i, j) :
        Finset (ι × Fin (Module.finrank F L) × Fin (Module.finrank F L))),
        Qd t.1 t.2.1 t.2.2 := ⟨_, rfl⟩
  have hb_eval : bivarEval α β b ≠ 0 := by
    rw [hbdef, bivarEval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => hQd _ _ _
  have hb : b ≠ 0 := by
    intro h0
    apply hb_eval
    rw [h0, bivarEval_zero]
  have hN : ∀ a i j, ((bs.repr ((⟨g a, hgL a⟩ : L) * bs j) i : F) : ℂ) * bivarEval α β b =
      bivarEval α β (N a i j) := by
    intro a i j
    have hsplit : b = Qd a i j * ∏ t ∈ (Finset.univ.erase (a, i, j) :
        Finset (ι × Fin (Module.finrank F L) × Fin (Module.finrank F L))),
        Qd t.1 t.2.1 t.2.2 := by
      rw [hbdef]
      exact (Finset.mul_prod_erase Finset.univ
        (fun t : ι × Fin (Module.finrank F L) × Fin (Module.finrank F L) => Qd t.1 t.2.1 t.2.2)
        (Finset.mem_univ (a, i, j))).symm
    have hNapp : N a i j = Pn a i j * ∏ t ∈ (Finset.univ.erase (a, i, j) :
        Finset (ι × Fin (Module.finrank F L) × Fin (Module.finrank F L))),
        Qd t.1 t.2.1 t.2.2 := by
      rw [hNdef]
    rw [hNapp, hsplit, bivarEval_mul, bivarEval_mul, ← mul_assoc, hPQ a i j]
  let αF : F := ⟨α, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let βF : F := ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let bivarEvalF : Polynomial (Polynomial ℤ) →+* F :=
    Polynomial.eval₂RingHom (Polynomial.aeval αF).toRingHom βF
  have hcoe : ∀ P : Polynomial (Polynomial ℤ),
      ((bivarEvalF P : F) : ℂ) = bivarEval α β P := by
    intro P
    have hhom : F.val.toRingHom.comp bivarEvalF = bivarEvalHom α β := by
      refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
      · ext n; simp [bivarEvalF, bivarEvalHom]
      · simp [bivarEvalF, bivarEvalHom, αF]
      · simp [bivarEvalF, bivarEvalHom, βF]
    exact RingHom.congr_fun hhom P
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℕ, δ₁ = ∑ t : ι × Fin (Module.finrank F L) × Fin (Module.finrank F L),
      degX (N t.1 t.2.1 t.2.2) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℕ, δ₂ = ∑ t : ι × Fin (Module.finrank F L) × Fin (Module.finrank F L),
      degY (N t.1 t.2.1 t.2.2) := ⟨_, rfl⟩
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℕ, h₀ = ∑ t : ι × Fin (Module.finrank F L) × Fin (Module.finrank F L),
      bivarNorm (N t.1 t.2.1 t.2.2) := ⟨_, rfl⟩
  have hsingle : ∀ {κ : Type} [Fintype κ] (f : κ → ℕ) (k : κ), f k ≤ ∑ t : κ, f t :=
    fun f k => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  refine ⟨Module.finrank F L, fun i => ((bs i : L) : ℂ), b, max δ₁ δ₂, h₀,
    Module.finrank_pos, hb, ?_, ?_⟩
  · intro q hq i
    have hL : ∑ i, bivarEvalF (q i) • bs i = (0 : L) := by
      refine Subtype.ext ?_
      rw [IntermediateField.coe_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hq
      rw [← hcoe (q i)]
      rfl
    have hzero := Fintype.linearIndependent_iff.mp bs.linearIndependent
      (fun i => bivarEvalF (q i)) hL i
    by_contra hqi
    refine bivarEval_ne_zero_of_algIndep hind hqi ?_
    rw [← hcoe (q i), hzero]
    rfl
  · intro a
    refine ⟨Matrix.of fun i j => N a i j, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun j => ?_⟩
    · rw [Matrix.of_apply]
      refine le_trans ?_ (le_max_left δ₁ δ₂)
      rw [hδ₁]
      exact hsingle (fun t : ι × Fin (Module.finrank F L) × Fin (Module.finrank F L) =>
        degX (N t.1 t.2.1 t.2.2)) (a, i, j)
    · rw [Matrix.of_apply]
      refine le_trans ?_ (le_max_right δ₁ δ₂)
      rw [hδ₂]
      exact hsingle (fun t : ι × Fin (Module.finrank F L) × Fin (Module.finrank F L) =>
        degY (N t.1 t.2.1 t.2.2)) (a, i, j)
    · rw [Matrix.of_apply, hh₀]
      exact hsingle (fun t : ι × Fin (Module.finrank F L) × Fin (Module.finrank F L) =>
        bivarNorm (N t.1 t.2.1 t.2.2)) (a, i, j)
    · rw [pow_one, mul_assoc, hcoord a j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.of_apply, ← hN a i j]
      ring

end BivarRepSection

/-! ## Section 4: Bivariate `ℤ[X][Y]` Norm-Elimination Lemmas -/

section BivarNormElim

theorem bivar_omega_ne_zero {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ}
    (hω : ∀ q : Fin D → Polynomial (Polynomial ℤ),
      ∑ i, bivarEval α β (q i) * ω i = 0 → ∀ i, q i = 0)
    (k : Fin D) : ω k ≠ 0 := by
  classical
  intro h0
  have h1 := hω (Pi.single k 1) (by
    rw [Finset.sum_eq_single k]
    · simp [h0]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi, bivarEval_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk) k
  simp at h1

/-- Bivariate `ℤ[X][Y]` Norm-Elimination Step via multiplication-matrix determinant. -/
theorem bivar_norm_step {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {D : ℕ} {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)} (hb : b ≠ 0)
    (hω : ∀ q : Fin D → Polynomial (Polynomial ℤ),
      ∑ i, bivarEval α β (q i) * ω i = 0 → ∀ i, q i = 0)
    {T d h : ℕ} (hh : 1 ≤ h) {ξ : ℂ} (hξ : ξ ≠ 0)
    (hrep : BivarRep α β ω b T d h ξ)
    {Θ : ℝ} (hΘ1 : 1 ≤ Θ) (hα : ‖α‖ ≤ Θ) (hβ : ‖β‖ ≤ Θ) (k0 : Fin D) :
    ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧ degX P ≤ D * d ∧ degY P ≤ D * d ∧
      bivarNorm P ≤ D.factorial * h ^ D ∧
      ‖bivarEval α β P‖ * ‖ω k0‖ ≤ ‖bivarEval α β b‖ ^ T * ‖ξ‖ *
        (((D.factorial * h ^ D : ℕ) : ℝ) * Θ ^ (2 * D * d) * ∑ j, ‖ω j‖) := by
  classical
  obtain ⟨M, hMdx, hMdy, hMn, hM⟩ := hrep
  refine ⟨M.det, ?_, degX_det_le M hMdx, degY_det_le M hMdy, bivarNorm_det_le M hMn, ?_⟩
  · intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hbT : (bivarEval α β b) ^ T * ξ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (bivarEval_ne_zero_of_algIndep hind hb)) hξ
    have h1 : (bivarEval α β b) ^ T * ξ * ∑ j, bivarEval α β (v j) * ω j = 0 := by
      calc (bivarEval α β b) ^ T * ξ * ∑ j, bivarEval α β (v j) * ω j
          = ∑ j, bivarEval α β (v j) * ((bivarEval α β b) ^ T * ξ * ω j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j, bivarEval α β (v j) * ∑ i, bivarEval α β (M i j) * ω i :=
            Finset.sum_congr rfl fun j _ => by rw [hM j]
        _ = ∑ i, bivarEval α β ((M.mulVec v) i) * ω i := by
            simp_rw [Matrix.mulVec, dotProduct, bivarEval_sum, bivarEval_mul, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by
            rw [hv]
            simp [bivarEval_zero]
    have hsum : ∑ j, bivarEval α β (v j) * ω j = 0 := (mul_eq_zero.mp h1).resolve_left hbT
    exact hv0 (funext (hω v hsum))
  · have hadj : bivarEval α β M.det * ω k0 =
        (bivarEval α β b) ^ T * ξ * ∑ j, bivarEval α β (M.adjugate j k0) * ω j := by
      calc bivarEval α β M.det * ω k0
          = ∑ i, bivarEval α β ((M * M.adjugate) i k0) * ω i := by
            rw [Matrix.mul_adjugate, Finset.sum_eq_single k0]
            · simp [Matrix.smul_apply]
            · intro i _ hi
              simp [Matrix.smul_apply, Matrix.one_apply_ne hi, bivarEval_zero]
            · intro hk
              exact absurd (Finset.mem_univ k0) hk
        _ = ∑ j, bivarEval α β (M.adjugate j k0) * ∑ i, bivarEval α β (M i j) * ω i := by
            simp_rw [Matrix.mul_apply, bivarEval_sum, bivarEval_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j, bivarEval α β (M.adjugate j k0) * ((bivarEval α β b) ^ T * ξ * ω j) :=
            Finset.sum_congr rfl fun j _ => by rw [hM j]
        _ = (bivarEval α β b) ^ T * ξ * ∑ j, bivarEval α β (M.adjugate j k0) * ω j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have hΘ0 : (0 : ℝ) ≤ Θ := le_trans zero_le_one hΘ1
    have hadjnorm : ‖∑ j, bivarEval α β (M.adjugate j k0) * ω j‖ ≤
        ((D.factorial * h ^ D : ℕ) : ℝ) * Θ ^ (2 * D * d) * ∑ j, ‖ω j‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      obtain ⟨hdx', hdy', hn'⟩ := bivar_adjugate_entry_bounds M hh hMdx hMdy hMn j k0
      have h2 := norm_bivarEval_le_bivarNorm α β (M.adjugate j k0) hΘ1 hα hβ hdx' hdy'
      have e2d : D * d + D * d = 2 * D * d := by ring
      rw [e2d] at h2
      have h3 : (bivarNorm (M.adjugate j k0) : ℝ) * Θ ^ (2 * D * d) ≤
          ((D.factorial * h ^ D : ℕ) : ℝ) * Θ ^ (2 * D * d) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn') (pow_nonneg hΘ0 _)
      exact mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg _)
    calc ‖bivarEval α β M.det‖ * ‖ω k0‖ = ‖bivarEval α β M.det * ω k0‖ := (norm_mul _ _).symm
      _ = ‖bivarEval α β b‖ ^ T * ‖ξ‖ * ‖∑ j, bivarEval α β (M.adjugate j k0) * ω j‖ := by
          rw [hadj, norm_mul, norm_mul, norm_pow]
      _ ≤ ‖bivarEval α β b‖ ^ T * ‖ξ‖ *
          (((D.factorial * h ^ D : ℕ) : ℝ) * Θ ^ (2 * D * d) * ∑ j, ‖ω j‖) :=
          mul_le_mul_of_nonneg_left hadjnorm (by positivity)

/-- **Bivariate `ℤ[X][Y]` Norm-Elimination Lemma** for an explicit coordinate representation
`d_z(α, β) * z = ∑ k, u_k(α, β) * ω_k`. -/
theorem bivar_norm_elimination_of_coords {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {D : ℕ} (hD : 1 ≤ D) {ω : Fin D → ℂ}
    (hω : ∀ q : Fin D → Polynomial (Polynomial ℤ),
      ∑ i, bivarEval α β (q i) * ω i = 0 → ∀ i, q i = 0)
    {b_ω : Polynomial (Polynomial ℤ)} (hb_ω : b_ω ≠ 0) {δ_ω h_ω : ℕ} (hh_ω : 1 ≤ h_ω)
    (hmult : ∀ k : Fin D, BivarRep α β ω b_ω 1 δ_ω h_ω (ω k))
    {d_z : Polynomial (Polynomial ℤ)} (hd_z : d_z ≠ 0)
    {u : Fin D → Polynomial (Polynomial ℤ)} {B_deg B_norm : ℕ}
    (hBdeg : 1 ≤ B_deg) (hBnorm : 1 ≤ B_norm)
    (hudx : ∀ k, degX (u k) ≤ B_deg) (hudy : ∀ k, degY (u k) ≤ B_deg)
    (hun : ∀ k, bivarNorm (u k) ≤ B_norm)
    {z : ℂ} (hz : z ≠ 0) (hzcoord : bivarEval α β d_z * z = ∑ k, bivarEval α β (u k) * ω k)
    {Θ : ℝ} (hΘ1 : 1 ≤ Θ) (hα : ‖α‖ ≤ Θ) (hβ : ‖β‖ ≤ Θ) (k0 : Fin D) :
    ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
      degX P ≤ D * (1 + δ_ω) * B_deg ∧ degY P ≤ D * (1 + δ_ω) * B_deg ∧
      bivarNorm P ≤ D.factorial * (D * h_ω * B_norm) ^ D ∧
      Real.log (bivarNorm P : ℝ) ≤
        (Real.log ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) + (D : ℝ)) *
          ((B_deg : ℝ) + Real.log (B_norm : ℝ)) ∧
      ‖bivarEval α β P‖ ≤
        (‖bivarEval α β b_ω‖ * ‖bivarEval α β d_z‖ *
          (((D.factorial * (D * h_ω * B_norm) ^ D : ℕ) : ℝ) *
            Θ ^ (2 * D * (B_deg + δ_ω)) * ∑ j, ‖ω j‖) / ‖ω k0‖) * ‖z‖ := by
  classical
  have hsum_rep : BivarRep α β ω b_ω 1 (B_deg + δ_ω) (D * h_ω * B_norm)
      (bivarEval α β d_z * z) := by
    rw [hzcoord]
    have h1 := bivarRep_sum (Finset.univ : Finset (Fin D))
      (fun k => bivarEval α β (u k) * ω k)
      (T := 1) (d := B_deg + δ_ω) (h := B_norm * h_ω)
      (fun k _ => ((hmult k).poly_mul (u k)).mono
        (Nat.add_le_add_right (max_le (hudx k) (hudy k)) _)
        (Nat.mul_le_mul_right _ (hun k)))
    simpa [mul_comm, mul_assoc, mul_left_comm] using h1
  obtain ⟨Q, hQdx, hQdy, hQn, hQ⟩ := hsum_rep
  have hz_rep : BivarRep α β ω (b_ω * d_z) 1 (B_deg + δ_ω) (D * h_ω * B_norm) z := by
    refine ⟨Q, hQdx, hQdy, hQn, fun j => ?_⟩
    rw [pow_one, bivarEval_mul]
    have h1 := hQ j
    rw [pow_one] at h1
    simpa [mul_assoc] using h1
  have hh_prod : 1 ≤ D * h_ω * B_norm :=
    Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hD hh_ω) hBnorm)
  have hbd_ne : b_ω * d_z ≠ 0 := mul_ne_zero hb_ω hd_z
  obtain ⟨P, hPne, hPdx, hPdy, hPn, hPnorm⟩ :=
    bivar_norm_step hind hbd_ne hω hh_prod hz hz_rep hΘ1 hα hβ k0
  have hdeg_le : D * (B_deg + δ_ω) ≤ D * (1 + δ_ω) * B_deg := by
    have h1 : B_deg + δ_ω ≤ B_deg + δ_ω * B_deg :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right δ_ω hBdeg) B_deg
    calc D * (B_deg + δ_ω) ≤ D * (B_deg + δ_ω * B_deg) := Nat.mul_le_mul_left D h1
      _ = D * (1 + δ_ω) * B_deg := by ring
  have hP1 : (1 : ℝ) ≤ (bivarNorm P : ℝ) := by exact_mod_cast one_le_bivarNorm_of_ne_zero hPne
  have hPpos : (0 : ℝ) < (bivarNorm P : ℝ) := by linarith
  have hApos : (1 : ℕ) ≤ D.factorial * (D * h_ω) ^ D := by
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos D)
      (Nat.pow_pos (Nat.mul_pos hD hh_ω)))
  have hAreal : (1 : ℝ) ≤ ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) := by exact_mod_cast hApos
  have hBreal : (1 : ℝ) ≤ (B_norm : ℝ) := by exact_mod_cast hBnorm
  have hBdreal : (1 : ℝ) ≤ (B_deg : ℝ) := by exact_mod_cast hBdeg
  have hprod_le : (bivarNorm P : ℝ) ≤
      ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) * (B_norm : ℝ) ^ D := by
    have hnat : bivarNorm P ≤ (D.factorial * (D * h_ω) ^ D) * B_norm ^ D := by
      refine hPn.trans (le_of_eq ?_)
      rw [mul_pow]
      ring
    have hcast : ((bivarNorm P : ℕ) : ℝ) ≤ (((D.factorial * (D * h_ω) ^ D) * B_norm ^ D : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  have hlogP : Real.log (bivarNorm P : ℝ) ≤
      Real.log ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) + (D : ℝ) * Real.log (B_norm : ℝ) := by
    have hprod_pos : 0 < ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) * (B_norm : ℝ) ^ D := by
      positivity
    calc Real.log (bivarNorm P : ℝ)
        ≤ Real.log (((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) * (B_norm : ℝ) ^ D) :=
          Real.log_le_log hPpos hprod_le
      _ = Real.log ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) + Real.log ((B_norm : ℝ) ^ D) :=
          Real.log_mul (by linarith) (by positivity)
      _ = Real.log ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) + (D : ℝ) * Real.log (B_norm : ℝ) := by
          rw [Real.log_pow]
  have hlogA_nn : 0 ≤ Real.log ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) := Real.log_nonneg hAreal
  have hlogB_nn : 0 ≤ Real.log (B_norm : ℝ) := Real.log_nonneg hBreal
  have hlog_bound : Real.log (bivarNorm P : ℝ) ≤
      (Real.log ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) + (D : ℝ)) *
        ((B_deg : ℝ) + Real.log (B_norm : ℝ)) := by
    have h1 : Real.log ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) + (D : ℝ) * Real.log (B_norm : ℝ) ≤
        (Real.log ((D.factorial * (D * h_ω) ^ D : ℕ) : ℝ) + (D : ℝ)) *
          ((B_deg : ℝ) + Real.log (B_norm : ℝ)) := by
      nlinarith
    exact hlogP.trans h1
  have hωpos : 0 < ‖ω k0‖ := norm_pos_iff.mpr (bivar_omega_ne_zero hω k0)
  have hPnorm' : ‖bivarEval α β P‖ ≤
      (‖bivarEval α β b_ω‖ * ‖bivarEval α β d_z‖ *
        (((D.factorial * (D * h_ω * B_norm) ^ D : ℕ) : ℝ) *
          Θ ^ (2 * D * (B_deg + δ_ω)) * ∑ j, ‖ω j‖) / ‖ω k0‖) * ‖z‖ := by
    have h2 : ‖bivarEval α β P‖ * ‖ω k0‖ ≤
        (‖bivarEval α β b_ω‖ * ‖bivarEval α β d_z‖ *
          (((D.factorial * (D * h_ω * B_norm) ^ D : ℕ) : ℝ) *
            Θ ^ (2 * D * (B_deg + δ_ω)) * ∑ j, ‖ω j‖) * ‖z‖) := by
      rw [pow_one, bivarEval_mul, norm_mul] at hPnorm
      calc ‖bivarEval α β P‖ * ‖ω k0‖
          ≤ ‖bivarEval α β b_ω‖ * ‖bivarEval α β d_z‖ * ‖z‖ *
              (((D.factorial * (D * h_ω * B_norm) ^ D : ℕ) : ℝ) *
                Θ ^ (2 * D * (B_deg + δ_ω)) * ∑ j, ‖ω j‖) := hPnorm
        _ = _ := by ring
    calc ‖bivarEval α β P‖ ≤ (‖bivarEval α β b_ω‖ * ‖bivarEval α β d_z‖ *
          (((D.factorial * (D * h_ω * B_norm) ^ D : ℕ) : ℝ) *
            Θ ^ (2 * D * (B_deg + δ_ω)) * ∑ j, ‖ω j‖) * ‖z‖) / ‖ω k0‖ :=
          (le_div_iff₀ hωpos).mpr h2
      _ = _ := by ring
  exact ⟨P, hPne, hPdx.trans hdeg_le, hPdy.trans hdeg_le, hPn, hlog_bound, hPnorm'⟩

end BivarNormElim

/-! ## Section 5: `9 × 8` Pure `𝔾_m^8` Words, Bivariate Siegel Step, Tijdeman & Schwarz -/

section BivarGmNineEight

/-- Grid point `∑ i : Fin 9, s i * x i`. -/
def gm98GridPt (x : Fin 9 → ℂ) (s : Fin 9 → ℕ) : ℂ :=
  ∑ i : Fin 9, (s i : ℂ) * x i

/-- Frequency `∑ j : Fin 8, μ j * y j`. -/
def gm98Freq (y : Fin 8 → ℂ) (μ : Fin 8 → ℕ) : ℂ :=
  ∑ j : Fin 8, (μ j : ℂ) * y j

/-- Pure exponential generator monomial `∏_{q : Fin 9 × Fin 8} E_{q.1, q.2}^{s_{q.1} μ_{q.2}}`. -/
def gm98Word (E : Fin 9 → Fin 8 → ℂ) (s : Fin 9 → ℕ) (μ : Fin 8 → ℕ) : ℂ :=
  ∏ q : Fin 9 × Fin 8, E q.1 q.2 ^ (s q.1 * μ q.2)

/-- Common denominator exponent on `[0, S]^9 × [0, L1]^8` (`9 * 8 = 72`). -/
def gm98ParamT (S L1 : ℕ) : ℕ := 72 * S * L1

/-- Uniform `ℓ¹`-length bound for multiplication tables of `gm98Word`. -/
def gm98WordLen (D h S L1 : ℕ) : ℕ :=
  D ^ 72 * (D * h) ^ gm98ParamT S L1

theorem rep_gm98Word {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)}
    {δ h : ℕ} {E : Fin 9 → Fin 8 → ℂ}
    (hgE : ∀ i j, BivarRep α β ω b 1 δ h (E i j))
    (hbdx : degX b ≤ δ) (hbdy : degY b ≤ δ) (hbh : bivarNorm b ≤ h)
    (hD : 1 ≤ D) (_hh : 1 ≤ h)
    {S L1 : ℕ} (s : Fin 9 → ℕ) (μ : Fin 8 → ℕ)
    (hs : ∀ i, s i ≤ S) (hμ : ∀ j, μ j ≤ L1) :
    BivarRep α β ω b (gm98ParamT S L1) (δ * gm98ParamT S L1) (gm98WordLen D h S L1)
      (gm98Word E s μ) := by
  have hE : ∀ q ∈ (Finset.univ : Finset (Fin 9 × Fin 8)),
      BivarRep α β ω b (s q.1 * μ q.2) (s q.1 * μ q.2 * δ) ((D * h) ^ (s q.1 * μ q.2))
        (E q.1 q.2 ^ (s q.1 * μ q.2)) := by
    intro q _
    have h1 := (hgE q.1 q.2).pow (s q.1 * μ q.2)
    rw [mul_one] at h1
    exact h1
  have hprod := bivarRep_prod (Finset.univ : Finset (Fin 9 × Fin 8))
    (fun q => E q.1 q.2 ^ (s q.1 * μ q.2)) (fun q => s q.1 * μ q.2) hE
  have hcard : (Finset.univ : Finset (Fin 9 × Fin 8)).card = 72 := by simp
  rw [hcard] at hprod
  have he_le : ∑ q : Fin 9 × Fin 8, s q.1 * μ q.2 ≤ 72 * S * L1 := by
    calc ∑ q : Fin 9 × Fin 8, s q.1 * μ q.2 ≤ ∑ _q : Fin 9 × Fin 8, S * L1 :=
          Finset.sum_le_sum fun q _ => Nat.mul_le_mul (hs q.1) (hμ q.2)
      _ = 72 * S * L1 := by simp [mul_assoc]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he_le
  have hpad := hprod.pad k
  unfold gm98WordLen gm98ParamT gm98Word
  rw [hk]
  refine hpad.mono ?_ ?_
  · calc k * max (degX b) (degY b) + (∑ q : Fin 9 × Fin 8, s q.1 * μ q.2) * δ
        ≤ k * δ + (∑ q : Fin 9 × Fin 8, s q.1 * μ q.2) * δ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left k (max_le hbdx hbdy)) _
      _ = δ * ((∑ q : Fin 9 × Fin 8, s q.1 * μ q.2) + k) := by ring
  · have h1 : bivarNorm b ^ k ≤ (D * h) ^ k :=
      Nat.pow_le_pow_left (hbh.trans (Nat.le_mul_of_pos_left h hD)) k
    calc bivarNorm b ^ k * (D ^ 72 * (D * h) ^ ∑ q : Fin 9 × Fin 8, s q.1 * μ q.2)
        ≤ (D * h) ^ k * (D ^ 72 * (D * h) ^ ∑ q : Fin 9 × Fin 8, s q.1 * μ q.2) :=
          Nat.mul_le_mul_right _ h1
      _ = D ^ 72 * (D * h) ^ ((∑ q : Fin 9 × Fin 8, s q.1 * μ q.2) + k) := by ring

/-- Bivariate Siegel lemma over `ℤ[α, β]` for the `9 × 8` pure-exponential grid
(the `(d + 1)^2` factor cancels on both sides of the equation/unknown count). -/
theorem bivar_gm98_siegel_step {α β : ℂ} {D : ℕ} {ω : Fin D → ℂ}
    {b : Polynomial (Polynomial ℤ)} {E : Fin 9 → Fin 8 → ℂ} {S L1 T d B : ℕ}
    (hw : ∀ (s : Fin 9 → Fin S) (μ : Fin 8 → Fin (L1 + 1)),
      BivarRep α β ω b T d B (gm98Word E (fun i => (s i : ℕ)) (fun j => (μ j : ℕ))))
    (hS : 1 ≤ S) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (S ^ 9 * D ^ 2 * (2 * d + 1) ^ 2) ≤ (L1 + 1) ^ 8 * (d + 1) ^ 2) :
    ∃ p : (Fin 8 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ),
      (∃ μ, p μ ≠ 0) ∧
      (∀ μ, degX (p μ) ≤ d) ∧ (∀ μ, degY (p μ) ≤ d) ∧
      (∀ μ, bivarNorm (p μ) ≤ (d + 1) ^ 2 * ((L1 + 1) ^ 8 * (d + 1) ^ 2 * B)) ∧
      ∀ (s : Fin 9 → Fin S) (j : Fin D),
        (bivarEval α β b) ^ T * (∑ μ, bivarEval α β (p μ) *
          gm98Word E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ))) * ω j = 0 := by
  classical
  choose Q hQdx hQdy hQn hQ using hw
  let A : ((Fin 9 → Fin S) × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) →
      ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) → ℤ := fun r c =>
    if (c.2.1 : ℕ) ≤ (r.2.2.2.1 : ℕ) ∧ (c.2.2 : ℕ) ≤ (r.2.2.2.2 : ℕ) then
      ((Q r.1 c.1 r.2.1 r.2.2.1).coeff ((r.2.2.2.2 : ℕ) - (c.2.2 : ℕ))).coeff
        ((r.2.2.2.1 : ℕ) - (c.2.1 : ℕ))
    else 0
  have hcardι :
      Fintype.card ((Fin 9 → Fin S) × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) =
        S ^ 9 * D ^ 2 * (2 * d + 1) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hcardκ :
      Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) =
        (L1 + 1) ^ 8 * (d + 1) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hA : ∀ r c, |A r c| ≤ (B : ℤ) := by
    intro r c
    simp only [A]
    split_ifs with hle
    · have h1 := natAbs_coeff_coeff_le_bivarNorm (Q r.1 c.1 r.2.1 r.2.2.1)
        ((r.2.2.2.1 : ℕ) - (c.2.1 : ℕ)) ((r.2.2.2.2 : ℕ) - (c.2.2 : ℕ))
      have h2 := hQn r.1 c.1 r.2.1 r.2.2.1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    · simp
  have hK1 :
      1 ≤ Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) * B := by
    rw [hcardκ]
    exact Nat.mul_pos (by positivity) hB
  have hM0 :
      Fintype.card ((Fin 9 → Fin S) × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]
    have : 0 < S ^ 9 * D ^ 2 * (2 * d + 1) ^ 2 := by positivity
    omega
  have hMN2 :
      2 * Fintype.card ((Fin 9 → Fin S) × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) ≤
        Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) := by
    rw [hcardι, hcardκ]
    exact hcount
  have hcard :
      (Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) * B *
          (Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) * B) + 1) ^
        Fintype.card ((Fin 9 → Fin S) × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) <
      (Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) * B + 1) ^
        Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) := by
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega) ?_
    calc (Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) * B) ^
          Fintype.card ((Fin 9 → Fin S) × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1))
        < (Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) * B + 1) ^
          Fintype.card ((Fin 9 → Fin S) × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1)) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0
      _ ≤ (Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) * B + 1) ^
          (Fintype.card ((Fin 8 → Fin (L1 + 1)) × Fin (d + 1) × Fin (d + 1)) -
            Fintype.card ((Fin 9 → Fin S) × Fin D × Fin D × Fin (2 * d + 1) × Fin (2 * d + 1))) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : (Fin 8 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ) := fun μ =>
    ∑ uv : Fin (d + 1) × Fin (d + 1), bivarMonomial (c (μ, uv)) (uv.1 : ℕ) (uv.2 : ℕ)
  have hpcoeff : ∀ μ (uv : Fin (d + 1) × Fin (d + 1)),
      ((p μ).coeff (uv.2 : ℕ)).coeff (uv.1 : ℕ) = c (μ, uv) := fun μ uv =>
    coeff_coeff_sum_bivarMonomial (fun x => c (μ, x)) uv.1 uv.2
  refine ⟨p, ⟨c0.1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := hpcoeff c0.1 c0.2
    rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at h1
    exact hc0 h1.symm
  · intro μ
    refine degX_sum_le_of_forall_le _ _ _ fun uv _ => ?_
    exact (degX_bivarMonomial_le _ _ _).trans (Nat.lt_succ_iff.mp uv.1.isLt)
  · intro μ
    refine degY_sum_le_of_forall_le _ _ _ fun uv _ => ?_
    exact (degY_bivarMonomial_le _ _ _).trans (Nat.lt_succ_iff.mp uv.2.isLt)
  · intro μ
    refine (bivarNorm_sum_le _ _).trans ?_
    calc ∑ uv : Fin (d + 1) × Fin (d + 1), bivarNorm (bivarMonomial (c (μ, uv)) (uv.1 : ℕ) (uv.2 : ℕ))
        ≤ ∑ _uv : Fin (d + 1) × Fin (d + 1), (L1 + 1) ^ 8 * (d + 1) ^ 2 * B := by
          refine Finset.sum_le_sum fun uv _ => ?_
          rw [bivarNorm_bivarMonomial]
          have h1 := hcH (μ, uv)
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
      _ = (d + 1) ^ 2 * ((L1 + 1) ^ 8 * (d + 1) ^ 2 * B) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          ring
  · intro s j
    have hpoly : ∀ i : Fin D, ∑ μ : Fin 8 → Fin (L1 + 1), p μ * Q s μ i j = 0 := by
      intro i
      ext nY nX
      rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
        Polynomial.coeff_zero, Polynomial.coeff_zero]
      have hterm : ∀ μ : Fin 8 → Fin (L1 + 1),
          ((p μ * Q s μ i j).coeff nY).coeff nX =
            ∑ uv : Fin (d + 1) × Fin (d + 1), c (μ, uv) *
              (if (uv.1 : ℕ) ≤ nX ∧ (uv.2 : ℕ) ≤ nY then
                ((Q s μ i j).coeff (nY - (uv.2 : ℕ))).coeff (nX - (uv.1 : ℕ))
              else 0) := by
        intro μ
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff,
          coeff_coeff_bivarMonomial_mul]
      simp only [hterm]
      by_cases hnX : nX < 2 * d + 1
      · by_cases hnY : nY < 2 * d + 1
        · have h1 := hcz (s, i, j, ⟨nX, hnX⟩, ⟨nY, hnY⟩)
          rw [Fintype.sum_prod_type] at h1
          refine Eq.trans
            (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun uv _ => ?_) h1
          exact mul_comm _ _
        · refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun uv _ => ?_
          have hv : (uv.2 : ℕ) ≤ d := Nat.lt_succ_iff.mp uv.2.isLt
          have hdegY : degY (Q s μ i j) < nY - (uv.2 : ℕ) :=
            lt_of_le_of_lt (hQdy s μ i j) (by omega)
          have hleY : (uv.2 : ℕ) ≤ nY := by omega
          by_cases hleX : (uv.1 : ℕ) ≤ nX
          · simp only [hleX, hleY, and_self, ↓reduceIte,
              Polynomial.coeff_eq_zero_of_natDegree_lt hdegY, Polynomial.coeff_zero, mul_zero]
          · simp [hleX]
      · refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun uv _ => ?_
        have hu : (uv.1 : ℕ) ≤ d := Nat.lt_succ_iff.mp uv.1.isLt
        have hdegX : ((Q s μ i j).coeff (nY - (uv.2 : ℕ))).natDegree < nX - (uv.1 : ℕ) :=
          lt_of_le_of_lt (degX_le_iff.mp (hQdx s μ i j) _) (by omega)
        have hleX : (uv.1 : ℕ) ≤ nX := by omega
        by_cases hleY : (uv.2 : ℕ) ≤ nY
        · simp only [hleX, hleY, and_self, ↓reduceIte,
            Polynomial.coeff_eq_zero_of_natDegree_lt hdegX, mul_zero]
        · simp [hleY]
    calc (bivarEval α β b) ^ T * (∑ μ, bivarEval α β (p μ) *
          gm98Word E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ))) * ω j
        = ∑ μ : Fin 8 → Fin (L1 + 1), bivarEval α β (p μ) *
            ((bivarEval α β b) ^ T * gm98Word E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ)) * ω j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun μ _ => by ring
      _ = ∑ μ : Fin 8 → Fin (L1 + 1), bivarEval α β (p μ) * ∑ i, bivarEval α β (Q s μ i j) * ω i :=
          Finset.sum_congr rfl fun μ _ => by rw [hQ s μ j]
      _ = ∑ i, bivarEval α β (∑ μ : Fin 8 → Fin (L1 + 1), p μ * Q s μ i j) * ω i := by
          simp_rw [bivarEval_sum, bivarEval_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => by ring
      _ = 0 := by simp [hpoly, bivarEval_zero]

/-- Pure exponential auxiliary function `F(z) = ∑ μ, p_μ(α, β) exp((μ · y) z)`. -/
noncomputable def gm98AuxFun (α β : ℂ) (y : Fin 8 → ℂ) {L1 : ℕ}
    (p : (Fin 8 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)) : ℂ → ℂ :=
  fun z => ∑ μ : Fin 8 → Fin (L1 + 1),
    bivarEval α β (p μ) * Complex.exp (gm98Freq y (fun j => (μ j : ℕ)) * z)

private theorem differentiable_gm98AuxFun (α β : ℂ) (y : Fin 8 → ℂ) {L1 : ℕ}
    (p : (Fin 8 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)) :
    Differentiable ℂ (gm98AuxFun α β y p) := by
  unfold gm98AuxFun
  refine Differentiable.fun_sum fun μ _ => ?_
  exact (differentiable_const _).mul
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))

private theorem gm98AuxFun_gridPt (α β : ℂ) (x : Fin 9 → ℂ) (y : Fin 8 → ℂ) {L1 : ℕ}
    (p : (Fin 8 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)) (s : Fin 9 → ℕ) :
    gm98AuxFun α β y p (gm98GridPt x s) =
      ∑ μ : Fin 8 → Fin (L1 + 1),
        bivarEval α β (p μ) *
          gm98Word (fun i j => Complex.exp (x i * y j)) s (fun j => (μ j : ℕ)) := by
  unfold gm98AuxFun gm98Word
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  have hsum : gm98Freq y (fun j => (μ j : ℕ)) * gm98GridPt x s =
      ∑ q : Fin 9 × Fin 8, ((s q.1 * (μ q.2 : ℕ) : ℕ) : ℂ) * (x q.1 * y q.2) := by
    unfold gm98Freq gm98GridPt
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hsum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun q _ => Complex.exp_nat_mul _ _

private theorem norm_gm98GridPt_le (x : Fin 9 → ℂ) (s : Fin 9 → ℕ) {S : ℕ}
    (hs : ∀ i, s i ≤ S) {X : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) :
    ‖gm98GridPt x s‖ ≤ S * X := by
  unfold gm98GridPt
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(s i : ℂ) * x i‖ ≤ ∑ i, (S : ℝ) * ‖x i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (norm_nonneg _)
    _ = S * ∑ i, ‖x i‖ := by rw [Finset.mul_sum]
    _ ≤ S * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)

private theorem norm_gm98Freq_le (y : Fin 8 → ℂ) (μ : Fin 8 → ℕ) {L1 : ℕ}
    (hμ : ∀ j, μ j ≤ L1) {Y : ℝ} (hY : ∑ j, ‖y j‖ ≤ Y) :
    ‖gm98Freq y μ‖ ≤ L1 * Y := by
  unfold gm98Freq
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(μ j : ℂ) * y j‖ ≤ ∑ j, (L1 : ℝ) * ‖y j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμ j) (norm_nonneg _)
    _ = L1 * ∑ j, ‖y j‖ := by rw [Finset.mul_sum]
    _ ≤ L1 * Y := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)

theorem gm98GridPt_injective {x : Fin 9 → ℂ} (hx : LinearIndependent ℚ x) :
    Function.Injective (gm98GridPt x) := by
  intro s s' hEq
  rw [Fintype.linearIndependent_iff] at hx
  have hg := hx (fun i => (s i : ℚ) - (s' i : ℚ)) (by
    simp only [gm98GridPt] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.mp (hg i)

theorem gm98Freq_injective {y : Fin 8 → ℂ} (hy : LinearIndependent ℚ y) :
    Function.Injective (gm98Freq y) := by
  intro μ μ' hEq
  rw [Fintype.linearIndependent_iff] at hy
  have hg := hy (fun j => (μ j : ℚ) - (μ' j : ℚ)) (by
    simp only [gm98Freq] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext j
  exact_mod_cast sub_eq_zero.mp (hg j)

private theorem norm_gm98AuxFun_le {α β : ℂ} {y : Fin 8 → ℂ} {L1 : ℕ}
    {p : (Fin 8 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)} {Pmax : ℝ}
    (hp : ∀ μ, ‖bivarEval α β (p μ)‖ ≤ Pmax) {Rm Y : ℝ} (_hRm0 : 0 ≤ Rm)
    (hY : ∑ j, ‖y j‖ ≤ Y) {z : ℂ} (hz : ‖z‖ ≤ Rm) :
    ‖gm98AuxFun α β y p z‖ ≤ (((L1 + 1) ^ 8 : ℕ) : ℝ) * Pmax * Real.exp (L1 * Y * Rm) := by
  have hterm : ∀ μ : Fin 8 → Fin (L1 + 1),
      ‖bivarEval α β (p μ) * Complex.exp (gm98Freq y (fun j => (μ j : ℕ)) * z)‖ ≤
        Pmax * Real.exp (L1 * Y * Rm) := by
    intro μ
    rw [norm_mul]
    have h2 : ‖Complex.exp (gm98Freq y (fun j => (μ j : ℕ)) * z)‖ ≤ Real.exp (L1 * Y * Rm) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      have hω := norm_gm98Freq_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
      exact mul_le_mul hω hz (norm_nonneg _) ((norm_nonneg _).trans hω)
    exact mul_le_mul (hp μ) h2 (norm_nonneg _) ((norm_nonneg _).trans (hp μ))
  unfold gm98AuxFun
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ : Fin 8 → Fin (L1 + 1),
        ‖bivarEval α β (p μ) * Complex.exp (gm98Freq y (fun j => (μ j : ℕ)) * z)‖
      ≤ ∑ _μ : Fin 8 → Fin (L1 + 1), Pmax * Real.exp (L1 * Y * Rm) :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = (((L1 + 1) ^ 8 : ℕ) : ℝ) * Pmax * Real.exp (L1 * Y * Rm) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

private theorem gm98AuxFun_ne_zero {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {y : Fin 8 → ℂ} (hy : LinearIndependent ℚ y) {L1 : ℕ}
    {p : (Fin 8 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)} (hp : ∃ μ, p μ ≠ 0) :
    ∃ z : ℂ, (∑ μ : Fin 8 → Fin (L1 + 1),
      (Polynomial.C (bivarEval α β (p μ)) : ℂ[X]).eval z *
        Complex.exp (gm98Freq y (fun j => (μ j : ℕ)) * z)) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨μ0, hμ0⟩ := hp
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 8 → Fin (L1 + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin 8 → Fin (L1 + 1))),
      gm98Freq y (fun j => (a j : ℕ)) = gm98Freq y (fun j => (b j : ℕ)) → a = b := by
    intro a _ b _ hab
    have h1 := gm98Freq_injective hy hab
    funext j
    exact Fin.ext (congrFun h1 j)
  have hzero := PiTower.TijdemanZeroEstimate.expPoly_eq_zero_forall_imp
    (Finset.univ : Finset (Fin 8 → Fin (L1 + 1)))
    (fun μ => (Polynomial.C (bivarEval α β (p μ)) : ℂ[X]))
    (fun μ => gm98Freq y (fun j => (μ j : ℕ))) hinj hall μ0 (Finset.mem_univ _)
  have hc0 := congrArg (fun q : ℂ[X] => q.coeff 0) hzero
  simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc0
  exact bivarEval_ne_zero_of_algIndep hind hμ0 hc0

/-- Tijdeman zero-estimate step on `[0, S1)^9` (`L0 = 0`). -/
theorem gm98_exists_grid_ne_zero {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {x : Fin 9 → ℂ} {y : Fin 8 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {L1 : ℕ}
    {p : (Fin 8 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)} (hp : ∃ μ, p μ ≠ 0)
    {S1 : ℕ} {X Y : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) (hY : ∑ j, ‖y j‖ ≤ Y)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 8 : ℕ) : ℝ) + 9 * (S1 * X) * (L1 * Y) < (S1 : ℝ) ^ 9) :
    ∃ s : Fin 9 → Fin S1, gm98AuxFun α β y p (gm98GridPt x (fun i => (s i : ℕ))) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hX0 : 0 ≤ X := (Finset.sum_nonneg fun i _ => norm_nonneg (x i)).trans hX
  have hY0 : 0 ≤ Y := (Finset.sum_nonneg fun j _ => norm_nonneg (y j)).trans hY
  have hinj :
      Function.Injective (fun s : Fin 9 → Fin S1 => gm98GridPt x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gm98GridPt_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ :=
    Finset.univ.image (fun s : Fin 9 → Fin S1 => gm98GridPt x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S1 ^ 9 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gm98GridPt_le x _ (fun i => (s i).isLt.le) hX
  have hZzero : ∀ c ∈ Z, (∑ μ : Fin 8 → Fin (L1 + 1),
      (Polynomial.C (bivarEval α β (p μ)) : ℂ[X]).eval c *
        Complex.exp (gm98Freq y (fun j => (μ j : ℕ)) * c)) = 0 := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    simpa [gm98AuxFun] using hall s
  have hω : ∀ μ : Fin 8 → Fin (L1 + 1), ‖gm98Freq y (fun j => (μ j : ℕ))‖ ≤ (L1 : ℝ) * Y :=
    fun μ => norm_gm98Freq_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
  have hr : (0 : ℝ) ≤ (S1 : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
  have hΩ : (0 : ℝ) ≤ (L1 : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) hY0
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_simple_zero_count_bound
    (fun μ : Fin 8 → Fin (L1 + 1) => (Polynomial.C (bivarEval α β (p μ)) : ℂ[X]))
    (fun μ : Fin 8 → Fin (L1 + 1) => gm98Freq y (fun j => (μ j : ℕ)))
    (fun _ => 0) (fun _ => by simp) (gm98AuxFun_ne_zero hind hy hp) hr hω Z hZnorm hZzero
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound hr hΩ hbound
  have hsum : (∑ _μ : Fin 8 → Fin (L1 + 1), (0 + 1)) = (L1 + 1) ^ 8 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, zero_add, mul_one]
  rw [hsum, hZcard] at hrat
  push_cast at hrat htij
  linarith

/-- Schwarz interpolation bound on `[0, S0)^9 ⊆ [0, S1)^9`. -/
theorem gm98_schwarz_grid_bound {α β : ℂ} {x : Fin 9 → ℂ} {y : Fin 8 → ℂ}
    (hx : LinearIndependent ℚ x) {L1 : ℕ}
    {p : (Fin 8 → Fin (L1 + 1)) → Polynomial (Polynomial ℤ)}
    {S0 S1 : ℕ} (hS : S0 ≤ S1) (hS1 : 1 ≤ S1) {X : ℝ} (hX0 : 0 < X) (hX : ∑ i, ‖x i‖ ≤ X)
    (hzero : ∀ s : Fin 9 → Fin S0, gm98AuxFun α β y p (gm98GridPt x (fun i => (s i : ℕ))) = 0)
    {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hcirc : ∀ w : ℂ, ‖w‖ = 5 * (S1 * X) → ‖gm98AuxFun α β y p w‖ ≤ Bc)
    (s : Fin 9 → Fin S1) :
    ‖gm98AuxFun α β y p (gm98GridPt x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 9) ≤ Bc := by
  classical
  have hinj :
      Function.Injective (fun s : Fin 9 → Fin S0 => gm98GridPt x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gm98GridPt_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ :=
    Finset.univ.image (fun s : Fin 9 → Fin S0 => gm98GridPt x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S0 ^ 9 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hr0 : (0 : ℝ) < (S1 : ℝ) * X := mul_pos (by exact_mod_cast hS1) hX0
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gm98GridPt_le x _ (fun i => ((t i).isLt.le).trans hS) hX
  have hZzero : ∀ c ∈ Z, gm98AuxFun α β y p c = 0 := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact hzero t
  have hz0 : ‖gm98GridPt x (fun i => (s i : ℕ))‖ ≤ (S1 : ℝ) * X :=
    norm_gm98GridPt_le x _ (fun i => (s i).isLt.le) hX
  have hsch := PiTower.SchneiderEngine.schwarz_interpolation_bound
    (differentiable_gm98AuxFun α β y p) Z hZzero hr0.le
    (by linarith : (S1 : ℝ) * X < 5 * ((S1 : ℝ) * X)) hBc hZnorm hz0 hcirc
  have hratio : (2 * ((S1 : ℝ) * X)) / (5 * ((S1 : ℝ) * X) - (S1 : ℝ) * X) = 1 / 2 := by
    field_simp; ring
  rw [hratio, hZcard] at hsch
  have h2pos : (0 : ℝ) < 2 ^ (S0 ^ 9) := by positivity
  calc ‖gm98AuxFun α β y p (gm98GridPt x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 9)
      ≤ Bc * (1 / 2) ^ (S0 ^ 9) * 2 ^ (S0 ^ 9) := mul_le_mul_of_nonneg_right hsch h2pos.le
    _ = Bc := by rw [mul_assoc, ← mul_pow]; norm_num

end BivarGmNineEight

/-! ## Section 6: Core Step, `EBN17` Bookkeeping & Main `9 × 8` Sequence Theorems -/

section CoreAndSequence

/-- Unknowns parameter for the bivariate `9 × 8` Siegel system (`(L1 + 1)^8 * (d + 1)^2`). -/
def gm98ParamN (δ S L1 : ℕ) : ℕ := (L1 + 1) ^ 8 * (δ * gm98ParamT S L1 + 1) ^ 2

/-- Explicit natural-number bound for `‖bivarEval α β P‖ * 2 ^ (S0 ^ 9)` from one `9 × 8` step. -/
def gm98FinalNat (D δ h Θn Xn Yn ρn S L1 : ℕ) : ℕ :=
  (h * Θn ^ (2 * δ)) ^ gm98ParamT S L1 *
    (gm98ParamN δ S L1 ^ 2 * gm98WordLen D h S L1 * Θn ^ (2 * δ * gm98ParamT S L1) *
      3 ^ (5 * S * Xn * L1 * Yn)) *
    (D.factorial * (gm98ParamN δ S L1 ^ 2 * gm98WordLen D h S L1 ^ 2) ^ D *
      Θn ^ (4 * D * δ * gm98ParamT S L1) * ρn)

private theorem gm98ParamT_mono {S0 S1 : ℕ} (hS : S0 ≤ S1) (L1 : ℕ) :
    gm98ParamT S0 L1 ≤ gm98ParamT S1 L1 :=
  Nat.mul_le_mul_right L1 (Nat.mul_le_mul_left 72 hS)

private theorem gm98ParamN_mono (δ : ℕ) {S0 S1 : ℕ} (hS : S0 ≤ S1) (L1 : ℕ) :
    gm98ParamN δ S0 L1 ≤ gm98ParamN δ S1 L1 :=
  Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ (gm98ParamT_mono hS L1)) _) 2)

private theorem gm98WordLen_mono {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) {S0 S1 : ℕ} (hS : S0 ≤ S1)
    (L1 : ℕ) : gm98WordLen D h S0 L1 ≤ gm98WordLen D h S1 L1 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hD hh) (gm98ParamT_mono hS L1))

private theorem one_le_gm98WordLen {D h : ℕ} (_hD : 1 ≤ D) (_hh : 1 ≤ h) (S L1 : ℕ) :
    1 ≤ gm98WordLen D h S L1 := by
  unfold gm98WordLen
  exact Nat.succ_le_of_lt (by positivity)

/-- One step of the bivariate `ℤ[X][Y]` pure-exponential `9 × 8` engine. -/
theorem gm98_core_step {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {x : Fin 9 → ℂ} {y : Fin 8 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)} (hb : b ≠ 0)
    (hω : ∀ q : Fin D → Polynomial (Polynomial ℤ),
      ∑ i, bivarEval α β (q i) * ω i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hbdx : degX b ≤ δ) (hbdy : degY b ≤ δ) (hbh : bivarNorm b ≤ h) (hh : 1 ≤ h)
    (hgE : ∀ i j, BivarRep α β ω b 1 δ h (Complex.exp (x i * y j)))
    {Θn Xn Yn ρn : ℕ} (hΘ1 : 1 ≤ Θn) (hα : ‖α‖ ≤ Θn) (hβ : ‖β‖ ≤ Θn)
    (hX1 : 1 ≤ Xn) (hX : ∑ i, ‖x i‖ ≤ Xn) (hY : ∑ j, ‖y j‖ ≤ Yn) (k0 : Fin D)
    (hρ : ∑ j, ‖ω j‖ ≤ ρn * ‖ω k0‖)
    {S0 S1 L1 : ℕ} (hS0 : 1 ≤ S0) (hS01 : S0 ≤ S1)
    (hcount : 2 * (S0 ^ 9 * D ^ 2 * (2 * (δ * gm98ParamT S0 L1) + 1) ^ 2) ≤
      (L1 + 1) ^ 8 * (δ * gm98ParamT S0 L1 + 1) ^ 2)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 8 : ℕ) : ℝ) + 9 * (S1 * Xn) * (L1 * Yn) < (S1 : ℝ) ^ 9) :
    ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
      degX P ≤ 2 * D * δ * gm98ParamT S1 L1 ∧
      degY P ≤ 2 * D * δ * gm98ParamT S1 L1 ∧
      bivarNorm P ≤ D.factorial * (gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 ^ 2) ^ D ∧
      ‖bivarEval α β P‖ * 2 ^ (S0 ^ 9) ≤ (gm98FinalNat D δ h Θn Xn Yn ρn S1 L1 : ℝ) := by
  classical
  have hS1 : 1 ≤ S1 := hS0.trans hS01
  have hT01 := gm98ParamT_mono hS01 L1
  have hN01 := gm98ParamN_mono δ hS01 L1
  have hB01 := gm98WordLen_mono hD hh hS01 L1
  have hB0 := one_le_gm98WordLen hD hh S0 L1
  have hB1 := one_le_gm98WordLen hD hh S1 L1
  have hωk : ω k0 ≠ 0 := bivar_omega_ne_zero hω k0
  have hbEval : bivarEval α β b ≠ 0 := bivarEval_ne_zero_of_algIndep hind hb
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  have hw0 : ∀ (s : Fin 9 → Fin S0) (μ : Fin 8 → Fin (L1 + 1)),
      BivarRep α β ω b (gm98ParamT S0 L1) (δ * gm98ParamT S0 L1) (gm98WordLen D h S0 L1)
        (gm98Word (fun i j => Complex.exp (x i * y j)) (fun i => (s i : ℕ))
          (fun j => (μ j : ℕ))) :=
    fun s μ => rep_gm98Word hgE hbdx hbdy hbh hD hh _ _ (fun i => (s i).isLt.le)
      (fun j => Nat.lt_succ_iff.mp (μ j).isLt)
  obtain ⟨p, hpne, hpdx, hpdy, hpn, hpzero⟩ := bivar_gm98_siegel_step hw0 hS0 hD hB0 hcount
  have hzero :
      ∀ s : Fin 9 → Fin S0, gm98AuxFun α β y p (gm98GridPt x (fun i => (s i : ℕ))) = 0 := by
    intro s
    rw [gm98AuxFun_gridPt]
    have h1 := hpzero s k0
    have h2 := (mul_eq_zero.mp h1).resolve_right hωk
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hbEval)
  obtain ⟨s1, hs1⟩ := gm98_exists_grid_ne_zero hind hx hy hpne (S1 := S1) hX hY htij
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℕ, Lp = (δ * gm98ParamT S0 L1 + 1) ^ 2 *
      ((L1 + 1) ^ 8 * (δ * gm98ParamT S0 L1 + 1) ^ 2 * gm98WordLen D h S0 L1) := ⟨_, rfl⟩
  rw [← hLp] at hpn
  have hpnorm :
      ∀ μ, ‖bivarEval α β (p μ)‖ ≤ (Lp : ℝ) * (Θn : ℝ) ^ (2 * δ * gm98ParamT S0 L1) := by
    intro μ
    have h2 : δ * gm98ParamT S0 L1 + δ * gm98ParamT S0 L1 = 2 * δ * gm98ParamT S0 L1 := by ring
    have h1 := norm_bivarEval_le_bivarNorm α β (p μ) hΘ1' hα hβ (hpdx μ) (hpdy μ)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hpn μ) (by positivity))
  have hX1' : (1 : ℝ) ≤ (Xn : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (Xn : ℝ) := by linarith
  have hRm0 : (0 : ℝ) ≤ 5 * ((S1 : ℝ) * (Xn : ℝ)) := by positivity
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (((L1 + 1) ^ 8 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (2 * δ * gm98ParamT S0 L1)) *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hcirc : ∀ w : ℂ, ‖w‖ = 5 * ((S1 : ℝ) * (Xn : ℝ)) → ‖gm98AuxFun α β y p w‖ ≤ Bc := by
    intro w hw
    rw [hBc]
    exact norm_gm98AuxFun_le hpnorm hRm0 hY (le_of_eq hw)
  have hsch := gm98_schwarz_grid_bound hx hS01 hS1 hXpos hX hzero hBc0 hcirc s1
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ, ξ = gm98AuxFun α β y p (gm98GridPt x (fun i => (s1 i : ℕ))) :=
    ⟨_, rfl⟩
  rw [← hξdef] at hsch hs1
  have hξrep : BivarRep α β ω b (gm98ParamT S1 L1)
      (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)
      ((L1 + 1) ^ 8 * (Lp * gm98WordLen D h S1 L1)) ξ := by
    rw [hξdef, gm98AuxFun_gridPt]
    have h1 := bivarRep_sum (α := α) (β := β) (ω := ω) (b := b)
      (Finset.univ : Finset (Fin 8 → Fin (L1 + 1)))
      (fun μ => bivarEval α β (p μ) * gm98Word (fun i j => Complex.exp (x i * y j))
        (fun i => (s1 i : ℕ)) (fun j => (μ j : ℕ)))
      (T := gm98ParamT S1 L1) (d := δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)
      (h := Lp * gm98WordLen D h S1 L1)
      (fun μ _ => ((rep_gm98Word hgE hbdx hbdy hbh hD hh _ _ (fun i => (s1 i).isLt.le)
          (fun j => Nat.lt_succ_iff.mp (μ j).isLt)).poly_mul (p μ)).mono
          (Nat.add_le_add_right (max_le (hpdx μ) (hpdy μ)) _)
          (Nat.mul_le_mul_right _ (hpn μ)))
    have hcard : (Finset.univ : Finset (Fin 8 → Fin (L1 + 1))).card = (L1 + 1) ^ 8 := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at h1
    exact h1
  have hLp1 : 1 ≤ Lp := by
    rw [hLp]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _))
      (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L1 + 1) ^ 8 * (Lp * gm98WordLen D h S1 L1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdx, hPdy, hPn, hPnorm⟩ :=
    bivar_norm_step hind hb hω hhF hs1 hξrep hΘ1' hα hβ k0
  have hF_le : (L1 + 1) ^ 8 * (Lp * gm98WordLen D h S1 L1) ≤
      gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 ^ 2 := by
    have e : (L1 + 1) ^ 8 * (Lp * gm98WordLen D h S1 L1) =
        gm98ParamN δ S0 L1 ^ 2 * (gm98WordLen D h S0 L1 * gm98WordLen D h S1 L1) := by
      rw [hLp]; unfold gm98ParamN; ring
    rw [e]
    calc gm98ParamN δ S0 L1 ^ 2 * (gm98WordLen D h S0 L1 * gm98WordLen D h S1 L1)
        ≤ gm98ParamN δ S1 L1 ^ 2 * (gm98WordLen D h S1 L1 * gm98WordLen D h S1 L1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) (Nat.mul_le_mul_right _ hB01)
      _ = gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 ^ 2 := by ring
  have hdM_le : D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1) ≤ 2 * D * δ * gm98ParamT S1 L1 := by
    calc D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)
        ≤ D * (δ * gm98ParamT S1 L1 + δ * gm98ParamT S1 L1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT01) _)
      _ = 2 * D * δ * gm98ParamT S1 L1 := by ring
  refine ⟨P, hPne, hPdx.trans hdM_le, hPdy.trans hdM_le,
    hPn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D)), ?_⟩
  have hωpos : 0 < ‖ω k0‖ := norm_pos_iff.mpr hωk
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = D.factorial *
      ((L1 + 1) ^ 8 * (Lp * gm98WordLen D h S1 L1)) ^ D := ⟨_, rfl⟩
  rw [← hG] at hPnorm
  have h1 : ‖bivarEval α β P‖ * ‖ω k0‖ ≤
      (‖bivarEval α β b‖ ^ gm98ParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
        (Θn : ℝ) ^ (2 * D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)) * (ρn : ℝ))) *
        ‖ω k0‖ := by
    calc ‖bivarEval α β P‖ * ‖ω k0‖
        ≤ ‖bivarEval α β b‖ ^ gm98ParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (2 * D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)) * ∑ j, ‖ω j‖) :=
          hPnorm
      _ ≤ ‖bivarEval α β b‖ ^ gm98ParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (2 * D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)) *
            ((ρn : ℝ) * ‖ω k0‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity)) (by positivity)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_right h1 hωpos
  have hbnorm : ‖bivarEval α β b‖ ≤ ((h * Θn ^ (2 * δ) : ℕ) : ℝ) := by
    have h1b := norm_bivarEval_le_bivarNorm α β b hΘ1' hα hβ hbdx hbdy
    rw [← two_mul] at h1b
    push_cast
    exact h1b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbh) (by positivity))
  have hexp : Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) ≤
      ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he : (L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))) =
        ((5 * S1 * Xn * L1 * Yn : ℕ) : ℝ) * 1 := by push_cast; ring
    rw [he, Real.exp_nat_mul]
    push_cast
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have hBc_le : Bc ≤ ((gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 *
      Θn ^ (2 * δ * gm98ParamT S1 L1) * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have hnat : (L1 + 1) ^ 8 * Lp * Θn ^ (2 * δ * gm98ParamT S0 L1) ≤
        gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 * Θn ^ (2 * δ * gm98ParamT S1 L1) := by
      have e : (L1 + 1) ^ 8 * Lp = gm98ParamN δ S0 L1 ^ 2 * gm98WordLen D h S0 L1 := by
        rw [hLp]; unfold gm98ParamN; ring
      rw [e]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) hB01)
        (Nat.pow_le_pow_right hΘ1 (Nat.mul_le_mul_left _ hT01))
    have hcast : (((L1 + 1) ^ 8 : ℕ) : ℝ) * ((Lp : ℝ) * (Θn : ℝ) ^ (2 * δ * gm98ParamT S0 L1)) =
        (((L1 + 1) ^ 8 * Lp * Θn ^ (2 * δ * gm98ParamT S0 L1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hBc, hcast]
    have hnat' : (((L1 + 1) ^ 8 * Lp * Θn ^ (2 * δ * gm98ParamT S0 L1) : ℕ) : ℝ) ≤
        ((gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 * Θn ^ (2 * δ * gm98ParamT S1 L1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (((L1 + 1) ^ 8 * Lp * Θn ^ (2 * δ * gm98ParamT S0 L1) : ℕ) : ℝ) *
          Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))))
        ≤ ((gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 *
            Θn ^ (2 * δ * gm98ParamT S1 L1) : ℕ) : ℝ) *
          ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) :=
          mul_le_mul hnat' hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hG_le : (G : ℝ) * (Θn : ℝ) ^ (2 * D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)) *
      (ρn : ℝ) ≤
      ((D.factorial * (gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 ^ 2) ^ D *
        Θn ^ (4 * D * δ * gm98ParamT S1 L1) * ρn : ℕ) : ℝ) := by
    have hdM2 : 2 * D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1) ≤
        4 * D * δ * gm98ParamT S1 L1 := by
      calc 2 * D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)
          = 2 * (D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)) := by ring
        _ ≤ 2 * (2 * D * δ * gm98ParamT S1 L1) := Nat.mul_le_mul_left 2 hdM_le
        _ = 4 * D * δ * gm98ParamT S1 L1 := by ring
    have hnat : G * Θn ^ (2 * D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)) * ρn ≤
        D.factorial * (gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 ^ 2) ^ D *
          Θn ^ (4 * D * δ * gm98ParamT S1 L1) * ρn := by
      rw [hG]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D))
        (Nat.pow_le_pow_right hΘ1 hdM2))
    exact_mod_cast hnat
  calc ‖bivarEval α β P‖ * 2 ^ (S0 ^ 9)
      ≤ (‖bivarEval α β b‖ ^ gm98ParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
          (Θn : ℝ) ^ (2 * D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)) * (ρn : ℝ))) *
          2 ^ (S0 ^ 9) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ‖bivarEval α β b‖ ^ gm98ParamT S1 L1 * (‖ξ‖ * 2 ^ (S0 ^ 9)) * ((G : ℝ) *
          (Θn : ℝ) ^ (2 * D * (δ * gm98ParamT S0 L1 + δ * gm98ParamT S1 L1)) * (ρn : ℝ)) := by ring
    _ ≤ ((h * Θn ^ (2 * δ) : ℕ) : ℝ) ^ gm98ParamT S1 L1 *
          ((gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 *
            Θn ^ (2 * δ * gm98ParamT S1 L1) * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) *
          ((D.factorial * (gm98ParamN δ S1 L1 ^ 2 * gm98WordLen D h S1 L1 ^ 2) ^ D *
            Θn ^ (4 * D * δ * gm98ParamT S1 L1) * ρn : ℕ) : ℝ) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbnorm _)
          (hsch.trans hBc_le) (by positivity) (by positivity)) hG_le (by positivity) (by positivity)
    _ = (gm98FinalNat D δ h Θn Xn Yn ρn S1 L1 : ℝ) := by
        unfold gm98FinalNat; push_cast; ring

/-- `EBN17 f`: there is a constant `W` with `f m ≤ W ^ (m ^ 17)` for all `m ≥ 1`. -/
def EBN17 (f : ℕ → ℕ) : Prop := ∃ W : ℕ, ∀ m : ℕ, 1 ≤ m → f m ≤ W ^ (m ^ 17)

theorem ebn17_const (c : ℕ) : EBN17 (fun _ => c) := by
  refine ⟨c + 1, fun m hm => ?_⟩
  have h17 : m ^ 17 ≠ 0 := by positivity
  exact (Nat.le_succ c).trans (Nat.le_self_pow h17 (c + 1))

theorem ebn17_mul {f g : ℕ → ℕ} (hf : EBN17 f) (hg : EBN17 g) : EBN17 (fun m => f m * g m) := by
  obtain ⟨W, hW⟩ := hf
  obtain ⟨V, hV⟩ := hg
  refine ⟨W * V, fun m hm => ?_⟩
  rw [mul_pow]
  exact Nat.mul_le_mul (hW m hm) (hV m hm)

theorem ebn17_pow {f : ℕ → ℕ} (hf : EBN17 f) (k : ℕ) : EBN17 (fun m => f m ^ k) := by
  obtain ⟨W, hW⟩ := hf
  refine ⟨W ^ k, fun m hm => ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (hW m hm) k

theorem ebn17_const_pow (c : ℕ) {e : ℕ → ℕ} (k : ℕ) (he : ∀ m, 1 ≤ m → e m ≤ k * m ^ 17) :
    EBN17 (fun m => c ^ e m) := by
  refine ⟨(c + 1) ^ k, fun m hm => ?_⟩
  rw [← pow_mul]
  calc c ^ e m ≤ (c + 1) ^ e m := Nat.pow_le_pow_left (Nat.le_succ c) _
    _ ≤ (c + 1) ^ (k * m ^ 17) := Nat.pow_le_pow_right (Nat.succ_pos c) (he m hm)

theorem ebn17_poly {f : ℕ → ℕ} (c k : ℕ) (hf : ∀ m, 1 ≤ m → f m ≤ c * m ^ k) : EBN17 f := by
  refine ⟨(c + 1) * 2 ^ k, fun m hm => ?_⟩
  rw [mul_pow]
  have h17 : m ^ 17 ≠ 0 := by positivity
  have hm17 : m ≤ m ^ 17 := Nat.le_self_pow (by norm_num) m
  have h1 : m ^ k ≤ (2 ^ k) ^ (m ^ 17) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left
      ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) hm17)) k
  calc f m ≤ c * m ^ k := hf m hm
    _ ≤ (c + 1) ^ (m ^ 17) * (2 ^ k) ^ (m ^ 17) :=
        Nat.mul_le_mul ((Nat.le_succ c).trans (Nat.le_self_pow h17 (c + 1))) h1

private theorem gm98ParamT_le (D M0 : ℕ) {m : ℕ} (_hm : 1 ≤ m) :
    gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9) ≤ (144 * D * M0) * m ^ 17 := by
  unfold gm98ParamT
  exact le_of_eq (by ring)

private theorem gm98ParamN_le {D : ℕ} (_hD : 1 ≤ D) (δ M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    gm98ParamN δ (M0 * m ^ 8) (2 * D * m ^ 9) ≤
      (6561 * D ^ 8 * (δ * (144 * D * M0) + 1) ^ 2) * m ^ 106 := by
  unfold gm98ParamN
  have h9 : 1 ≤ m ^ 9 := Nat.one_le_pow _ _ hm
  have h17 : 1 ≤ m ^ 17 := Nat.one_le_pow _ _ hm
  have hT := gm98ParamT_le D M0 hm
  have a1 : (2 * D * m ^ 9 + 1) ^ 8 ≤ 6561 * D ^ 8 * m ^ 72 := by
    have h1 : 2 * D * m ^ 9 + 1 ≤ 3 * D * m ^ 9 := by nlinarith
    calc (2 * D * m ^ 9 + 1) ^ 8 ≤ (3 * D * m ^ 9) ^ 8 := Nat.pow_le_pow_left h1 8
      _ = 6561 * D ^ 8 * m ^ 72 := by ring
  have a2 :
      (δ * gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9) + 1) ^ 2 ≤
        (δ * (144 * D * M0) + 1) ^ 2 * m ^ 34 := by
    have h2 : δ * gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9) + 1 ≤
        (δ * (144 * D * M0) + 1) * m ^ 17 := by
      calc δ * gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9) + 1
          ≤ δ * ((144 * D * M0) * m ^ 17) + m ^ 17 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hT) h17
        _ = (δ * (144 * D * M0) + 1) * m ^ 17 := by ring
    calc (δ * gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9) + 1) ^ 2
        ≤ ((δ * (144 * D * M0) + 1) * m ^ 17) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = (δ * (144 * D * M0) + 1) ^ 2 * m ^ 34 := by ring
  calc (2 * D * m ^ 9 + 1) ^ 8 * (δ * gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9) + 1) ^ 2
      ≤ (6561 * D ^ 8 * m ^ 72) * ((δ * (144 * D * M0) + 1) ^ 2 * m ^ 34) := Nat.mul_le_mul a1 a2
    _ = (6561 * D ^ 8 * (δ * (144 * D * M0) + 1) ^ 2) * m ^ 106 := by ring

private theorem ebn17_gm98ParamN {D : ℕ} (hD : 1 ≤ D) (δ M0 : ℕ) :
    EBN17 (fun m => gm98ParamN δ (M0 * m ^ 8) (2 * D * m ^ 9)) :=
  ebn17_poly _ 106 fun _ hm => gm98ParamN_le hD δ M0 hm

private theorem ebn17_gm98WordLen (D h M0 : ℕ) :
    EBN17 (fun m => gm98WordLen D h (M0 * m ^ 8) (2 * D * m ^ 9)) :=
  ebn17_mul (ebn17_const (D ^ 72))
    (ebn17_const_pow (D * h) (144 * D * M0) fun _ hm => gm98ParamT_le D M0 hm)

private theorem ebn17_gm98Theta_pow (D M0 Θn k : ℕ) :
    EBN17 (fun m => Θn ^ (k * gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9))) := by
  refine ebn17_const_pow Θn (k * (144 * D * M0)) fun m hm => ?_
  calc k * gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9)
      ≤ k * ((144 * D * M0) * m ^ 17) := Nat.mul_le_mul_left _ (gm98ParamT_le D M0 hm)
    _ = k * (144 * D * M0) * m ^ 17 := by ring

private theorem ebn17_gm98LenBound {D : ℕ} (hD : 1 ≤ D) (δ h M0 : ℕ) :
    EBN17 (fun m => D.factorial *
      (gm98ParamN δ (M0 * m ^ 8) (2 * D * m ^ 9) ^ 2 *
        gm98WordLen D h (M0 * m ^ 8) (2 * D * m ^ 9) ^ 2) ^ D) :=
  ebn17_mul (ebn17_const _)
    (ebn17_pow (ebn17_mul (ebn17_pow (ebn17_gm98ParamN hD δ M0) 2)
      (ebn17_pow (ebn17_gm98WordLen D h M0) 2)) D)

private theorem ebn17_gm98FinalNat {D : ℕ} (hD : 1 ≤ D) (δ h Θn Xn Yn ρn M0 : ℕ) :
    EBN17 (fun m => gm98FinalNat D δ h Θn Xn Yn ρn (M0 * m ^ 8) (2 * D * m ^ 9)) := by
  unfold gm98FinalNat
  refine ebn17_mul (ebn17_mul ?_ ?_) ?_
  · exact ebn17_const_pow (h * Θn ^ (2 * δ)) (144 * D * M0) fun _ hm => gm98ParamT_le D M0 hm
  · refine ebn17_mul (ebn17_mul (ebn17_mul (ebn17_pow (ebn17_gm98ParamN hD δ M0) 2)
      (ebn17_gm98WordLen D h M0)) (ebn17_gm98Theta_pow D M0 Θn (2 * δ))) ?_
    exact ebn17_const_pow 3 (10 * D * M0 * Xn * Yn) fun _ _ => le_of_eq (by ring)
  · exact ebn17_mul (ebn17_mul (ebn17_gm98LenBound hD δ h M0)
      (ebn17_gm98Theta_pow D M0 Θn (4 * D * δ))) (ebn17_const ρn)

private theorem gm98_count_ok {D : ℕ} (hD : 1 ≤ D) (m t : ℕ) :
    2 * ((m ^ 8) ^ 9 * D ^ 2 * (2 * t + 1) ^ 2) ≤
      (2 * D * m ^ 9 + 1) ^ 8 * (t + 1) ^ 2 := by
  have ht2 : (2 * t + 1) ^ 2 ≤ 4 * (t + 1) ^ 2 := by
    calc (2 * t + 1) ^ 2 ≤ (2 * t + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (t + 1) ^ 2 := by ring
  have hD28 : D ^ 2 ≤ D ^ 8 := Nat.pow_le_pow_right hD (by norm_num)
  have h8_256 : 8 * D ^ 2 ≤ 256 * D ^ 8 := Nat.mul_le_mul (by norm_num) hD28
  calc 2 * ((m ^ 8) ^ 9 * D ^ 2 * (2 * t + 1) ^ 2)
      ≤ 2 * ((m ^ 8) ^ 9 * D ^ 2 * (4 * (t + 1) ^ 2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ ht2)
    _ = 8 * D ^ 2 * m ^ 72 * (t + 1) ^ 2 := by ring
    _ ≤ 256 * D ^ 8 * m ^ 72 * (t + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8_256)
    _ = (2 * D * m ^ 9) ^ 8 * (t + 1) ^ 2 := by ring
    _ ≤ (2 * D * m ^ 9 + 1) ^ 8 * (t + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) 8)

private theorem gm98_tijdeman_ok {D : ℕ} (_hD : 1 ≤ D) (Xn Yn : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (5 / 2 : ℝ) * (((2 * D * m ^ 9 + 1) ^ 8 : ℕ) : ℝ) +
        9 * (((32805 * D ^ 8 + 18 * D * Xn * Yn + 2) * m ^ 8 : ℕ) * (Xn : ℝ)) *
          (((2 * D * m ^ 9 : ℕ) : ℝ) * (Yn : ℝ)) <
      (((32805 * D ^ 8 + 18 * D * Xn * Yn + 2) * m ^ 8 : ℕ) : ℝ) ^ 9 := by
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 32805 * D ^ 8 + 18 * D * Xn * Yn + 2 := ⟨_, rfl⟩
  rw [← hM0]
  have hM1 : 1 ≤ M0 := by omega
  have hconst : 32805 * D ^ 8 + 36 * D * M0 * Xn * Yn < 2 * M0 ^ 9 := by
    have h29 : M0 ^ 2 ≤ M0 ^ 9 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h3 : 32805 * D ^ 8 ≤ M0 * (32805 * D ^ 8) := Nat.le_mul_of_pos_left _ hM1
    have h4 : M0 ^ 2 = M0 * (32805 * D ^ 8) + M0 * (18 * D * Xn * Yn) + 2 * M0 := by
      rw [sq]
      nth_rewrite 2 [hM0]
      ring
    have h5 : 36 * D * M0 * Xn * Yn = 2 * (M0 * (18 * D * Xn * Yn)) := by ring
    omega
  have h9 : 1 ≤ m ^ 9 := Nat.one_le_pow _ _ hm
  have h17_72 : m ^ 17 ≤ m ^ 72 := Nat.pow_le_pow_right hm (by norm_num)
  have a1 : (2 * D * m ^ 9 + 1) ^ 8 ≤ 6561 * D ^ 8 * m ^ 72 := by
    have h1 : 2 * D * m ^ 9 + 1 ≤ 3 * D * m ^ 9 := by nlinarith
    calc (2 * D * m ^ 9 + 1) ^ 8 ≤ (3 * D * m ^ 9) ^ 8 := Nat.pow_le_pow_left h1 8
      _ = 6561 * D ^ 8 * m ^ 72 := by ring
  have hnat : 5 * (2 * D * m ^ 9 + 1) ^ 8 +
      18 * (M0 * m ^ 8 * Xn) * (2 * D * m ^ 9 * Yn) < 2 * (M0 * m ^ 8) ^ 9 := by
    have e : 18 * (M0 * m ^ 8 * Xn) * (2 * D * m ^ 9 * Yn) =
        36 * D * M0 * Xn * Yn * m ^ 17 := by ring
    rw [e]
    calc 5 * (2 * D * m ^ 9 + 1) ^ 8 + 36 * D * M0 * Xn * Yn * m ^ 17
        ≤ 5 * (6561 * D ^ 8 * m ^ 72) + 36 * D * M0 * Xn * Yn * m ^ 72 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ h17_72)
      _ = (32805 * D ^ 8 + 36 * D * M0 * Xn * Yn) * m ^ 72 := by ring
      _ < 2 * M0 ^ 9 * m ^ 72 := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 * (M0 * m ^ 8) ^ 9 := by ring
  have hreal : (5 : ℝ) * (((2 * D * m ^ 9 + 1) ^ 8 : ℕ) : ℝ) +
      18 * (((M0 * m ^ 8 : ℕ) : ℝ) * (Xn : ℝ)) * (((2 * D * m ^ 9 : ℕ) : ℝ) * (Yn : ℝ)) <
      2 * (((M0 * m ^ 8 : ℕ) : ℝ)) ^ 9 := by
    exact_mod_cast hnat
  linarith

/-- Sequence of small bivariate polynomial values at `(α, β)` produced by a `BivarRep` package on `9 × 8`. -/
theorem bivar_gm98_core_seq {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {x : Fin 9 → ℂ} {y : Fin 8 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {ω : Fin D → ℂ} {b : Polynomial (Polynomial ℤ)} (hb : b ≠ 0)
    (hω : ∀ q : Fin D → Polynomial (Polynomial ℤ),
      ∑ i, bivarEval α β (q i) * ω i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hgE : ∀ i j, BivarRep α β ω b 1 δ h (Complex.exp (x i * y j))) :
    ∃ c W W' : ℕ, ∀ m : ℕ, 1 ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        degX P ≤ c * m ^ 17 ∧ degY P ≤ c * m ^ 17 ∧
        bivarNorm P ≤ W ^ (m ^ 17) ∧
        ‖bivarEval α β P‖ * 2 ^ (m ^ 72) ≤ (W' : ℝ) ^ (m ^ 17) := by
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℕ, δ' = max δ (max (degX b) (degY b)) := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℕ, h' = max (max h (bivarNorm b)) 1 := ⟨_, rfl⟩
  have hbdx : degX b ≤ δ' := by
    rw [hδ']; exact (le_max_left _ _).trans (le_max_right _ _)
  have hbdy : degY b ≤ δ' := by
    rw [hδ']; exact (le_max_right _ _).trans (le_max_right _ _)
  have hbh : bivarNorm b ≤ h' := by
    rw [hh']; exact (le_max_right _ _).trans (le_max_left _ _)
  have hh1 : 1 ≤ h' := by rw [hh']; exact le_max_right _ _
  have hδδ : δ ≤ δ' := by rw [hδ']; exact le_max_left _ _
  have hhh : h ≤ h' := by rw [hh']; exact (le_max_left _ _).trans (le_max_left _ _)
  have hgE' : ∀ i j, BivarRep α β ω b 1 δ' h' (Complex.exp (x i * y j)) :=
    fun i j => (hgE i j).mono hδδ hhh
  obtain ⟨k0, -⟩ : ∃ k0 : Fin D, True := ⟨⟨0, hD⟩, trivial⟩
  have hωk : ω k0 ≠ 0 := bivar_omega_ne_zero hω k0
  obtain ⟨Θn, hΘn⟩ : ∃ Θn : ℕ, Θn = max ⌈‖α‖⌉₊ ⌈‖β‖⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Xn, hXn⟩ : ∃ Xn : ℕ, Xn = ⌈∑ i, ‖x i‖⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Yn, hYn⟩ : ∃ Yn : ℕ, Yn = ⌈∑ j, ‖y j‖⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρn, hρn⟩ : ∃ ρn : ℕ, ρn = ⌈(∑ j, ‖ω j‖) / ‖ω k0‖⌉₊ := ⟨_, rfl⟩
  have hΘ1 : 1 ≤ Θn := by omega
  have hα : ‖α‖ ≤ (Θn : ℝ) := by
    rw [hΘn]
    have h1 : ‖α‖ ≤ (⌈‖α‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈‖α‖⌉₊ : ℝ) ≤ (max ⌈‖α‖⌉₊ ⌈‖β‖⌉₊ : ℝ) := by exact_mod_cast le_max_left _ _
    push_cast
    linarith
  have hβ : ‖β‖ ≤ (Θn : ℝ) := by
    rw [hΘn]
    have h1 : ‖β‖ ≤ (⌈‖β‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈‖β‖⌉₊ : ℝ) ≤ (max ⌈‖α‖⌉₊ ⌈‖β‖⌉₊ : ℝ) := by exact_mod_cast le_max_right _ _
    push_cast
    linarith
  have hX1 : 1 ≤ Xn := by omega
  have hX : ∑ i, ‖x i‖ ≤ (Xn : ℝ) := by
    rw [hXn]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hY : ∑ j, ‖y j‖ ≤ (Yn : ℝ) := by rw [hYn]; exact Nat.le_ceil _
  have hρ : ∑ j, ‖ω j‖ ≤ (ρn : ℝ) * ‖ω k0‖ := by
    have hpos : 0 < ‖ω k0‖ := norm_pos_iff.mpr hωk
    exact (div_le_iff₀ hpos).mp (by rw [hρn]; exact Nat.le_ceil _)
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 32805 * D ^ 8 + 18 * D * Xn * Yn + 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M0 := by omega
  obtain ⟨W, hW⟩ := ebn17_gm98LenBound hD δ' h' M0
  obtain ⟨W', hW'⟩ := ebn17_gm98FinalNat hD δ' h' Θn Xn Yn ρn M0
  refine ⟨2 * D * δ' * (144 * D * M0), W, W', fun m hm => ?_⟩
  have hS0 : 1 ≤ m ^ 8 := Nat.one_le_pow _ _ hm
  have hS01 : m ^ 8 ≤ M0 * m ^ 8 := Nat.le_mul_of_pos_left _ hM1
  have htij := gm98_tijdeman_ok hD Xn Yn hm
  rw [← hM0] at htij
  obtain ⟨P, hPne, hPdx, hPdy, hPn, hPnorm⟩ := gm98_core_step hind hx hy hD hb hω hbdx hbdy hbh
    hh1 hgE' hΘ1 hα hβ hX1 hX hY k0 hρ hS0 hS01 (gm98_count_ok hD m _) htij
  refine ⟨P, hPne, ?_, ?_, hPn.trans (hW m hm), ?_⟩
  · calc degX P ≤ 2 * D * δ' * gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9) := hPdx
      _ ≤ 2 * D * δ' * ((144 * D * M0) * m ^ 17) :=
          Nat.mul_le_mul_left _ (gm98ParamT_le D M0 hm)
      _ = 2 * D * δ' * (144 * D * M0) * m ^ 17 := by ring
  · calc degY P ≤ 2 * D * δ' * gm98ParamT (M0 * m ^ 8) (2 * D * m ^ 9) := hPdy
      _ ≤ 2 * D * δ' * ((144 * D * M0) * m ^ 17) :=
          Nat.mul_le_mul_left _ (gm98ParamT_le D M0 hm)
      _ = 2 * D * δ' * (144 * D * M0) * m ^ 17 := by ring
  · have hm72 : (m ^ 8) ^ 9 = m ^ 72 := by ring
    rw [hm72] at hPnorm
    exact hPnorm.trans (by exact_mod_cast hW' m hm)

/-- **Main `9 × 8` Pure `𝔾_m^8` Bivariate Auxiliary-Polynomial Sequence Theorem:**
under `AlgebraicIndependent ℚ ![α, β]`, `LinearIndependent ℚ x` (`x : Fin 9 → ℂ`),
`LinearIndependent ℚ y` (`y : Fin 8 → ℂ`), and algebraicity of all 72 exponentials
`exp (x i * y j)` over `ℚ(α, β)`, there exist `C₁, C₂, c₃ > 0` and `M_start ≥ 1` such that for
every `m ≥ M_start`, there is a nonzero `P : Polynomial (Polynomial ℤ)` with
`degX P ≤ C₁ * m^17`, `degY P ≤ C₁ * m^17`, `log (bivarNorm P) ≤ C₂ * m^17`, and
`‖bivarEval α β P‖ ≤ exp (-c₃ * m^72)`. -/
theorem bivar_gm98_exists_small_poly_seq {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {x : Fin 9 → ℂ} {y : Fin 8 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hEa : ∀ (i : Fin 9) (j : Fin 8),
      IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (Complex.exp (x i * y j))) :
    ∃ (C₁ : ℕ) (C₂ c₃ : ℝ) (M_start : ℕ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧ 1 ≤ M_start ∧
      ∀ m : ℕ, M_start ≤ m →
        ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
          degX P ≤ C₁ * m ^ 17 ∧ degY P ≤ C₁ * m ^ 17 ∧
          Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ 17 ∧
          ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ 72) := by
  obtain ⟨D, ω, b, δ, h, hD, hb, hω, hrep⟩ :=
    exists_bivar_package hind (fun q : Fin 9 × Fin 8 => Complex.exp (x q.1 * y q.2))
      (fun q => hEa q.1 q.2)
  obtain ⟨c, W, W', hseq⟩ :=
    bivar_gm98_core_seq hind hx hy hD hb hω (fun i j => hrep (i, j))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₁ : ℕ := max c 1
  let C₂ : ℝ := Real.log ((W : ℝ) + 1) + 1
  let c₃ : ℝ := Real.log 2 / 2
  let M_start : ℕ := ⌈Real.log ((W' : ℝ) + 1) / c₃⌉₊ + 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hlogW : 0 ≤ Real.log ((W : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) W])
  have hC₂ : 0 < C₂ := by dsimp [C₂]; linarith
  have hc₃ : 0 < c₃ := by dsimp [c₃]; linarith
  have hMs : 1 ≤ M_start := by dsimp [M_start]; omega
  refine ⟨C₁, C₂, c₃, M_start, hC₁, hC₂, hc₃, hMs, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := hMs.trans hm
  obtain ⟨P, hPne, hPdx, hPdy, hPn, hPnorm⟩ := hseq m hm1
  have hPdx' : degX P ≤ C₁ * m ^ 17 := hPdx.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hPdy' : degY P ≤ C₁ * m ^ 17 := hPdy.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hPn1 : (1 : ℝ) ≤ (bivarNorm P : ℝ) := by
    exact_mod_cast one_le_bivarNorm_of_ne_zero hPne
  have hPnPos : (0 : ℝ) < (bivarNorm P : ℝ) := by linarith
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg _
  have hPn_real : (bivarNorm P : ℝ) ≤ ((W : ℝ) + 1) ^ (m ^ 17) := by
    have h1 : (bivarNorm P : ℝ) ≤ ((W ^ (m ^ 17) : ℕ) : ℝ) := by exact_mod_cast hPn
    refine h1.trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hW0 (by linarith) _
  have hlog_le : Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ 17 := by
    have h1 : Real.log (bivarNorm P : ℝ) ≤ ((m ^ 17 : ℕ) : ℝ) * Real.log ((W : ℝ) + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hPnPos hPn_real
    rw [Nat.cast_pow] at h1
    have hm17pos : (0 : ℝ) ≤ (m : ℝ) ^ 17 := by positivity
    calc Real.log (bivarNorm P : ℝ)
        ≤ (m : ℝ) ^ 17 * Real.log ((W : ℝ) + 1) := h1
      _ ≤ (m : ℝ) ^ 17 * (Real.log ((W : ℝ) + 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hm17pos
      _ = C₂ * (m : ℝ) ^ 17 := by dsimp [C₂]; ring
  have hW'0 : (0 : ℝ) ≤ (W' : ℝ) := Nat.cast_nonneg _
  have hW'pos : (0 : ℝ) < (W' : ℝ) + 1 := by linarith
  have hlogW' : 0 ≤ Real.log ((W' : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h2pos : (0 : ℝ) < 2 ^ (m ^ 72) := by positivity
  have hnorm1 : ‖bivarEval α β P‖ ≤ ((W' : ℝ) + 1) ^ (m ^ 17) / 2 ^ (m ^ 72) :=
    (le_div_iff₀ h2pos).mpr (hPnorm.trans (pow_le_pow_left₀ hW'0 (by linarith) _))
  have hexp_eq : ((W' : ℝ) + 1) ^ (m ^ 17) / 2 ^ (m ^ 72) =
      Real.exp ((m : ℝ) ^ 17 * Real.log ((W' : ℝ) + 1) - (m : ℝ) ^ 72 * Real.log 2) := by
    rw [Real.exp_sub, ← Nat.cast_pow m 17, ← Nat.cast_pow m 72,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hW'pos, Real.exp_log (by norm_num)]
  have hm_real1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_ceil : Real.log ((W' : ℝ) + 1) / c₃ ≤ (m : ℝ) := by
    have hMs_le : (⌈Real.log ((W' : ℝ) + 1) / c₃⌉₊ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hm
    exact (Nat.le_ceil _).trans hMs_le
  have hkey1 : Real.log ((W' : ℝ) + 1) ≤ (m : ℝ) * c₃ := (div_le_iff₀ hc₃).mp hm_ceil
  have hm18_72 : (m : ℝ) ^ 18 ≤ (m : ℝ) ^ 72 := pow_le_pow_right₀ hm_real1 (by norm_num)
  have hkey2 : (m : ℝ) ^ 17 * Real.log ((W' : ℝ) + 1) ≤ (m : ℝ) ^ 72 * c₃ := by
    calc (m : ℝ) ^ 17 * Real.log ((W' : ℝ) + 1)
        ≤ (m : ℝ) ^ 17 * ((m : ℝ) * c₃) :=
          mul_le_mul_of_nonneg_left hkey1 (by positivity)
      _ = (m : ℝ) ^ 18 * c₃ := by ring
      _ ≤ (m : ℝ) ^ 72 * c₃ := mul_le_mul_of_nonneg_right hm18_72 hc₃.le
  have hdiff : (m : ℝ) ^ 17 * Real.log ((W' : ℝ) + 1) - (m : ℝ) ^ 72 * Real.log 2 ≤
      -c₃ * (m : ℝ) ^ 72 := by
    have he2 : Real.log 2 = 2 * c₃ := by dsimp [c₃]; ring
    rw [he2]
    linarith
  have hnorm_final : ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ 72) :=
    (hnorm1.trans (le_of_eq hexp_eq)).trans (Real.exp_le_exp.mpr hdiff)
  exact ⟨P, hPne, hPdx', hPdy', hlog_le, hnorm_final⟩

/-- Variant of `bivar_gm98_exists_small_poly_seq` with `m^18` height ceiling (`17 * 3 + 18 = 69 < 72`). -/
theorem bivar_gm98_exists_small_poly_seq_pow18 {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {x : Fin 9 → ℂ} {y : Fin 8 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hEa : ∀ (i : Fin 9) (j : Fin 8),
      IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (Complex.exp (x i * y j))) :
    ∃ (C₁ : ℕ) (C₂ c₃ : ℝ) (M_start : ℕ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧ 1 ≤ M_start ∧
      ∀ m : ℕ, M_start ≤ m →
        ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
          degX P ≤ C₁ * m ^ 17 ∧ degY P ≤ C₁ * m ^ 17 ∧
          Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ 18 ∧
          ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ 72) := by
  obtain ⟨C₁, C₂, c₃, M_start, hC₁, hC₂, hc₃, hMs, hseq⟩ :=
    bivar_gm98_exists_small_poly_seq hind hx hy hEa
  refine ⟨C₁, C₂, c₃, M_start, hC₁, hC₂, hc₃, hMs, fun m hm => ?_⟩
  obtain ⟨P, hPne, hPdx, hPdy, hlog, hnorm⟩ := hseq m hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMs.trans hm
  have hm17_18 : (m : ℝ) ^ 17 ≤ (m : ℝ) ^ 18 := pow_le_pow_right₀ hm1 (by norm_num)
  exact ⟨P, hPne, hPdx, hPdy, hlog.trans (mul_le_mul_of_nonneg_left hm17_18 hC₂.le), hnorm⟩

/-- Variant of `bivar_gm98_exists_small_poly_seq` with `m^17 * log m` height ceiling (`m ≥ max M_start 3`). -/
theorem bivar_gm98_exists_small_poly_seq_log {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {x : Fin 9 → ℂ} {y : Fin 8 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hEa : ∀ (i : Fin 9) (j : Fin 8),
      IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (Complex.exp (x i * y j))) :
    ∃ (C₁ : ℕ) (C₂ c₃ : ℝ) (M_start : ℕ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧ 3 ≤ M_start ∧
      ∀ m : ℕ, M_start ≤ m →
        ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
          degX P ≤ C₁ * m ^ 17 ∧ degY P ≤ C₁ * m ^ 17 ∧
          Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ 17 * Real.log (m : ℝ) ∧
          ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ 72) := by
  obtain ⟨C₁, C₂, c₃, M₀, hC₁, hC₂, hc₃, _hM₀, hseq⟩ :=
    bivar_gm98_exists_small_poly_seq hind hx hy hEa
  refine ⟨C₁, C₂, c₃, max M₀ 3, hC₁, hC₂, hc₃, le_max_right _ _, fun m hm => ?_⟩
  obtain ⟨P, hPne, hPdx, hPdy, hlog, hnorm⟩ := hseq m ((le_max_left _ _).trans hm)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right M₀ 3).trans hm
  have he3 : Real.exp 1 ≤ (m : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlogm : 1 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he3
  have hC₂m : 0 ≤ C₂ * (m : ℝ) ^ 17 := by positivity
  calc ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
      degX P ≤ C₁ * m ^ 17 ∧ degY P ≤ C₁ * m ^ 17 ∧
      Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ 17 * Real.log (m : ℝ) ∧
      ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ 72) :=
    ⟨P, hPne, hPdx, hPdy,
      hlog.trans (by simpa [mul_one] using mul_le_mul_of_nonneg_left hlogm hC₂m), hnorm⟩

end CoreAndSequence

/-! ## Section 7: O3 Hypothesis-Necessity Controls -/

section O3Controls

/-- **O3 control (the `x`-independence hypothesis cannot be dropped):**
with `x = 0` and `y_j = α^j` (`ℚ`-LI), all 72 exponentials equal `1` and are algebraic over `ℚ(α, β)`. -/
theorem o3_x_zero_all_exp_algebraic {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β]) :
    ∃ (x : Fin 9 → ℂ) (y : Fin 8 → ℂ),
      LinearIndependent ℚ y ∧ ¬ LinearIndependent ℚ x ∧
      ∀ (i : Fin 9) (j : Fin 8),
        IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (Complex.exp (x i * y j)) := by
  have hα : Transcendental ℚ α := hind.transcendental 0
  refine ⟨fun _ => 0, fun j => α ^ (j : ℕ),
    linearIndependent_pow_of_transcendental hα 8, ?_, fun i j => ?_⟩
  · intro hx
    have h0 := Fintype.linearIndependent_iff.mp hx (fun _ => 1) (by simp) 0
    exact one_ne_zero h0
  · simp only [zero_mul, Complex.exp_zero]
    exact isAlgebraic_one

/-- **O3 control (the `y`-independence hypothesis cannot be dropped):**
with `x_i = α^i` (`ℚ`-LI) and `y = 0`, all 72 exponentials equal `1` and are algebraic over `ℚ(α, β)`. -/
theorem o3_y_zero_all_exp_algebraic {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β]) :
    ∃ (x : Fin 9 → ℂ) (y : Fin 8 → ℂ),
      LinearIndependent ℚ x ∧ ¬ LinearIndependent ℚ y ∧
      ∀ (i : Fin 9) (j : Fin 8),
        IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (Complex.exp (x i * y j)) := by
  have hα : Transcendental ℚ α := hind.transcendental 0
  refine ⟨fun i => α ^ (i : ℕ), fun _ => 0,
    linearIndependent_pow_of_transcendental hα 9, ?_, fun i j => ?_⟩
  · intro hy
    have h0 := Fintype.linearIndependent_iff.mp hy (fun _ => 1) (by simp) 0
    exact one_ne_zero h0
  · simp only [mul_zero, Complex.exp_zero]
    exact isAlgebraic_one

/-- **O3 control (injective nowhere-zero rank-1 grid collapses):**
with `α = e`, `β` algebraically independent of `e` over `ℚ`, `x_i = i + 1`, and `y_j = j + 1`,
both `x` and `y` are injective and nowhere zero (rank 1), yet all 72 exponentials lie in `ℚ(α, β)`. -/
theorem o3_rank_one_grid_all_exp_algebraic :
    ∃ (α β : ℂ) (x : Fin 9 → ℂ) (y : Fin 8 → ℂ),
      AlgebraicIndependent ℚ ![α, β] ∧
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i, x i ≠ 0) ∧ (∀ j, y j ≠ 0) ∧
      ¬ LinearIndependent ℚ x ∧ ¬ LinearIndependent ℚ y ∧
      ∀ (i : Fin 9) (j : Fin 8),
        IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (Complex.exp (x i * y j)) := by
  have he : Transcendental ℚ (Complex.exp 1) :=
    PiTower.transcendental_exp_of_isAlgebraic_ne_zero isAlgebraic_one one_ne_zero
  obtain ⟨β, -, hind⟩ :=
    exists_algebraicIndependent_pair linearIndependent_piX linearIndependent_piY he
  let x : Fin 9 → ℂ := fun i => ((i : ℕ) : ℂ) + 1
  let y : Fin 8 → ℂ := fun j => ((j : ℕ) : ℂ) + 1
  refine ⟨Complex.exp 1, β, x, y, hind, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : ((a : ℕ) : ℂ) = ((b : ℕ) : ℂ) := add_right_cancel hab
    exact Fin.ext (by exact_mod_cast h1)
  · intro a b hab
    have h1 : ((a : ℕ) : ℂ) = ((b : ℕ) : ℂ) := add_right_cancel hab
    exact Fin.ext (by exact_mod_cast h1)
  · intro i; exact Nat.cast_add_one_ne_zero (i : ℕ)
  · intro j; exact Nat.cast_add_one_ne_zero (j : ℕ)
  · intro hx
    let c : Fin 9 → ℚ := fun i => if i = 0 then 2 else if i = 1 then -1 else 0
    have hsum : ∑ i : Fin 9, c i • x i = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
      simp [c, x]
      ring
    have hc0 := Fintype.linearIndependent_iff.mp hx c hsum 0
    norm_num [c] at hc0
  · intro hy
    let c : Fin 8 → ℚ := fun j => if j = 0 then 2 else if j = 1 then -1 else 0
    have hsum : ∑ j : Fin 8, c j • y j = 0 := by
      rw [Fin.sum_univ_eight]
      simp [c, y]
      ring
    have hc0 := Fintype.linearIndependent_iff.mp hy c hsum 0
    norm_num [c] at hc0
  · intro i j
    have hexp : Complex.exp (x i * y j) =
        Complex.exp 1 ^ (((i : ℕ) + 1) * ((j : ℕ) + 1)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [x, y]
      push_cast
      ring
    rw [hexp]
    have hmem : Complex.exp 1 ∈ IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h := isAlgebraic_algebraMap
      (R := IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ)) (A := ℂ)
      ((⟨Complex.exp 1, hmem⟩ :
        IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ)) ^ (((i : ℕ) + 1) * ((j : ℕ) + 1)))
    simpa using h

/-- **O3 control (rank-2 `x` × rank-1 `y` still collapses):**
with `α = e`, `β` algebraically independent of `e` over `ℚ`, `x = (log β, 1, 2, ..., 8)`
(`ℚ`-rank ≥ 2 since `![log β, 1]` is `ℚ`-LI) and `y_j = j + 1`, all 72 exponentials lie in
`ℚ(e, β)`. -/
theorem o3_rank_two_grid_all_exp_algebraic :
    ∃ (α β : ℂ) (x : Fin 9 → ℂ) (y : Fin 8 → ℂ),
      AlgebraicIndependent ℚ ![α, β] ∧
      LinearIndependent ℚ ![x 0, x 1] ∧
      ¬ LinearIndependent ℚ y ∧
      ∀ (i : Fin 9) (j : Fin 8),
        IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (Complex.exp (x i * y j)) := by
  have he : Transcendental ℚ (Complex.exp 1) :=
    PiTower.transcendental_exp_of_isAlgebraic_ne_zero isAlgebraic_one one_ne_zero
  obtain ⟨β, -, hind⟩ :=
    exists_algebraicIndependent_pair linearIndependent_piX linearIndependent_piY he
  have hβ_tr : Transcendental ℚ β := hind.transcendental 1
  have hβ0 : β ≠ 0 := fun h0 => hβ_tr (h0 ▸ isAlgebraic_zero)
  let x : Fin 9 → ℂ := fun i => if i = 0 then Complex.log β else ((i : ℕ) : ℂ)
  let y : Fin 8 → ℂ := fun j => ((j : ℕ) : ℂ) + 1
  refine ⟨Complex.exp 1, β, x, y, hind, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : (c 0 : ℂ) * Complex.log β + (c 1 : ℂ) = 0 := by
      have h0 : ∑ i : Fin 2, c i • ![x 0, x 1] i = 0 := hc
      rw [Fin.sum_univ_two] at h0
      simpa [x, Rat.smul_def] using h0
    by_cases h0 : c 0 = 0
    · have hc1 : (c 1 : ℂ) = 0 := by simpa [h0] using hc'
      have hc1q : c 1 = 0 := Rat.cast_injective hc1
      intro i
      fin_cases i
      · exact h0
      · exact hc1q
    · exfalso
      let q : ℚ := -c 1 / c 0
      have hq : Complex.log β = (q : ℂ) := by
        have h0c : (c 0 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h0
        have hmul_eq : Complex.log β * (c 0 : ℂ) = -((c 1 : ℂ)) := by
          rw [mul_comm]
          exact eq_neg_of_add_eq_zero_left hc'
        have hdiv : Complex.log β = -((c 1 : ℂ)) / (c 0 : ℂ) :=
          eq_div_of_mul_eq h0c hmul_eq
        rw [hdiv]
        simp [q]
      let k : ℕ := q.num.natAbs
      let n : ℕ := q.den
      have hn : 1 ≤ n := q.pos
      have hq_eq : (q : ℂ) = (q.num : ℂ) / (n : ℂ) := by
        simp [q, n, Rat.cast_def]
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnlog : (n : ℂ) * Complex.log β = (q.num : ℂ) := by
        rw [hq, hq_eq]
        field_simp
      have hpow_eq : β ^ n = Complex.exp (q.num : ℂ) := by
        calc β ^ n = Complex.exp (Complex.log β) ^ n := by rw [Complex.exp_log hβ0]
          _ = Complex.exp ((n : ℂ) * Complex.log β) := by rw [← Complex.exp_nat_mul]
          _ = Complex.exp (q.num : ℂ) := by rw [hnlog]
      rcases le_total 0 q.num with hnum | hnum
      · have hk_eq : (k : ℤ) = q.num := Int.natAbs_of_nonneg hnum
        have hrel : β ^ n - Complex.exp 1 ^ k = 0 := by
          have hexp : Complex.exp 1 ^ k = Complex.exp (q.num : ℂ) := by
            rw [← Complex.exp_nat_mul, mul_one, ← hk_eq]
            simp
          rw [hpow_eq, hexp, sub_self]
        let P : Polynomial (Polynomial ℤ) :=
          Polynomial.X ^ n - Polynomial.C (Polynomial.X ^ k)
        have hP_ne : P ≠ 0 := by
          intro hP0
          have hc1 := congrArg (fun Q : Polynomial (Polynomial ℤ) => Q.coeff n) hP0
          have hC0 : (Polynomial.C (Polynomial.X ^ k : ℤ[X])).coeff n = 0 :=
            Polynomial.coeff_C_of_ne_zero (by omega)
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, hC0,
            sub_zero, Polynomial.coeff_zero] at hc1
          exact one_ne_zero hc1
        have hP_eval : bivarEval (Complex.exp 1) β P = 0 := by
          simp only [P, bivarEval_sub, bivarEval_pow, bivarEval_X, bivarEval_C, map_pow,
            Polynomial.aeval_X, hrel]
        exact absurd hP_eval (bivarEval_ne_zero_of_algIndep hind hP_ne)
      · have hk_eq : -(k : ℤ) = q.num := by
          have h1 := Int.ofNat_natAbs_of_nonpos hnum
          omega
        have hrel : β ^ n * Complex.exp 1 ^ k - 1 = 0 := by
          have hexp : Complex.exp 1 ^ k = Complex.exp (-(q.num : ℂ)) := by
            rw [← Complex.exp_nat_mul, mul_one]
            congr 1
            exact_mod_cast (by omega : (k : ℤ) = -q.num)
          rw [hpow_eq, hexp, ← Complex.exp_add]
          simp
        let P : Polynomial (Polynomial ℤ) :=
          Polynomial.X ^ n * Polynomial.C (Polynomial.X ^ k) - 1
        have hP_ne : P ≠ 0 := by
          intro hP0
          have hc0 := congrArg (fun Q : Polynomial (Polynomial ℤ) => Q.coeff 0) hP0
          have hn0 : (Polynomial.X ^ n * Polynomial.C (Polynomial.X ^ k) : Polynomial (Polynomial ℤ)) =
              Polynomial.C (Polynomial.X ^ k) * Polynomial.X ^ n := mul_comm _ _
          have hcoeff0 : (Polynomial.X ^ n * Polynomial.C (Polynomial.X ^ k) :
              Polynomial (Polynomial ℤ)).coeff 0 = 0 := by
            rw [hn0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            simp [show 0 ≠ n by omega]
          simp only [P, Polynomial.coeff_sub, hcoeff0, AddMonoidAlgebra.coeff_one_zero, zero_sub,
            Polynomial.coeff_zero, neg_eq_zero] at hc0
          exact one_ne_zero hc0
        have hP_eval : bivarEval (Complex.exp 1) β P = 0 := by
          simp only [P, bivarEval_sub, bivarEval_mul, bivarEval_one, bivarEval_pow, bivarEval_X,
            bivarEval_C, map_pow, Polynomial.aeval_X, hrel]
        exact absurd hP_eval (bivarEval_ne_zero_of_algIndep hind hP_ne)
  · intro hy
    let c : Fin 8 → ℚ := fun j => if j = 0 then 2 else if j = 1 then -1 else 0
    have hsum : ∑ j : Fin 8, c j • y j = 0 := by
      rw [Fin.sum_univ_eight]
      simp [c, y]
      ring
    have hc0 := Fintype.linearIndependent_iff.mp hy c hsum 0
    norm_num [c] at hc0
  · intro i j
    by_cases hi : i = 0
    · subst hi
      have hexp : Complex.exp (x 0 * y j) = β ^ ((j : ℕ) + 1) := by
        have hmul : x 0 * y j = (((j : ℕ) + 1 : ℕ) : ℂ) * Complex.log β := by
          simp only [x, y, ↓reduceIte]
          push_cast
          ring
        rw [hmul, Complex.exp_nat_mul, Complex.exp_log hβ0]
      rw [hexp]
      have hmem : β ∈ IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h := isAlgebraic_algebraMap
        (R := IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ)) (A := ℂ)
        ((⟨β, hmem⟩ :
          IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ)) ^ ((j : ℕ) + 1))
      simpa using h
    · have hexp : Complex.exp (x i * y j) =
          Complex.exp 1 ^ ((i : ℕ) * ((j : ℕ) + 1)) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        simp only [x, y, hi, ↓reduceIte]
        push_cast
        ring
      rw [hexp]
      have hmem : Complex.exp 1 ∈ IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h := isAlgebraic_algebraMap
        (R := IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ)) (A := ℂ)
        ((⟨Complex.exp 1, hmem⟩ :
          IntermediateField.adjoin ℚ ({Complex.exp 1, β} : Set ℂ)) ^ ((i : ℕ) * ((j : ℕ) + 1)))
      simpa using h

/-- **O3 control (rank-1 grid map `gm98GridPt` is not injective):**
even when `x : Fin 9 → ℂ` is injective and nowhere zero (`x i = i + 1`). -/
theorem o3_rank_one_gridPt_not_injective :
    ¬ Function.Injective (gm98GridPt (fun i : Fin 9 => ((i : ℕ) : ℂ) + 1)) := by
  intro hinj
  let s1 : Fin 9 → ℕ := ![2, 0, 0, 0, 0, 0, 0, 0, 0]
  let s2 : Fin 9 → ℕ := ![0, 1, 0, 0, 0, 0, 0, 0, 0]
  have heq : gm98GridPt (fun i : Fin 9 => ((i : ℕ) : ℂ) + 1) s1 =
      gm98GridPt (fun i : Fin 9 => ((i : ℕ) : ℂ) + 1) s2 := by
    simp only [gm98GridPt, Fin.sum_univ_succ]
    norm_num [s1, s2]
  have hs := congrFun (hinj heq) 0
  norm_num [s1, s2] at hs

/-- **O3 control (rank-1 frequency map `gm98Freq` is not injective):**
even when `y : Fin 8 → ℂ` is injective and nowhere zero (`y j = j + 1`). -/
theorem o3_rank_one_freq_not_injective :
    ¬ Function.Injective (gm98Freq (fun j : Fin 8 => ((j : ℕ) : ℂ) + 1)) := by
  intro hinj
  let μ1 : Fin 8 → ℕ := ![2, 0, 0, 0, 0, 0, 0, 0]
  let μ2 : Fin 8 → ℕ := ![0, 1, 0, 0, 0, 0, 0, 0]
  have heq : gm98Freq (fun j : Fin 8 => ((j : ℕ) : ℂ) + 1) μ1 =
      gm98Freq (fun j : Fin 8 => ((j : ℕ) : ℂ) + 1) μ2 := by
    simp only [gm98Freq, Fin.sum_univ_eight]
    norm_num [μ1, μ2]
  have hμ := congrFun (hinj heq) 0
  norm_num [μ1, μ2] at hμ

/-- **O3 control (`bivarEval` requires algebraic independence of `(α, β)`):**
if `α = β`, the nonzero polynomial `Y - X : Polynomial (Polynomial ℤ)` vanishes under `bivarEval α α`. -/
theorem o3_bivarEval_vanishes_if_equal (α : ℂ) :
    ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧ bivarEval α α P = 0 := by
  let P : Polynomial (Polynomial ℤ) := Polynomial.X - Polynomial.C Polynomial.X
  refine ⟨P, ?_, ?_⟩
  · intro hP
    have hc := congrArg (fun Q : Polynomial (Polynomial ℤ) => Q.coeff 1) hP
    simp [P] at hc
  · simp only [P, bivarEval_sub, bivarEval_X, bivarEval_C, Polynomial.aeval_X, sub_self]

end O3Controls

end PiTower.Staging.W9A2BivarSiegelGm98
