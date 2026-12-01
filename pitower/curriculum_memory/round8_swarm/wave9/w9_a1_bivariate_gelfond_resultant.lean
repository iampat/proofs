import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.GaGm3MultiHomogeneousChowAndElimination
import PiTower.Verified.PiTowerTrdegTwo

/-!
# Bivariate `ℤ[X][Y]` Sylvester Resultant, Gel'fond Height-Product Inequality, and Factor Extraction
(`PiTower.Staging.W9A1BivariateGelfondResultant`)

Unconditional Lean 4 formalization of:
1. Bivariate degrees (`degX`, `degY`), sup-norm (`bivarNorm`), and complex evaluation (`bivarEval`)
   on `Polynomial (Polynomial ℤ)`.
2. Bivariate Sylvester resultant `resY : Polynomial (Polynomial ℤ) → Polynomial (Polynomial ℤ) → Polynomial ℤ`
   with all four core bounds:
   - `natDegree_resY_le` (`≤ degX P * degY Q + degX Q * degY P`)
   - `polyNorm_resY_le` (explicit Leibniz determinant norm bound)
   - `exists_bezout_resY` and `abs_eval_resY_le` (cofactor/Cramer evaluation bound)
   - `resY_ne_zero_of_isRelPrime` and `resY_ne_zero_of_irreducible_not_dvd` (UFD non-vanishing)
3. Bivariate Gel'fond product-height inequality `bivar_gelfond_product_bound` (explicit constant `4`),
   divisibility bounds `bivar_gelfond_dvd_bound` / `bivar_gelfond_pow_dvd_bound`, and sharp
   weighted-pigeonhole UFD primary-power factor extraction `exists_irreducible_factor_pow_bound`.
4. Concrete O3 resultant controls (`o3_resY_linear_pair`, `o3_resY_shared_factor_zero`).
-/

namespace PiTower.Staging.W9A1BivariateGelfondResultant

open scoped Polynomial Matrix BigOperators Real
open Polynomial Complex Finset
open PiTower.PiTowerTrdegTwo
open PiTower.SylvesterResultantAndGelfond
open PiTower.GaGm3MultiHomogeneousChowAndElimination

noncomputable section

/-! ## Part 1: Bivariate Degrees, Sup-Norm, and Complex Evaluation on `ℤ[X][Y]` -/

/-- Coefficient sup-norm of an integer polynomial `p : Polynomial ℤ`. -/
def polyNorm (p : Polynomial ℤ) : ℕ :=
  p.support.sup (fun i => (p.coeff i).natAbs)

/-- `X`-degree of a bivariate integer polynomial `P : Polynomial (Polynomial ℤ)`. -/
def degX (P : Polynomial (Polynomial ℤ)) : ℕ :=
  P.support.sup (fun j => (P.coeff j).natDegree)

/-- `Y`-degree of a bivariate integer polynomial `P : Polynomial (Polynomial ℤ)`. -/
def degY (P : Polynomial (Polynomial ℤ)) : ℕ :=
  P.natDegree

/-- Bivariate coefficient sup-norm of `P : Polynomial (Polynomial ℤ)`. -/
def bivarNorm (P : Polynomial (Polynomial ℤ)) : ℕ :=
  P.support.sup (fun j => (P.coeff j).support.sup (fun i => ((P.coeff j).coeff i).natAbs))

/-- Evaluation ring homomorphism `ℤ[X] →+* ℂ` at `α : ℂ`. -/
def evalIntHom (α : ℂ) : Polynomial ℤ →+* ℂ :=
  (Polynomial.evalRingHom α).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))

/-- Evaluation ring homomorphism `ℤ[X][Y] →+* ℂ` at `(α, β) : ℂ × ℂ`. -/
def bivarEvalHom (α β : ℂ) : Polynomial (Polynomial ℤ) →+* ℂ :=
  (Polynomial.evalRingHom β).comp (Polynomial.mapRingHom (evalIntHom α))

/-- Bivariate evaluation `P(α, β) : ℂ` for `P : Polynomial (Polynomial ℤ)`. -/
def bivarEval (α β : ℂ) (P : Polynomial (Polynomial ℤ)) : ℂ :=
  bivarEvalHom α β P

/-- Additive bivariate height-degree size `degX P + degY P + log(bivarNorm P)`. -/
def bivarSize (P : Polynomial (Polynomial ℤ)) : ℝ :=
  (degX P + degY P : ℝ) + Real.log (bivarNorm P : ℝ)

section PolyNormHelpers

private theorem coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

@[simp]
theorem polyNorm_zero : polyNorm 0 = 0 := by
  simp [polyNorm]

theorem polyNorm_C (c : ℤ) : polyNorm (C c) = c.natAbs := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [polyNorm, Polynomial.support_C hc]
    simp

@[simp]
theorem polyNorm_one : polyNorm 1 = 1 := by
  rw [show (1 : Polynomial ℤ) = C 1 from rfl, polyNorm_C]
  rfl

theorem polyNorm_neg (p : Polynomial ℤ) : polyNorm (-p) = polyNorm p := by
  simp [polyNorm, Polynomial.support_neg]

theorem natAbs_coeff_le_polyNorm (p : Polynomial ℤ) (i : ℕ) : (p.coeff i).natAbs ≤ polyNorm p := by
  by_cases hi : i ∈ p.support
  · exact Finset.le_sup (f := fun k => (p.coeff k).natAbs) hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    simp

theorem polyNorm_le_iff {p : Polynomial ℤ} {B : ℕ} :
    polyNorm p ≤ B ↔ ∀ i, (p.coeff i).natAbs ≤ B := by
  constructor
  · intro h i
    exact (natAbs_coeff_le_polyNorm p i).trans h
  · intro h
    exact Finset.sup_le fun i _ => h i

theorem polyNorm_eq_zero_iff (p : Polynomial ℤ) : polyNorm p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext i
    have h0 : (p.coeff i).natAbs ≤ 0 := polyNorm_le_iff.mp h.le i
    exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp h0)
  · rintro rfl
    exact polyNorm_zero

theorem one_le_polyNorm_of_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) : 1 ≤ polyNorm p := by
  have h0 : polyNorm p ≠ 0 := mt (polyNorm_eq_zero_iff p).mp hp
  omega

theorem polyNorm_le_polyLen (p : Polynomial ℤ) : polyNorm p ≤ polyLen p :=
  polyNorm_le_iff.mpr (natAbs_coeff_le_polyLen p)

theorem polyLen_le_natDegree_add_one_mul_polyNorm (p : Polynomial ℤ) :
    polyLen p ≤ (p.natDegree + 1) * polyNorm p := by
  rw [polyLen]
  calc ∑ n ∈ p.support, (p.coeff n).natAbs
      ≤ ∑ _n ∈ p.support, polyNorm p := Finset.sum_le_sum fun n _ => natAbs_coeff_le_polyNorm p n
    _ = p.support.card * polyNorm p := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ (p.natDegree + 1) * polyNorm p := Nat.mul_le_mul_right _ p.card_supp_le_succ_natDegree

theorem polySupNormInt_eq_polyNorm (p : Polynomial ℤ) :
    polySupNormInt p = (polyNorm p : ℝ) := by
  by_cases hp : p = 0
  · subst hp
    simp [polySupNormInt, polyNorm]
  unfold polySupNormInt polyNorm
  let qC : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  change qC.supNorm = ((p.support.sup (fun i => (p.coeff i).natAbs) : ℕ) : ℝ)
  have hne : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := qC.exists_eq_supNorm
    rw [hi, Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
    by_cases him : i ∈ p.support
    · exact_mod_cast Finset.le_sup (f := fun k => (p.coeff k).natAbs) him
    · rw [Polynomial.notMem_support_iff.mp him]
      simp
  · obtain ⟨i, _, hisup⟩ := Finset.exists_mem_eq_sup p.support hne (fun k => (p.coeff k).natAbs)
    rw [hisup]
    have hi := qC.le_supNorm i
    rw [show qC = p.map (Int.castRingHom ℂ) from rfl, Polynomial.coeff_map,
      Int.coe_castRingHom, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast] at hi
    exact hi

theorem polyNorm_add_le (p q : Polynomial ℤ) : polyNorm (p + q) ≤ polyNorm p + polyNorm q := by
  refine polyNorm_le_iff.mpr fun i => ?_
  rw [Polynomial.coeff_add]
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (natAbs_coeff_le_polyNorm p i) (natAbs_coeff_le_polyNorm q i))

theorem polyNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    polyNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem polyNorm_mul_le (p q : Polynomial ℤ) :
    polyNorm (p * q) ≤ (p.natDegree + 1) * polyNorm p * polyNorm q := by
  refine polyNorm_le_iff.mpr fun k => ?_
  have hp : p = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ i :=
    p.as_sum_range_C_mul_X_pow
  have hcoeff : (p * q).coeff k =
      ∑ i ∈ Finset.range (p.natDegree + 1), if i ≤ k then p.coeff i * q.coeff (k - i) else 0 := by
    conv_lhs => rw [hp, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> simp
  rw [hcoeff]
  calc (∑ i ∈ Finset.range (p.natDegree + 1),
          if i ≤ k then p.coeff i * q.coeff (k - i) else 0).natAbs
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
          (if i ≤ k then p.coeff i * q.coeff (k - i) else 0).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (p.natDegree + 1), polyNorm p * polyNorm q := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (natAbs_coeff_le_polyNorm p i) (natAbs_coeff_le_polyNorm q (k - i))
        · simp
    _ = (p.natDegree + 1) * (polyNorm p * polyNorm q) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ = (p.natDegree + 1) * polyNorm p * polyNorm q := by ring

end PolyNormHelpers

section BivarAlgebra

@[simp]
theorem degX_zero : degX 0 = 0 := by simp [degX]

@[simp]
theorem degY_zero : degY 0 = 0 := by simp [degY]

@[simp]
theorem bivarNorm_zero : bivarNorm 0 = 0 := by simp [bivarNorm]

theorem degX_C (p : Polynomial ℤ) : degX (C p) = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · simp [degX, Polynomial.support_C hp]

theorem degY_C (p : Polynomial ℤ) : degY (C p) = 0 := by
  simp [degY]

theorem bivarNorm_C (p : Polynomial ℤ) : bivarNorm (C p) = polyNorm p := by
  by_cases hp : p = 0
  · simp [hp]
  · simp [bivarNorm, polyNorm, Polynomial.support_C hp]

@[simp]
theorem degX_one : degX 1 = 0 := by
  rw [show (1 : Polynomial (Polynomial ℤ)) = C 1 from rfl, degX_C, Polynomial.natDegree_one]

@[simp]
theorem degY_one : degY 1 = 0 := by simp [degY]

@[simp]
theorem bivarNorm_one : bivarNorm 1 = 1 := by
  rw [show (1 : Polynomial (Polynomial ℤ)) = C 1 from rfl, bivarNorm_C, polyNorm_one]

theorem degX_neg (P : Polynomial (Polynomial ℤ)) : degX (-P) = degX P := by
  simp [degX, Polynomial.support_neg]

theorem degY_neg (P : Polynomial (Polynomial ℤ)) : degY (-P) = degY P := by
  simp [degY]

theorem bivarNorm_neg (P : Polynomial (Polynomial ℤ)) : bivarNorm (-P) = bivarNorm P := by
  simp [bivarNorm, Polynomial.support_neg]

theorem natDegree_coeff_le_degX (P : Polynomial (Polynomial ℤ)) (j : ℕ) :
    (P.coeff j).natDegree ≤ degX P := by
  by_cases hj : j ∈ P.support
  · exact Finset.le_sup (f := fun k => (P.coeff k).natDegree) hj
  · rw [Polynomial.notMem_support_iff.mp hj]
    simp

theorem polyNorm_coeff_le_bivarNorm (P : Polynomial (Polynomial ℤ)) (j : ℕ) :
    polyNorm (P.coeff j) ≤ bivarNorm P := by
  by_cases hj : j ∈ P.support
  · exact Finset.le_sup (f := fun k => polyNorm (P.coeff k)) hj
  · rw [Polynomial.notMem_support_iff.mp hj]
    simp

theorem natAbs_coeff_coeff_le_bivarNorm (P : Polynomial (Polynomial ℤ)) (j i : ℕ) :
    ((P.coeff j).coeff i).natAbs ≤ bivarNorm P :=
  (natAbs_coeff_le_polyNorm (P.coeff j) i).trans (polyNorm_coeff_le_bivarNorm P j)

theorem bivarNorm_le_iff {P : Polynomial (Polynomial ℤ)} {B : ℕ} :
    bivarNorm P ≤ B ↔ ∀ j, polyNorm (P.coeff j) ≤ B := by
  constructor
  · intro h j
    exact (polyNorm_coeff_le_bivarNorm P j).trans h
  · intro h
    exact Finset.sup_le fun j _ => h j

theorem degX_le_iff {P : Polynomial (Polynomial ℤ)} {B : ℕ} :
    degX P ≤ B ↔ ∀ j, (P.coeff j).natDegree ≤ B := by
  constructor
  · intro h j
    exact (natDegree_coeff_le_degX P j).trans h
  · intro h
    exact Finset.sup_le fun j _ => h j

theorem bivarNorm_eq_zero_iff (P : Polynomial (Polynomial ℤ)) : bivarNorm P = 0 ↔ P = 0 := by
  constructor
  · intro h
    ext j i
    have h0 : ((P.coeff j).coeff i).natAbs ≤ 0 :=
      (natAbs_coeff_coeff_le_bivarNorm P j i).trans h.le
    simp [Int.natAbs_eq_zero.mp (Nat.le_zero.mp h0)]
  · rintro rfl
    exact bivarNorm_zero

theorem one_le_bivarNorm_of_ne_zero {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) :
    1 ≤ bivarNorm P := by
  have h0 : bivarNorm P ≠ 0 := mt (bivarNorm_eq_zero_iff P).mp hP
  omega

theorem degX_add_le (P Q : Polynomial (Polynomial ℤ)) : degX (P + Q) ≤ max (degX P) (degX Q) := by
  refine degX_le_iff.mpr fun j => ?_
  rw [Polynomial.coeff_add]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le_max (natDegree_coeff_le_degX P j) (natDegree_coeff_le_degX Q j))

theorem degY_add_le (P Q : Polynomial (Polynomial ℤ)) : degY (P + Q) ≤ max (degY P) (degY Q) :=
  Polynomial.natDegree_add_le P Q

theorem bivarNorm_add_le (P Q : Polynomial (Polynomial ℤ)) :
    bivarNorm (P + Q) ≤ bivarNorm P + bivarNorm Q := by
  refine bivarNorm_le_iff.mpr fun j => ?_
  rw [Polynomial.coeff_add]
  exact (polyNorm_add_le _ _).trans
    (Nat.add_le_add (polyNorm_coeff_le_bivarNorm P j) (polyNorm_coeff_le_bivarNorm Q j))

theorem degX_mul_le (P Q : Polynomial (Polynomial ℤ)) : degX (P * Q) ≤ degX P + degX Q := by
  refine degX_le_iff.mpr fun k => ?_
  rw [Polynomial.coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  exact (Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add (natDegree_coeff_le_degX P x.1) (natDegree_coeff_le_degX Q x.2))

theorem degY_mul_le (P Q : Polynomial (Polynomial ℤ)) : degY (P * Q) ≤ degY P + degY Q :=
  Polynomial.natDegree_mul_le

theorem degY_mul {P Q : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degY (P * Q) = degY P + degY Q :=
  Polynomial.natDegree_mul hP hQ

theorem degX_mul {P Q : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degX (P * Q) = degX P + degX Q := by
  refine le_antisymm (degX_mul_le P Q) ?_
  classical
  let SP : Finset ℕ := P.support.filter (fun j => (P.coeff j).natDegree = degX P)
  let SQ : Finset ℕ := Q.support.filter (fun k => (Q.coeff k).natDegree = degX Q)
  have hSP : SP.Nonempty := by
    obtain ⟨j, hj, hjdeg⟩ := Finset.exists_mem_eq_sup P.support
      (Polynomial.support_nonempty.mpr hP) (fun j => (P.coeff j).natDegree)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjdeg.symm⟩⟩
  have hSQ : SQ.Nonempty := by
    obtain ⟨k, hk, hkdeg⟩ := Finset.exists_mem_eq_sup Q.support
      (Polynomial.support_nonempty.mpr hQ) (fun k => (Q.coeff k).natDegree)
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkdeg.symm⟩⟩
  let j₀ : ℕ := SP.max' hSP
  let k₀ : ℕ := SQ.max' hSQ
  have hj₀_mem : j₀ ∈ SP := Finset.max'_mem SP hSP
  have hk₀_mem : k₀ ∈ SQ := Finset.max'_mem SQ hSQ
  have hj₀_supp : j₀ ∈ P.support := (Finset.mem_filter.mp hj₀_mem).1
  have hk₀_supp : k₀ ∈ Q.support := (Finset.mem_filter.mp hk₀_mem).1
  have hj₀_deg : (P.coeff j₀).natDegree = degX P := (Finset.mem_filter.mp hj₀_mem).2
  have hk₀_deg : (Q.coeff k₀).natDegree = degX Q := (Finset.mem_filter.mp hk₀_mem).2
  have hj₀_gt : ∀ j > j₀, (P.coeff j).natDegree < degX P ∨ P.coeff j = 0 := by
    intro j hj
    by_cases hjs : j ∈ P.support
    · left
      have hle := natDegree_coeff_le_degX P j
      have hne : (P.coeff j).natDegree ≠ degX P := by
        intro heq
        have hjSP : j ∈ SP := Finset.mem_filter.mpr ⟨hjs, heq⟩
        have := Finset.le_max' SP j hjSP
        omega
      omega
    · right
      exact Polynomial.notMem_support_iff.mp hjs
  have hk₀_gt : ∀ k > k₀, (Q.coeff k).natDegree < degX Q ∨ Q.coeff k = 0 := by
    intro k hk
    by_cases hks : k ∈ Q.support
    · left
      have hle := natDegree_coeff_le_degX Q k
      have hne : (Q.coeff k).natDegree ≠ degX Q := by
        intro heq
        have hkSQ : k ∈ SQ := Finset.mem_filter.mpr ⟨hks, heq⟩
        have := Finset.le_max' SQ k hkSQ
        omega
      omega
    · right
      exact Polynomial.notMem_support_iff.mp hks
  have hterm_zero : ∀ x ∈ Finset.antidiagonal (j₀ + k₀), x ≠ (j₀, k₀) →
      ((P.coeff x.1 * Q.coeff x.2).coeff (degX P + degX Q)) = 0 := by
    intro ⟨j, k⟩ hx hne
    rw [Finset.mem_antidiagonal] at hx
    have hgt : j > j₀ ∨ k > k₀ := by
      by_contra hnot
      push Not at hnot
      have hj_eq : j = j₀ := by omega
      have hk_eq : k = k₀ := by omega
      exact hne (Prod.ext hj_eq hk_eq)
    rcases hgt with hj | hk
    · rcases hj₀_gt j hj with hlt | h0
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine (Polynomial.natDegree_mul_le).trans_lt ?_
        have hQle : (Q.coeff k).natDegree ≤ degX Q := natDegree_coeff_le_degX Q k
        dsimp only at *
        omega
      · simp [h0]
    · rcases hk₀_gt k hk with hlt | h0
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine (Polynomial.natDegree_mul_le).trans_lt ?_
        have hPle : (P.coeff j).natDegree ≤ degX P := natDegree_coeff_le_degX P j
        dsimp only at *
        omega
      · simp [h0]
  have hcoeff : ((P * Q).coeff (j₀ + k₀)).coeff (degX P + degX Q) =
      (P.coeff j₀).coeff (degX P) * (Q.coeff k₀).coeff (degX Q) := by
    rw [Polynomial.coeff_mul, coeff_sum]
    rw [Finset.sum_eq_single (j₀, k₀)]
    · have hP0 : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀_supp
      have hQ0 : Q.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp hk₀_supp
      have hmul_deg : (P.coeff j₀ * Q.coeff k₀).natDegree = degX P + degX Q := by
        rw [Polynomial.natDegree_mul hP0 hQ0, hj₀_deg, hk₀_deg]
      have := Polynomial.leadingCoeff_mul (P.coeff j₀) (Q.coeff k₀)
      simpa [Polynomial.leadingCoeff, hmul_deg, hj₀_deg, hk₀_deg] using this
    · intro x hx hne
      exact hterm_zero x hx hne
    · intro hmem
      exfalso
      exact hmem (Finset.mem_antidiagonal.mpr rfl)
  have hP0 : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀_supp
  have hQ0 : Q.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp hk₀_supp
  have hlcP : (P.coeff j₀).coeff (degX P) ≠ 0 := by
    rw [← hj₀_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hlcQ : (Q.coeff k₀).coeff (degX Q) ≠ 0 := by
    rw [← hk₀_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hne0 : ((P * Q).coeff (j₀ + k₀)).coeff (degX P + degX Q) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero hlcP hlcQ
  have hdeg_ge : degX P + degX Q ≤ ((P * Q).coeff (j₀ + k₀)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hne0
  exact hdeg_ge.trans (natDegree_coeff_le_degX (P * Q) (j₀ + k₀))

theorem bivarNorm_mul_le (P Q : Polynomial (Polynomial ℤ)) :
    bivarNorm (P * Q) ≤ (degX P + 1) * (degY P + 1) * bivarNorm P * bivarNorm Q := by
  refine bivarNorm_le_iff.mpr fun k => ?_
  have hP : P = ∑ j ∈ Finset.range (degY P + 1), C (P.coeff j) * X ^ j :=
    P.as_sum_range_C_mul_X_pow
  have hcoeff : (P * Q).coeff k =
      ∑ j ∈ Finset.range (degY P + 1), if j ≤ k then P.coeff j * Q.coeff (k - j) else 0 := by
    conv_lhs => rw [hP, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> simp
  rw [hcoeff]
  refine (polyNorm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (degY P + 1),
          polyNorm (if j ≤ k then P.coeff j * Q.coeff (k - j) else 0)
      ≤ ∑ _j ∈ Finset.range (degY P + 1),
          (degX P + 1) * bivarNorm P * bivarNorm Q := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · refine (polyNorm_mul_le (P.coeff j) (Q.coeff (k - j))).trans ?_
          exact Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.add_le_add_right (natDegree_coeff_le_degX P j) 1)
              (polyNorm_coeff_le_bivarNorm P j))
            (polyNorm_coeff_le_bivarNorm Q (k - j))
        · simp
    _ = (degY P + 1) * ((degX P + 1) * bivarNorm P * bivarNorm Q) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ = (degX P + 1) * (degY P + 1) * bivarNorm P * bivarNorm Q := by ring

theorem evalIntHom_apply (α : ℂ) (p : Polynomial ℤ) :
    evalIntHom α p = Polynomial.aeval α p := by
  simp [evalIntHom, Polynomial.aeval_def, Polynomial.eval_map]

@[simp]
theorem bivarEval_zero (α β : ℂ) : bivarEval α β 0 = 0 := by
  simp [bivarEval]

@[simp]
theorem bivarEval_one (α β : ℂ) : bivarEval α β 1 = 1 := by
  simp [bivarEval]

@[simp]
theorem bivarEval_neg (α β : ℂ) (P : Polynomial (Polynomial ℤ)) :
    bivarEval α β (-P) = -bivarEval α β P := by
  simp [bivarEval]

theorem bivarEval_add (α β : ℂ) (P Q : Polynomial (Polynomial ℤ)) :
    bivarEval α β (P + Q) = bivarEval α β P + bivarEval α β Q := by
  simp [bivarEval]

theorem bivarEval_mul (α β : ℂ) (P Q : Polynomial (Polynomial ℤ)) :
    bivarEval α β (P * Q) = bivarEval α β P * bivarEval α β Q := by
  simp [bivarEval]

theorem bivarEval_pow (α β : ℂ) (P : Polynomial (Polynomial ℤ)) (n : ℕ) :
    bivarEval α β (P ^ n) = (bivarEval α β P) ^ n := by
  simp [bivarEval]

theorem bivarEval_C (α β : ℂ) (p : Polynomial ℤ) :
    bivarEval α β (C p) = evalIntHom α p := by
  simp [bivarEval, bivarEvalHom]

theorem bivarEval_X (α β : ℂ) : bivarEval α β X = β := by
  simp [bivarEval, bivarEvalHom]

theorem abs_evalIntHom_le (α : ℂ) (p : Polynomial ℤ) :
    ‖evalIntHom α p‖ ≤ ((p.natDegree : ℝ) + 1) * (polyNorm p : ℝ) * max 1 ‖α‖ ^ p.natDegree := by
  have hp : p = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ i :=
    p.as_sum_range_C_mul_X_pow
  have hev : evalIntHom α p =
      ∑ i ∈ Finset.range (p.natDegree + 1), ((p.coeff i : ℤ) : ℂ) * α ^ i := by
    conv_lhs => rw [hp, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [evalIntHom]
  rw [hev]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (p.natDegree + 1), ‖((p.coeff i : ℤ) : ℂ) * α ^ i‖
      ≤ ∑ _i ∈ Finset.range (p.natDegree + 1), (polyNorm p : ℝ) * max 1 ‖α‖ ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [norm_mul, norm_pow, Complex.norm_intCast]
        have hc : |((p.coeff i : ℤ) : ℝ)| ≤ (polyNorm p : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact_mod_cast natAbs_coeff_le_polyNorm p i
        have ha : ‖α‖ ^ i ≤ max 1 ‖α‖ ^ p.natDegree :=
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖α‖) i).trans
            (pow_le_pow_right₀ (le_max_left 1 ‖α‖) (by omega))
        exact mul_le_mul hc ha (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
    _ = ((p.natDegree : ℝ) + 1) * ((polyNorm p : ℝ) * max 1 ‖α‖ ^ p.natDegree) := by
        simp [Finset.sum_const, Nat.cast_add]
    _ = ((p.natDegree : ℝ) + 1) * (polyNorm p : ℝ) * max 1 ‖α‖ ^ p.natDegree := by ring

theorem abs_bivarEval_le (α β : ℂ) (P : Polynomial (Polynomial ℤ)) :
    ‖bivarEval α β P‖ ≤
      ((degX P : ℝ) + 1) * ((degY P : ℝ) + 1) * (bivarNorm P : ℝ) *
        max 1 ‖α‖ ^ degX P * max 1 ‖β‖ ^ degY P := by
  have hP : P = ∑ j ∈ Finset.range (degY P + 1), C (P.coeff j) * X ^ j :=
    P.as_sum_range_C_mul_X_pow
  have hev : bivarEval α β P =
      ∑ j ∈ Finset.range (degY P + 1), evalIntHom α (P.coeff j) * β ^ j := by
    conv_lhs => rw [hP]
    simp only [bivarEval, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [bivarEvalHom]
  rw [hev]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (degY P + 1), ‖evalIntHom α (P.coeff j) * β ^ j‖
      ≤ ∑ _j ∈ Finset.range (degY P + 1),
          ((degX P : ℝ) + 1) * (bivarNorm P : ℝ) * max 1 ‖α‖ ^ degX P * max 1 ‖β‖ ^ degY P := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [norm_mul, norm_pow]
        have h1 : ‖evalIntHom α (P.coeff j)‖ ≤
            ((degX P : ℝ) + 1) * (bivarNorm P : ℝ) * max 1 ‖α‖ ^ degX P := by
          refine (abs_evalIntHom_le α (P.coeff j)).trans ?_
          have hd : ((P.coeff j).natDegree : ℝ) + 1 ≤ (degX P : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (natDegree_coeff_le_degX P j) 1
          have hn : (polyNorm (P.coeff j) : ℝ) ≤ (bivarNorm P : ℝ) := by
            exact_mod_cast polyNorm_coeff_le_bivarNorm P j
          have ha : max 1 ‖α‖ ^ (P.coeff j).natDegree ≤ max 1 ‖α‖ ^ degX P :=
            pow_le_pow_right₀ (le_max_left 1 ‖α‖) (natDegree_coeff_le_degX P j)
          exact mul_le_mul (mul_le_mul hd hn (Nat.cast_nonneg _) (by positivity)) ha
            (pow_nonneg (le_trans zero_le_one (le_max_left 1 ‖α‖)) _) (by positivity)
        have hb : ‖β‖ ^ j ≤ max 1 ‖β‖ ^ degY P :=
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖β‖) j).trans
            (pow_le_pow_right₀ (le_max_left 1 ‖β‖) (by omega))
        exact mul_le_mul h1 hb (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = ((degY P : ℝ) + 1) *
          (((degX P : ℝ) + 1) * (bivarNorm P : ℝ) * max 1 ‖α‖ ^ degX P * max 1 ‖β‖ ^ degY P) := by
        simp [Finset.sum_const, Nat.cast_add]
    _ = ((degX P : ℝ) + 1) * ((degY P : ℝ) + 1) * (bivarNorm P : ℝ) *
          max 1 ‖α‖ ^ degX P * max 1 ‖β‖ ^ degY P := by ring

end BivarAlgebra

/-! ## Part 2: Bivariate Sylvester Resultant `resY` and Core Bounds -/

/-- Bivariate Sylvester resultant eliminating `Y` from `P, Q : Polynomial (Polynomial ℤ)`. -/
def resY (P Q : Polynomial (Polynomial ℤ)) : Polynomial ℤ :=
  Polynomial.resultant P Q

section ResultantBounds

theorem natDegree_det_le_sum_col {k : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℤ))
    (b : Fin k → ℕ) (h : ∀ i j, (M i j).natDegree ≤ b j) :
    M.det.natDegree ≤ ∑ j : Fin k, b j := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial ℤ)).natDegree = 0 := by
    rw [← Polynomial.C_eq_intCast]
    exact Polynomial.natDegree_C _
  rw [h1, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin k, (M (σ i) i).natDegree
      ≤ ∑ i : Fin k, b i := Finset.sum_le_sum fun i _ => h _ _

theorem polyLen_det_le_prod_col {k : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℤ))
    (b : Fin k → ℕ) (h : ∀ i j, polyLen (M i j) ≤ b j) :
    polyLen M.det ≤ k.factorial * ∏ j : Fin k, b j := by
  rw [Matrix.det_apply']
  refine (polyLen_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      polyLen ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial ℤ) * ∏ i, M (σ i) i) ≤
        ∏ j : Fin k, b j := by
    intro σ
    refine (polyLen_mul_le _ _).trans ?_
    have h1 : polyLen ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial ℤ)) = 1 := by
      rw [← Polynomial.C_eq_intCast, polyLen_C]
      exact Int.units_natAbs _
    rw [h1, one_mul]
    refine (polyLen_prod_le _ _).trans ?_
    exact Finset.prod_le_prod fun i _ => h (σ i) i
  calc ∑ σ : Equiv.Perm (Fin k),
          polyLen ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial ℤ) * ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm (Fin k), ∏ j : Fin k, b j := Finset.sum_le_sum fun σ _ => hterm σ
    _ = k.factorial * ∏ j : Fin k, b j := by simp [Fintype.card_perm]

private theorem sylvester_entry_natDegree_le (P Q : Polynomial (Polynomial ℤ))
    (m n : ℕ) (i : Fin (m + n)) (j : Fin (m + n)) :
    ((P.sylvester Q m n) i j).natDegree ≤
      Fin.addCases (fun _ => degX Q) (fun _ => degX P) j := by
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact natDegree_coeff_le_degX Q _
    · simp
  | right j₂ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact natDegree_coeff_le_degX P _
    · simp

private theorem sylvester_entry_polyLen_le (P Q : Polynomial (Polynomial ℤ))
    (m n : ℕ) (i : Fin (m + n)) (j : Fin (m + n)) :
    polyLen ((P.sylvester Q m n) i j) ≤
      Fin.addCases (fun _ => (degX Q + 1) * bivarNorm Q)
        (fun _ => (degX P + 1) * bivarNorm P) j := by
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · refine (polyLen_le_natDegree_add_one_mul_polyNorm _).trans ?_
      exact Nat.mul_le_mul (Nat.add_le_add_right (natDegree_coeff_le_degX Q _) 1)
        (polyNorm_coeff_le_bivarNorm Q _)
    · simp [polyLen_zero]
  | right j₂ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · refine (polyLen_le_natDegree_add_one_mul_polyNorm _).trans ?_
      exact Nat.mul_le_mul (Nat.add_le_add_right (natDegree_coeff_le_degX P _) 1)
        (polyNorm_coeff_le_bivarNorm P _)
    · simp [polyLen_zero]

/-- **Resultant `X`-degree bound:**
`deg (resY P Q) ≤ degX P * degY Q + degX Q * degY P`. -/
theorem natDegree_resY_le (P Q : Polynomial (Polynomial ℤ)) :
    (resY P Q).natDegree ≤ degX P * degY Q + degX Q * degY P := by
  rw [resY, Polynomial.resultant]
  refine (natDegree_det_le_sum_col _ _ (sylvester_entry_natDegree_le P Q P.natDegree Q.natDegree)).trans ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  change P.natDegree * degX Q + Q.natDegree * degX P ≤ degX P * degY Q + degX Q * degY P
  unfold degY
  ring_nf
  exact le_rfl

/-- **Resultant `ℓ¹`-length bound:**
`polyLen (resY P Q) ≤ (degY P + degY Q)! * ((degX P + 1) * bivarNorm P) ^ degY Q * ((degX Q + 1) * bivarNorm Q) ^ degY P`. -/
theorem polyLen_resY_le (P Q : Polynomial (Polynomial ℤ)) :
    polyLen (resY P Q) ≤
      (degY P + degY Q).factorial * ((degX P + 1) * bivarNorm P) ^ degY Q *
        ((degX Q + 1) * bivarNorm Q) ^ degY P := by
  rw [resY, Polynomial.resultant]
  refine (polyLen_det_le_prod_col _ _ (sylvester_entry_polyLen_le P Q P.natDegree Q.natDegree)).trans ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  unfold degY
  rw [mul_assoc, mul_comm (((degX Q + 1) * bivarNorm Q) ^ P.natDegree)]

/-- **Resultant sup-norm bound:**
`polyNorm (resY P Q) ≤ (degY P + degY Q)! * ((degX P + 1) * bivarNorm P) ^ degY Q * ((degX Q + 1) * bivarNorm Q) ^ degY P`. -/
theorem polyNorm_resY_le (P Q : Polynomial (Polynomial ℤ)) :
    polyNorm (resY P Q) ≤
      (degY P + degY Q).factorial * ((degX P + 1) * bivarNorm P) ^ degY Q *
        ((degX Q + 1) * bivarNorm Q) ^ degY P :=
  (polyNorm_le_polyLen (resY P Q)).trans (polyLen_resY_le P Q)

private theorem sylvester_adjugate_left_bounds (P Q : Polynomial (Polynomial ℤ))
    (m n : ℕ) (j₁ : Fin m) (r : Fin (m + n)) :
    ((P.sylvester Q m n).adjugate (Fin.castAdd n j₁) r).natDegree ≤
        degX P * n + degX Q * (m - 1) ∧
      polyLen ((P.sylvester Q m n).adjugate (Fin.castAdd n j₁) r) ≤
        (m + n).factorial * ((degX P + 1) * bivarNorm P) ^ n *
          ((degX Q + 1) * bivarNorm Q) ^ (m - 1) := by
  let k0 : Fin (m + n) := Fin.castAdd n j₁
  let B : Matrix (Fin (m + n)) (Fin (m + n)) (Polynomial ℤ) :=
    (P.sylvester Q m n).updateCol k0 (Pi.single r 1)
  have hdet : (P.sylvester Q m n).adjugate k0 r = B.det :=
    adjugate_apply_eq_det_updateCol (P.sylvester Q m n) k0 r
  rw [hdet]
  have hdegB : ∀ i c, (B i c).natDegree ≤
      Fin.addCases (fun j => if j = j₁ then 0 else degX Q) (fun _ => degX P) c := by
    intro i c
    induction c using Fin.addCases with
    | left j =>
      by_cases hjj : j = j₁
      · subst hjj
        simp only [B, k0, Matrix.updateCol_self, Fin.addCases_left, ↓reduceIte]
        by_cases hir : i = r
        · subst hir; simp
        · simp [Pi.single_eq_of_ne hir]
      · have hne : Fin.castAdd n j ≠ k0 := fun heq => hjj (Fin.ext (by
          have := congrArg Fin.val heq
          simpa [k0] using this))
        simp only [B, Matrix.updateCol_ne hne, Fin.addCases_left, hjj, ↓reduceIte]
        simpa using sylvester_entry_natDegree_le P Q m n i (Fin.castAdd n j)
    | right j₂ =>
      have hne : Fin.natAdd m j₂ ≠ k0 := fun heq => by
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd, k0] at this
        omega
      simp only [B, Matrix.updateCol_ne hne, Fin.addCases_right]
      simpa using sylvester_entry_natDegree_le P Q m n i (Fin.natAdd m j₂)
  have hlenB : ∀ i c, polyLen (B i c) ≤
      Fin.addCases (fun j => if j = j₁ then 1 else (degX Q + 1) * bivarNorm Q)
        (fun _ => (degX P + 1) * bivarNorm P) c := by
    intro i c
    induction c using Fin.addCases with
    | left j =>
      by_cases hjj : j = j₁
      · subst hjj
        simp only [B, k0, Matrix.updateCol_self, Fin.addCases_left, ↓reduceIte]
        by_cases hir : i = r
        · subst hir; simp [polyLen_one]
        · simp [Pi.single_eq_of_ne hir, polyLen_zero]
      · have hne : Fin.castAdd n j ≠ k0 := fun heq => hjj (Fin.ext (by
          have := congrArg Fin.val heq
          simpa [k0] using this))
        simp only [B, Matrix.updateCol_ne hne, Fin.addCases_left, hjj, ↓reduceIte]
        simpa using sylvester_entry_polyLen_le P Q m n i (Fin.castAdd n j)
    | right j₂ =>
      have hne : Fin.natAdd m j₂ ≠ k0 := fun heq => by
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd, k0] at this
        omega
      simp only [B, Matrix.updateCol_ne hne, Fin.addCases_right]
      simpa using sylvester_entry_polyLen_le P Q m n i (Fin.natAdd m j₂)
  constructor
  · refine (natDegree_det_le_sum_col B _ hdegB).trans ?_
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
    simp only [↓reduceIte, zero_add]
    have herase : ∑ j ∈ Finset.univ.erase j₁, (if j = j₁ then 0 else degX Q) =
        (m - 1) * degX Q := by
      calc ∑ j ∈ Finset.univ.erase j₁, (if j = j₁ then 0 else degX Q)
          = ∑ _j ∈ Finset.univ.erase j₁, degX Q := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hj).1]
        _ = (m - 1) * degX Q := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [herase]
    ring_nf
    exact le_rfl
  · refine (polyLen_det_le_prod_col B _ hlenB).trans ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
    simp only [↓reduceIte, one_mul]
    have herase : ∏ j ∈ Finset.univ.erase j₁,
          (if j = j₁ then 1 else (degX Q + 1) * bivarNorm Q) =
        ((degX Q + 1) * bivarNorm Q) ^ (m - 1) := by
      calc ∏ j ∈ Finset.univ.erase j₁, (if j = j₁ then 1 else (degX Q + 1) * bivarNorm Q)
          = ∏ _j ∈ Finset.univ.erase j₁, ((degX Q + 1) * bivarNorm Q) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hj).1]
        _ = ((degX Q + 1) * bivarNorm Q) ^ (m - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
              Finset.card_univ, Fintype.card_fin]
    rw [herase, mul_assoc, mul_comm (((degX Q + 1) * bivarNorm Q) ^ (m - 1))]

private theorem sylvester_adjugate_right_bounds (P Q : Polynomial (Polynomial ℤ))
    (m n : ℕ) (j₂ : Fin n) (r : Fin (m + n)) :
    ((P.sylvester Q m n).adjugate (Fin.natAdd m j₂) r).natDegree ≤
        degX P * (n - 1) + degX Q * m ∧
      polyLen ((P.sylvester Q m n).adjugate (Fin.natAdd m j₂) r) ≤
        (m + n).factorial * ((degX P + 1) * bivarNorm P) ^ (n - 1) *
          ((degX Q + 1) * bivarNorm Q) ^ m := by
  let k0 : Fin (m + n) := Fin.natAdd m j₂
  let B : Matrix (Fin (m + n)) (Fin (m + n)) (Polynomial ℤ) :=
    (P.sylvester Q m n).updateCol k0 (Pi.single r 1)
  have hdet : (P.sylvester Q m n).adjugate k0 r = B.det :=
    adjugate_apply_eq_det_updateCol (P.sylvester Q m n) k0 r
  rw [hdet]
  have hdegB : ∀ i c, (B i c).natDegree ≤
      Fin.addCases (fun _ => degX Q) (fun j => if j = j₂ then 0 else degX P) c := by
    intro i c
    induction c using Fin.addCases with
    | left j₁ =>
      have hne : Fin.castAdd n j₁ ≠ k0 := fun heq => by
        have := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd, k0] at this
        omega
      simp only [B, Matrix.updateCol_ne hne, Fin.addCases_left]
      simpa using sylvester_entry_natDegree_le P Q m n i (Fin.castAdd n j₁)
    | right j =>
      by_cases hjj : j = j₂
      · subst hjj
        simp only [B, k0, Matrix.updateCol_self, Fin.addCases_right, ↓reduceIte]
        by_cases hir : i = r
        · subst hir; simp
        · simp [Pi.single_eq_of_ne hir]
      · have hne : Fin.natAdd m j ≠ k0 := fun heq => hjj (Fin.ext (by
          have := congrArg Fin.val heq
          simpa [k0] using this))
        simp only [B, Matrix.updateCol_ne hne, Fin.addCases_right, hjj, ↓reduceIte]
        simpa using sylvester_entry_natDegree_le P Q m n i (Fin.natAdd m j)
  have hlenB : ∀ i c, polyLen (B i c) ≤
      Fin.addCases (fun _ => (degX Q + 1) * bivarNorm Q)
        (fun j => if j = j₂ then 1 else (degX P + 1) * bivarNorm P) c := by
    intro i c
    induction c using Fin.addCases with
    | left j₁ =>
      have hne : Fin.castAdd n j₁ ≠ k0 := fun heq => by
        have := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd, k0] at this
        omega
      simp only [B, Matrix.updateCol_ne hne, Fin.addCases_left]
      simpa using sylvester_entry_polyLen_le P Q m n i (Fin.castAdd n j₁)
    | right j =>
      by_cases hjj : j = j₂
      · subst hjj
        simp only [B, k0, Matrix.updateCol_self, Fin.addCases_right, ↓reduceIte]
        by_cases hir : i = r
        · subst hir; simp [polyLen_one]
        · simp [Pi.single_eq_of_ne hir, polyLen_zero]
      · have hne : Fin.natAdd m j ≠ k0 := fun heq => hjj (Fin.ext (by
          have := congrArg Fin.val heq
          simpa [k0] using this))
        simp only [B, Matrix.updateCol_ne hne, Fin.addCases_right, hjj, ↓reduceIte]
        simpa using sylvester_entry_polyLen_le P Q m n i (Fin.natAdd m j)
  constructor
  · refine (natDegree_det_le_sum_col B _ hdegB).trans ?_
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂)]
    simp only [↓reduceIte, zero_add]
    have herase : ∑ j ∈ Finset.univ.erase j₂, (if j = j₂ then 0 else degX P) =
        (n - 1) * degX P := by
      calc ∑ j ∈ Finset.univ.erase j₂, (if j = j₂ then 0 else degX P)
          = ∑ _j ∈ Finset.univ.erase j₂, degX P := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hj).1]
        _ = (n - 1) * degX P := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₂),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [herase]
    ring_nf
    exact le_rfl
  · refine (polyLen_det_le_prod_col B _ hlenB).trans ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₂)]
    simp only [↓reduceIte, one_mul]
    have herase : ∏ j ∈ Finset.univ.erase j₂,
          (if j = j₂ then 1 else (degX P + 1) * bivarNorm P) =
        ((degX P + 1) * bivarNorm P) ^ (n - 1) := by
      calc ∏ j ∈ Finset.univ.erase j₂, (if j = j₂ then 1 else (degX P + 1) * bivarNorm P)
          = ∏ _j ∈ Finset.univ.erase j₂, ((degX P + 1) * bivarNorm P) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hj).1]
        _ = ((degX P + 1) * bivarNorm P) ^ (n - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₂),
              Finset.card_univ, Fintype.card_fin]
    rw [herase, mul_assoc, mul_comm (((degX Q + 1) * bivarNorm Q) ^ m)]

/-- **Bivariate Sylvester Bézout Identity with Explicit Degree and Norm Bounds:**
whenever `0 < degY P + degY Q`, there exist `U, V : Polynomial (Polynomial ℤ)` satisfying
`Polynomial.C (resY P Q) = U * P + V * Q` with controlled `degX, degY, bivarNorm`. -/
theorem exists_bezout_resY (P Q : Polynomial (Polynomial ℤ)) (hdeg : 0 < degY P + degY Q) :
    ∃ U V : Polynomial (Polynomial ℤ),
      Polynomial.C (resY P Q) = U * P + V * Q ∧
      (degY Q = 0 → U = 0) ∧
      (degY P = 0 → V = 0) ∧
      degY U ≤ degY Q - 1 ∧
      degY V ≤ degY P - 1 ∧
      degX U ≤ degX P * (degY Q - 1) + degX Q * degY P ∧
      degX V ≤ degX P * degY Q + degX Q * (degY P - 1) ∧
      bivarNorm U ≤ (degY P + degY Q).factorial *
        ((degX P + 1) * bivarNorm P) ^ (degY Q - 1) *
        ((degX Q + 1) * bivarNorm Q) ^ degY P ∧
      bivarNorm V ≤ (degY P + degY Q).factorial *
        ((degX P + 1) * bivarNorm P) ^ degY Q *
        ((degX Q + 1) * bivarNorm Q) ^ (degY P - 1) := by
  let m : ℕ := degY P
  let n : ℕ := degY Q
  have hmn : 0 < m + n := hdeg
  let U : Polynomial (Polynomial ℤ) := sylvesterBezoutA P Q m n hmn
  let V : Polynomial (Polynomial ℤ) := sylvesterBezoutB P Q m n hmn
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sylvester_bezout P Q le_rfl le_rfl hmn).symm
  · intro hn
    dsimp [U, sylvesterBezoutA]
    exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
  · intro hm
    dsimp [V, sylvesterBezoutB]
    exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
  · by_cases hn : n = 0
    · have hU0 : U = 0 := by
        dsimp [U, sylvesterBezoutA]
        exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
      simp [degY, hU0]
    · have hlt := natDegree_sylvesterBezoutA_lt P Q m n (Nat.pos_of_ne_zero hn)
      change (sylvesterBezoutA P Q m n hmn).natDegree ≤ n - 1
      omega
  · by_cases hm : m = 0
    · have hV0 : V = 0 := by
        dsimp [V, sylvesterBezoutB]
        exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
      simp [degY, hV0]
    · have hlt := natDegree_sylvesterBezoutB_lt P Q m n (Nat.pos_of_ne_zero hm)
      change (sylvesterBezoutB P Q m n hmn).natDegree ≤ m - 1
      omega
  · refine degX_le_iff.mpr fun k => ?_
    rw [coeff_sylvesterBezoutA]
    split_ifs with hk
    · exact (sylvester_adjugate_right_bounds P Q m n ⟨k, hk⟩ ⟨0, hmn⟩).1
    · simp
  · refine degX_le_iff.mpr fun k => ?_
    rw [coeff_sylvesterBezoutB]
    split_ifs with hk
    · exact (sylvester_adjugate_left_bounds P Q m n ⟨k, hk⟩ ⟨0, hmn⟩).1
    · simp
  · refine bivarNorm_le_iff.mpr fun k => ?_
    rw [coeff_sylvesterBezoutA]
    split_ifs with hk
    · exact (polyNorm_le_polyLen _).trans
        (sylvester_adjugate_right_bounds P Q m n ⟨k, hk⟩ ⟨0, hmn⟩).2
    · simp
  · refine bivarNorm_le_iff.mpr fun k => ?_
    rw [coeff_sylvesterBezoutB]
    split_ifs with hk
    · exact (polyNorm_le_polyLen _).trans
        (sylvester_adjugate_left_bounds P Q m n ⟨k, hk⟩ ⟨0, hmn⟩).2
    · simp

/-- Explicit evaluation-transfer constant `C_sylv(P, Q, α, β)` for `abs_eval_resY_le`. -/
def sylvEvalConst (P Q : Polynomial (Polynomial ℤ)) (α β : ℂ) : ℝ :=
  let dXU : ℝ := (degX P * (degY Q - 1) + degX Q * degY P : ℕ)
  let dXV : ℝ := (degX P * degY Q + degX Q * (degY P - 1) : ℕ)
  let bU : ℝ := ((degY P + degY Q).factorial : ℝ) *
      (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) ^ (degY Q - 1) *
      (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY P
  let bV : ℝ := ((degY P + degY Q).factorial : ℝ) *
      (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) ^ degY Q *
      (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ (degY P - 1)
  (dXU + 1) * (degY Q : ℝ) * bU *
      max 1 ‖α‖ ^ (degX P * (degY Q - 1) + degX Q * degY P) * max 1 ‖β‖ ^ (degY Q - 1) +
  (dXV + 1) * (degY P : ℝ) * bV *
      max 1 ‖α‖ ^ (degX P * degY Q + degX Q * (degY P - 1)) * max 1 ‖β‖ ^ (degY P - 1)

/-- **Bivariate Resultant Evaluation Bound:**
whenever `0 < degY P + degY Q`,
`‖Polynomial.aeval α (resY P Q)‖ ≤ sylvEvalConst P Q α β * max ‖bivarEval α β P‖ ‖bivarEval α β Q‖`. -/
theorem abs_eval_resY_le (P Q : Polynomial (Polynomial ℤ)) (hdeg : 0 < degY P + degY Q) (α β : ℂ) :
    ‖Polynomial.aeval α (resY P Q)‖ ≤
      sylvEvalConst P Q α β * max ‖bivarEval α β P‖ ‖bivarEval α β Q‖ := by
  obtain ⟨U, V, hbez, hU0, hV0, hdYU, hdYV, hdXU, hdXV, hnormU, hnormV⟩ :=
    exists_bezout_resY P Q hdeg
  have hev : Polynomial.aeval α (resY P Q) =
      bivarEval α β U * bivarEval α β P + bivarEval α β V * bivarEval α β Q := by
    have h1 : bivarEval α β (C (resY P Q)) = bivarEval α β (U * P + V * Q) :=
      congrArg (bivarEval α β) hbez
    rw [bivarEval_C, evalIntHom_apply] at h1
    simpa [bivarEval, map_add, map_mul] using h1
  have hnorm_ev : ‖Polynomial.aeval α (resY P Q)‖ ≤
      (‖bivarEval α β U‖ + ‖bivarEval α β V‖) * max ‖bivarEval α β P‖ ‖bivarEval α β Q‖ := by
    rw [hev]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
  have hU_bd : ‖bivarEval α β U‖ ≤
      ((degX P * (degY Q - 1) + degX Q * degY P : ℕ) + 1 : ℝ) * (degY Q : ℝ) *
        (((degY P + degY Q).factorial : ℝ) *
          (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) ^ (degY Q - 1) *
          (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY P) *
        max 1 ‖α‖ ^ (degX P * (degY Q - 1) + degX Q * degY P) * max 1 ‖β‖ ^ (degY Q - 1) := by
    by_cases hQ0 : degY Q = 0
    · rw [hU0 hQ0]
      simp [bivarEval, hQ0]
    · refine (abs_bivarEval_le α β U).trans ?_
      have h1 : (degX U : ℝ) + 1 ≤ ((degX P * (degY Q - 1) + degX Q * degY P : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hdXU 1
      have h2 : (degY U : ℝ) + 1 ≤ (degY Q : ℝ) := by
        have : degY U + 1 ≤ degY Q := by omega
        exact_mod_cast this
      have h3 : (bivarNorm U : ℝ) ≤ ((degY P + degY Q).factorial : ℝ) *
          (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) ^ (degY Q - 1) *
          (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY P := by
        exact_mod_cast hnormU
      have h4 : max 1 ‖α‖ ^ degX U ≤ max 1 ‖α‖ ^ (degX P * (degY Q - 1) + degX Q * degY P) :=
        pow_le_pow_right₀ (le_max_left 1 ‖α‖) hdXU
      have h5 : max 1 ‖β‖ ^ degY U ≤ max 1 ‖β‖ ^ (degY Q - 1) :=
        pow_le_pow_right₀ (le_max_left 1 ‖β‖) hdYU
      have h12 : ((degX U : ℝ) + 1) * ((degY U : ℝ) + 1) ≤
          (((degX P * (degY Q - 1) + degX Q * degY P : ℕ) : ℝ) + 1) * (degY Q : ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h123 : ((degX U : ℝ) + 1) * ((degY U : ℝ) + 1) * (bivarNorm U : ℝ) ≤
          (((degX P * (degY Q - 1) + degX Q * degY P : ℕ) : ℝ) + 1) * (degY Q : ℝ) *
            (((degY P + degY Q).factorial : ℝ) *
              (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) ^ (degY Q - 1) *
              (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ degY P) :=
        mul_le_mul h12 h3 (Nat.cast_nonneg _) (by positivity)
      have h1234 := mul_le_mul h123 h4 (by positivity) (by positivity)
      exact mul_le_mul h1234 h5 (by positivity) (by positivity)
  have hV_bd : ‖bivarEval α β V‖ ≤
      ((degX P * degY Q + degX Q * (degY P - 1) : ℕ) + 1 : ℝ) * (degY P : ℝ) *
        (((degY P + degY Q).factorial : ℝ) *
          (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) ^ degY Q *
          (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ (degY P - 1)) *
        max 1 ‖α‖ ^ (degX P * degY Q + degX Q * (degY P - 1)) * max 1 ‖β‖ ^ (degY P - 1) := by
    by_cases hP0 : degY P = 0
    · rw [hV0 hP0]
      simp [bivarEval, hP0]
    · refine (abs_bivarEval_le α β V).trans ?_
      have h1 : (degX V : ℝ) + 1 ≤ ((degX P * degY Q + degX Q * (degY P - 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hdXV 1
      have h2 : (degY V : ℝ) + 1 ≤ (degY P : ℝ) := by
        have : degY V + 1 ≤ degY P := by omega
        exact_mod_cast this
      have h3 : (bivarNorm V : ℝ) ≤ ((degY P + degY Q).factorial : ℝ) *
          (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) ^ degY Q *
          (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ (degY P - 1) := by
        exact_mod_cast hnormV
      have h4 : max 1 ‖α‖ ^ degX V ≤ max 1 ‖α‖ ^ (degX P * degY Q + degX Q * (degY P - 1)) :=
        pow_le_pow_right₀ (le_max_left 1 ‖α‖) hdXV
      have h5 : max 1 ‖β‖ ^ degY V ≤ max 1 ‖β‖ ^ (degY P - 1) :=
        pow_le_pow_right₀ (le_max_left 1 ‖β‖) hdYV
      have h12 : ((degX V : ℝ) + 1) * ((degY V : ℝ) + 1) ≤
          (((degX P * degY Q + degX Q * (degY P - 1) : ℕ) : ℝ) + 1) * (degY P : ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h123 : ((degX V : ℝ) + 1) * ((degY V : ℝ) + 1) * (bivarNorm V : ℝ) ≤
          (((degX P * degY Q + degX Q * (degY P - 1) : ℕ) : ℝ) + 1) * (degY P : ℝ) *
            (((degY P + degY Q).factorial : ℝ) *
              (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) ^ degY Q *
              (((degX Q : ℝ) + 1) * (bivarNorm Q : ℝ)) ^ (degY P - 1)) :=
        mul_le_mul h12 h3 (Nat.cast_nonneg _) (by positivity)
      have h1234 := mul_le_mul h123 h4 (by positivity) (by positivity)
      exact mul_le_mul h1234 h5 (by positivity) (by positivity)
  refine hnorm_ev.trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add hU_bd hV_bd)
    (le_trans (norm_nonneg _) (le_max_left _ _))

/-- **UFD Non-Vanishing (Relatively Prime Form):**
if `P, Q : Polynomial (Polynomial ℤ)` satisfy `IsRelPrime P Q`, then `resY P Q ≠ 0`. -/
theorem resY_ne_zero_of_isRelPrime {P Q : Polynomial (Polynomial ℤ)} (hrel : IsRelPrime P Q) :
    resY P Q ≠ 0 := by
  classical
  let K := FractionRing (Polynomial ℤ)
  let φ : Polynomial ℤ →+* K := algebraMap (Polynomial ℤ) K
  have hinj : Function.Injective φ := IsFractionRing.injective (Polynomial ℤ) K
  intro hres
  have hresK : (P.map φ).resultant (Q.map φ) = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.resultant_map_map, ← resY, hres, map_zero]
  obtain ⟨hne, hnc⟩ := Polynomial.resultant_eq_zero_iff.mp hresK
  let g : K[X] := EuclideanDomain.gcd (P.map φ) (Q.map φ)
  have hg_dvdP : g ∣ P.map φ := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvdQ : g ∣ Q.map φ := EuclideanDomain.gcd_dvd_right _ _
  have hg_nu : ¬ IsUnit g := by
    intro hgu
    apply hnc
    rcases hgu.exists_left_inv with ⟨u, hu⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (P.map φ) (Q.map φ)
    refine ⟨u * EuclideanDomain.gcdA (P.map φ) (Q.map φ),
      u * EuclideanDomain.gcdB (P.map φ) (Q.map φ), ?_⟩
    calc (u * EuclideanDomain.gcdA (P.map φ) (Q.map φ)) * (P.map φ) +
          (u * EuclideanDomain.gcdB (P.map φ) (Q.map φ)) * (Q.map φ)
        = u * ((P.map φ) * EuclideanDomain.gcdA (P.map φ) (Q.map φ) +
            (Q.map φ) * EuclideanDomain.gcdB (P.map φ) (Q.map φ)) := by ring
      _ = u * g := by rw [← hbez]
      _ = 1 := hu
  have hg0 : g ≠ 0 := by
    intro hz
    rw [hz] at hg_dvdP hg_dvdQ
    have hP0 : P.map φ = 0 := zero_dvd_iff.mp hg_dvdP
    have hQ0 : Q.map φ = 0 := zero_dvd_iff.mp hg_dvdQ
    exact hne.elim (fun h => h hP0) (fun h => h hQ0)
  let := Classical.arbitrary (NormalizedGCDMonoid (Polynomial ℤ))
  let gInt := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℤ)) g
  let g₀ : Polynomial (Polynomial ℤ) := gInt.primPart
  have hg₀_prim : g₀.IsPrimitive := gInt.isPrimitive_primPart
  have hg₀_nu : ¬ IsUnit g₀ := by
    intro hu
    exact hg_nu (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hg0 hu)
  have hg₀_dvd_g : g₀.map φ ∣ g := by
    obtain ⟨b, hb, hbg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℤ)) g
    have hb0 : φ b ≠ 0 := by
      intro hz
      exact (nonZeroDivisors.ne_zero hb) (hinj (hz.trans (map_zero φ).symm))
    have hmap : gInt.map φ = C (φ b) * g := by
      rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hbg
      exact hbg
    have heq : C (φ gInt.content) * g₀.map φ = C (φ b) * g := by
      rw [← hmap, ← Polynomial.map_C, ← Polynomial.map_mul, ← gInt.eq_C_content_mul_primPart]
    refine ⟨C ((φ b)⁻¹ * φ gInt.content), ?_⟩
    have hinv : C (φ b)⁻¹ * C (φ b) = 1 := by rw [← map_mul C, inv_mul_cancel₀ hb0, map_one]
    calc g = C (φ b)⁻¹ * (C (φ b) * g) := by rw [← mul_assoc, hinv, one_mul]
      _ = C (φ b)⁻¹ * (C (φ gInt.content) * g₀.map φ) := by rw [heq]
      _ = g₀.map φ * C ((φ b)⁻¹ * φ gInt.content) := by
          rw [← mul_assoc, ← map_mul C, mul_comm]
  have hdvdP : g₀ ∣ P := hg₀_prim.dvd_of_fraction_map_dvd_fraction_map (hg₀_dvd_g.trans hg_dvdP)
  have hdvdQ : g₀ ∣ Q := hg₀_prim.dvd_of_fraction_map_dvd_fraction_map (hg₀_dvd_g.trans hg_dvdQ)
  exact hg₀_nu (hrel hdvdP hdvdQ)

/-- **UFD Non-Vanishing (Irreducible Form):**
if `Q : Polynomial (Polynomial ℤ)` is irreducible with `1 ≤ degY Q` and `¬ Q ∣ P`,
then `resY Q P ≠ 0`. -/
theorem resY_ne_zero_of_irreducible_not_dvd {Q P : Polynomial (Polynomial ℤ)}
    (hQ : Irreducible Q) (_hdeg : 1 ≤ degY Q) (hdvd : ¬ Q ∣ P) :
    resY Q P ≠ 0 :=
  resY_ne_zero_of_isRelPrime (hQ.isRelPrime_iff_not_dvd.mpr hdvd)

end ResultantBounds

/-! ## Part 3: Bivariate Gel'fond Product-Height Inequality & Factor Extraction -/

section BivarGelfond

private theorem nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [pow_succ]
    omega

private theorem nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · calc n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Specialization of `P : Polynomial (Polynomial ℤ)` at `X = z : ℂ` as a univariate `ℂ[Y]`. -/
def evalX (z : ℂ) (P : Polynomial (Polynomial ℤ)) : Polynomial ℂ :=
  P.map (evalIntHom z)

theorem eval_evalX (z w : ℂ) (P : Polynomial (Polynomial ℤ)) :
    (evalX z P).eval w = bivarEval z w P := by
  simp [evalX, bivarEval, bivarEvalHom, Polynomial.eval_map]

theorem evalX_mul (z : ℂ) (P Q : Polynomial (Polynomial ℤ)) :
    evalX z (P * Q) = evalX z P * evalX z Q := by
  simp [evalX, Polynomial.map_mul]

theorem evalX_one (z : ℂ) : evalX z 1 = 1 := by
  simp [evalX]

theorem coeff_evalX (z : ℂ) (P : Polynomial (Polynomial ℤ)) (j : ℕ) :
    (evalX z P).coeff j = evalIntHom z (P.coeff j) := by
  simp [evalX]

theorem natDegree_evalX_le (z : ℂ) (P : Polynomial (Polynomial ℤ)) :
    (evalX z P).natDegree ≤ degY P :=
  Polynomial.natDegree_map_le

theorem norm_coeff_evalX_le_on_circle {z : ℂ} (hz : ‖z‖ = 1) (P : Polynomial (Polynomial ℤ))
    (j : ℕ) :
    ‖(evalX z P).coeff j‖ ≤ ((degX P : ℝ) + 1) * (bivarNorm P : ℝ) := by
  rw [coeff_evalX]
  refine (abs_evalIntHom_le z (P.coeff j)).trans ?_
  have hmax : max 1 ‖z‖ = 1 := by rw [hz]; norm_num
  rw [hmax, one_pow, mul_one]
  have hd : ((P.coeff j).natDegree : ℝ) + 1 ≤ (degX P : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (natDegree_coeff_le_degX P j) 1
  have hn : (polyNorm (P.coeff j) : ℝ) ≤ (bivarNorm P : ℝ) := by
    exact_mod_cast polyNorm_coeff_le_bivarNorm P j
  exact mul_le_mul hd hn (Nat.cast_nonneg _) (by positivity)

theorem mahlerMeasure_evalX_le_on_circle {z : ℂ} (hz : ‖z‖ = 1) (P : Polynomial (Polynomial ℤ)) :
    (evalX z P).mahlerMeasure ≤ (2 : ℝ) ^ (degX P + degY P) * (bivarNorm P : ℝ) := by
  have h1 := (evalX z P).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
  have hdegY : ((evalX z P).natDegree : ℝ) + 1 ≤ (degY P : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (natDegree_evalX_le z P) 1
  have hsqrt : Real.sqrt (((evalX z P).natDegree : ℝ) + 1) ≤ (degY P : ℝ) + 1 := by
    have hle1 : (1 : ℝ) ≤ ((evalX z P).natDegree : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (evalX z P).natDegree]
    have hsq : Real.sqrt (((evalX z P).natDegree : ℝ) + 1) ≤ ((evalX z P).natDegree : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    exact hsq.trans hdegY
  have hsup : (evalX z P).supNorm ≤ ((degX P : ℝ) + 1) * (bivarNorm P : ℝ) := by
    obtain ⟨j, hj⟩ := (evalX z P).exists_eq_supNorm
    rw [hj]
    exact norm_coeff_evalX_le_on_circle hz P j
  have h2X : ((degX P : ℝ) + 1) ≤ (2 : ℝ) ^ degX P := by exact_mod_cast nat_add_one_le_two_pow (degX P)
  have h2Y : ((degY P : ℝ) + 1) ≤ (2 : ℝ) ^ degY P := by exact_mod_cast nat_add_one_le_two_pow (degY P)
  calc (evalX z P).mahlerMeasure
      ≤ Real.sqrt (((evalX z P).natDegree : ℝ) + 1) * (evalX z P).supNorm := h1
    _ ≤ ((degY P : ℝ) + 1) * (((degX P : ℝ) + 1) * (bivarNorm P : ℝ)) :=
        mul_le_mul hsqrt hsup (Polynomial.supNorm_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ degY P * ((2 : ℝ) ^ degX P * (bivarNorm P : ℝ)) :=
        mul_le_mul h2Y (mul_le_mul_of_nonneg_right h2X (Nat.cast_nonneg _))
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (degX P + degY P) * (bivarNorm P : ℝ) := by
        rw [pow_add]
        ring

private theorem mahlerMeasure_le_of_bound_on_unit_circle (R : ℂ[X]) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖R.eval z‖ ≤ M) :
    R.mahlerMeasure ≤ M := by
  have h1 : R.mahlerMeasure ≤ Real.sqrt (∑ i ∈ R.support, ‖R.coeff i‖ ^ 2) :=
    R.mahlerMeasure_le_sqrt_sum_sq_norm_coeff
  rw [R.sum_sq_norm_coeff_eq_circleAverage] at h1
  have h2 : Real.circleAverage (fun z ↦ ‖R.eval z‖ ^ 2) 0 1 ≤ M ^ 2 := by
    by_cases hf : CircleIntegrable (fun z ↦ ‖R.eval z‖ ^ 2) 0 1
    · refine Real.circleAverage_mono_on_of_le_circle hf fun z hz => ?_
      simp only [Metric.mem_sphere, dist_zero_right] at hz
      have hz1 : ‖z‖ = 1 := by simpa using hz
      exact pow_le_pow_left₀ (norm_nonneg _) (h z hz1) 2
    · rw [Real.circleAverage.integral_undef hf]
      exact sq_nonneg M
  exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hM))

private lemma exists_coeff_polyNorm_eq_bivarNorm (A : Polynomial (Polynomial ℤ)) :
    ∃ j : ℕ, polyNorm (A.coeff j) = bivarNorm A := by
  by_cases hA : A = 0
  · subst hA
    exact ⟨0, by simp⟩
  · have hne : A.support.Nonempty := Polynomial.support_nonempty.mpr hA
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup A.support hne (fun j => polyNorm (A.coeff j))
    exact ⟨j, hj.symm⟩

private theorem bivarNorm_le_two_pow_degX_mul_mahlerMeasure_coeff
    (A : Polynomial (Polynomial ℤ)) (j : ℕ) (hj : polyNorm (A.coeff j) = bivarNorm A) :
    (bivarNorm A : ℝ) ≤
      (2 : ℝ) ^ degX A * ((A.coeff j).map (Int.castRingHom ℂ)).mahlerMeasure := by
  let qC : Polynomial ℂ := (A.coeff j).map (Int.castRingHom ℂ)
  have h1 : (bivarNorm A : ℝ) = qC.supNorm := by
    rw [← hj, ← polySupNormInt_eq_polyNorm]
    rfl
  have h2 : qC.supNorm ≤ (qC.natDegree.choose (qC.natDegree / 2) : ℝ) * qC.mahlerMeasure :=
    qC.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure
  have hch : (qC.natDegree.choose (qC.natDegree / 2) : ℝ) ≤ (2 : ℝ) ^ degX A := by
    have ha : qC.natDegree.choose (qC.natDegree / 2) ≤ 2 ^ qC.natDegree := nat_choose_le_two_pow _ _
    have hb : qC.natDegree ≤ degX A :=
      (Polynomial.natDegree_map_le).trans (natDegree_coeff_le_degX A j)
    have hc : 2 ^ qC.natDegree ≤ 2 ^ degX A := Nat.pow_le_pow_right (by omega) hb
    exact_mod_cast ha.trans hc
  change (bivarNorm A : ℝ) ≤ (2 : ℝ) ^ degX A * qC.mahlerMeasure
  calc (bivarNorm A : ℝ) = qC.supNorm := h1
    _ ≤ (qC.natDegree.choose (qC.natDegree / 2) : ℝ) * qC.mahlerMeasure := h2
    _ ≤ (2 : ℝ) ^ degX A * qC.mahlerMeasure :=
        mul_le_mul_of_nonneg_right hch qC.mahlerMeasure_nonneg

private theorem multiset_eval_prod {α : Type*} (m : Multiset α) (g : α → ℂ[X]) (z : ℂ) :
    ((m.map g).prod).eval z = (m.map (fun a => (g a).eval z)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [Polynomial.eval_mul, ih]

private theorem multiset_evalX_prod (m : Multiset (Polynomial (Polynomial ℤ))) (z : ℂ) :
    evalX z m.prod = (m.map (evalX z)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [evalX_one]
  | @cons a s ih => simp [evalX_mul, ih]

private theorem multiset_norm_prod {α : Type*} (m : Multiset α) (g : α → ℂ) :
    ‖(m.map g).prod‖ = (m.map (fun a => ‖g a‖)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih]

private theorem multiset_degX_prod (m : Multiset (Polynomial (Polynomial ℤ)))
    (hm : ∀ A ∈ m, A ≠ 0) : (m.map degX).sum = degX m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
    have hs : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hm 0 (Multiset.mem_cons_of_mem h) rfl)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    rw [degX_mul ha hs, ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]

private theorem multiset_degY_prod (m : Multiset (Polynomial (Polynomial ℤ)))
    (hm : ∀ A ∈ m, A ≠ 0) : (m.map degY).sum = degY m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
    have hs : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hm 0 (Multiset.mem_cons_of_mem h) rfl)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    rw [degY_mul ha hs, ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]

theorem bivar_gelfond_multiset_prod_bound (m : Multiset (Polynomial (Polynomial ℤ)))
    (hm : ∀ A ∈ m, A ≠ 0) :
    (m.map (fun A => (bivarNorm A : ℝ))).prod ≤
      (4 : ℝ) ^ (degX m.prod + degY m.prod) * (bivarNorm m.prod : ℝ) := by
  let jChoice : Polynomial (Polynomial ℤ) → ℕ :=
    fun A => Classical.choose (exists_coeff_polyNorm_eq_bivarNorm A)
  have hjChoice : ∀ A, polyNorm (A.coeff (jChoice A)) = bivarNorm A :=
    fun A => Classical.choose_spec (exists_coeff_polyNorm_eq_bivarNorm A)
  let fFn : Polynomial (Polynomial ℤ) → ℂ[X] :=
    fun A => (A.coeff (jChoice A)).map (Int.castRingHom ℂ)
  let R : ℂ[X] := (m.map fFn).prod
  have hdegX_sum : (m.map degX).sum = degX m.prod := multiset_degX_prod m hm
  have hdegY_sum : (m.map degY).sum = degY m.prod := multiset_degY_prod m hm
  have hprod_leX : (m.map (fun A => (bivarNorm A : ℝ))).prod ≤
      (m.map (fun A => (2 : ℝ) ^ degX A * (fFn A).mahlerMeasure)).prod := by
    clear hdegX_sum hdegY_sum
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact mul_le_mul (bivarNorm_le_two_pow_degX_mul_mahlerMeasure_coeff a (jChoice a) (hjChoice a))
        (ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb)))
        (Multiset.prod_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨B, _, rfl⟩
          exact Nat.cast_nonneg _)
        (mul_nonneg (by positivity) (Polynomial.mahlerMeasure_nonneg _))
  have hsplitX : (m.map (fun A => (2 : ℝ) ^ degX A * (fFn A).mahlerMeasure)).prod =
      (2 : ℝ) ^ degX m.prod * R.mahlerMeasure := by
    rw [← hdegX_sum]
    dsimp [R]
    clear hprod_leX hdegX_sum hdegY_sum hm
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Polynomial.mahlerMeasure_mul]
      rw [ih, pow_add]
      ring
  have hR_circle : ∀ z : ℂ, ‖z‖ = 1 →
      ‖R.eval z‖ ≤ (2 : ℝ) ^ degY m.prod * ((2 : ℝ) ^ (degX m.prod + degY m.prod) * (bivarNorm m.prod : ℝ)) := by
    intro z hz
    have hcoeff_bd : ∀ A : Polynomial (Polynomial ℤ),
        ‖(fFn A).eval z‖ ≤ (2 : ℝ) ^ degY A * (evalX z A).mahlerMeasure := by
      intro A
      have hev : (fFn A).eval z = (evalX z A).coeff (jChoice A) := by
        rw [coeff_evalX, evalIntHom_apply, Polynomial.aeval_def, Polynomial.eval_map]
        rfl
      rw [hev]
      refine ((evalX z A).norm_coeff_le_choose_mul_mahlerMeasure (jChoice A)).trans ?_
      have hch : ((evalX z A).natDegree.choose (jChoice A) : ℝ) ≤ (2 : ℝ) ^ degY A := by
        have ha : (evalX z A).natDegree.choose (jChoice A) ≤ 2 ^ (evalX z A).natDegree :=
          nat_choose_le_two_pow _ _
        have hb : 2 ^ (evalX z A).natDegree ≤ 2 ^ degY A :=
          Nat.pow_le_pow_right (by omega) (natDegree_evalX_le z A)
        exact_mod_cast ha.trans hb
      exact mul_le_mul_of_nonneg_right hch (Polynomial.mahlerMeasure_nonneg _)
    have hR_prod_le : ‖R.eval z‖ ≤
        (m.map (fun A => (2 : ℝ) ^ degY A * (evalX z A).mahlerMeasure)).prod := by
      dsimp [R]
      rw [multiset_eval_prod, multiset_norm_prod]
      clear hprod_leX hsplitX hdegX_sum hdegY_sum hm
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact mul_le_mul (hcoeff_bd a) ih
          (Multiset.prod_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨B, _, rfl⟩
            exact norm_nonneg _)
          (mul_nonneg (by positivity) (Polynomial.mahlerMeasure_nonneg _))
    have hsplitY : (m.map (fun A => (2 : ℝ) ^ degY A * (evalX z A).mahlerMeasure)).prod =
        (2 : ℝ) ^ degY m.prod * (evalX z m.prod).mahlerMeasure := by
      rw [← hdegY_sum, multiset_evalX_prod]
      clear hR_prod_le hprod_leX hsplitX hdegX_sum hdegY_sum hm
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Polynomial.mahlerMeasure_mul]
        rw [ih, pow_add]
        ring
    calc ‖R.eval z‖
        ≤ (2 : ℝ) ^ degY m.prod * (evalX z m.prod).mahlerMeasure := hR_prod_le.trans_eq hsplitY
      _ ≤ (2 : ℝ) ^ degY m.prod * ((2 : ℝ) ^ (degX m.prod + degY m.prod) * (bivarNorm m.prod : ℝ)) :=
          mul_le_mul_of_nonneg_left (mahlerMeasure_evalX_le_on_circle hz m.prod) (by positivity)
  have hR_mahler : R.mahlerMeasure ≤
      (2 : ℝ) ^ degY m.prod * ((2 : ℝ) ^ (degX m.prod + degY m.prod) * (bivarNorm m.prod : ℝ)) :=
    mahlerMeasure_le_of_bound_on_unit_circle R (by positivity) hR_circle
  calc (m.map (fun A => (bivarNorm A : ℝ))).prod
      ≤ (2 : ℝ) ^ degX m.prod * R.mahlerMeasure := hprod_leX.trans_eq hsplitX
    _ ≤ (2 : ℝ) ^ degX m.prod *
          ((2 : ℝ) ^ degY m.prod * ((2 : ℝ) ^ (degX m.prod + degY m.prod) * (bivarNorm m.prod : ℝ))) :=
        mul_le_mul_of_nonneg_left hR_mahler (by positivity)
    _ = (4 : ℝ) ^ (degX m.prod + degY m.prod) * (bivarNorm m.prod : ℝ) := by
        have h4 : (4 : ℝ) = (2 : ℝ) * 2 := by norm_num
        rw [h4, mul_pow, pow_add]
        ring

/-- **Bivariate Gel'fond Product-Height Inequality (`C = 4`):**
for nonzero `A, B : Polynomial (Polynomial ℤ)`,
`(bivarNorm A : ℝ) * (bivarNorm B : ℝ) ≤ 4 ^ (degX (A * B) + degY (A * B)) * (bivarNorm (A * B) : ℝ)`. -/
theorem bivar_gelfond_product_bound {A B : Polynomial (Polynomial ℤ)} (hA : A ≠ 0) (hB : B ≠ 0) :
    (bivarNorm A : ℝ) * (bivarNorm B : ℝ) ≤
      (4 : ℝ) ^ (degX (A * B) + degY (A * B)) * (bivarNorm (A * B) : ℝ) := by
  have hm : ∀ X ∈ ({A, B} : Multiset (Polynomial (Polynomial ℤ))), X ≠ 0 := by
    intro X hX
    rcases Multiset.mem_cons.mp hX with rfl | hX'
    · exact hA
    · rw [Multiset.mem_singleton.mp hX']
      exact hB
  simpa using bivar_gelfond_multiset_prod_bound {A, B} hm

/-- Power-product form of Gel'fond's bivariate height inequality. -/
theorem bivar_gelfond_pow_mul_bound {A B : Polynomial (Polynomial ℤ)} (hA : A ≠ 0) (hB : B ≠ 0)
    (e : ℕ) :
    (bivarNorm A : ℝ) ^ e * (bivarNorm B : ℝ) ≤
      (4 : ℝ) ^ (degX (A ^ e * B) + degY (A ^ e * B)) * (bivarNorm (A ^ e * B) : ℝ) := by
  let m : Multiset (Polynomial (Polynomial ℤ)) := B ::ₘ Multiset.replicate e A
  have hm : ∀ X ∈ m, X ≠ 0 := by
    intro X hX
    rcases Multiset.mem_cons.mp hX with rfl | hX'
    · exact hB
    · rw [Multiset.mem_replicate.mp hX' |>.2]
      exact hA
  have h := bivar_gelfond_multiset_prod_bound m hm
  simpa [m, mul_comm] using h

/-- **Bivariate Gel'fond Divisibility Height Bound:**
if `A ∣ P` and `P ≠ 0`, then `(bivarNorm A : ℝ) ≤ 4 ^ (degX P + degY P) * (bivarNorm P : ℝ)`. -/
theorem bivar_gelfond_dvd_bound {A P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) (hdvd : A ∣ P) :
    (bivarNorm A : ℝ) ≤ (4 : ℝ) ^ (degX P + degY P) * (bivarNorm P : ℝ) := by
  rcases hdvd with ⟨B, rfl⟩
  have hA : A ≠ 0 := left_ne_zero_of_mul hP
  have hB : B ≠ 0 := right_ne_zero_of_mul hP
  have hB1 : (1 : ℝ) ≤ (bivarNorm B : ℝ) := by exact_mod_cast one_le_bivarNorm_of_ne_zero hB
  calc (bivarNorm A : ℝ) ≤ (bivarNorm A : ℝ) * (bivarNorm B : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hB1
    _ ≤ (4 : ℝ) ^ (degX (A * B) + degY (A * B)) * (bivarNorm (A * B) : ℝ) :=
        bivar_gelfond_product_bound hA hB

/-- **Bivariate Gel'fond Prime-Power Divisibility Height Bound:**
if `A ^ e ∣ P` and `P ≠ 0`, then `(bivarNorm A : ℝ) ^ e ≤ 4 ^ (degX P + degY P) * (bivarNorm P : ℝ)`. -/
theorem bivar_gelfond_pow_dvd_bound {A P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) {e : ℕ}
    (hdvd : A ^ e ∣ P) :
    (bivarNorm A : ℝ) ^ e ≤ (4 : ℝ) ^ (degX P + degY P) * (bivarNorm P : ℝ) := by
  rcases hdvd with ⟨B, rfl⟩
  have hAe : A ^ e ≠ 0 := left_ne_zero_of_mul hP
  have hB : B ≠ 0 := right_ne_zero_of_mul hP
  by_cases he : e = 0
  · subst he
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (degX (A ^ 0 * B) + degY (A ^ 0 * B)) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (bivarNorm (A ^ 0 * B) : ℝ) := by exact_mod_cast one_le_bivarNorm_of_ne_zero hP
    simpa using mul_le_mul h1 h2 zero_le_one (by positivity)
  · have hA : A ≠ 0 := fun h0 => hAe (by simp [h0, he])
    have hB1 : (1 : ℝ) ≤ (bivarNorm B : ℝ) := by exact_mod_cast one_le_bivarNorm_of_ne_zero hB
    calc (bivarNorm A : ℝ) ^ e ≤ (bivarNorm A : ℝ) ^ e * (bivarNorm B : ℝ) :=
          le_mul_of_one_le_right (by positivity) hB1
      _ ≤ (4 : ℝ) ^ (degX (A ^ e * B) + degY (A ^ e * B)) * (bivarNorm (A ^ e * B) : ℝ) :=
          bivar_gelfond_pow_mul_bound hA hB e

/-- Finite weighted pigeonhole inequality (works for arbitrary signs of `L i`). -/
theorem exists_weighted_pigeonhole {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (w L : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) :
    ∃ i ∈ S, (∑ j ∈ S, w j) * L i ≤ w i * (∑ j ∈ S, L j) := by
  by_contra h
  push Not at h
  have hW_pos : 0 < ∑ j ∈ S, w j := Finset.sum_pos hw hS
  have hdiv : ∀ i ∈ S, (w i / ∑ j ∈ S, w j) * (∑ j ∈ S, L j) < L i := by
    intro i hi
    have hi_lt := h i hi
    rw [div_mul_eq_mul_div, div_lt_iff₀ hW_pos]
    linarith
  have hsum_lt : (∑ i ∈ S, (w i / ∑ j ∈ S, w j) * (∑ j ∈ S, L j)) < ∑ i ∈ S, L i :=
    Finset.sum_lt_sum_of_nonempty hS hdiv
  have hsum_eq : (∑ i ∈ S, (w i / ∑ j ∈ S, w j) * (∑ j ∈ S, L j)) = ∑ j ∈ S, L j := by
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hW_pos.ne', one_mul]
  linarith

private theorem isUnit_bivar_iff (u : Polynomial (Polynomial ℤ)) :
    IsUnit u ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, huv⟩
    have hu0 : u ≠ 0 := fun h0 => by simp [h0] at huv
    have hv0 : v ≠ 0 := fun h0 => by simp [h0] at huv
    have hdegY : degY u + degY v = 0 := by
      rw [← degY_mul hu0 hv0, huv, degY_one]
    have huY0 : u.natDegree = 0 := by unfold degY at hdegY; omega
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp huY0
    have hdegX : degX u + degX v = 0 := by
      rw [← degX_mul hu0 hv0, huv, degX_one]
    have huX0 : a.natDegree = 0 := by
      have := degX_C a
      rw [ha] at this
      omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp huX0
    have ha_unit : IsUnit a := Polynomial.isUnit_C.mp (ha ▸ hu)
    have hc_unit : IsUnit c := Polynomial.isUnit_C.mp (hc ▸ ha_unit)
    rcases Int.isUnit_iff.mp hc_unit with rfl | rfl
    · left; rw [← ha, ← hc]; simp
    · right; rw [← ha, ← hc]; simp
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_neg_one (α := Polynomial (Polynomial ℤ))

private def canonSign (Q : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  if 0 ≤ Q.leadingCoeff.leadingCoeff then Q else -Q

private theorem canonSign_eq_or_neg (Q : Polynomial (Polynomial ℤ)) :
    canonSign Q = Q ∨ canonSign Q = -Q := by
  unfold canonSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem canonSign_degX (Q : Polynomial (Polynomial ℤ)) : degX (canonSign Q) = degX Q := by
  rcases canonSign_eq_or_neg Q with h | h <;> simp [h, degX_neg]

private theorem canonSign_degY (Q : Polynomial (Polynomial ℤ)) : degY (canonSign Q) = degY Q := by
  rcases canonSign_eq_or_neg Q with h | h <;> simp [h, degY_neg]

private theorem canonSign_bivarNorm (Q : Polynomial (Polynomial ℤ)) :
    bivarNorm (canonSign Q) = bivarNorm Q := by
  rcases canonSign_eq_or_neg Q with h | h <;> simp [h, bivarNorm_neg]

private theorem canonSign_bivarSize (Q : Polynomial (Polynomial ℤ)) :
    bivarSize (canonSign Q) = bivarSize Q := by
  simp [bivarSize, canonSign_degX, canonSign_degY, canonSign_bivarNorm]

private theorem canonSign_norm_bivarEval (α β : ℂ) (Q : Polynomial (Polynomial ℤ)) :
    ‖bivarEval α β (canonSign Q)‖ = ‖bivarEval α β Q‖ := by
  rcases canonSign_eq_or_neg Q with h | h <;> simp [h]

private theorem canonSign_associated (Q : Polynomial (Polynomial ℤ)) :
    Associated (canonSign Q) Q := by
  rcases canonSign_eq_or_neg Q with h | h
  · rw [h]
  · rw [h]
    exact Associated.symm ⟨-1, by simp⟩

private theorem canonSign_eq_of_associated {Q₁ Q₂ : Polynomial (Polynomial ℤ)}
    (hQ₁ : Q₁ ≠ 0) (hassoc : Associated Q₁ Q₂) : canonSign Q₁ = canonSign Q₂ := by
  rcases hassoc with ⟨u, hu⟩
  rcases (isUnit_bivar_iff u.val).mp u.isUnit with hu1 | hum1
  · have heq : Q₂ = Q₁ := by rw [← hu, show (u : Polynomial (Polynomial ℤ)) = 1 from hu1, mul_one]
    rw [heq]
  · have heq : Q₂ = -Q₁ := by
      rw [← hu, show (u : Polynomial (Polynomial ℤ)) = -1 from hum1]
      ring
    have hlc_ne : Q₁.leadingCoeff.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ₁)
    have hlc_neg : (-Q₁).leadingCoeff.leadingCoeff = -Q₁.leadingCoeff.leadingCoeff := by
      simp [Polynomial.leadingCoeff_neg]
    rw [heq]
    unfold canonSign
    rw [hlc_neg]
    split_ifs with h1 h2
    · exfalso; omega
    · rw [neg_neg]
    · rfl
    · exfalso; omega

theorem one_le_bivarSize_of_pos_deg {Q : Polynomial (Polynomial ℤ)}
    (hQ : Q ≠ 0) (hdeg : 1 ≤ degX Q + degY Q) : (1 : ℝ) ≤ bivarSize Q := by
  unfold bivarSize
  have h1 : (1 : ℝ) ≤ (degX Q + degY Q : ℝ) := by exact_mod_cast hdeg
  have h2 : (0 : ℝ) ≤ Real.log (bivarNorm Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast one_le_bivarNorm_of_ne_zero hQ)
  linarith

private theorem multiset_prod_eq_or_neg_of_map_canonSign (m : Multiset (Polynomial (Polynomial ℤ))) :
    (m.map canonSign).prod = m.prod ∨ (m.map canonSign).prod = -m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rcases canonSign_eq_or_neg a with ha | ha <;> rcases ih with hs | hs
    · left; rw [ha, hs]
    · right; rw [ha, hs]; ring
    · right; rw [ha, hs]; ring
    · left; rw [ha, hs]; ring

private theorem prime_dvd_multiset_prod {Q : Polynomial (Polynomial ℤ)} (hQ : Prime Q)
    {m : Multiset (Polynomial (Polynomial ℤ))} (h : Q ∣ m.prod) : ∃ R ∈ m, Q ∣ R := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero] at h
    exact absurd h hQ.not_dvd_one
  | @cons a s ih =>
    rw [Multiset.prod_cons] at h
    rcases hQ.dvd_or_dvd h with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨R, hRs, hQR⟩ := ih hs
      exact ⟨R, Multiset.mem_cons_of_mem hRs, hQR⟩

private theorem prime_dvd_finset_prod {ι : Type*} {Q : Polynomial (Polynomial ℤ)} (hQ : Prime Q)
    {s : Finset ι} {f : ι → Polynomial (Polynomial ℤ)} (h : Q ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, Q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h hQ.not_dvd_one
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at h
    rcases hQ.dvd_or_dvd h with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hit, hQi⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hit, hQi⟩

/-- **Sharp Weighted-Pigeonhole UFD Primary-Power Factor Extraction (General Form):**
for nonzero `P : Polynomial (Polynomial ℤ)` with `1 ≤ degX P + degY P` and `bivarEval α β P ≠ 0`,
there exist an irreducible factor `Q`, multiplicity `e ≥ 1`, and total positive weight `W₀` with
`1 ≤ W₀ ≤ (1 + Real.log 4) * (degX P + degY P : ℝ) + Real.log (bivarNorm P : ℝ)` such that
`Q ^ e ∣ P`, `¬ Q ^ (e + 1) ∣ P`, `e * degX Q ≤ degX P`, `e * degY Q ≤ degY P`,
`(bivarNorm Q : ℝ) ^ e ≤ 4 ^ (degX P + degY P) * (bivarNorm P : ℝ)`, and BOTH
`W₀ * Real.log ‖bivarEval α β Q‖ ≤ bivarSize Q * Real.log ‖bivarEval α β P‖` and
`W₀ * ((e : ℝ) * Real.log ‖bivarEval α β Q‖) ≤ (e : ℝ) * bivarSize Q * Real.log ‖bivarEval α β P‖`. -/
theorem exists_irreducible_factor_pow_bound_exact (α β : ℂ) {P : Polynomial (Polynomial ℤ)}
    (hP : P ≠ 0) (hdeg : 1 ≤ degX P + degY P) (hev : bivarEval α β P ≠ 0) :
    ∃ (Q : Polynomial (Polynomial ℤ)) (e : ℕ) (W₀ : ℝ),
      Irreducible Q ∧ 1 ≤ e ∧ 1 ≤ degX Q + degY Q ∧
      Q ^ e ∣ P ∧ ¬ Q ^ (e + 1) ∣ P ∧
      e * degX Q ≤ degX P ∧ e * degY Q ≤ degY P ∧
      (bivarNorm Q : ℝ) ^ e ≤ (4 : ℝ) ^ (degX P + degY P) * (bivarNorm P : ℝ) ∧
      (1 : ℝ) ≤ W₀ ∧ W₀ ≤ (1 + Real.log 4) * (degX P + degY P : ℝ) + Real.log (bivarNorm P : ℝ) ∧
      W₀ * Real.log ‖bivarEval α β Q‖ ≤ bivarSize Q * Real.log ‖bivarEval α β P‖ ∧
      W₀ * ((e : ℝ) * Real.log ‖bivarEval α β Q‖) ≤
        (e : ℝ) * bivarSize Q * Real.log ‖bivarEval α β P‖ := by
  classical
  let M : Multiset (Polynomial (Polynomial ℤ)) := UniqueFactorizationMonoid.factors P
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
  have hM_irr : ∀ R ∈ M, Irreducible R := fun R hR =>
    UniqueFactorizationMonoid.irreducible_of_factor R hR
  have hM_ne : ∀ R ∈ M, R ≠ 0 := fun R hR => (hM_irr R hR).ne_zero
  let M_const : Multiset (Polynomial (Polynomial ℤ)) :=
    M.filter (fun R => degX R + degY R = 0)
  let M_pos_raw : Multiset (Polynomial (Polynomial ℤ)) :=
    M.filter (fun R => 1 ≤ degX R + degY R)
  let M_pos : Multiset (Polynomial (Polynomial ℤ)) := M_pos_raw.map canonSign
  have hM_split : M_const + M_pos_raw = M := by
    have hpred : ∀ R, (degX R + degY R = 0) ↔ ¬ (1 ≤ degX R + degY R) := fun R => by omega
    rw [add_comm]
    simpa [M_const, M_pos_raw, hpred] using Multiset.filter_add_not (fun R => 1 ≤ degX R + degY R) M
  have hM_const_mem : ∀ R ∈ M_const, R ≠ 0 ∧ degX R = 0 ∧ degY R = 0 := by
    intro R hR
    have hRM : R ∈ M := (Multiset.mem_filter.mp hR).1
    have hRdeg : degX R + degY R = 0 := (Multiset.mem_filter.mp hR).2
    exact ⟨hM_ne R hRM, by omega, by omega⟩
  have hM_const_norm : (1 : ℝ) ≤ ‖bivarEval α β M_const.prod‖ := by
    have hprod_eval : ∀ m : Multiset (Polynomial (Polynomial ℤ)),
        (∀ R ∈ m, R ≠ 0 ∧ degX R = 0 ∧ degY R = 0) → (1 : ℝ) ≤ ‖bivarEval α β m.prod‖ := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp [bivarEval]
      | @cons a s ih =>
        have ha := hm a (Multiset.mem_cons_self a s)
        have ha_eval : (1 : ℝ) ≤ ‖bivarEval α β a‖ := by
          obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp ha.2.2
          have hc_deg : c.natDegree = 0 := by
            have := degX_C c
            rw [hc] at this
            omega
          obtain ⟨k, hk⟩ := Polynomial.natDegree_eq_zero.mp hc_deg
          have hk0 : k ≠ 0 := by
            intro h0
            apply ha.1
            rw [← hc, ← hk, h0]
            simp
          have hev_a : bivarEval α β a = ((k : ℤ) : ℂ) := by
            rw [← hc, ← hk, bivarEval_C, evalIntHom_apply, aeval_C]
            rfl
          rw [hev_a, Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs hk0
        rw [Multiset.prod_cons, bivarEval_mul, norm_mul]
        exact one_le_mul_of_one_le_of_one_le ha_eval
          (ih fun b hb => hm b (Multiset.mem_cons_of_mem hb))
    exact hprod_eval M_const hM_const_mem
  have hunit_norm : ‖bivarEval α β u.val‖ = 1 := by
    rcases (isUnit_bivar_iff u.val).mp u.isUnit with hu1 | hum1
    · rw [hu1, bivarEval_one, norm_one]
    · rw [hum1, bivarEval_neg, bivarEval_one, norm_neg, norm_one]
  have hsign_prod := multiset_prod_eq_or_neg_of_map_canonSign M_pos_raw
  have hP_norm_eq : ‖bivarEval α β P‖ = ‖bivarEval α β M_const.prod‖ * ‖bivarEval α β M_pos.prod‖ := by
    have hMprod : M.prod = M_const.prod * M_pos_raw.prod := by
      rw [← hM_split, Multiset.prod_add]
    have hpos_eq : ‖bivarEval α β M_pos.prod‖ = ‖bivarEval α β M_pos_raw.prod‖ := by
      rcases hsign_prod with h | h
      · rw [show M_pos = M_pos_raw.map canonSign from rfl, h]
      · rw [show M_pos = M_pos_raw.map canonSign from rfl, h, bivarEval_neg, norm_neg]
    rw [← hu, bivarEval_mul, norm_mul]
    change ‖bivarEval α β M.prod‖ * ‖bivarEval α β u.val‖ =
      ‖bivarEval α β M_const.prod‖ * ‖bivarEval α β M_pos.prod‖
    rw [hunit_norm, mul_one, hMprod, bivarEval_mul, norm_mul, hpos_eq]
  have hM_pos_ne : ∀ R ∈ M_pos, R ≠ 0 := by
    intro R hR
    rcases Multiset.mem_map.mp hR with ⟨R₀, hR₀, rfl⟩
    exact (canonSign_associated R₀).ne_zero_iff.mpr (hM_ne R₀ (Multiset.mem_filter.mp hR₀).1)
  have hM_pos_irr : ∀ R ∈ M_pos, Irreducible R := by
    intro R hR
    rcases Multiset.mem_map.mp hR with ⟨R₀, hR₀, rfl⟩
    exact (canonSign_associated R₀).irreducible_iff.mpr (hM_irr R₀ (Multiset.mem_filter.mp hR₀).1)
  have hM_pos_deg : ∀ R ∈ M_pos, 1 ≤ degX R + degY R := by
    intro R hR
    rcases Multiset.mem_map.mp hR with ⟨R₀, hR₀, rfl⟩
    rw [canonSign_degX, canonSign_degY]
    exact (Multiset.mem_filter.mp hR₀).2
  have hM_const_deg : degX M_const.prod = 0 ∧ degY M_const.prod = 0 := by
    have hprod_deg : ∀ m : Multiset (Polynomial (Polynomial ℤ)),
        (∀ R ∈ m, R ≠ 0 ∧ degX R = 0 ∧ degY R = 0) → degX m.prod = 0 ∧ degY m.prod = 0 := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        have ha := hm a (Multiset.mem_cons_self a s)
        have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hm 0 (Multiset.mem_cons_of_mem h0)).1 rfl)
        have hs := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
        simp only [Multiset.prod_cons]
        rw [degX_mul ha.1 hs0, degY_mul ha.1 hs0, ha.2.1, ha.2.2, hs.1, hs.2]
        exact ⟨rfl, rfl⟩
    exact hprod_deg M_const hM_const_mem
  have hM_pos_prod_ne : M_pos.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hM_pos_ne 0 h rfl)
  have hM_const_prod_ne : M_const.prod ≠ 0 :=
    Multiset.prod_ne_zero (fun h => (hM_const_mem 0 h).1 rfl)
  have hP_deg_eq : degX M_pos.prod = degX P ∧ degY M_pos.prod = degY P := by
    have hMprod : M.prod = M_const.prod * M_pos_raw.prod := by
      rw [← hM_split, Multiset.prod_add]
    have hraw0 : M_pos_raw.prod ≠ 0 :=
      Multiset.prod_ne_zero (fun h => hM_ne 0 (Multiset.mem_filter.mp h).1 rfl)
    have hpos_degX : degX M_pos.prod = degX M_pos_raw.prod := by
      rcases hsign_prod with h | h
      · rw [show M_pos = M_pos_raw.map canonSign from rfl, h]
      · rw [show M_pos = M_pos_raw.map canonSign from rfl, h, degX_neg]
    have hpos_degY : degY M_pos.prod = degY M_pos_raw.prod := by
      rcases hsign_prod with h | h
      · rw [show M_pos = M_pos_raw.map canonSign from rfl, h]
      · rw [show M_pos = M_pos_raw.map canonSign from rfl, h, degY_neg]
    have hPuX : degX P = degX M.prod := by
      rw [← hu]
      rcases (isUnit_bivar_iff u.val).mp u.isUnit with hu1 | hum1
      · rw [show (u : Polynomial (Polynomial ℤ)) = 1 from hu1, mul_one]
      · rw [show (u : Polynomial (Polynomial ℤ)) = -1 from hum1,
          show M.prod * (-1 : Polynomial (Polynomial ℤ)) = -M.prod by ring, degX_neg]
    have hPuY : degY P = degY M.prod := by
      rw [← hu]
      rcases (isUnit_bivar_iff u.val).mp u.isUnit with hu1 | hum1
      · rw [show (u : Polynomial (Polynomial ℤ)) = 1 from hu1, mul_one]
      · rw [show (u : Polynomial (Polynomial ℤ)) = -1 from hum1,
          show M.prod * (-1 : Polynomial (Polynomial ℤ)) = -M.prod by ring, degY_neg]
    rw [hpos_degX, hpos_degY, hPuX, hPuY, hMprod, degX_mul hM_const_prod_ne hraw0,
      degY_mul hM_const_prod_ne hraw0, hM_const_deg.1, hM_const_deg.2, zero_add, zero_add]
    exact ⟨rfl, rfl⟩
  have hM_pos_nonempty : M_pos ≠ 0 := by
    intro h0
    rw [h0, Multiset.prod_zero, degX_one, degY_one] at hP_deg_eq
    omega
  let S : Finset (Polynomial (Polynomial ℤ)) := M_pos.toFinset
  have hS : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hM_pos_nonempty (Multiset.toFinset_eq_empty.mp h0)
  let eFn : Polynomial (Polynomial ℤ) → ℕ := fun R => M_pos.count R
  let w : Polynomial (Polynomial ℤ) → ℝ := fun R => (eFn R : ℝ) * bivarSize R
  let L : Polynomial (Polynomial ℤ) → ℝ := fun R => (eFn R : ℝ) * Real.log ‖bivarEval α β R‖
  have hw_pos : ∀ R ∈ S, (1 : ℝ) ≤ w R := by
    intro R hR
    have hRm : R ∈ M_pos := Multiset.mem_toFinset.mp hR
    have he1 : (1 : ℝ) ≤ (eFn R : ℝ) := by exact_mod_cast Multiset.count_pos.mpr hRm
    have hbs1 : (1 : ℝ) ≤ bivarSize R :=
      one_le_bivarSize_of_pos_deg (hM_pos_ne R hRm) (hM_pos_deg R hRm)
    exact one_le_mul_of_one_le_of_one_le he1 hbs1
  obtain ⟨Q, hQS, hQpigeon⟩ := exists_weighted_pigeonhole S hS w L (fun R hR => lt_of_lt_of_le one_pos (hw_pos R hR))
  have hQm : Q ∈ M_pos := Multiset.mem_toFinset.mp hQS
  have hQ_irr : Irreducible Q := hM_pos_irr Q hQm
  have hQ_ne : Q ≠ 0 := hM_pos_ne Q hQm
  have he1 : 1 ≤ eFn Q := Multiset.count_pos.mpr hQm
  have hQ_deg : 1 ≤ degX Q + degY Q := hM_pos_deg Q hQm
  have hM_pos_prod_eq : M_pos.prod = ∏ R ∈ S, R ^ eFn R := by
    simpa [S, eFn] using Finset.prod_multiset_count M_pos
  have hQ_dvd_pos : Q ^ eFn Q ∣ M_pos.prod := by
    rw [hM_pos_prod_eq, ← Finset.mul_prod_erase S _ hQS]
    exact dvd_mul_right _ _
  have hpos_dvd_P : M_pos.prod ∣ P := by
    have hMprod : M.prod = M_const.prod * M_pos_raw.prod := by
      rw [← hM_split, Multiset.prod_add]
    have hraw_dvd : M_pos_raw.prod ∣ P := ⟨↑u * M_const.prod, by rw [← hu, hMprod]; ring⟩
    rcases hsign_prod with h | h
    · rw [show M_pos = M_pos_raw.map canonSign from rfl, h]
      exact hraw_dvd
    · refine dvd_trans ?_ hraw_dvd
      rw [show M_pos = M_pos_raw.map canonSign from rfl, h]
      exact ⟨-1, by ring⟩
  have hQ_dvd_P : Q ^ eFn Q ∣ P := hQ_dvd_pos.trans hpos_dvd_P
  have hQ_not_dvd_succ : ¬ Q ^ (eFn Q + 1) ∣ P := by
    intro hsucc
    have hMprod : M.prod = M_const.prod * M_pos_raw.prod := by
      rw [← hM_split, Multiset.prod_add]
    have hP_pos : P ∣ M_const.prod * M_pos.prod := by
      have h1 : P ∣ M_const.prod * M_pos_raw.prod :=
        ⟨↑u⁻¹, by rw [← hu, mul_assoc, Units.mul_inv u, mul_one, hMprod]⟩
      rcases hsign_prod with h | h
      · rw [show M_pos = M_pos_raw.map canonSign from rfl, h]
        exact h1
      · refine h1.trans ⟨-1, ?_⟩
        rw [show M_pos = M_pos_raw.map canonSign from rfl, h]
        ring
    have hsucc' : Q ^ (eFn Q + 1) ∣ M_const.prod * (Q ^ eFn Q * ∏ R ∈ S.erase Q, R ^ eFn R) := by
      have h2 := hsucc.trans hP_pos
      rwa [hM_pos_prod_eq, ← Finset.mul_prod_erase S _ hQS] at h2
    have hrew : M_const.prod * (Q ^ eFn Q * ∏ R ∈ S.erase Q, R ^ eFn R) =
        Q ^ eFn Q * (M_const.prod * ∏ R ∈ S.erase Q, R ^ eFn R) := by ring
    rw [hrew, pow_succ] at hsucc'
    have hQpow_ne : Q ^ eFn Q ≠ 0 := pow_ne_zero _ hQ_ne
    have hQdvd_rem : Q ∣ M_const.prod * ∏ R ∈ S.erase Q, R ^ eFn R :=
      (mul_dvd_mul_iff_left hQpow_ne).mp hsucc'
    have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irr
    rcases hQ_prime.dvd_or_dvd hQdvd_rem with hC | hRprod
    · obtain ⟨C₀, hC₀m, hQC₀⟩ := prime_dvd_multiset_prod hQ_prime hC
      have hC₀_deg := hM_const_mem C₀ hC₀m
      have hdeg_le : degX Q + degY Q ≤ degX C₀ + degY C₀ := by
        rcases hQC₀ with ⟨D, hD⟩
        have hD0 : D ≠ 0 := right_ne_zero_of_mul (hD ▸ hC₀_deg.1)
        rw [hD, degX_mul hQ_ne hD0, degY_mul hQ_ne hD0]
        omega
      omega
    · obtain ⟨R, hRS, hQRpow⟩ := prime_dvd_finset_prod hQ_prime hRprod
      have hQR : Q ∣ R := hQ_prime.dvd_of_dvd_pow hQRpow
      have hRm : R ∈ M_pos := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hRS)
      have hR_irr : Irreducible R := hM_pos_irr R hRm
      have hassoc : Associated Q R := hQ_irr.associated_of_dvd hR_irr hQR
      have hcanon : canonSign Q = canonSign R := canonSign_eq_of_associated hQ_ne hassoc
      have hcanon_id : ∀ X ∈ M_pos, canonSign X = X := by
        intro X hX
        rcases Multiset.mem_map.mp hX with ⟨X₀, hX₀, rfl⟩
        exact canonSign_eq_of_associated
          ((canonSign_associated X₀).ne_zero_iff.mpr (hM_ne X₀ (Multiset.mem_filter.mp hX₀).1))
          (canonSign_associated X₀)
      rw [hcanon_id Q hQm, hcanon_id R hRm] at hcanon
      exact (Finset.mem_erase.mp hRS).1 hcanon.symm
  have hQ_degX_le : eFn Q * degX Q ≤ degX P := by
    rcases hQ_dvd_P with ⟨B, hPB⟩
    have hB0 : B ≠ 0 := right_ne_zero_of_mul (hPB ▸ hP)
    have hQp0 : Q ^ eFn Q ≠ 0 := pow_ne_zero _ hQ_ne
    have hpow_degX : ∀ k : ℕ, degX (Q ^ k) = k * degX Q := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', degX_mul hQ_ne (pow_ne_zero k hQ_ne), ih]
        ring
    rw [hPB, degX_mul hQp0 hB0, hpow_degX]
    omega
  have hQ_degY_le : eFn Q * degY Q ≤ degY P := by
    rcases hQ_dvd_P with ⟨B, hPB⟩
    have hB0 : B ≠ 0 := right_ne_zero_of_mul (hPB ▸ hP)
    have hQp0 : Q ^ eFn Q ≠ 0 := pow_ne_zero _ hQ_ne
    rw [hPB, degY_mul hQp0 hB0]
    unfold degY
    rw [Polynomial.natDegree_pow]
    omega
  have hQ_norm_le : (bivarNorm Q : ℝ) ^ eFn Q ≤ (4 : ℝ) ^ (degX P + degY P) * (bivarNorm P : ℝ) :=
    bivar_gelfond_pow_dvd_bound hP hQ_dvd_P
  let W₀ : ℝ := ∑ R ∈ S, w R
  have hW₀_ge1 : (1 : ℝ) ≤ W₀ := by
    calc (1 : ℝ) ≤ w Q := hw_pos Q hQS
      _ ≤ ∑ R ∈ S, w R := Finset.single_le_sum (fun R hR => le_trans zero_le_one (hw_pos R hR)) hQS
  have hW₀_eq : W₀ = (M_pos.map bivarSize).sum := by
    simpa [W₀, S, w, eFn, nsmul_eq_mul] using (Finset.sum_multiset_map_count M_pos bivarSize).symm
  have hW₀_le : W₀ ≤ (1 + Real.log 4) * (degX P + degY P : ℝ) + Real.log (bivarNorm P : ℝ) := by
    rw [hW₀_eq]
    have hsplit_sum : (M_pos.map bivarSize).sum =
        (degX M_pos.prod + degY M_pos.prod : ℝ) +
          (M_pos.map (fun R => Real.log (bivarNorm R : ℝ))).sum := by
      have hsum_degX : (M_pos.map (fun R => (degX R : ℝ))).sum = (degX M_pos.prod : ℝ) := by
        rw [← multiset_degX_prod M_pos hM_pos_ne]
        have hcast : ∀ m : Multiset (Polynomial (Polynomial ℤ)),
            (m.map (fun R => (degX R : ℝ))).sum = ((m.map degX).sum : ℝ) := by
          intro m
          induction m using Multiset.induction_on with
          | empty => simp
          | @cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih]
        exact hcast M_pos
      have hsum_degY : (M_pos.map (fun R => (degY R : ℝ))).sum = (degY M_pos.prod : ℝ) := by
        rw [← multiset_degY_prod M_pos hM_pos_ne]
        have hcast : ∀ m : Multiset (Polynomial (Polynomial ℤ)),
            (m.map (fun R => (degY R : ℝ))).sum = ((m.map degY).sum : ℝ) := by
          intro m
          induction m using Multiset.induction_on with
          | empty => simp
          | @cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih]
        exact hcast M_pos
      rw [← hsum_degX, ← hsum_degY]
      clear hsum_degX hsum_degY
      induction M_pos using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [ih]
        unfold bivarSize
        ring
    have hlog_prod : (M_pos.map (fun R => Real.log (bivarNorm R : ℝ))).sum =
        Real.log (M_pos.map (fun R => (bivarNorm R : ℝ))).prod := by
      have hgen_log : ∀ m : Multiset (Polynomial (Polynomial ℤ)), (∀ R ∈ m, R ≠ 0) →
          (m.map (fun R => Real.log (bivarNorm R : ℝ))).sum =
            Real.log (m.map (fun R => (bivarNorm R : ℝ))).prod := by
        intro m hm
        induction m using Multiset.induction_on with
        | empty => simp
        | @cons a s ih =>
          have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
          have ha_pos : (bivarNorm a : ℝ) ≠ 0 := by
            have := one_le_bivarNorm_of_ne_zero ha
            positivity
          have hs_pos : (s.map (fun R => (bivarNorm R : ℝ))).prod ≠ 0 := by
            apply Multiset.prod_ne_zero
            intro h0
            rcases Multiset.mem_map.mp h0 with ⟨R, hR, hR0⟩
            have h1R : (1 : ℝ) ≤ (bivarNorm R : ℝ) := by
              exact_mod_cast one_le_bivarNorm_of_ne_zero (hm R (Multiset.mem_cons_of_mem hR))
            linarith
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
          rw [Real.log_mul ha_pos hs_pos, ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))]
      exact hgen_log M_pos hM_pos_ne
    have hprod_le : (M_pos.map (fun R => (bivarNorm R : ℝ))).prod ≤
        (4 : ℝ) ^ (degX P + degY P) * (bivarNorm P : ℝ) := by
      have hm_all : ∀ R ∈ M_const + M_pos, R ≠ 0 := by
        intro R hR
        rcases Multiset.mem_add.mp hR with hR | hR
        · exact (hM_const_mem R hR).1
        · exact hM_pos_ne R hR
      have hfull := bivar_gelfond_multiset_prod_bound (M_const + M_pos) hm_all
      have h1 : (1 : ℝ) ≤ (M_const.map (fun R => (bivarNorm R : ℝ))).prod := by
        apply Multiset.one_le_prod
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨R, hR, rfl⟩
        exact_mod_cast one_le_bivarNorm_of_ne_zero (hM_const_mem R hR).1
      have hprod_eq : (M_const + M_pos).prod = P * ↑u⁻¹ ∨
          (M_const + M_pos).prod = -(P * ↑u⁻¹) := by
        have hMprod : M.prod = M_const.prod * M_pos_raw.prod := by
          rw [← hM_split, Multiset.prod_add]
        have hMu : M.prod = P * ↑u⁻¹ := by
          rw [← hu, mul_assoc, Units.mul_inv u, mul_one]
        rw [Multiset.prod_add]
        rcases hsign_prod with h | h
        · left; rw [show M_pos = M_pos_raw.map canonSign from rfl, h, ← hMprod, hMu]
        · right
          rw [show M_pos = M_pos_raw.map canonSign from rfl, h,
            show M_const.prod * -M_pos_raw.prod = -(M_const.prod * M_pos_raw.prod) by ring,
            ← hMprod, hMu]
      have hinv_unit : IsUnit (↑u⁻¹ : Polynomial (Polynomial ℤ)) := Units.isUnit u⁻¹
      have hdeg_eq : degX (M_const + M_pos).prod + degY (M_const + M_pos).prod = degX P + degY P := by
        have hinv_deg : ∀ X, degX (X * (↑u⁻¹ : Polynomial (Polynomial ℤ))) = degX X ∧
            degY (X * (↑u⁻¹ : Polynomial (Polynomial ℤ))) = degY X := by
          intro X
          rcases (isUnit_bivar_iff (↑u⁻¹ : Polynomial (Polynomial ℤ))).mp hinv_unit with hi | hi
          · rw [hi, mul_one]; exact ⟨rfl, rfl⟩
          · rw [hi, show X * (-1 : Polynomial (Polynomial ℤ)) = -X by ring, degX_neg, degY_neg]
            exact ⟨rfl, rfl⟩
        rcases hprod_eq with h | h
        · rw [h, (hinv_deg P).1, (hinv_deg P).2]
        · rw [h, degX_neg, degY_neg, (hinv_deg P).1, (hinv_deg P).2]
      have hbn_eq : bivarNorm (M_const + M_pos).prod = bivarNorm P := by
        have hinv_bn : bivarNorm (P * (↑u⁻¹ : Polynomial (Polynomial ℤ))) = bivarNorm P := by
          rcases (isUnit_bivar_iff (↑u⁻¹ : Polynomial (Polynomial ℤ))).mp hinv_unit with hi | hi
          · rw [hi, mul_one]
          · rw [hi, show P * (-1 : Polynomial (Polynomial ℤ)) = -P by ring, bivarNorm_neg]
        rcases hprod_eq with h | h
        · rw [h, hinv_bn]
        · rw [h, bivarNorm_neg, hinv_bn]
      rw [hdeg_eq, hbn_eq] at hfull
      rw [Multiset.map_add, Multiset.prod_add] at hfull
      exact (le_mul_of_one_le_left (Multiset.prod_nonneg (by
        intro x hx; rcases Multiset.mem_map.mp hx with ⟨R, _, rfl⟩; exact Nat.cast_nonneg _)) h1).trans hfull
    have hprod_pos : 0 < (M_pos.map (fun R => (bivarNorm R : ℝ))).prod := by
      apply Multiset.prod_pos
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨R, hR, rfl⟩
      have := one_le_bivarNorm_of_ne_zero (hM_pos_ne R hR)
      positivity
    have hlog_le : Real.log (M_pos.map (fun R => (bivarNorm R : ℝ))).prod ≤
        (degX P + degY P : ℝ) * Real.log 4 + Real.log (bivarNorm P : ℝ) := by
      refine (Real.log_le_log hprod_pos hprod_le).trans_eq ?_
      have hbP_pos : (bivarNorm P : ℝ) ≠ 0 := by
        have := one_le_bivarNorm_of_ne_zero hP
        positivity
      rw [Real.log_mul (by positivity) hbP_pos, Real.log_pow]
      push_cast
      ring
    rw [hsplit_sum, hP_deg_eq.1, hP_deg_eq.2, hlog_prod]
    linarith
  have hsumL_le : ∑ R ∈ S, L R ≤ Real.log ‖bivarEval α β P‖ := by
    have hev_prod : bivarEval α β M_pos.prod ≠ 0 := by
      intro h0
      apply hev
      have hzero : ‖bivarEval α β P‖ = 0 := by
        rw [hP_norm_eq, h0, norm_zero, mul_zero]
      exact norm_eq_zero.mp hzero
    have hlog_prod : ∑ R ∈ S, L R = Real.log ‖bivarEval α β M_pos.prod‖ := by
      rw [hM_pos_prod_eq]
      have hgen : ∀ T : Finset (Polynomial (Polynomial ℤ)),
          bivarEval α β (∏ A ∈ T, A ^ eFn A) ≠ 0 →
          ∑ R ∈ T, L R = Real.log ‖bivarEval α β (∏ A ∈ T, A ^ eFn A)‖ := by
        intro T hT
        induction T using Finset.induction with
        | empty => simp
        | @insert R T hRT ih =>
          rw [Finset.prod_insert hRT] at hT ⊢
          have hT' : bivarEval α β (R ^ eFn R) * bivarEval α β (∏ A ∈ T, A ^ eFn A) ≠ 0 := by
            rwa [← bivarEval_mul]
          have hR_ne : bivarEval α β (R ^ eFn R) ≠ 0 := left_ne_zero_of_mul hT'
          have hprodT_ne : bivarEval α β (∏ A ∈ T, A ^ eFn A) ≠ 0 := right_ne_zero_of_mul hT'
          have hR_pos : 0 < ‖bivarEval α β (R ^ eFn R)‖ := norm_pos_iff.mpr hR_ne
          have hT_pos : 0 < ‖bivarEval α β (∏ A ∈ T, A ^ eFn A)‖ := norm_pos_iff.mpr hprodT_ne
          rw [bivarEval_mul, norm_mul, Finset.sum_insert hRT, Real.log_mul hR_pos.ne' hT_pos.ne',
            ih hprodT_ne]
          have hpow : L R = Real.log ‖bivarEval α β (R ^ eFn R)‖ := by
            dsimp [L]
            rw [bivarEval_pow, norm_pow, Real.log_pow]
          rw [hpow]
      exact hgen S (by rwa [← hM_pos_prod_eq])
    have hnorm_le : ‖bivarEval α β M_pos.prod‖ ≤ ‖bivarEval α β P‖ := by
      rw [hP_norm_eq]
      exact le_mul_of_one_le_left (norm_nonneg _) hM_const_norm
    rw [hlog_prod]
    exact Real.log_le_log (norm_pos_iff.mpr hev_prod) hnorm_le
  have hW_pos : 0 < W₀ := lt_of_lt_of_le one_pos hW₀_ge1
  have h1 : W₀ * L Q ≤ w Q * Real.log ‖bivarEval α β P‖ :=
    hQpigeon.trans (mul_le_mul_of_nonneg_left hsumL_le (le_trans zero_le_one (hw_pos Q hQS)))
  have he_pos : (0 : ℝ) < (eFn Q : ℝ) := by exact_mod_cast he1
  have h2 : W₀ * Real.log ‖bivarEval α β Q‖ ≤ bivarSize Q * Real.log ‖bivarEval α β P‖ := by
    have hmul : (eFn Q : ℝ) * (W₀ * Real.log ‖bivarEval α β Q‖) ≤
        (eFn Q : ℝ) * (bivarSize Q * Real.log ‖bivarEval α β P‖) := by
      dsimp [L, w] at h1
      linarith
    exact (mul_le_mul_iff_right₀ he_pos).mp hmul
  exact ⟨Q, eFn Q, W₀, hQ_irr, he1, hQ_deg, hQ_dvd_P, hQ_not_dvd_succ, hQ_degX_le, hQ_degY_le,
    hQ_norm_le, hW₀_ge1, hW₀_le, h2, h1⟩

/-- **Sharp Weighted-Pigeonhole UFD Primary-Power Factor Extraction (Normalized Evaluation `‖P(α,β)‖ ≤ 1`):**
when `‖bivarEval α β P‖ ≤ 1`, letting `W = (1 + Real.log 4) * (degX P + degY P) + Real.log (bivarNorm P)`,
there exist an irreducible `Q` and `e ≥ 1` with `Q ^ e ∣ P` and `¬ Q ^ (e + 1) ∣ P` satisfying
all degree/norm bounds AND
`Real.log ‖bivarEval α β Q‖ ≤ (bivarSize Q / W) * Real.log ‖bivarEval α β P‖` and
`‖bivarEval α β Q‖ ^ e ≤ ‖bivarEval α β P‖ ^ (((e : ℝ) * bivarSize Q) / W)`. -/
theorem exists_irreducible_factor_pow_bound (α β : ℂ) {P : Polynomial (Polynomial ℤ)}
    (hP : P ≠ 0) (hdeg : 1 ≤ degX P + degY P) (hev : bivarEval α β P ≠ 0)
    (hle1 : ‖bivarEval α β P‖ ≤ 1) :
    let W : ℝ := (1 + Real.log 4) * (degX P + degY P : ℝ) + Real.log (bivarNorm P : ℝ)
    ∃ (Q : Polynomial (Polynomial ℤ)) (e : ℕ),
      Irreducible Q ∧ 1 ≤ e ∧ 1 ≤ degX Q + degY Q ∧
      Q ^ e ∣ P ∧ ¬ Q ^ (e + 1) ∣ P ∧
      e * degX Q ≤ degX P ∧ e * degY Q ≤ degY P ∧
      (bivarNorm Q : ℝ) ^ e ≤ (4 : ℝ) ^ (degX P + degY P) * (bivarNorm P : ℝ) ∧
      (0 : ℝ) < W ∧
      Real.log ‖bivarEval α β Q‖ ≤ (bivarSize Q / W) * Real.log ‖bivarEval α β P‖ ∧
      (e : ℝ) * Real.log ‖bivarEval α β Q‖ ≤
        (((e : ℝ) * bivarSize Q) / W) * Real.log ‖bivarEval α β P‖ ∧
      ‖bivarEval α β Q‖ ^ e ≤ ‖bivarEval α β P‖ ^ (((e : ℝ) * bivarSize Q) / W) := by
  intro W
  obtain ⟨Q, e, W₀, hQ_irr, he1, hQ_deg, hQ_dvd, hQ_ndvd, hQ_degX, hQ_degY, hQ_norm,
    hW₀_ge1, hW₀_le, hlog1, hloge⟩ := exists_irreducible_factor_pow_bound_exact α β hP hdeg hev
  have hW_pos : 0 < W := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hW₀_ge1) hW₀_le
  have hW₀_pos : 0 < W₀ := lt_of_lt_of_le zero_lt_one hW₀_ge1
  have hev_pos : 0 < ‖bivarEval α β P‖ := norm_pos_iff.mpr hev
  have hlogP_nonpos : Real.log ‖bivarEval α β P‖ ≤ 0 := Real.log_nonpos hev_pos.le hle1
  have hQ_ev_ne : bivarEval α β Q ≠ 0 := by
    intro h0
    apply hev
    rcases hQ_dvd with ⟨B, rfl⟩
    rw [bivarEval_mul, bivarEval_pow, h0, zero_pow (by omega), zero_mul]
  have hQ_ev_pos : 0 < ‖bivarEval α β Q‖ := norm_pos_iff.mpr hQ_ev_ne
  have hQ_ne : Q ≠ 0 := hQ_irr.ne_zero
  have hbsQ_nonneg : 0 ≤ bivarSize Q := by
    have := one_le_bivarSize_of_pos_deg hQ_ne hQ_deg
    linarith
  have hlog_div1 : Real.log ‖bivarEval α β Q‖ ≤ (bivarSize Q / W) * Real.log ‖bivarEval α β P‖ := by
    have h1 : Real.log ‖bivarEval α β Q‖ ≤ (bivarSize Q / W₀) * Real.log ‖bivarEval α β P‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hW₀_pos]
      linarith
    have hinv : W⁻¹ ≤ W₀⁻¹ := inv_anti₀ hW₀_pos hW₀_le
    have hdiv_le : bivarSize Q / W₀ ≥ bivarSize Q / W := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hbsQ_nonneg
    have h2 : (bivarSize Q / W₀) * Real.log ‖bivarEval α β P‖ ≤
        (bivarSize Q / W) * Real.log ‖bivarEval α β P‖ :=
      mul_le_mul_of_nonpos_right hdiv_le hlogP_nonpos
    exact h1.trans h2
  have hlog_dive : (e : ℝ) * Real.log ‖bivarEval α β Q‖ ≤
      (((e : ℝ) * bivarSize Q) / W) * Real.log ‖bivarEval α β P‖ := by
    calc (e : ℝ) * Real.log ‖bivarEval α β Q‖
        ≤ (e : ℝ) * ((bivarSize Q / W) * Real.log ‖bivarEval α β P‖) :=
          mul_le_mul_of_nonneg_left hlog_div1 (Nat.cast_nonneg _)
      _ = (((e : ℝ) * bivarSize Q) / W) * Real.log ‖bivarEval α β P‖ := by ring
  have hrpow : ‖bivarEval α β Q‖ ^ e ≤ ‖bivarEval α β P‖ ^ (((e : ℝ) * bivarSize Q) / W) := by
    rw [← Real.exp_log (pow_pos hQ_ev_pos e), Real.log_pow, Real.rpow_def_of_pos hev_pos,
      mul_comm (Real.log ‖bivarEval α β P‖)]
    exact Real.exp_le_exp.mpr hlog_dive
  exact ⟨Q, e, hQ_irr, he1, hQ_deg, hQ_dvd, hQ_ndvd, hQ_degX, hQ_degY, hQ_norm,
    hW_pos, hlog_div1, hlog_dive, hrpow⟩

end BivarGelfond

/-! ## Part 4: O3 Controls -/

section O3Controls

/-- **O3 Control 1 (Linear Pair Resultant):**
`resY (Y - C X) (Y - C 2) = X - 2` (exact nonzero resultant). -/
theorem o3_resY_linear_pair :
    resY (X - C (X : Polynomial ℤ)) (X - C (2 : Polynomial ℤ)) = (X - 2 : Polynomial ℤ) ∧
      (X - 2 : Polynomial ℤ) ≠ 0 := by
  have h1 : (X - C (X : Polynomial ℤ)).natDegree = 1 := by compute_degree!
  have h2 : (X - C (2 : Polynomial ℤ)).natDegree = 1 := by compute_degree!
  have hres : resY (X - C (X : Polynomial ℤ)) (X - C (2 : Polynomial ℤ)) = (X - 2 : Polynomial ℤ) := by
    rw [resY, Polynomial.resultant, h1, h2]
    change (X - C (X : Polynomial ℤ)).resultant (X - C (2 : Polynomial ℤ)) 1 1 = _
    rw [Polynomial.resultant_X_sub_C_left _ _ _ (le_of_eq h2)]
    simp [Polynomial.eval_sub]
  refine ⟨hres, ?_⟩
  intro hz
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) hz
  simp at hc

/-- **O3 Control 2 (Shared Factor Gives Zero Resultant):**
`resY ((Y - C X) * (Y - 1)) ((Y - C X) * (Y - 2)) = 0`. -/
theorem o3_resY_shared_factor_zero :
    resY ((X - C (X : Polynomial ℤ)) * (X - 1))
      ((X - C (X : Polynomial ℤ)) * (X - 2)) = 0 := by
  let L : Polynomial (Polynomial ℤ) := X - C (X : Polynomial ℤ)
  have hL_deg : L.natDegree = 1 := by dsimp [L]; compute_degree!
  have h1_deg : (X - 1 : Polynomial (Polynomial ℤ)).natDegree = 1 := by compute_degree!
  have h2_deg : (X - 2 : Polynomial (Polynomial ℤ)).natDegree = 1 := by compute_degree!
  have hP1_ne : L ≠ 0 := fun h0 => by simp [h0] at hL_deg
  have h1_ne : (X - 1 : Polynomial (Polynomial ℤ)) ≠ 0 := fun h0 => by simp [h0] at h1_deg
  have h2_ne : (X - 2 : Polynomial (Polynomial ℤ)) ≠ 0 := fun h0 => by simp [h0] at h2_deg
  have hP1_deg : (L * (X - 1)).natDegree = 2 := by
    rw [Polynomial.natDegree_mul hP1_ne h1_ne, hL_deg, h1_deg]
  have hP2_deg : (L * (X - 2)).natDegree = 2 := by
    rw [Polynomial.natDegree_mul hP1_ne h2_ne, hL_deg, h2_deg]
  rw [resY, Polynomial.resultant, hP1_deg, hP2_deg]
  change (L * (X - 1)).resultant (L * (X - 2)) 2 2 = 0
  nth_rw 1 [show (2 : ℕ) = L.natDegree + (X - 1 : Polynomial (Polynomial ℤ)).natDegree by
    rw [hL_deg, h1_deg]]
  rw [Polynomial.resultant_mul_left L (X - 1) (L * (X - 2)) 2 (le_of_eq hP2_deg)]
  rw [hL_deg, Polynomial.resultant_X_sub_C_left _ 2 (X : Polynomial ℤ) (le_of_eq hP2_deg)]
  simp [L, Polynomial.eval_mul, Polynomial.eval_sub]

end O3Controls

end

end PiTower.Staging.W9A1BivariateGelfondResultant
