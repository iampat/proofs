import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# Number-Field Monomial Differential System, Base Change, and Field Embedding

Staging module for Wave 35 leaf `W35-E3` (Round 8 Strike 7, number-field Siegel-Shidlovskii):
- `evalK` and `IsEFunK`: evaluation and strict `E`-function predicate over a number field `K`.
- `monomial_system_field`: closed first-order differential system for monomials over any field `F`.
- `linear_independence_base_change_field` and `algebraicIndependent_map_field`: base change of
  linear and algebraic independence of power series along any field homomorphism `ψ : F →+* L`.
- `house_map_le`, `IsEFunK.map`, `evalK_map`, and `exists_numberField_containing`: number-field
  house comparison, preservation of `IsEFunK`, evaluation compatibility, and construction of a
  number field inside `ℂ` containing `φ(K)` and finitely many algebraic numbers.
- `map_Rform` and `map_iterate_T_derivative`: commutation of `PowerSeries.map` with `Rform` and
  iterates of `T d/dX`.
-/

namespace PiTower.Staging.W35E3NfMonomialAndBaseChange

noncomputable section

open scoped Polynomial PowerSeries NumberField
open NumberField
open PiTower.Round8ShidlovskiiLemma (Rform)

/- ### Shared Definitions -/

/-- Value at `z : ℂ`, through the embedding `φ`, of a power series with coefficients in `K`. -/
def evalK {K : Type*} [Field K] (φ : K →+* ℂ) (f : K⟦X⟧) (z : ℂ) : ℂ :=
  ∑' k, φ (PowerSeries.coeff k f) * z ^ k

section NumberFieldDefs

variable {K : Type*} [Field K] [NumberField K]

/-- Strict `E`-function with coefficients in the number field `K`. -/
def IsEFunK (f : K⟦X⟧) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ^ (n + 1) ∧
    ∀ k ≤ n, IsIntegral ℤ ((d : K) * ((k.factorial : K) * PowerSeries.coeff k f)) ∧
      house ((d : K) * ((k.factorial : K) * PowerSeries.coeff k f)) ≤ (C : ℝ) ^ (n + 1)

end NumberFieldDefs

/- ### Monomial Differential System over Any Field -/

private lemma derivation_prod {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq ι] (D : Derivation R A A) (s : Finset ι) (g : ι → A) :
    D (∏ i ∈ s, g i) = ∑ i ∈ s, (∏ k ∈ s.erase i, g k) * D (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [D.map_one_eq_zero]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, D.leibniz, smul_eq_mul, smul_eq_mul, ih,
        Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have ha_erase : a ∉ s.erase i := fun h => ha (Finset.erase_subset i s h)
      rw [Finset.erase_insert_of_ne hai, Finset.prod_insert ha_erase, mul_assoc]

private def expEquivFin (r N : ℕ) :
    {v : Fin r → ℕ // ∑ i, v i ≤ N} ≃ {v : Fin r → Fin (N + 1) // ∑ i, (v i : ℕ) ≤ N} where
  toFun v :=
    ⟨fun i =>
      ⟨v.1 i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans v.2)⟩,
      v.2⟩
  invFun v := ⟨fun i => (v.1 i : ℕ), v.2⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)

private lemma sum_update_sub_one {r : ℕ} (v : Fin r → ℕ) (i : Fin r) (hi : 1 ≤ v i) :
    ∑ k, Function.update v i (v i - 1) k + 1 = ∑ k, v k := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update v i (v i - 1)) (Finset.mem_univ i),
    Function.update_self]
  have hrest :
      ∑ k ∈ Finset.univ.erase i, Function.update v i (v i - 1) k =
        ∑ k ∈ Finset.univ.erase i, v k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ v
  rw [hrest, add_right_comm, Nat.sub_add_cancel hi,
    Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)]

private def decExp {r N : ℕ} (v : {v : Fin r → ℕ // ∑ i, v i ≤ N})
    (i : Fin r) (hi : 1 ≤ v.1 i) : {w : Fin r → ℕ // ∑ k, w k ≤ N} :=
  ⟨Function.update v.1 i (v.1 i - 1), by
    have hsum := sum_update_sub_one v.1 i hi
    have := v.2
    omega⟩

private def shiftExp {r N : ℕ} (v : {v : Fin r → ℕ // ∑ i, v i ≤ N})
    (i j : Fin r) (hi : 1 ≤ v.1 i) : {w : Fin r → ℕ // ∑ k, w k ≤ N} :=
  ⟨Function.update (decExp v i hi).1 j ((decExp v i hi).1 j + 1), by
    let u := (decExp v i hi).1
    have hsum1 : ∑ k, u k + 1 = ∑ k, v.1 k := sum_update_sub_one v.1 i hi
    have hsum2 : ∑ k, Function.update u j (u j + 1) k = ∑ k, u k + 1 := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update u j (u j + 1)) (Finset.mem_univ j),
        Function.update_self]
      have hrest :
          ∑ k ∈ Finset.univ.erase j, Function.update u j (u j + 1) k =
            ∑ k ∈ Finset.univ.erase j, u k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ u
      rw [hrest, add_right_comm, Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)]
    rw [hsum2, hsum1]
    exact v.2⟩

private lemma prod_pow_decExp {F : Type*} [CommRing F] {r N : ℕ} (f : Fin r → F⟦X⟧)
    (v : {v : Fin r → ℕ // ∑ i, v i ≤ N}) (i : Fin r) (hi : 1 ≤ v.1 i) :
    ∏ k, f k ^ (decExp v i hi).1 k =
      (∏ k ∈ Finset.univ.erase i, f k ^ v.1 k) * f i ^ (v.1 i - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun k => f k ^ (decExp v i hi).1 k) (Finset.mem_univ i)]
  dsimp only [decExp]
  rw [Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private lemma prod_pow_shiftExp {F : Type*} [CommRing F] {r N : ℕ} (f : Fin r → F⟦X⟧)
    (v : {v : Fin r → ℕ // ∑ i, v i ≤ N}) (i j : Fin r) (hi : 1 ≤ v.1 i) :
    ∏ k, f k ^ (shiftExp v i j hi).1 k = (∏ k, f k ^ (decExp v i hi).1 k) * f j := by
  rw [← Finset.mul_prod_erase Finset.univ (fun k => f k ^ (shiftExp v i j hi).1 k) (Finset.mem_univ j)]
  dsimp only [shiftExp]
  rw [Function.update_self, pow_succ]
  have hrest :
      ∏ k ∈ Finset.univ.erase j, f k ^ Function.update (decExp v i hi).1 j ((decExp v i hi).1 j + 1) k =
        ∏ k ∈ Finset.univ.erase j, f k ^ (decExp v i hi).1 k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, mul_right_comm,
    Finset.mul_prod_erase Finset.univ (fun k => f k ^ (decExp v i hi).1 k) (Finset.mem_univ j)]

private lemma coe_ite_zero {F : Type*} [CommRing F] (P : Prop) [Decidable P] (p : F[X]) :
    ((if P then p else 0 : F[X]) : F⟦X⟧) = if P then (p : F⟦X⟧) else 0 := by
  split_ifs <;> simp

private lemma coe_sum_fin {F : Type*} [CommRing F] {ι : Type*} (s : Finset ι) (g : ι → F[X]) :
    ((∑ i ∈ s, g i : F[X]) : F⟦X⟧) = ∑ i ∈ s, (g i : F⟦X⟧) :=
  map_sum Polynomial.coeToPowerSeries.ringHom g s

/-- Closed first-order differential system for all monomials `∏ i, f_i ^ v_i` of total
degree `∑ i, v_i ≤ N` over an arbitrary field `F`, induced by a linear ODE system
`T f' = b + A f`. -/
theorem monomial_system_field {F : Type*} [Field F] {r : ℕ} (f : Fin r → F⟦X⟧) (T : F[X])
    (A : Matrix (Fin r) (Fin r) F[X]) (b : Fin r → F[X])
    (hode : ∀ i, (T : F⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : F⟦X⟧) + ∑ j, (A i j : F⟦X⟧) * f j) (N : ℕ) :
    ∃ (M : ℕ) (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N})
      (AN : Matrix (Fin M) (Fin M) F[X]),
      ∀ μ : Fin M, (T : F⟦X⟧) * PowerSeries.derivative (∏ i, f i ^ (e μ).1 i) =
        ∑ μ' : Fin M, (AN μ μ' : F⟦X⟧) * ∏ i, f i ^ (e μ').1 i := by
  let inst : Fintype {v : Fin r → ℕ // ∑ i, v i ≤ N} := Fintype.ofEquiv _ (expEquivFin r N).symm
  let M := @Fintype.card _ inst
  let e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N} := (@Fintype.equivFin _ inst).symm
  let AN : Matrix (Fin M) (Fin M) F[X] := fun μ μ' =>
    ∑ i : Fin r,
      if hi : 1 ≤ (e μ).1 i then
        (if e.symm (decExp (e μ) i hi) = μ' then ((e μ).1 i : F[X]) * b i else 0) +
        ∑ j : Fin r,
          if e.symm (shiftExp (e μ) i j hi) = μ' then ((e μ).1 i : F[X]) * A i j else 0
      else 0
  refine ⟨M, e, AN, fun μ => ?_⟩
  rw [derivation_prod PowerSeries.derivative Finset.univ (fun i => f i ^ (e μ).1 i),
    Finset.mul_sum]
  have hrhs :
      ∑ μ' : Fin M, (AN μ μ' : F⟦X⟧) * ∏ i, f i ^ (e μ').1 i =
        ∑ i : Fin r,
          if hi : 1 ≤ (e μ).1 i then
            (((e μ).1 i : F[X]) : F⟦X⟧) *
              ((b i : F⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k +
                ∑ j : Fin r, (A i j : F⟦X⟧) * ∏ k, f k ^ (shiftExp (e μ) i j hi).1 k)
          else 0 := by
    calc
      ∑ μ' : Fin M, (AN μ μ' : F⟦X⟧) * ∏ i, f i ^ (e μ').1 i
          = ∑ μ' : Fin M, ∑ i : Fin r,
              ((if hi : 1 ≤ (e μ).1 i then
                (if e.symm (decExp (e μ) i hi) = μ' then
                  (((e μ).1 i : F[X]) : F⟦X⟧) * (b i : F⟦X⟧) else 0) +
                ∑ j : Fin r,
                  if e.symm (shiftExp (e μ) i j hi) = μ' then
                    (((e μ).1 i : F[X]) : F⟦X⟧) * (A i j : F⟦X⟧) else 0
                else 0) * ∏ k, f k ^ (e μ').1 k) := by
              refine Finset.sum_congr rfl fun μ' _ => ?_
              dsimp only [AN]
              rw [coe_sum_fin, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              by_cases hi : 1 ≤ (e μ).1 i
              · simp only [hi, dite_true, Polynomial.coe_add, coe_ite_zero, coe_sum_fin]
                congr 1
                · split_ifs <;> simp [Polynomial.coe_mul]
                · refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [Polynomial.coe_mul]
              · simp only [hi, dite_false, Polynomial.coe_zero]
      _ = ∑ i : Fin r, ∑ μ' : Fin M,
              ((if hi : 1 ≤ (e μ).1 i then
                (if e.symm (decExp (e μ) i hi) = μ' then
                  (((e μ).1 i : F[X]) : F⟦X⟧) * (b i : F⟦X⟧) else 0) +
                ∑ j : Fin r,
                  if e.symm (shiftExp (e μ) i j hi) = μ' then
                    (((e μ).1 i : F[X]) : F⟦X⟧) * (A i j : F⟦X⟧) else 0
                else 0) * ∏ k, f k ^ (e μ').1 k) := Finset.sum_comm
      _ = ∑ i : Fin r,
            if hi : 1 ≤ (e μ).1 i then
              (((e μ).1 i : F[X]) : F⟦X⟧) *
                ((b i : F⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k +
                  ∑ j : Fin r, (A i j : F⟦X⟧) * ∏ k, f k ^ (shiftExp (e μ) i j hi).1 k)
            else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : 1 ≤ (e μ).1 i
          · simp only [hi, dite_true, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
            have hdec :
                ∑ μ' : Fin M,
                  (if e.symm (decExp (e μ) i hi) = μ' then
                    (((e μ).1 i : F[X]) : F⟦X⟧) * (b i : F⟦X⟧) else 0) *
                      ∏ k, f k ^ (e μ').1 k =
                  (((e μ).1 i : F[X]) : F⟦X⟧) *
                    ((b i : F⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k) := by
              simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
                e.apply_symm_apply, mul_assoc]
            have hshift :
                ∑ μ' : Fin M, ∑ j : Fin r,
                  (if e.symm (shiftExp (e μ) i j hi) = μ' then
                    (((e μ).1 i : F[X]) : F⟦X⟧) * (A i j : F⟦X⟧) else 0) *
                      ∏ k, f k ^ (e μ').1 k =
                  (((e μ).1 i : F[X]) : F⟦X⟧) *
                    ∑ j : Fin r, (A i j : F⟦X⟧) * ∏ k, f k ^ (shiftExp (e μ) i j hi).1 k := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
                e.apply_symm_apply, mul_assoc]
            rw [hdec, hshift, mul_add]
          · simp only [hi, dite_false, zero_mul, Finset.sum_const_zero]
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 1 ≤ (e μ).1 i
  · simp only [hi, dite_true, PowerSeries.derivative_pow]
    have hnat : (((e μ).1 i : F[X]) : F⟦X⟧) = ((e μ).1 i : F⟦X⟧) :=
      map_natCast Polynomial.coeToPowerSeries.ringHom ((e μ).1 i)
    rw [hnat]
    calc
      (T : F⟦X⟧) *
          ((∏ k ∈ Finset.univ.erase i, f k ^ (e μ).1 k) *
            (((e μ).1 i : F⟦X⟧) * f i ^ ((e μ).1 i - 1) * PowerSeries.derivative (f i)))
          = ((e μ).1 i : F⟦X⟧) *
              ((∏ k ∈ Finset.univ.erase i, f k ^ (e μ).1 k) * f i ^ ((e μ).1 i - 1)) *
              ((T : F⟦X⟧) * PowerSeries.derivative (f i)) := by ring
      _ = ((e μ).1 i : F⟦X⟧) * (∏ k, f k ^ (decExp (e μ) i hi).1 k) *
              ((b i : F⟦X⟧) + ∑ j, (A i j : F⟦X⟧) * f j) := by
          rw [← prod_pow_decExp f (e μ) i hi, hode i]
      _ = ((e μ).1 i : F⟦X⟧) *
              ((b i : F⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k +
                ∑ j : Fin r, (A i j : F⟦X⟧) *
                  ((∏ k, f k ^ (decExp (e μ) i hi).1 k) * f j)) := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ((e μ).1 i : F⟦X⟧) *
              ((b i : F⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k +
                ∑ j : Fin r, (A i j : F⟦X⟧) * ∏ k, f k ^ (shiftExp (e μ) i j hi).1 k) := by
          congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [prod_pow_shiftExp]
  · have hzero : (e μ).1 i = 0 := by omega
    simp only [hi, dite_false]
    rw [hzero]
    simp

/- ### Field Base Change for Linear and Algebraic Independence -/

private def applyLinearPoly {F L : Type*} [Field F] [Field L] [Algebra F L]
    (φ : L →ₗ[F] F) (p : L[X]) : F[X] :=
  ∑ d ∈ p.support, Polynomial.monomial d (φ (p.coeff d))

private lemma coeff_applyLinearPoly {F L : Type*} [Field F] [Field L] [Algebra F L]
    (φ : L →ₗ[F] F) (p : L[X]) (k : ℕ) :
    (applyLinearPoly φ p).coeff k = φ (p.coeff k) := by
  unfold applyLinearPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at hk
    rw [hk, map_zero]

private lemma linearMap_mul_algebraMap {F L : Type*} [Field F] [Field L] [Algebra F L]
    (φ : L →ₗ[F] F) (c : L) (q : F) :
    φ (c * algebraMap F L q) = φ c * q := by
  rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma coeff_Rform_applyLinearPoly {F L : Type*} [Field F] [Field L] [Algebra F L]
    {m : ℕ} (φ : L →ₗ[F] F) (f : Fin m → F⟦X⟧) (g : Fin m → L[X]) (n : ℕ) :
    PowerSeries.coeff n (Rform f fun j => applyLinearPoly φ (g j)) =
      φ (PowerSeries.coeff n (Rform (fun j => (f j).map (algebraMap F L)) g)) := by
  unfold Rform
  simp only [map_sum, PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_map,
    coeff_applyLinearPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun ab _ => ?_
  exact (linearMap_mul_algebraMap φ ((g j).coeff ab.1) (PowerSeries.coeff ab.2 (f j))).symm

/-- Linear independence over `F[X]` of formal power series in `F⟦X⟧` lifts to linear
independence over `L[X]` along any field homomorphism `ψ : F →+* L`. -/
theorem linear_independence_base_change_field {F L : Type*} [Field F] [Field L] (ψ : F →+* L)
    {m : ℕ} (f : Fin m → F⟦X⟧) (hli : ∀ g : Fin m → F[X], Rform f g = 0 → g = 0) :
    ∀ g : Fin m → L[X], Rform (fun j => PowerSeries.map ψ (f j)) g = 0 → g = 0 := by
  classical
  let _ : Algebra F L := ψ.toAlgebra
  intro g hR
  let b := Module.Basis.ofVectorSpace F L
  have hcoord : ∀ i, ∀ j, ∀ k, b.coord i ((g j).coeff k) = 0 := by
    intro i j k
    have hRi : Rform f (fun l => applyLinearPoly (b.coord i) (g l)) = 0 := by
      ext n
      rw [coeff_Rform_applyLinearPoly, RingHom.algebraMap_toAlgebra, hR, map_zero, map_zero,
        map_zero]
    have hgi := hli _ hRi
    have h0 : (applyLinearPoly (b.coord i) (g j)).coeff k = 0 := by
      rw [congr_fun hgi j]
      simp
    rwa [coeff_applyLinearPoly] at h0
  funext j
  ext k
  exact (b.forall_coord_eq_zero_iff).mp fun i => hcoord i j k

private def applyLinearMvPoly {F L : Type*} [Field F] [Field L] [Algebra F L] {r : ℕ}
    (φ : L →ₗ[F] F) (Q : MvPolynomial (Fin r) (Polynomial L)) :
    MvPolynomial (Fin r) (Polynomial F) :=
  ∑ m ∈ Q.support, MvPolynomial.monomial m (applyLinearPoly φ (Q.coeff m))

private lemma coeff_applyLinearMvPoly {F L : Type*} [Field F] [Field L] [Algebra F L] {r : ℕ}
    (φ : L →ₗ[F] F) (Q : MvPolynomial (Fin r) (Polynomial L)) (m : Fin r →₀ ℕ) :
    (applyLinearMvPoly φ Q).coeff m = applyLinearPoly φ (Q.coeff m) := by
  unfold applyLinearMvPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    ext k
    simp [coeff_applyLinearPoly, hm]

private lemma coeff_algebraMap_poly {R : Type*} [CommSemiring R] (p : Polynomial R) (k : ℕ) :
    PowerSeries.coeff k (algebraMap (Polynomial R) (PowerSeries R) p) = p.coeff k := by
  rw [PowerSeries.algebraMap_apply']
  simp

private lemma coeff_aeval_applyLinearMvPoly {F L : Type*} [Field F] [Field L] [Algebra F L]
    {r : ℕ} (φ : L →ₗ[F] F) (f : Fin r → PowerSeries F)
    (Q : MvPolynomial (Fin r) (Polynomial L)) (n : ℕ) :
    PowerSeries.coeff n (MvPolynomial.aeval f (applyLinearMvPoly φ Q)) =
      φ (PowerSeries.coeff n
        (MvPolynomial.aeval (fun i => PowerSeries.map (algebraMap F L) (f i)) Q)) := by
  conv_rhs => rw [Q.as_sum]
  unfold applyLinearMvPoly
  simp only [map_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (m.prod fun i k => (PowerSeries.map (algebraMap F L) (f i)) ^ k) =
      PowerSeries.map (algebraMap F L) (m.prod fun i k => f i ^ k) := by
    unfold Finsupp.prod
    simp only [map_prod, map_pow]
  rw [hprod, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [coeff_algebraMap_poly, coeff_algebraMap_poly, coeff_applyLinearPoly, PowerSeries.coeff_map,
    linearMap_mul_algebraMap]

/-- Base change of algebraic independence over the polynomial ring along a field embedding. -/
theorem algebraicIndependent_map_field {F L : Type*} [Field F] [Field L] (ψ : F →+* L)
    {r : ℕ} (f : Fin r → F⟦X⟧) (hf : AlgebraicIndependent F[X] f) :
    AlgebraicIndependent L[X] (fun i => PowerSeries.map ψ (f i)) := by
  classical
  let _ : Algebra F L := ψ.toAlgebra
  rw [algebraicIndependent_iff] at hf ⊢
  intro Q hQ
  let b := Module.Basis.ofVectorSpace F L
  have hcoord : ∀ i m k, b.coord i ((Q.coeff m).coeff k) = 0 := by
    intro i m k
    have hQi : MvPolynomial.aeval f (applyLinearMvPoly (b.coord i) Q) = 0 := by
      ext n
      rw [coeff_aeval_applyLinearMvPoly, RingHom.algebraMap_toAlgebra, hQ, map_zero, map_zero,
        map_zero]
    have h0 : ((applyLinearMvPoly (b.coord i) Q).coeff m).coeff k = 0 := by
      rw [hf _ hQi]
      simp
    rwa [coeff_applyLinearMvPoly, coeff_applyLinearPoly] at h0
  ext m k
  change (Q.coeff m).coeff k = 0
  exact (b.forall_coord_eq_zero_iff).mp fun i => hcoord i m k

/- ### Number-Field House, `IsEFunK.map`, `evalK_map`, and Constructing `L` -/

private lemma house_le_of_forall_embedding {M : Type*} [Field M] [NumberField M]
    {x : M} {C : ℝ} (h : ∀ φ : M →+* ℂ, ‖φ x‖ ≤ C) :
    house x ≤ C := by
  rw [NumberField.house_eq_sup']
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := M →+* ℂ))
    (fun φ : M →+* ℂ => ‖φ x‖₊)
  rw [hφ]
  exact h φ

section NumberFieldTheorems

variable {K : Type*} [Field K] [NumberField K]

/-- The easy direction of the house comparison along a field embedding. -/
theorem house_map_le {L : Type*} [Field L] [NumberField L] (ψ : K →+* L) (x : K) :
    house (ψ x) ≤ house x := by
  refine house_le_of_forall_embedding fun σ => ?_
  exact NumberField.norm_embedding_le_house x (σ.comp ψ)

/-- Mapping a strict `E`-function along a ring homomorphism between number fields preserves
the `IsEFunK` property. -/
theorem IsEFunK.map {L : Type*} [Field L] [NumberField L] (ψ : K →+* L) {f : K⟦X⟧}
    (hf : IsEFunK f) : IsEFunK (PowerSeries.map ψ f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun n => ?_⟩
  obtain ⟨d, hd0, hdC, hd⟩ := hC n
  refine ⟨d, hd0, hdC, fun k hk => ?_⟩
  obtain ⟨hk1, hk2⟩ := hd k hk
  have heq : (d : L) * ((k.factorial : L) * PowerSeries.coeff k (PowerSeries.map ψ f)) =
      ψ ((d : K) * ((k.factorial : K) * PowerSeries.coeff k f)) := by
    simp [PowerSeries.coeff_map]
  rw [heq]
  let ψAlg : K →ₐ[ℤ] L :=
    { toRingHom := ψ
      commutes' := fun m => by simp }
  exact ⟨IsIntegral.map ψAlg hk1, (house_map_le ψ _).trans hk2⟩

omit [NumberField K] in
/-- Evaluating a mapped power series `PowerSeries.map ψ f` through `φ : L →+* ℂ` agrees with
evaluating `f` through `φ.comp ψ`. -/
theorem evalK_map {L : Type*} [Field L] (ψ : K →+* L) (φ : L →+* ℂ) (f : K⟦X⟧) (z : ℂ) :
    evalK φ (PowerSeries.map ψ f) z = evalK (φ.comp ψ) f z := by
  simp [evalK, PowerSeries.coeff_map]

/-- A number field inside `ℂ` containing `φ(K)` and finitely many given algebraic numbers. -/
theorem exists_numberField_containing (φ : K →+* ℂ) (S : Finset ℂ)
    (hS : ∀ x ∈ S, IsAlgebraic ℚ x) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
      ∃ ψ : K →+* L, (∀ x, ((ψ x : L) : ℂ) = φ x) ∧ ∀ x ∈ S, ∃ a : L, (a : ℂ) = x := by
  classical
  let b := Module.finBasis ℚ K
  let T : Finset ℂ := Finset.univ.image (fun i => φ (b i)) ∪ S
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (T : Set ℂ)
  have _ : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have hT_int : ∀ z ∈ (T : Set ℂ), IsIntegral ℚ z := by
    intro z hz
    simp only [T, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range, Finset.mem_coe] at hz
    rcases hz with ⟨i, rfl⟩ | hzS
    · exact ((Algebra.IsAlgebraic.isAlgebraic (b i)).algHom φ.toRatAlgHom).isIntegral
    · exact (hS z hzS).isIntegral
  have _ : Finite (T : Set ℂ) := Finset.finite_toSet T
  have hL_fin : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin hT_int
  have hφ_mem : ∀ x : K, φ x ∈ L := by
    intro x
    rw [← b.sum_repr x, map_sum]
    refine L.sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    refine L.mul_mem ?_ (IntermediateField.subset_adjoin ℚ (T : Set ℂ) ?_)
    · have hrat : φ (algebraMap ℚ K (b.repr x i)) = algebraMap ℚ ℂ (b.repr x i) :=
        φ.toRatAlgHom.commutes (b.repr x i)
      rw [hrat]
      exact L.algebraMap_mem _
    · simp only [T, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range, Finset.mem_coe]
      exact Or.inl ⟨i, rfl⟩
  let ψ : K →+* L :=
    { toFun := fun x => ⟨φ x, hφ_mem x⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ x y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ x y) }
  refine ⟨L, hL_fin, ψ, fun _ => rfl, fun x hx => ?_⟩
  exact ⟨⟨x, IntermediateField.subset_adjoin ℚ (T : Set ℂ) (by simp [T, hx])⟩, rfl⟩

end NumberFieldTheorems

/- ### Commutation of `PowerSeries.map` with `Rform` and `T d/dX` Iterates -/

private lemma map_coe_poly {F L : Type*} [Field F] [Field L] (ψ : F →+* L) (p : F[X]) :
    PowerSeries.map ψ (p : F⟦X⟧) = ((p.map ψ : L[X]) : L⟦X⟧) := by
  ext n
  simp [PowerSeries.coeff_map]

private lemma map_derivative {F L : Type*} [Field F] [Field L] (ψ : F →+* L) (g : F⟦X⟧) :
    PowerSeries.map ψ (PowerSeries.derivative g) =
      PowerSeries.derivative (PowerSeries.map ψ g) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

/-- `PowerSeries.map` commutes with `Rform`. -/
theorem map_Rform {F L : Type*} [Field F] [Field L] (ψ : F →+* L) {m : ℕ} (f : Fin m → F⟦X⟧)
    (P : Fin m → F[X]) :
    PowerSeries.map ψ (Rform f P) =
      Rform (fun j => PowerSeries.map ψ (f j)) (fun j => (P j).map ψ) := by
  unfold Rform
  simp only [map_sum, map_mul, map_coe_poly]

/-- `PowerSeries.map` commutes with the iterates of `T d/dX`. -/
theorem map_iterate_T_derivative {F L : Type*} [Field F] [Field L] (ψ : F →+* L) (T : F[X])
    (χ : F⟦X⟧) (k : ℕ) :
    PowerSeries.map ψ ((fun g : F⟦X⟧ => (T : F⟦X⟧) * PowerSeries.derivative g)^[k] χ) =
      (fun g : L⟦X⟧ => ((T.map ψ : L[X]) : L⟦X⟧) * PowerSeries.derivative g)^[k]
        (PowerSeries.map ψ χ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_mul, map_coe_poly,
        map_derivative, ih]

end

end PiTower.Staging.W35E3NfMonomialAndBaseChange
