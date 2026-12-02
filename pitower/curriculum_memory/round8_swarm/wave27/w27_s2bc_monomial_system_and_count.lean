import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
# Monomial Differential System, Base Change, and Monomial Count (Nodes S2b, S2c, S4c)

Staging module for Strike 3 (Siegel-Shidlovskii 1959):
- `Rform`: polynomial linear form in formal power series.
- `linear_independence_base_change`: base change of `ℚ[X]`-linear independence to `ℂ[X]`.
- `monomial_system`: closed first-order differential system for monomials of total degree `≤ N`.
- `nat_card_monomials_le` and `card_exponent_sum_le`: exact count `(N + r).choose r`.
- `monomial_count` and `o3_monomial_count_sharp_at_N_sub_one`: Siegel-Shidlovskii counting
  inequality and its sharpness control.
-/

namespace PiTower.Staging.W27S2BCMonomialSystemAndCount

noncomputable section

open scoped Polynomial PowerSeries

/-- The linear form `R(P) = ∑ P_j f_j`, a power series at `0`. -/
def Rform {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (P : Fin m → K[X]) : K⟦X⟧ :=
  ∑ j, (P j : K⟦X⟧) * f j

/- ### Node S2c: Base change from `ℚ` to `ℂ` -/

private def applyLinearPoly (φ : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) : ℚ[X] :=
  ∑ d ∈ p.support, Polynomial.monomial d (φ (p.coeff d))

private lemma coeff_applyLinearPoly (φ : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) (k : ℕ) :
    (applyLinearPoly φ p).coeff k = φ (p.coeff k) := by
  unfold applyLinearPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at hk
    rw [hk, map_zero]

private lemma linearMap_mul_algebraMap (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (q : ℚ) :
    φ (c * algebraMap ℚ ℂ q) = φ c * q := by
  rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma coeff_Rform_applyLinearPoly {m : ℕ} (φ : ℂ →ₗ[ℚ] ℚ)
    (f : Fin m → ℚ⟦X⟧) (g : Fin m → ℂ[X]) (n : ℕ) :
    PowerSeries.coeff n (Rform f fun j => applyLinearPoly φ (g j)) =
      φ (PowerSeries.coeff n (Rform (fun j => (f j).map (algebraMap ℚ ℂ)) g)) := by
  unfold Rform
  simp only [map_sum, PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_map,
    coeff_applyLinearPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun ab _ => ?_
  exact (linearMap_mul_algebraMap φ ((g j).coeff ab.1) (PowerSeries.coeff ab.2 (f j))).symm

/-- Linear independence over `ℚ[X]` of formal power series in `ℚ⟦X⟧` lifts to linear
independence over `ℂ[X]` after mapping coefficients along `algebraMap ℚ ℂ`. -/
theorem linear_independence_base_change {m : ℕ} (f : Fin m → ℚ⟦X⟧)
    (hli : ∀ g : Fin m → ℚ[X], Rform f g = 0 → g = 0) :
    ∀ g : Fin m → ℂ[X], Rform (fun j => (f j).map (algebraMap ℚ ℂ)) g = 0 → g = 0 := by
  intro g hR
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  have hcoord : ∀ i, ∀ j, ∀ k, b.coord i ((g j).coeff k) = 0 := by
    intro i j k
    have hRi : Rform f (fun l => applyLinearPoly (b.coord i) (g l)) = 0 := by
      ext n
      rw [coeff_Rform_applyLinearPoly, hR, map_zero, map_zero, map_zero]
    have hgi := hli _ hRi
    have h0 : (applyLinearPoly (b.coord i) (g j)).coeff k = 0 := by
      rw [congr_fun hgi j]
      simp
    rwa [coeff_applyLinearPoly] at h0
  funext j
  ext k
  exact (b.forall_coord_eq_zero_iff).mp fun i => hcoord i j k

/- ### Node S2b: Monomial differential system and exponent count -/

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

private lemma finiteExp (r N : ℕ) : Finite {v : Fin r → ℕ // ∑ i, v i ≤ N} :=
  Finite.of_equiv _ (expEquivFin r N).symm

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

private lemma prod_pow_decExp {r N : ℕ} (f : Fin r → ℚ⟦X⟧)
    (v : {v : Fin r → ℕ // ∑ i, v i ≤ N}) (i : Fin r) (hi : 1 ≤ v.1 i) :
    ∏ k, f k ^ (decExp v i hi).1 k =
      (∏ k ∈ Finset.univ.erase i, f k ^ v.1 k) * f i ^ (v.1 i - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun k => f k ^ (decExp v i hi).1 k) (Finset.mem_univ i)]
  dsimp only [decExp]
  rw [Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private lemma prod_pow_shiftExp {r N : ℕ} (f : Fin r → ℚ⟦X⟧)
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

private lemma coe_ite_zero (P : Prop) [Decidable P] (p : ℚ[X]) :
    ((if P then p else 0 : ℚ[X]) : ℚ⟦X⟧) = if P then (p : ℚ⟦X⟧) else 0 := by
  split_ifs <;> simp

private lemma coe_sum_fin {ι : Type*} (s : Finset ι) (g : ι → ℚ[X]) :
    ((∑ i ∈ s, g i : ℚ[X]) : ℚ⟦X⟧) = ∑ i ∈ s, (g i : ℚ⟦X⟧) :=
  map_sum Polynomial.coeToPowerSeries.ringHom g s

/-- Closed first-order differential system for all monomials `∏ i, f_i ^ v_i` of total
degree `∑ i, v_i ≤ N` induced by a linear ODE system `T f' = b + A f`. -/
theorem monomial_system {r : ℕ} (f : Fin r → ℚ⟦X⟧) (T : ℚ[X])
    (A : Matrix (Fin r) (Fin r) ℚ[X]) (b : Fin r → ℚ[X])
    (hode : ∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : ℚ⟦X⟧) + ∑ j, (A i j : ℚ⟦X⟧) * f j) (N : ℕ) :
    ∃ (M : ℕ) (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N})
      (AN : Matrix (Fin M) (Fin M) ℚ[X]),
      ∀ μ : Fin M, (T : ℚ⟦X⟧) * PowerSeries.derivative (∏ i, f i ^ (e μ).1 i) =
        ∑ μ' : Fin M, (AN μ μ' : ℚ⟦X⟧) * ∏ i, f i ^ (e μ').1 i := by
  let inst : Fintype {v : Fin r → ℕ // ∑ i, v i ≤ N} := Fintype.ofEquiv _ (expEquivFin r N).symm
  let M := @Fintype.card _ inst
  let e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N} := (@Fintype.equivFin _ inst).symm
  let AN : Matrix (Fin M) (Fin M) ℚ[X] := fun μ μ' =>
    ∑ i : Fin r,
      if hi : 1 ≤ (e μ).1 i then
        (if e.symm (decExp (e μ) i hi) = μ' then ((e μ).1 i : ℚ[X]) * b i else 0) +
        ∑ j : Fin r,
          if e.symm (shiftExp (e μ) i j hi) = μ' then ((e μ).1 i : ℚ[X]) * A i j else 0
      else 0
  refine ⟨M, e, AN, fun μ => ?_⟩
  rw [derivation_prod PowerSeries.derivative Finset.univ (fun i => f i ^ (e μ).1 i),
    Finset.mul_sum]
  have hrhs :
      ∑ μ' : Fin M, (AN μ μ' : ℚ⟦X⟧) * ∏ i, f i ^ (e μ').1 i =
        ∑ i : Fin r,
          if hi : 1 ≤ (e μ).1 i then
            (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) *
              ((b i : ℚ⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k +
                ∑ j : Fin r, (A i j : ℚ⟦X⟧) * ∏ k, f k ^ (shiftExp (e μ) i j hi).1 k)
          else 0 := by
    calc
      ∑ μ' : Fin M, (AN μ μ' : ℚ⟦X⟧) * ∏ i, f i ^ (e μ').1 i
          = ∑ μ' : Fin M, ∑ i : Fin r,
              ((if hi : 1 ≤ (e μ).1 i then
                (if e.symm (decExp (e μ) i hi) = μ' then
                  (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) * (b i : ℚ⟦X⟧) else 0) +
                ∑ j : Fin r,
                  if e.symm (shiftExp (e μ) i j hi) = μ' then
                    (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) * (A i j : ℚ⟦X⟧) else 0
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
                  (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) * (b i : ℚ⟦X⟧) else 0) +
                ∑ j : Fin r,
                  if e.symm (shiftExp (e μ) i j hi) = μ' then
                    (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) * (A i j : ℚ⟦X⟧) else 0
                else 0) * ∏ k, f k ^ (e μ').1 k) := Finset.sum_comm
      _ = ∑ i : Fin r,
            if hi : 1 ≤ (e μ).1 i then
              (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) *
                ((b i : ℚ⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k +
                  ∑ j : Fin r, (A i j : ℚ⟦X⟧) * ∏ k, f k ^ (shiftExp (e μ) i j hi).1 k)
            else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : 1 ≤ (e μ).1 i
          · simp only [hi, dite_true, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
            have hdec :
                ∑ μ' : Fin M,
                  (if e.symm (decExp (e μ) i hi) = μ' then
                    (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) * (b i : ℚ⟦X⟧) else 0) *
                      ∏ k, f k ^ (e μ').1 k =
                  (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) *
                    ((b i : ℚ⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k) := by
              simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
                e.apply_symm_apply, mul_assoc]
            have hshift :
                ∑ μ' : Fin M, ∑ j : Fin r,
                  (if e.symm (shiftExp (e μ) i j hi) = μ' then
                    (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) * (A i j : ℚ⟦X⟧) else 0) *
                      ∏ k, f k ^ (e μ').1 k =
                  (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) *
                    ∑ j : Fin r, (A i j : ℚ⟦X⟧) * ∏ k, f k ^ (shiftExp (e μ) i j hi).1 k := by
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
    have hnat : (((e μ).1 i : ℚ[X]) : ℚ⟦X⟧) = ((e μ).1 i : ℚ⟦X⟧) :=
      map_natCast Polynomial.coeToPowerSeries.ringHom ((e μ).1 i)
    rw [hnat]
    calc
      (T : ℚ⟦X⟧) *
          ((∏ k ∈ Finset.univ.erase i, f k ^ (e μ).1 k) *
            (((e μ).1 i : ℚ⟦X⟧) * f i ^ ((e μ).1 i - 1) * PowerSeries.derivative (f i)))
          = ((e μ).1 i : ℚ⟦X⟧) *
              ((∏ k ∈ Finset.univ.erase i, f k ^ (e μ).1 k) * f i ^ ((e μ).1 i - 1)) *
              ((T : ℚ⟦X⟧) * PowerSeries.derivative (f i)) := by ring
      _ = ((e μ).1 i : ℚ⟦X⟧) * (∏ k, f k ^ (decExp (e μ) i hi).1 k) *
              ((b i : ℚ⟦X⟧) + ∑ j, (A i j : ℚ⟦X⟧) * f j) := by
          rw [← prod_pow_decExp f (e μ) i hi, hode i]
      _ = ((e μ).1 i : ℚ⟦X⟧) *
              ((b i : ℚ⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k +
                ∑ j : Fin r, (A i j : ℚ⟦X⟧) *
                  ((∏ k, f k ^ (decExp (e μ) i hi).1 k) * f j)) := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ((e μ).1 i : ℚ⟦X⟧) *
              ((b i : ℚ⟦X⟧) * ∏ k, f k ^ (decExp (e μ) i hi).1 k +
                ∑ j : Fin r, (A i j : ℚ⟦X⟧) * ∏ k, f k ^ (shiftExp (e μ) i j hi).1 k) := by
          congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [prod_pow_shiftExp]
  · have hzero : (e μ).1 i = 0 := by omega
    simp only [hi, dite_false]
    rw [hzero]
    simp

private lemma sum_range_add_choose (r N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k + r).choose r = (N + (r + 1)).choose (r + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : N + 1 + r = N + r + 1 := by omega
      have h2 : N + (r + 1) = N + r + 1 := by omega
      have h3 : N + 1 + (r + 1) = N + r + 1 + 1 := by omega
      rw [h1, h2, h3, add_comm ((N + r + 1).choose (r + 1)) ((N + r + 1).choose r)]
      exact (Nat.choose_succ_succ (N + r + 1) r).symm

private def expSuccEquiv (r N : ℕ) :
    {v : Fin (r + 1) → ℕ // ∑ i, v i ≤ N} ≃
      Σ k : Fin (N + 1), {w : Fin r → ℕ // ∑ i, w i ≤ N - k.1} where
  toFun v :=
    ⟨⟨v.1 0, by
      have hv := v.2
      rw [Fin.sum_univ_succ] at hv
      omega⟩,
      ⟨fun i => v.1 i.succ, by
        dsimp only
        have hv := v.2
        rw [Fin.sum_univ_succ] at hv
        omega⟩⟩
  invFun kw :=
    let w : Fin (r + 1) → ℕ := Fin.cons (α := fun _ => ℕ) kw.1.1 kw.2.1
    ⟨w, by
      rw [Fin.sum_univ_succ]
      have h0 : w 0 = kw.1.1 := Fin.cons_zero (α := fun _ => ℕ) _ _
      have hrest : ∑ i : Fin r, w i.succ = ∑ i : Fin r, kw.2.1 i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Fin.cons_succ (α := fun _ => ℕ) kw.1.1 kw.2.1 i
      have := kw.1.2
      have hw := kw.2.2
      rw [h0, hrest]
      omega⟩
  left_inv v := Subtype.ext (Fin.cons_self_tail v.1)
  right_inv kw := by
    rcases kw with ⟨⟨k, hk⟩, ⟨w, hw⟩⟩
    apply Sigma.ext
    · exact Fin.ext (Fin.cons_zero (α := fun _ => ℕ) k w)
    · refine (Subtype.heq_iff_coe_eq fun u => ?_).mpr ?_
      · dsimp only
        rw [Fin.cons_zero (α := fun _ => ℕ) k w]
      · funext i
        exact Fin.cons_succ (α := fun _ => ℕ) k w i

/-- Exact count of non-negative `r`-tuples summing to at most `N`. -/
theorem nat_card_monomials_le (r N : ℕ) :
    Nat.card {v : Fin r → ℕ // ∑ i, v i ≤ N} = (N + r).choose r := by
  induction r generalizing N with
  | zero =>
      have heq : {v : Fin 0 → ℕ // ∑ i, v i ≤ N} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨Fin.elim0, by simp⟩
          left_inv := fun v => Subtype.ext (funext fun i => Fin.elim0 i)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq, Nat.card_unique]
      simp
  | succ r ih =>
      let _ (k : Fin (N + 1)) : Finite {w : Fin r → ℕ // ∑ i, w i ≤ N - k.1} :=
        finiteExp r (N - k.1)
      rw [Nat.card_congr (expSuccEquiv r N), Nat.card_sigma]
      have hterm :
          ∑ k : Fin (N + 1), Nat.card {w : Fin r → ℕ // ∑ i, w i ≤ N - k.1} =
            ∑ k : Fin (N + 1), (N - k.1 + r).choose r := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact ih (N - k.1)
      rw [hterm]
      have hrev :
          ∑ k : Fin (N + 1), (N - k.1 + r).choose r =
            ∑ k : Fin (N + 1), (k.1 + r).choose r := by
        refine (Finset.sum_congr rfl fun k _ => ?_).trans
          (Equiv.sum_comp Fin.revPerm (fun k : Fin (N + 1) => (k.1 + r).choose r))
        have hk : (Fin.revPerm k : ℕ) = N - k.1 := by
          rw [Fin.revPerm_apply, Fin.val_rev]
          omega
        rw [hk]
      rw [hrev, Fin.sum_univ_eq_sum_range (fun k => (k + r).choose r) (N + 1)]
      exact sum_range_add_choose r N

/-- Exact cardinality of the filtered `Fin (N + 1)` exponent tuples with sum at most `N`. -/
theorem card_exponent_sum_le (r N : ℕ) :
    (Finset.univ.filter fun v : Fin r → Fin (N + 1) => ∑ i, (v i : ℕ) ≤ N).card =
      (N + r).choose r := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (expEquivFin r N).symm]
  exact nat_card_monomials_le r N

/- ### Node S4c: Monomial counting inequality and O3 sharpness control -/

private lemma choose_add_mul_factorial (m : ℕ) :
    ∀ r : ℕ, (m + r).choose r * r.factorial = ∏ j ∈ Finset.range r, (m + 1 + j)
  | 0 => by simp
  | r + 1 => by
      have ih := choose_add_mul_factorial m r
      rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
      have hch := Nat.add_one_mul_choose_eq (m + r) r
      have h1 : m + (r + 1) = m + r + 1 := by omega
      rw [h1]
      calc
        (m + r + 1).choose (r + 1) * ((r + 1) * r.factorial)
            = ((m + r + 1).choose (r + 1) * (r + 1)) * r.factorial := by ring
        _ = ((m + r + 1) * (m + r).choose r) * r.factorial := by rw [← hch]
        _ = (m + r).choose r * r.factorial * (m + 1 + r) := by ring

private lemma pow_add_le_pow_add_mul (a D : ℕ) :
    ∀ r : ℕ, (a + D) ^ (r + 1) ≤ a ^ (r + 1) + (r + 1) * D * (a + D) ^ r
  | 0 => by simp
  | r + 1 => by
      have ih := pow_add_le_pow_add_mul a D r
      have hmul : a * (a + D) ^ r ≤ (a + D) * (a + D) ^ r :=
        Nat.mul_le_mul_right _ (Nat.le_add_right a D)
      have hpow : (a + D) * (a + D) ^ r = (a + D) ^ (r + 1) := by ring
      calc
        (a + D) ^ (r + 1 + 1)
            = a * (a + D) ^ (r + 1) + D * (a + D) ^ (r + 1) := by ring
        _ ≤ a * (a ^ (r + 1) + (r + 1) * D * (a + D) ^ r) + D * (a + D) ^ (r + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left a ih) _
        _ = a ^ (r + 1 + 1) + (r + 1) * D * (a * (a + D) ^ r) + D * (a + D) ^ (r + 1) := by
            ring
        _ ≤ a ^ (r + 1 + 1) + (r + 1) * D * ((a + D) * (a + D) ^ r) +
              D * (a + D) ^ (r + 1) := by
            gcongr
        _ = a ^ (r + 1 + 1) + (r + 1 + 1) * D * (a + D) ^ (r + 1) := by
            rw [hpow]
            ring

/-- Siegel-Shidlovskii monomial count estimate: for `N = d * D * r` with `r, D, d ≥ 1`,
`d` times the number of monomials dropped by lowering degree by `D` is strictly smaller than
the total number of monomials of degree `≤ N`. -/
theorem monomial_count (r D d : ℕ) (hr : 1 ≤ r) (hD : 1 ≤ D) (hd : 1 ≤ d) :
    d * ((d * D * r + r).choose r - (d * D * r - D + r).choose r) < (d * D * r + r).choose r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  set N := d * D * (r' + 1)
  have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos hd hD) (Nat.succ_pos r')
  have hDN : D ≤ N := by
    calc
      D = 1 * D * 1 := by ring
      _ ≤ d * D * (r' + 1) := by gcongr
  set a := N - D + 1
  have haD : a + D = N + 1 := by omega
  have hpow := pow_add_le_pow_add_mul a D r'
  rw [haD] at hpow
  have hpow_d : d * (N + 1) ^ (r' + 1) ≤ d * a ^ (r' + 1) + N * (N + 1) ^ r' := by
    calc
      d * (N + 1) ^ (r' + 1)
          ≤ d * (a ^ (r' + 1) + (r' + 1) * D * (N + 1) ^ r') := Nat.mul_le_mul_left d hpow
      _ = d * a ^ (r' + 1) + N * (N + 1) ^ r' := by
          dsimp [N]
          ring
  have hpow_pos : 0 < (N + 1) ^ r' := pow_pos (Nat.lt_succ_of_lt hNpos) r'
  have hNlt : N * (N + 1) ^ r' < (N + 1) * (N + 1) ^ r' :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self N) hpow_pos
  have hbern : d * (N + 1) ^ (r' + 1) < d * a ^ (r' + 1) + (N + 1) ^ (r' + 1) := by
    have hpow_succ : (N + 1) * (N + 1) ^ r' = (N + 1) ^ (r' + 1) := by ring
    omega
  let P := ∏ j ∈ Finset.range (r' + 1), (N + 1 + j)
  let Q := ∏ j ∈ Finset.range (r' + 1), (a + j)
  have hPpos : 0 < P := Finset.prod_pos fun j _ => Nat.add_pos_left (Nat.succ_pos N) j
  have hprod_le : a ^ (r' + 1) * P ≤ (N + 1) ^ (r' + 1) * Q := by
    have ha_prod : a ^ (r' + 1) = ∏ _j ∈ Finset.range (r' + 1), a := by
      simp [Finset.prod_const, Finset.card_range]
    have hN_prod : (N + 1) ^ (r' + 1) = ∏ _j ∈ Finset.range (r' + 1), (N + 1) := by
      simp [Finset.prod_const, Finset.card_range]
    rw [ha_prod, hN_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j _ => ?_
    have : a ≤ N + 1 := by omega
    nlinarith
  have hPQ : d * P < d * Q + P := by
    have h1 : (d * (N + 1) ^ (r' + 1)) * P < (d * a ^ (r' + 1) + (N + 1) ^ (r' + 1)) * P :=
      Nat.mul_lt_mul_of_pos_right hbern hPpos
    have h2 :
        (d * a ^ (r' + 1) + (N + 1) ^ (r' + 1)) * P ≤
          (N + 1) ^ (r' + 1) * (d * Q + P) := by
      calc
        (d * a ^ (r' + 1) + (N + 1) ^ (r' + 1)) * P
            = d * (a ^ (r' + 1) * P) + (N + 1) ^ (r' + 1) * P := by ring
        _ ≤ d * ((N + 1) ^ (r' + 1) * Q) + (N + 1) ^ (r' + 1) * P :=
            Nat.add_le_add_right (Nat.mul_le_mul_left d hprod_le) _
        _ = (N + 1) ^ (r' + 1) * (d * Q + P) := by ring
    have h3 : (N + 1) ^ (r' + 1) * (d * P) < (N + 1) ^ (r' + 1) * (d * Q + P) := by
      calc
        (N + 1) ^ (r' + 1) * (d * P) = (d * (N + 1) ^ (r' + 1)) * P := by ring
        _ < (d * a ^ (r' + 1) + (N + 1) ^ (r' + 1)) * P := h1
        _ ≤ (N + 1) ^ (r' + 1) * (d * Q + P) := h2
    exact Nat.lt_of_mul_lt_mul_left h3
  have hPeq : (N + (r' + 1)).choose (r' + 1) * (r' + 1).factorial = P :=
    choose_add_mul_factorial N (r' + 1)
  have hQeq : (N - D + (r' + 1)).choose (r' + 1) * (r' + 1).factorial = Q := by
    simpa [a] using choose_add_mul_factorial (N - D) (r' + 1)
  have hAB_fac :
      (d * (N + (r' + 1)).choose (r' + 1)) * (r' + 1).factorial <
        (d * (N - D + (r' + 1)).choose (r' + 1) + (N + (r' + 1)).choose (r' + 1)) *
          (r' + 1).factorial := by
    calc
      (d * (N + (r' + 1)).choose (r' + 1)) * (r' + 1).factorial
          = d * ((N + (r' + 1)).choose (r' + 1) * (r' + 1).factorial) := by ring
      _ = d * P := by rw [hPeq]
      _ < d * Q + P := hPQ
      _ = d * ((N - D + (r' + 1)).choose (r' + 1) * (r' + 1).factorial) +
            (N + (r' + 1)).choose (r' + 1) * (r' + 1).factorial := by rw [hQeq, hPeq]
      _ = (d * (N - D + (r' + 1)).choose (r' + 1) + (N + (r' + 1)).choose (r' + 1)) *
            (r' + 1).factorial := by ring
  have hAB :
      d * (N + (r' + 1)).choose (r' + 1) <
        d * (N - D + (r' + 1)).choose (r' + 1) + (N + (r' + 1)).choose (r' + 1) :=
    Nat.lt_of_mul_lt_mul_right hAB_fac
  have hBA : (N - D + (r' + 1)).choose (r' + 1) ≤ (N + (r' + 1)).choose (r' + 1) :=
    Nat.choose_le_choose (r' + 1) (by omega)
  have hmul_le :
      d * (N - D + (r' + 1)).choose (r' + 1) ≤ d * (N + (r' + 1)).choose (r' + 1) :=
    Nat.mul_le_mul_left d hBA
  simp only [Nat.succ_eq_add_one]
  change d * ((N + (r' + 1)).choose (r' + 1) - (N - D + (r' + 1)).choose (r' + 1)) <
    (N + (r' + 1)).choose (r' + 1)
  rw [Nat.mul_sub]
  omega

/-- O3 sharpness control: replacing `N = d * D * r = 2` by `N - 1 = 1` at `r = 1, D = 1, d = 2`
violates the monomial counting inequality. -/
theorem o3_monomial_count_sharp_at_N_sub_one :
    ¬ (2 * ((1 + 1).choose 1 - (1 - 1 + 1).choose 1) < (1 + 1).choose 1) := by
  decide

end

end PiTower.Staging.W27S2BCMonomialSystemAndCount
