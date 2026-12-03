import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-
# Wave 38 leaf B6: homogeneous monomials of exact degree `N` solve a system with the same `T`

For power series `f_1, ..., f_r` over a field `F` with `T f' = A f`, the monomials
`∏ i, f_i ^ v_i` with `∑ i, v_i = N` satisfy `T m' = A_N m` for a polynomial matrix `A_N`
with the SAME `T`. The proof is a port of `monomial_system_field`
(`PiTower.Verified.Round8NfMonomialAndBaseChange`) to the exact-degree index set: without the
inhomogeneous term `b`, every exponent shift `v ↦ v - e_i + e_j` keeps the total degree.
-/

namespace PiTower.Staging.W38B6HomogeneousMonomialSystem

noncomputable section

open scoped Polynomial PowerSeries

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

/-- Exponent tuples of exact total degree `N` as tuples with entries in `Fin (N + 1)`. -/
private def expEquivFin (r N : ℕ) :
    {v : Fin r → ℕ // ∑ i, v i = N} ≃ {v : Fin r → Fin (N + 1) // ∑ i, (v i : ℕ) = N} where
  toFun v :=
    ⟨fun i =>
      ⟨v.1 i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans v.2.le)⟩,
      v.2⟩
  invFun v := ⟨fun i => (v.1 i : ℕ), v.2⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)

/-- The shifted exponent `v - e_i + e_j`. -/
private def shiftRaw {r : ℕ} (v : Fin r → ℕ) (i j : Fin r) : Fin r → ℕ :=
  Function.update (Function.update v i (v i - 1)) j (Function.update v i (v i - 1) j + 1)

private lemma sum_update_add_one {r : ℕ} (u : Fin r → ℕ) (j : Fin r) (c : ℕ) :
    ∑ k, Function.update u j c k + u j = ∑ k, u k + c := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update u j c) (Finset.mem_univ j),
    Function.update_self, ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)]
  have hrest :
      ∑ k ∈ Finset.univ.erase j, Function.update u j c k = ∑ k ∈ Finset.univ.erase j, u k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ u
  rw [hrest]
  ring

private lemma sum_shiftRaw {r : ℕ} (v : Fin r → ℕ) (i j : Fin r) (hi : 1 ≤ v i) :
    ∑ k, shiftRaw v i j k = ∑ k, v k := by
  have h1 := sum_update_add_one v i (v i - 1)
  have h2 := sum_update_add_one (Function.update v i (v i - 1)) j
    (Function.update v i (v i - 1) j + 1)
  unfold shiftRaw
  omega

private lemma prod_pow_shiftRaw {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → R)
    (v : Fin r → ℕ) (i j : Fin r) :
    ∏ k, f k ^ shiftRaw v i j k =
      (∏ k ∈ Finset.univ.erase i, f k ^ v k) * f i ^ (v i - 1) * f j := by
  have hdec : ∏ k, f k ^ Function.update v i (v i - 1) k =
      (∏ k ∈ Finset.univ.erase i, f k ^ v k) * f i ^ (v i - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => f k ^ Function.update v i (v i - 1) k)
      (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  set u := Function.update v i (v i - 1) with hu
  rw [← hdec]
  unfold shiftRaw
  rw [← hu, ← Finset.mul_prod_erase Finset.univ (fun k => f k ^ Function.update u j (u j + 1) k)
    (Finset.mem_univ j), Function.update_self, pow_succ]
  have hrest :
      ∏ k ∈ Finset.univ.erase j, f k ^ Function.update u j (u j + 1) k =
        ∏ k ∈ Finset.univ.erase j, f k ^ u k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, mul_right_comm,
    Finset.mul_prod_erase Finset.univ (fun k => f k ^ u k) (Finset.mem_univ j)]

private lemma sum_ite_index {R : Type*} [CommRing R] {r N M : ℕ}
    (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i = N}) (w : Fin r → ℕ) (c : R)
    (g : (Fin r → ℕ) → R) (hw : ∑ i, w i = N ∨ c = 0) :
    ∑ μ' : Fin M, (if w = (e μ').1 then c else 0) * g (e μ').1 = c * g w := by
  classical
  let _ : Fintype {v : Fin r → ℕ // ∑ i, v i = N} := Fintype.ofEquiv _ e
  rcases hw with hw | hc
  · rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (⟨w, hw⟩ : {v : Fin r → ℕ // ∑ i, v i = N})]
    · simp
    · intro s _ hs
      have hne : w ≠ s.1 := fun h => hs (Subtype.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp [hc]

/-- The homogeneous monomials `∏ i, f_i ^ v_i` of exact total degree `∑ i, v_i = N` in
solutions of a homogeneous linear system `T f' = A f` over a field `F` satisfy a closed
homogeneous linear system `T m' = A_N m` with the same polynomial `T`. -/
theorem homogeneous_monomial_system {F : Type*} [Field F] {r : ℕ} (f : Fin r → F⟦X⟧) (T : F[X])
    (A : Matrix (Fin r) (Fin r) F[X])
    (hode : ∀ i, (T : F⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : F⟦X⟧) * f j) (N : ℕ) :
    ∃ (M : ℕ) (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i = N})
      (AN : Matrix (Fin M) (Fin M) F[X]),
      ∀ μ : Fin M, (T : F⟦X⟧) * PowerSeries.derivative (∏ i, f i ^ (e μ).1 i) =
        ∑ μ' : Fin M, (AN μ μ' : F⟦X⟧) * ∏ i, f i ^ (e μ').1 i := by
  classical
  let inst : Fintype {v : Fin r → ℕ // ∑ i, v i = N} := Fintype.ofEquiv _ (expEquivFin r N).symm
  let M := @Fintype.card _ inst
  let e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i = N} := (@Fintype.equivFin _ inst).symm
  let AN : Matrix (Fin M) (Fin M) F[X] := fun μ μ' =>
    ∑ i : Fin r, ∑ j : Fin r,
      if shiftRaw (e μ).1 i j = (e μ').1 then ((e μ).1 i : F[X]) * A i j else 0
  refine ⟨M, e, AN, fun μ => ?_⟩
  set v := (e μ).1
  have hvN : ∑ k, v k = N := (e μ).2
  let ψ : F[X] →+* F⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  have hψ : ∀ p : F[X], ψ p = (p : F⟦X⟧) := fun _ => rfl
  have hrhs : ∑ μ' : Fin M, (AN μ μ' : F⟦X⟧) * ∏ i, f i ^ (e μ').1 i =
      ∑ i : Fin r, ∑ j : Fin r,
        ((v i : F⟦X⟧) * (A i j : F⟦X⟧)) * ∏ k, f k ^ shiftRaw v i j k := by
    calc ∑ μ' : Fin M, (AN μ μ' : F⟦X⟧) * ∏ i, f i ^ (e μ').1 i
        = ∑ μ' : Fin M, ∑ i : Fin r, ∑ j : Fin r,
            (if shiftRaw v i j = (e μ').1 then (v i : F⟦X⟧) * (A i j : F⟦X⟧) else 0) *
              ∏ k, f k ^ (e μ').1 k := by
          refine Finset.sum_congr rfl fun μ' _ => ?_
          rw [← hψ]
          simp only [AN, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [apply_ite ψ, map_mul, map_natCast, map_zero, hψ]
      _ = ∑ i : Fin r, ∑ j : Fin r, ∑ μ' : Fin M,
            (if shiftRaw v i j = (e μ').1 then (v i : F⟦X⟧) * (A i j : F⟦X⟧) else 0) *
              ∏ k, f k ^ (e μ').1 k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ i : Fin r, ∑ j : Fin r,
            ((v i : F⟦X⟧) * (A i j : F⟦X⟧)) * ∏ k, f k ^ shiftRaw v i j k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          refine sum_ite_index e (shiftRaw v i j) _ (fun w => ∏ k, f k ^ w k) ?_
          by_cases hi : 1 ≤ v i
          · exact Or.inl ((sum_shiftRaw v i j hi).trans hvN)
          · right
            have h0 : v i = 0 := by omega
            simp [h0]
  rw [hrhs, derivation_prod PowerSeries.derivative Finset.univ (fun i => f i ^ v i),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 1 ≤ v i
  · rw [PowerSeries.derivative_pow]
    calc (T : F⟦X⟧) *
          ((∏ k ∈ Finset.univ.erase i, f k ^ v k) *
            ((v i : F⟦X⟧) * f i ^ (v i - 1) * PowerSeries.derivative (f i)))
        = (v i : F⟦X⟧) * ((∏ k ∈ Finset.univ.erase i, f k ^ v k) * f i ^ (v i - 1)) *
            ((T : F⟦X⟧) * PowerSeries.derivative (f i)) := by ring
      _ = ∑ j : Fin r, ((v i : F⟦X⟧) * (A i j : F⟦X⟧)) *
            ((∏ k ∈ Finset.univ.erase i, f k ^ v k) * f i ^ (v i - 1) * f j) := by
          rw [hode i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ j : Fin r, ((v i : F⟦X⟧) * (A i j : F⟦X⟧)) * ∏ k, f k ^ shiftRaw v i j k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [prod_pow_shiftRaw f v i j]
  · have h0 : v i = 0 := by omega
    simp [h0]

end

end PiTower.Staging.W38B6HomogeneousMonomialSystem
