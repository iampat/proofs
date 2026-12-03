import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
# Wave 30 Leaves B3 and B7: Pure-Polynomial Partial Fractions and Local-Series Symmetry

Self-contained staging formalization for Strike 4A (Ball-Rivoal):
- `localDen`: the local denominator at pole `-k` in the shifted variable `u = t + k`.
- `partial_fractions_of_local_series` (Leaf B3): partial fraction expansion over `ℝ`
  and vanishing of the residue sum when `deg P + 1 < a * (n + 1)`, proved purely via
  polynomial divisibility and degree bounds without `RatFunc`.
- `local_series_symmetry` (Leaf B7): sign symmetry `coeff m T' = (-1)^(n * a + m) * coeff m T`
  relating local series at `-k` and `-(n - k)` when `P(-X - n) = P`.
- `o3_local_series_sign`: O3 control showing that `(-1)^(n * a + m)` is strictly necessary
  already at `n = 1, a = 1, k = 0, P = 1, m = 0`.
-/

namespace PiTower.Staging.W30B37PartialFractionsAndSymmetry

open scoped BigOperators

/-- The local denominator at the pole `-k`, in the variable `u = t + k`. -/
noncomputable def localDen (n k : ℕ) : Polynomial ℚ :=
  ∏ i ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C ((i : ℚ) - k))

private noncomputable def truncPoly (a : ℕ) (f : PowerSeries ℚ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range a, Polynomial.C (PowerSeries.coeff m f) * Polynomial.X ^ m

private noncomputable def shiftDen (n k : ℕ) : Polynomial ℚ :=
  ∏ i ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (i : ℚ))

private noncomputable def fullDen (n a : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C (j : ℚ)) ^ a

private lemma coeff_truncPoly (a : ℕ) (f : PowerSeries ℚ) (m : ℕ) :
    (truncPoly a f).coeff m = if m < a then PowerSeries.coeff m f else 0 := by
  unfold truncPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    eq_comm (a := m)]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]

private lemma natDegree_truncPoly_le (a : ℕ) (f : PowerSeries ℚ) :
    (truncPoly a f).natDegree ≤ a - 1 := by
  unfold truncPoly
  refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range a) _ fun m hm => ?_
  rw [Finset.mem_range] at hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ m).trans (Nat.le_pred_of_lt hm)

private lemma localDen_monic (n k : ℕ) : (localDen n k).Monic := by
  unfold localDen
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

private lemma shiftDen_monic (n k : ℕ) : (shiftDen n k).Monic := by
  unfold shiftDen
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

private lemma shiftDen_natDegree (n k : ℕ) (hk : k ≤ n) : (shiftDen n k).natDegree = n := by
  unfold shiftDen
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), Finset.card_range]
  omega

private lemma fullDen_natDegree (n a : ℕ) : (fullDen n a).natDegree = a * (n + 1) := by
  unfold fullDen
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_add_C _).pow a]
  simp only [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C _),
    Polynomial.natDegree_X_add_C, mul_one, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private lemma localDen_comp_X_add_C (n k : ℕ) :
    (localDen n k).comp (Polynomial.X + Polynomial.C (k : ℚ)) = shiftDen n k := by
  unfold localDen shiftDen
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← map_add]
  ring_nf

private lemma X_pow_dvd_truncPoly_mul_sub (n a k : ℕ) (P : Polynomial ℚ) (f : PowerSeries ℚ)
    (hf : f * ((localDen n k ^ a : Polynomial ℚ) : PowerSeries ℚ) =
      ((P.comp (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) :
    Polynomial.X ^ a ∣ truncPoly a f * localDen n k ^ a - P.comp (Polynomial.X - Polynomial.C (k : ℚ)) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub, sub_eq_zero, Polynomial.coeff_mul]
  have h1 : ∑ x ∈ Finset.antidiagonal m, (truncPoly a f).coeff x.1 * (localDen n k ^ a).coeff x.2 =
      ∑ x ∈ Finset.antidiagonal m, PowerSeries.coeff x.1 f * (localDen n k ^ a).coeff x.2 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hx1 : x.1 < a := by omega
    simp [coeff_truncPoly, hx1]
  rw [h1]
  have h2 : ∑ x ∈ Finset.antidiagonal m, PowerSeries.coeff x.1 f * (localDen n k ^ a).coeff x.2 =
      PowerSeries.coeff m (f * ((localDen n k ^ a : Polynomial ℚ) : PowerSeries ℚ)) := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_coe]
  rw [h2, hf, Polynomial.coeff_coe]

private lemma isCoprime_X_add_C_nat {i j : ℕ} (hij : i ≠ j) :
    IsCoprime (Polynomial.X + Polynomial.C (i : ℚ)) (Polynomial.X + Polynomial.C (j : ℚ)) := by
  have hsub : (i : ℚ) - (j : ℚ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij)
  refine ⟨Polynomial.C (((i : ℚ) - (j : ℚ))⁻¹), -Polynomial.C (((i : ℚ) - (j : ℚ))⁻¹), ?_⟩
  have h1 : Polynomial.C (((i : ℚ) - (j : ℚ))⁻¹) * (Polynomial.X + Polynomial.C (i : ℚ)) +
      -Polynomial.C (((i : ℚ) - (j : ℚ))⁻¹) * (Polynomial.X + Polynomial.C (j : ℚ)) =
      Polynomial.C (((i : ℚ) - (j : ℚ))⁻¹ * ((i : ℚ) - (j : ℚ))) := by
    rw [map_mul, map_sub]
    ring
  rw [h1, inv_mul_cancel₀ hsub, map_one]

private lemma sum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (q : Polynomial ℚ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q :=
  map_sum (Polynomial.compRingHom q) f s

private lemma poly_decomp_eq (n a : ℕ) (P : Polynomial ℚ) (hP : P.natDegree < a * (n + 1))
    (T : ℕ → PowerSeries ℚ)
    (hT : ∀ k ≤ n, T k * ((localDen n k ^ a : Polynomial ℚ) : PowerSeries ℚ) =
      ((P.comp (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) :
    P = ∑ k ∈ Finset.range (n + 1),
      (truncPoly a (T k)).comp (Polynomial.X + Polynomial.C (k : ℚ)) * shiftDen n k ^ a := by
  let term : ℕ → Polynomial ℚ := fun k =>
    (truncPoly a (T k)).comp (Polynomial.X + Polynomial.C (k : ℚ)) * shiftDen n k ^ a
  let R : Polynomial ℚ := P - ∑ k ∈ Finset.range (n + 1), term k
  have h_dvd_R : fullDen n a ∣ R := by
    unfold fullDen
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact (isCoprime_X_add_C_nat hij).pow
    · intro k hk_mem
      have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      obtain ⟨q, hq⟩ := X_pow_dvd_truncPoly_mul_sub n a k P (T k) (hT k hk)
      have h_comp := congrArg (fun p : Polynomial ℚ => p.comp (Polynomial.X + Polynomial.C (k : ℚ))) hq
      have h_lhs : (truncPoly a (T k) * localDen n k ^ a - P.comp (Polynomial.X - Polynomial.C (k : ℚ))).comp
          (Polynomial.X + Polynomial.C (k : ℚ)) = term k - P := by
        rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, localDen_comp_X_add_C,
          Polynomial.comp_assoc]
        have h_cancel : (Polynomial.X - Polynomial.C (k : ℚ)).comp (Polynomial.X + Polynomial.C (k : ℚ)) =
            Polynomial.X := by
          rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
          ring
        rw [h_cancel, Polynomial.comp_X]
      rw [h_lhs, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at h_comp
      have h_k : (Polynomial.X + Polynomial.C (k : ℚ)) ^ a ∣ P - term k := by
        rw [← neg_sub (term k) P, h_comp]
        exact dvd_neg.mpr ⟨_, rfl⟩
      have h_other : (Polynomial.X + Polynomial.C (k : ℚ)) ^ a ∣
          ∑ j ∈ (Finset.range (n + 1)).erase k, term j := by
        refine Finset.dvd_sum fun j hj => ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have h_in : k ∈ (Finset.range (n + 1)).erase j :=
          Finset.mem_erase.mpr ⟨hjk.symm, hk_mem⟩
        have h_lin : Polynomial.X + Polynomial.C (k : ℚ) ∣ shiftDen n j :=
          Finset.dvd_prod_of_mem _ h_in
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h_lin a) _
      have h_R_eq : R = (P - term k) - ∑ j ∈ (Finset.range (n + 1)).erase k, term j := by
        dsimp [R]
        rw [← Finset.add_sum_erase (Finset.range (n + 1)) term hk_mem]
        ring
      rw [h_R_eq]
      exact dvd_sub h_k h_other
  have h_term_deg : ∀ k ∈ Finset.range (n + 1), (term k).natDegree ≤ a * (n + 1) - 1 := by
    intro k hk_mem
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have h1 : ((truncPoly a (T k)).comp (Polynomial.X + Polynomial.C (k : ℚ))).natDegree ≤ a - 1 := by
      refine Polynomial.natDegree_comp_le.trans ?_
      rw [Polynomial.natDegree_X_add_C, mul_one]
      exact natDegree_truncPoly_le a (T k)
    have h2 : (shiftDen n k ^ a).natDegree = a * n := by
      rw [Polynomial.Monic.natDegree_pow (shiftDen_monic n k), shiftDen_natDegree n k hk]
    have ha1 : 1 ≤ a := by
      by_contra ha0
      have ha_zero : a = 0 := by omega
      rw [ha_zero, zero_mul] at hP
      omega
    have h_mul : a * (n + 1) = a * n + a := by ring
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [h2, h_mul]
    omega
  have h_sum_deg : (∑ k ∈ Finset.range (n + 1), term k).natDegree ≤ a * (n + 1) - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ h_term_deg
  have h_R_deg : R.natDegree < (fullDen n a).natDegree := by
    have hP_le : P.natDegree ≤ a * (n + 1) - 1 := by omega
    have hR_le : R.natDegree ≤ a * (n + 1) - 1 :=
      (Polynomial.natDegree_sub_le_iff_left h_sum_deg).mpr hP_le
    rw [fullDen_natDegree]
    omega
  have hR0 : R = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h_dvd_R h_R_deg
  exact sub_eq_zero.mp hR0

private lemma coeff_truncPoly_comp_X_add_C_top (a : ℕ) (ha : 1 ≤ a) (f : PowerSeries ℚ) (c : ℚ) :
    ((truncPoly a f).comp (Polynomial.X + Polynomial.C c)).coeff (a - 1) = PowerSeries.coeff (a - 1) f := by
  unfold truncPoly
  rw [sum_comp, Polynomial.finsetSum_coeff]
  have h_mem : a - 1 ∈ Finset.range a := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (a - 1)]
  · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]
    have h_mon : ((Polynomial.X + Polynomial.C c) ^ (a - 1)).Monic :=
      (Polynomial.monic_X_add_C c).pow (a - 1)
    have h_deg : ((Polynomial.X + Polynomial.C c) ^ (a - 1)).natDegree = a - 1 := by
      rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C c), Polynomial.natDegree_X_add_C,
        mul_one]
    have h_top : ((Polynomial.X + Polynomial.C c) ^ (a - 1)).coeff (a - 1) = 1 := by
      have h_lead := Polynomial.coeff_natDegree (p := (Polynomial.X + Polynomial.C c) ^ (a - 1))
      rw [h_deg, h_mon.leadingCoeff] at h_lead
      exact h_lead
    rw [h_top, mul_one]
  · intro m hm hne
    rw [Finset.mem_range] at hm
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have h_deg_le : (Polynomial.C (PowerSeries.coeff m f) * (Polynomial.X + Polynomial.C c) ^ m).natDegree ≤ m := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C c),
        Polynomial.natDegree_X_add_C, mul_one]
    exact lt_of_le_of_lt h_deg_le (by omega)
  · intro h_abs
    exact (h_abs h_mem).elim

/-- Partial fraction decomposition over `ℝ` and vanishing of the residue sum for a
polynomial numerator `P` of degree strictly below `a * (n + 1)` given its local power
series expansions `T k` at each pole `-k`. -/
theorem partial_fractions_of_local_series (n a : ℕ) (P : Polynomial ℚ)
    (hP : P.natDegree < a * (n + 1)) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ k ≤ n, T k * ((localDen n k ^ a : Polynomial ℚ) : PowerSeries ℚ) =
      ((P.comp (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) :
    (∀ t : ℝ, (∀ j ≤ n, t + (j : ℝ) ≠ 0) →
      (P.map (algebraMap ℚ ℝ)).eval t / ∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ^ a =
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a,
          ((PowerSeries.coeff (a - i) (T k) : ℚ) : ℝ) / (t + (k : ℝ)) ^ i) ∧
    (P.natDegree + 1 < a * (n + 1) →
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (a - 1) (T k) = 0) := by
  have hdecomp := poly_decomp_eq n a P hP T hT
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have ha_zero : a = 0 := by omega
    rw [ha_zero, zero_mul] at hP
    omega
  constructor
  · intro t ht
    let ev : Polynomial ℚ →+* ℝ :=
      (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (algebraMap ℚ ℝ))
    have hev_apply : ∀ q : Polynomial ℚ, ev q = (q.map (algebraMap ℚ ℝ)).eval t := fun _ => rfl
    have hev_lin : ∀ j : ℕ, ev (Polynomial.X + Polynomial.C (j : ℚ)) = t + (j : ℝ) := by
      intro j
      rw [hev_apply, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      simp
    rw [← hev_apply P, hdecomp, map_sum ev, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk_mem => ?_
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    rw [map_mul ev, map_pow ev]
    have hev_shift : ev (shiftDen n k) = ∏ i ∈ (Finset.range (n + 1)).erase k, (t + (i : ℝ)) := by
      unfold shiftDen
      rw [map_prod ev]
      exact Finset.prod_congr rfl fun i _ => hev_lin i
    have h_den_split : ∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ^ a =
        (t + (k : ℝ)) ^ a * ∏ i ∈ (Finset.range (n + 1)).erase k, (t + (i : ℝ)) ^ a :=
      (Finset.mul_prod_erase (Finset.range (n + 1)) (fun j => (t + (j : ℝ)) ^ a) hk_mem).symm
    have h_erase_ne : ∏ i ∈ (Finset.range (n + 1)).erase k, (t + (i : ℝ)) ^ a ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      exact pow_ne_zero a (ht i (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)))
    rw [hev_shift, ← Finset.prod_pow, h_den_split, mul_div_mul_right _ _ h_erase_ne]
    have hev_trunc : ev ((truncPoly a (T k)).comp (Polynomial.X + Polynomial.C (k : ℚ))) =
        ∑ m ∈ Finset.range a, ((PowerSeries.coeff m (T k) : ℚ) : ℝ) * (t + (k : ℝ)) ^ m := by
      rw [hev_apply, Polynomial.map_comp, Polynomial.eval_comp]
      have h_arg : ((Polynomial.X + Polynomial.C (k : ℚ)).map (algebraMap ℚ ℝ)).eval t =
          t + (k : ℝ) := by
        simp
      rw [h_arg]
      let ev2 : Polynomial ℚ →+* ℝ :=
        (Polynomial.evalRingHom (t + (k : ℝ))).comp (Polynomial.mapRingHom (algebraMap ℚ ℝ))
      change ev2 (truncPoly a (T k)) = _
      unfold truncPoly
      rw [map_sum ev2]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [ev2]
    rw [hev_trunc, Finset.sum_div]
    symm
    refine Finset.sum_bij (fun i _ => a - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ h_eq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨a - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have huk : t + (k : ℝ) ≠ 0 := ht k hk
      have h_pow_split : (t + (k : ℝ)) ^ a = (t + (k : ℝ)) ^ i * (t + (k : ℝ)) ^ (a - i) := by
        conv_lhs => rw [← Nat.add_sub_of_le hi.2, pow_add]
      rw [h_pow_split, mul_div_mul_right _ _ (pow_ne_zero (a - i) huk)]
  · intro hP1
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff (a * (n + 1) - 1)) hdecomp
    have h_lhs : P.coeff (a * (n + 1) - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h_lhs, Polynomial.finsetSum_coeff] at hcoeff
    have h_rhs : ∑ k ∈ Finset.range (n + 1),
        ((truncPoly a (T k)).comp (Polynomial.X + Polynomial.C (k : ℚ)) * shiftDen n k ^ a).coeff
          (a * (n + 1) - 1) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (a - 1) (T k) := by
      refine Finset.sum_congr rfl fun k hk_mem => ?_
      have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      have h_idx : a * (n + 1) - 1 = (a - 1) + a * n := by
        have h_mul : a * (n + 1) = a + a * n := by ring
        omega
      have h_deg1 : ((truncPoly a (T k)).comp (Polynomial.X + Polynomial.C (k : ℚ))).natDegree ≤ a - 1 := by
        refine Polynomial.natDegree_comp_le.trans ?_
        rw [Polynomial.natDegree_X_add_C, mul_one]
        exact natDegree_truncPoly_le a (T k)
      have h_mon : (shiftDen n k ^ a).Monic := (shiftDen_monic n k).pow a
      have h_deg2 : (shiftDen n k ^ a).natDegree = a * n := by
        rw [Polynomial.Monic.natDegree_pow (shiftDen_monic n k), shiftDen_natDegree n k hk]
      rw [h_idx, Polynomial.coeff_mul_add_eq_of_natDegree_le h_deg1 (le_of_eq h_deg2),
        coeff_truncPoly_comp_X_add_C_top a ha1 (T k) (k : ℚ)]
      have h_top2 : (shiftDen n k ^ a).coeff (a * n) = 1 := by
        have h_lead := Polynomial.coeff_natDegree (p := shiftDen n k ^ a)
        rw [h_deg2, h_mon.leadingCoeff] at h_lead
        exact h_lead
      rw [h_top2, mul_one]
    rw [h_rhs] at hcoeff
    exact hcoeff.symm

private noncomputable def negX : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun f := PowerSeries.mk fun m => (-1 : ℚ) ^ m * PowerSeries.coeff m f
  map_one' := by
    ext m
    cases m with
    | zero => simp
    | succ m => simp
  map_mul' f g := by
    ext m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring
  map_zero' := by
    ext m
    simp
  map_add' f g := by
    ext m
    simp [mul_add]

private lemma negX_coe_poly (p : Polynomial ℚ) :
    negX (p : PowerSeries ℚ) = ((p.comp (-Polynomial.X) : Polynomial ℚ) : PowerSeries ℚ) := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    ext m
    cases m with
    | zero => simp [negX]
    | succ m => simp [negX]
  · intro p q ihp ihq
    rw [Polynomial.coe_add, map_add, ihp, ihq, Polynomial.add_comp, Polynomial.coe_add]
  · intro k a ih
    have hX : negX ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) =
        ((-Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) := by
      ext m
      rcases m with _ | _ | m <;> simp [negX, PowerSeries.coeff_X]
    have hpow : (Polynomial.X ^ (k + 1) : Polynomial ℚ) = Polynomial.X ^ k * Polynomial.X := by
      rw [pow_succ]
    have hC_mul_pow : (Polynomial.C a * Polynomial.X ^ (k + 1) : Polynomial ℚ) =
        (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by
      rw [hpow, mul_assoc]
    rw [hC_mul_pow, Polynomial.coe_mul, map_mul, ih, hX, ← Polynomial.coe_mul]
    conv_rhs => rw [Polynomial.mul_comp, Polynomial.X_comp]

private lemma localDen_comp_neg_X (n k : ℕ) (hk : k ≤ n) :
    (localDen n k).comp (-Polynomial.X) = (-1 : Polynomial ℚ) ^ n * localDen n (n - k) := by
  unfold localDen
  rw [Polynomial.prod_comp]
  simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  have h_congr : ∏ i ∈ (Finset.range (n + 1)).erase k,
        ((-Polynomial.X) + Polynomial.C ((i : ℚ) - k)) =
      ∏ i ∈ (Finset.range (n + 1)).erase k,
        ((-1 : Polynomial ℚ) * (Polynomial.X + Polynomial.C (((n - i : ℕ) : ℚ) - ((n - k : ℕ) : ℚ)))) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
    rw [Nat.cast_sub hi_le, Nat.cast_sub hk]
    simp only [map_sub]
    ring
  rw [h_congr, Finset.prod_mul_distrib]
  have h_const : ∏ _ ∈ (Finset.range (n + 1)).erase k, (-1 : Polynomial ℚ) = (-1 : Polynomial ℚ) ^ n := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
      Finset.card_range]
    simp
  rw [h_const]
  congr 1
  refine Finset.prod_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_erase, Finset.mem_range] at hi ⊢
    exact ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ h_eq
    rw [Finset.mem_erase, Finset.mem_range] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_erase, Finset.mem_range] at hj
    refine ⟨n - j, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
  · intro _ _
    rfl

/-- Symmetry relation between the local power series `T` at pole `-k` and `T'` at the
reflected pole `-(n - k)` when `P(-X - n) = P`. -/
theorem local_series_symmetry (n a k : ℕ) (hk : k ≤ n) (P : Polynomial ℚ)
    (hsym : P.comp (-Polynomial.X - Polynomial.C (n : ℚ)) = P) (T T' : PowerSeries ℚ)
    (hT : T * ((localDen n k ^ a : Polynomial ℚ) : PowerSeries ℚ) =
      ((P.comp (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) : PowerSeries ℚ))
    (hT' : T' * ((localDen n (n - k) ^ a : Polynomial ℚ) : PowerSeries ℚ) =
      ((P.comp (Polynomial.X - Polynomial.C ((n - k : ℕ) : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) :
    ∀ m : ℕ, PowerSeries.coeff m T' = (-1) ^ (n * a + m) * PowerSeries.coeff m T := by
  have h_negT := congrArg negX hT
  rw [map_mul, negX_coe_poly, negX_coe_poly, Polynomial.pow_comp, localDen_comp_neg_X n k hk,
    mul_pow, ← pow_mul, Polynomial.coe_mul] at h_negT
  have h_pow_coe : (((-1 : Polynomial ℚ) ^ (n * a) : Polynomial ℚ) : PowerSeries ℚ) =
      (-1 : PowerSeries ℚ) ^ (n * a) := by
    rw [Polynomial.coe_pow, Polynomial.coe_neg, Polynomial.coe_one]
  have h_P_sym : (P.comp (Polynomial.X - Polynomial.C (k : ℚ))).comp (-Polynomial.X) =
      P.comp (Polynomial.X - Polynomial.C ((n - k : ℕ) : ℚ)) := by
    conv_rhs => rw [← hsym]
    rw [Polynomial.comp_assoc, Polynomial.comp_assoc]
    congr 1
    simp only [Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.X_comp, Polynomial.C_comp,
      Nat.cast_sub hk, map_sub]
    ring
  rw [h_pow_coe, h_P_sym, ← hT'] at h_negT
  have h_reassoc : ((-1 : PowerSeries ℚ) ^ (n * a) * negX T) *
      ((localDen n (n - k) ^ a : Polynomial ℚ) : PowerSeries ℚ) =
      T' * ((localDen n (n - k) ^ a : Polynomial ℚ) : PowerSeries ℚ) := by
    calc
      ((-1 : PowerSeries ℚ) ^ (n * a) * negX T) *
          ((localDen n (n - k) ^ a : Polynomial ℚ) : PowerSeries ℚ)
        = negX T * ((-1 : PowerSeries ℚ) ^ (n * a) *
            ((localDen n (n - k) ^ a : Polynomial ℚ) : PowerSeries ℚ)) := by ring
      _ = T' * ((localDen n (n - k) ^ a : Polynomial ℚ) : PowerSeries ℚ) := h_negT
  have hD_ne : ((localDen n (n - k) ^ a : Polynomial ℚ) : PowerSeries ℚ) ≠ 0 := by
    rw [ne_eq, Polynomial.coe_eq_zero_iff]
    exact ((localDen_monic n (n - k)).pow a).ne_zero
  have h_sub_mul : (T' - (-1 : PowerSeries ℚ) ^ (n * a) * negX T) *
      ((localDen n (n - k) ^ a : Polynomial ℚ) : PowerSeries ℚ) = 0 := by
    rw [sub_mul, ← h_reassoc, sub_self]
  have h_eq : T' = (-1 : PowerSeries ℚ) ^ (n * a) * negX T :=
    sub_eq_zero.mp ((mul_eq_zero.mp h_sub_mul).resolve_right hD_ne)
  intro m
  rw [h_eq]
  have h_C : (-1 : PowerSeries ℚ) ^ (n * a) = PowerSeries.C ((-1 : ℚ) ^ (n * a)) := by
    rw [map_pow, map_neg, map_one]
  rw [h_C, PowerSeries.coeff_C_mul]
  dsimp [negX]
  rw [PowerSeries.coeff_mk, pow_add]
  ring

/-- O3 hypothesis-necessity control for `local_series_symmetry`: at `n = 1`, `a = 1`, `k = 0`,
and `P = 1`, the power series `T = PowerSeries.mk (fun m => (-1 : ℚ) ^ m)` and
`T' = PowerSeries.mk (fun _ => (-1 : ℚ))` satisfy the exact local-denominator equations
`T * (localDen 1 0 ^ 1) = 1` and `T' * (localDen 1 1 ^ 1) = 1`, yet
`PowerSeries.coeff 0 T' ≠ PowerSeries.coeff 0 T`, confirming the sign factor
`(-1) ^ (n * a + m)` is strictly necessary. -/
theorem o3_local_series_sign :
    let T : PowerSeries ℚ := PowerSeries.mk (fun m => (-1 : ℚ) ^ m)
    let T' : PowerSeries ℚ := PowerSeries.mk (fun _ => (-1 : ℚ))
    T * ((localDen 1 0 ^ 1 : Polynomial ℚ) : PowerSeries ℚ) = 1 ∧
      T' * ((localDen 1 1 ^ 1 : Polynomial ℚ) : PowerSeries ℚ) = 1 ∧
      PowerSeries.coeff 0 T' ≠ PowerSeries.coeff 0 T := by
  have h_erase0 : (Finset.range 2).erase 0 = {1} := by decide
  have h_erase1 : (Finset.range 2).erase 1 = {0} := by decide
  have h_den0 : ((localDen 1 0 ^ 1 : Polynomial ℚ) : PowerSeries ℚ) = PowerSeries.X + 1 := by
    unfold localDen
    rw [pow_one, h_erase0, Finset.prod_singleton]
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, map_one, Polynomial.coe_add,
      Polynomial.coe_X, Polynomial.coe_one]
  have h_den1 : ((localDen 1 1 ^ 1 : Polynomial ℚ) : PowerSeries ℚ) = PowerSeries.X - 1 := by
    unfold localDen
    rw [pow_one, h_erase1, Finset.prod_singleton]
    simp only [Nat.cast_zero, Nat.cast_one, zero_sub, map_neg, map_one, Polynomial.coe_add,
      Polynomial.coe_X, Polynomial.coe_neg, Polynomial.coe_one]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h_den0]
    ext m
    cases m with
    | zero =>
      simp [mul_add]
    | succ m =>
      rw [mul_add, map_add, PowerSeries.coeff_succ_mul_X, mul_one, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, pow_succ]
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
      ring
  · rw [h_den1]
    ext m
    cases m with
    | zero =>
      simp [mul_sub]
    | succ m =>
      rw [mul_sub, map_sub, PowerSeries.coeff_succ_mul_X, mul_one, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, sub_self]
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
  · simp only [PowerSeries.coeff_mk, pow_zero]
    norm_num

end PiTower.Staging.W30B37PartialFractionsAndSymmetry
