import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
# Wave 30 Leaf B2: Lagrange Power-Series Brick (Ball-Rivoal)

Given a polynomial `G : Polynomial ℚ` of degree at most `n` whose values at the integers `-j`
(`0 ≤ j ≤ n`) are integer multiples `b j` of `∏_{i ≠ j} (i - j)`, we construct an explicit
formal power series `B : PowerSeries ℚ` centered at `-k` (`k ≤ n`) satisfying
`B * localDen n k = G(u - k)` and `LcmBdd (Nat.lcmUpto n) (∑ j ≤ n, |b j|) 0 B`.

Proof structure:
1. Lagrange interpolation in `Polynomial ℚ` expresses `G` as a `ℤ`-linear combination of the
   nodal basis polynomials `lagrangeBasis n j = ∏_{i ≠ j} (X + i)`.
2. Shifting by `u = X - C k` turns the `j = k` basis term into `localDen n k` and each `j ≠ k`
   basis term into `X * ∏_{i ≠ k, j} (X + i - k)`.
3. Summing `PowerSeries.C (b k : ℚ)` and the shifted geometric series `geomBrick ((j : ℚ) - k)`
   yields `B`, with coefficient denominators dividing `(Nat.lcmUpto n) ^ m` and absolute values
   bounded by `∑_{j ≤ n} |b j|`.
4. An O3 necessity witness `o3_exists_brick_needs_degree_le` shows that dropping `G.natDegree ≤ n`
   falsifies the existence statement.
-/

namespace PiTower.Staging.W30B2LagrangeBrick

/-- A power series over `ℚ` whose `m`-th coefficient has denominator dividing `d^m` and absolute
value at most `M (m + 1)^e`. -/
def LcmBdd (d : ℕ) (M : ℝ) (e : ℕ) (f : PowerSeries ℚ) : Prop :=
  ∀ m : ℕ, (∃ z : ℤ, (d : ℚ) ^ m * PowerSeries.coeff m f = z) ∧
    |((PowerSeries.coeff m f : ℚ) : ℝ)| ≤ M * ((m : ℝ) + 1) ^ e

/-- The local denominator at the pole `-k`, in the variable `u = t + k`. -/
noncomputable def localDen (n k : ℕ) : Polynomial ℚ :=
  ∏ i ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C ((i : ℚ) - k))

private noncomputable def lagrangeBasis (n j : ℕ) : Polynomial ℚ :=
  ∏ i ∈ (Finset.range (n + 1)).erase j, (Polynomial.X + Polynomial.C (i : ℚ))

private lemma natDegree_lagrangeBasis_le {n j : ℕ} (hj : j ∈ Finset.range (n + 1)) :
    (lagrangeBasis n j).natDegree ≤ n := by
  unfold lagrangeBasis
  refine le_trans (Polynomial.natDegree_prod_le ((Finset.range (n + 1)).erase j)
    fun i => Polynomial.X + Polynomial.C (i : ℚ)) ?_
  have hsum :
      ∑ i ∈ (Finset.range (n + 1)).erase j, (Polynomial.X + Polynomial.C (i : ℚ)).natDegree =
        n := by
    calc
      ∑ i ∈ (Finset.range (n + 1)).erase j, (Polynomial.X + Polynomial.C (i : ℚ)).natDegree
          = ∑ _i ∈ (Finset.range (n + 1)).erase j, 1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact Polynomial.natDegree_X_add_C (i : ℚ)
      _ = ((Finset.range (n + 1)).erase j).card := by simp
      _ = n := by
            rw [Finset.card_erase_of_mem hj, Finset.card_range]
            omega
  exact hsum.le

private lemma eval_lagrangeBasis_self (n j : ℕ) :
    (lagrangeBasis n j).eval (-(j : ℚ)) =
      ∏ i ∈ (Finset.range (n + 1)).erase j, ((i : ℚ) - j) := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  ring

private lemma eval_lagrangeBasis_ne {n j m : ℕ} (hm : m ∈ Finset.range (n + 1)) (hmj : m ≠ j) :
    (lagrangeBasis n j).eval (-(m : ℚ)) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, hm⟩) ?_
  simp

private noncomputable def lagrangePoly (n : ℕ) (b : ℕ → ℤ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (b j : ℚ) * lagrangeBasis n j

private lemma natDegree_lagrangePoly_le (n : ℕ) (b : ℕ → ℤ) :
    (lagrangePoly n b).natDegree ≤ n := by
  unfold lagrangePoly
  refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (n + 1)) _ fun j hj => ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_lagrangeBasis_le hj)

private lemma eval_lagrangePoly {n m : ℕ} (b : ℕ → ℤ) (hm : m ≤ n) :
    (lagrangePoly n b).eval (-(m : ℚ)) =
      (b m : ℚ) * ∏ i ∈ (Finset.range (n + 1)).erase m, ((i : ℚ) - m) := by
  unfold lagrangePoly
  rw [Polynomial.eval_finsetSum]
  have hmm : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  rw [Finset.sum_eq_single m]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_lagrangeBasis_self]
  · intro j _ hjm
    simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_lagrangeBasis_ne hmm hjm.symm,
      mul_zero]
  · intro habs
    exact absurd hmm habs

private lemma eq_lagrangePoly {n : ℕ} {G : Polynomial ℚ} (hG : G.natDegree ≤ n) (b : ℕ → ℤ)
    (hb : ∀ j ≤ n, G.eval (-(j : ℚ)) =
      b j * ∏ i ∈ (Finset.range (n + 1)).erase j, ((i : ℚ) - j)) :
    G = lagrangePoly n b := by
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq G (lagrangePoly n b)
    (ι := Fin (n + 1)) (f := fun j => -(j.1 : ℚ)) ?_ ?_ ?_
  · intro x y hxy
    exact Fin.ext (by exact_mod_cast neg_inj.mp hxy)
  · intro j
    have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
    rw [hb j.1 hj, eval_lagrangePoly b hj]
  · rw [Fintype.card_fin]
    have hdeg := natDegree_lagrangePoly_le n b
    omega

private lemma lagrangeBasis_comp_shift (n j k : ℕ) :
    (lagrangeBasis n j).comp (Polynomial.X - Polynomial.C (k : ℚ)) =
      ∏ i ∈ (Finset.range (n + 1)).erase j, (Polynomial.X + Polynomial.C ((i : ℚ) - k)) := by
  unfold lagrangeBasis
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
  ring

private lemma lagrangeBasis_comp_shift_self (n k : ℕ) :
    (lagrangeBasis n k).comp (Polynomial.X - Polynomial.C (k : ℚ)) = localDen n k := by
  rw [lagrangeBasis_comp_shift]
  rfl

private lemma localDen_eq_mul_erase {n k j : ℕ} (hj : j ∈ (Finset.range (n + 1)).erase k) :
    localDen n k =
      (Polynomial.X + Polynomial.C ((j : ℚ) - k)) *
        ∏ i ∈ ((Finset.range (n + 1)).erase k).erase j,
          (Polynomial.X + Polynomial.C ((i : ℚ) - k)) := by
  unfold localDen
  exact (Finset.mul_prod_erase ((Finset.range (n + 1)).erase k)
    (fun i => Polynomial.X + Polynomial.C ((i : ℚ) - k)) hj).symm

private lemma lagrangeBasis_comp_shift_ne {n k j : ℕ} (hk : k ≤ n)
    (hj : j ∈ (Finset.range (n + 1)).erase k) :
    (lagrangeBasis n j).comp (Polynomial.X - Polynomial.C (k : ℚ)) =
      Polynomial.X *
        ∏ i ∈ ((Finset.range (n + 1)).erase k).erase j,
          (Polynomial.X + Polynomial.C ((i : ℚ) - k)) := by
  rw [lagrangeBasis_comp_shift]
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have hk_mem : k ∈ (Finset.range (n + 1)).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩
  rw [← Finset.mul_prod_erase ((Finset.range (n + 1)).erase j)
    (fun i => Polynomial.X + Polynomial.C ((i : ℚ) - k)) hk_mem]
  have hzero : Polynomial.X + Polynomial.C ((k : ℚ) - k) = Polynomial.X := by
    simp [sub_self]
  rw [hzero, Finset.erase_right_comm]

private noncomputable def geomBrick (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (-1 : ℚ) ^ (m - 1) / c ^ m

private lemma coeff_geomBrick_zero (c : ℚ) :
    PowerSeries.coeff 0 (geomBrick c) = 0 := by
  simp [geomBrick]

private lemma coeff_geomBrick_succ (c : ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (geomBrick c) = (-1 : ℚ) ^ m / c ^ (m + 1) := by
  simp [geomBrick]

private lemma geomBrick_mul_linear {c : ℚ} (hc : c ≠ 0) :
    geomBrick c * ((Polynomial.X + Polynomial.C c : Polynomial ℚ) : PowerSeries ℚ) =
      PowerSeries.X := by
  rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, mul_add]
  refine PowerSeries.ext fun m => ?_
  rw [map_add]
  rcases m with _ | m
  · rw [PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_mul_C, coeff_geomBrick_zero, zero_mul,
      add_zero, PowerSeries.coeff_zero_X]
  · rcases m with _ | k
    · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, coeff_geomBrick_zero,
        coeff_geomBrick_succ, PowerSeries.coeff_one_X]
      field_simp [hc]
      ring
    · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, coeff_geomBrick_succ,
        coeff_geomBrick_succ, PowerSeries.coeff_X]
      simp only [show k + 1 + 1 ≠ 1 by omega, ↓reduceIte]
      field_simp [hc]
      ring

private lemma geomBrick_mul_localDen {n k j : ℕ} (hk : k ≤ n)
    (hj : j ∈ (Finset.range (n + 1)).erase k) :
    geomBrick ((j : ℚ) - k) * ((localDen n k : Polynomial ℚ) : PowerSeries ℚ) =
      (((lagrangeBasis n j).comp (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) :
        PowerSeries ℚ) := by
  have hne : j ≠ k := (Finset.mem_erase.mp hj).1
  have hc : (j : ℚ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  rw [localDen_eq_mul_erase hj, Polynomial.coe_mul, ← mul_assoc, geomBrick_mul_linear hc,
    ← Polynomial.coe_X, ← Polynomial.coe_mul, ← lagrangeBasis_comp_shift_ne hk hj]

private lemma coe_poly_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) :
    ((∑ i ∈ s, f i : Polynomial ℚ) : PowerSeries ℚ) =
      ∑ i ∈ s, ((f i : Polynomial ℚ) : PowerSeries ℚ) := by
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
    map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f s

private noncomputable def lagrangeBrick (n k : ℕ) (b : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.C (b k : ℚ) +
    ∑ j ∈ (Finset.range (n + 1)).erase k, PowerSeries.C (b j : ℚ) * geomBrick ((j : ℚ) - k)

private lemma lagrangeBrick_mul_localDen {n k : ℕ} (hk : k ≤ n) (b : ℕ → ℤ) :
    lagrangeBrick n k b * ((localDen n k : Polynomial ℚ) : PowerSeries ℚ) =
      (((lagrangePoly n b).comp (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) :
        PowerSeries ℚ) := by
  unfold lagrangeBrick
  rw [add_mul, Finset.sum_mul]
  have hself :
      PowerSeries.C (b k : ℚ) * ((localDen n k : Polynomial ℚ) : PowerSeries ℚ) =
        (((Polynomial.C (b k : ℚ) * lagrangeBasis n k).comp (Polynomial.X - Polynomial.C (k : ℚ)) :
          Polynomial ℚ) : PowerSeries ℚ) := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, lagrangeBasis_comp_shift_self,
      Polynomial.coe_mul, Polynomial.coe_C]
  have hsum :
      (∑ j ∈ (Finset.range (n + 1)).erase k,
          PowerSeries.C (b j : ℚ) * geomBrick ((j : ℚ) - k) *
            ((localDen n k : Polynomial ℚ) : PowerSeries ℚ)) =
        ∑ j ∈ (Finset.range (n + 1)).erase k,
          (((Polynomial.C (b j : ℚ) * lagrangeBasis n j).comp
            (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_assoc, geomBrick_mul_localDen hk hj, ← Polynomial.coe_C, ← Polynomial.coe_mul]
    congr 1
    rw [Polynomial.mul_comp, Polynomial.C_comp]
  rw [hself, hsum]
  have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [Finset.add_sum_erase (Finset.range (n + 1))
    (fun j => (((Polynomial.C (b j : ℚ) * lagrangeBasis n j).comp
      (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) hk_mem]
  rw [← coe_poly_sum, ← Polynomial.sum_comp]
  rfl

private lemma int_sub_dvd_lcmUpto {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) (hne : j ≠ k) :
    ((j : ℤ) - k) ∣ (Nat.lcmUpto n : ℤ) := by
  have habs_mem : ((j : ℤ) - k).natAbs ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc]
    omega
  have hdvd_nat : ((j : ℤ) - k).natAbs ∣ Nat.lcmUpto n :=
    Finset.dvd_lcm habs_mem
  rcases hdvd_nat with ⟨q, hq⟩
  have hq_int : (Nat.lcmUpto n : ℤ) = (((j : ℤ) - k).natAbs : ℤ) * (q : ℤ) := by
    exact_mod_cast hq
  rcases Int.natAbs_eq ((j : ℤ) - k) with hpos | hneg
  · refine ⟨(q : ℤ), ?_⟩
    rw [hq_int, ← hpos]
  · refine ⟨-(q : ℤ), ?_⟩
    have hneg' : (((j : ℤ) - k).natAbs : ℤ) = -((j : ℤ) - k) := by linarith
    rw [hq_int, hneg']
    ring

private lemma exists_int_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, ∃ z : ℤ, f x = z) : ∃ z : ℤ, ∑ x ∈ s, f x = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      rcases hf a (Finset.mem_insert_self a s) with ⟨za, hza⟩
      rcases ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) with ⟨zs, hzs⟩
      refine ⟨za + zs, ?_⟩
      rw [Finset.sum_insert ha, hza, hzs]
      push_cast
      ring

private lemma one_le_abs_natCast_sub {j k : ℕ} (hne : j ≠ k) :
    (1 : ℝ) ≤ |(j : ℝ) - k| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_r : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_of_neg (by linarith)]
    linarith
  · have hgt_r : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_pos (by linarith)]
    linarith

private lemma lcmBdd_lagrangeBrick (n k : ℕ) (hk : k ≤ n) (b : ℕ → ℤ) :
    LcmBdd (Nat.lcmUpto n) (∑ j ∈ Finset.range (n + 1), |(b j : ℝ)|) 0
      (lagrangeBrick n k b) := by
  intro m
  rcases m with _ | m
  · have hcoeff0 : PowerSeries.coeff 0 (lagrangeBrick n k b) = (b k : ℚ) := by
      unfold lagrangeBrick
      rw [map_add, PowerSeries.coeff_zero_C, map_sum]
      have hzero :
          (∑ j ∈ (Finset.range (n + 1)).erase k,
            PowerSeries.coeff 0 (PowerSeries.C (b j : ℚ) * geomBrick ((j : ℚ) - k))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [PowerSeries.coeff_C_mul, coeff_geomBrick_zero, mul_zero]
      rw [hzero, add_zero]
    rw [hcoeff0]
    refine ⟨⟨b k, by simp⟩, ?_⟩
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, Rat.cast_intCast]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (b j : ℝ))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · have hcoeff :
        PowerSeries.coeff (m + 1) (lagrangeBrick n k b) =
          ∑ j ∈ (Finset.range (n + 1)).erase k,
            (b j : ℚ) * ((-1 : ℚ) ^ m / ((j : ℚ) - k) ^ (m + 1)) := by
      unfold lagrangeBrick
      rw [map_add, PowerSeries.coeff_succ_C, zero_add, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerSeries.coeff_C_mul, coeff_geomBrick_succ]
    rw [hcoeff]
    refine ⟨?_, ?_⟩
    · rw [Finset.mul_sum]
      refine exists_int_sum _ _ fun j hj => ?_
      have hj_mem : j ∈ Finset.range (n + 1) := (Finset.mem_erase.mp hj).2
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      rcases int_sub_dvd_lcmUpto hj_le hk hjk with ⟨q, hq⟩
      have hq_rat : (Nat.lcmUpto n : ℚ) = ((j : ℚ) - k) * (q : ℚ) := by
        exact_mod_cast hq
      have hc : (j : ℚ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
      refine ⟨q ^ (m + 1) * b j * (-1 : ℤ) ^ m, ?_⟩
      rw [hq_rat, mul_pow]
      push_cast
      field_simp [hc]
    · simp only [pow_zero, mul_one]
      have hcast :
          ((∑ j ∈ (Finset.range (n + 1)).erase k,
              (b j : ℚ) * ((-1 : ℚ) ^ m / ((j : ℚ) - k) ^ (m + 1)) : ℚ) : ℝ) =
            ∑ j ∈ (Finset.range (n + 1)).erase k,
              (b j : ℝ) * ((-1 : ℝ) ^ m / ((j : ℝ) - k) ^ (m + 1)) := by
        push_cast
        rfl
      rw [hcast]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm :
          ∑ j ∈ (Finset.range (n + 1)).erase k,
              |(b j : ℝ) * ((-1 : ℝ) ^ m / ((j : ℝ) - k) ^ (m + 1))| ≤
            ∑ j ∈ (Finset.range (n + 1)).erase k, |(b j : ℝ)| := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have h1 : (1 : ℝ) ≤ |(j : ℝ) - k| := one_le_abs_natCast_sub hjk
        have hpow : (1 : ℝ) ≤ |(j : ℝ) - k| ^ (m + 1) := one_le_pow₀ h1
        rw [abs_mul, abs_div, abs_pow, abs_pow, abs_neg, abs_one, one_pow]
        have hdiv : (1 : ℝ) / |(j : ℝ) - k| ^ (m + 1) ≤ 1 :=
          div_le_one_of_le₀ hpow (by positivity)
        exact mul_le_of_le_one_right (abs_nonneg _) hdiv
      refine hterm.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k _)
        fun _ _ _ => abs_nonneg _

/-- Existence of the Lagrange power-series brick: any polynomial `G` of degree at most `n`
whose values at `-j` (`0 ≤ j ≤ n`) are integer multiples `b j` of `∏_{i ≠ j} (i - j)` admits
a power series `B` around `-k` satisfying `B * localDen n k = G(u - k)` and `LcmBdd` with
denominator base `Nat.lcmUpto n`, bound `∑_{j ≤ n} |b j|`, and polynomial exponent `0`. -/
theorem exists_brick (n k : ℕ) (hk : k ≤ n) (G : Polynomial ℚ) (hG : G.natDegree ≤ n) (b : ℕ → ℤ)
    (hb : ∀ j ≤ n, G.eval (-(j : ℚ)) =
      b j * ∏ i ∈ (Finset.range (n + 1)).erase j, ((i : ℚ) - j)) :
    ∃ B : PowerSeries ℚ,
      B * ((localDen n k : Polynomial ℚ) : PowerSeries ℚ) =
        ((G.comp (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) ∧
      LcmBdd (Nat.lcmUpto n) (∑ j ∈ Finset.range (n + 1), |(b j : ℝ)|) 0 B := by
  refine ⟨lagrangeBrick n k b, ?_, lcmBdd_lagrangeBrick n k hk b⟩
  rw [eq_lagrangePoly hG b hb]
  exact lagrangeBrick_mul_localDen hk b

/-- O3 hypothesis-necessity witness: dropping `G.natDegree ≤ n` falsifies `exists_brick`,
witnessed by `n = 0`, `k = 0`, `G = Polynomial.X`, and `b = fun _ => 0`. -/
theorem o3_exists_brick_needs_degree_le :
    ∃ (n k : ℕ) (G : Polynomial ℚ) (b : ℕ → ℤ),
      k ≤ n ∧
      (∀ j ≤ n, G.eval (-(j : ℚ)) =
        b j * ∏ i ∈ (Finset.range (n + 1)).erase j, ((i : ℚ) - j)) ∧
      ¬ ∃ B : PowerSeries ℚ,
        B * ((localDen n k : Polynomial ℚ) : PowerSeries ℚ) =
          ((G.comp (Polynomial.X - Polynomial.C (k : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) ∧
        LcmBdd (Nat.lcmUpto n) (∑ j ∈ Finset.range (n + 1), |(b j : ℝ)|) 0 B := by
  refine ⟨0, 0, Polynomial.X, fun _ => 0, le_rfl, ?_, ?_⟩
  · intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp
  · rintro ⟨B, hmul, hbdd⟩
    have hden : localDen 0 0 = 1 := by simp [localDen]
    have hcomp : Polynomial.X.comp (Polynomial.X - Polynomial.C ((0 : ℕ) : ℚ)) = Polynomial.X := by
      simp
    rw [hden, Polynomial.coe_one, mul_one, hcomp, Polynomial.coe_X] at hmul
    have h1 := (hbdd 1).2
    rw [hmul, PowerSeries.coeff_one_X] at h1
    simp at h1
    linarith

end PiTower.Staging.W30B2LagrangeBrick
