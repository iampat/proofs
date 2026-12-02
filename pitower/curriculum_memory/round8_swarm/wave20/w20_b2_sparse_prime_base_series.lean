import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PiTower.Verified.Round8RidoutPrimePower

/-
# Transcendence of Sparse Prime-Base Series and Reciprocal Fibonacci Power Series

This module proves:
- `transcendental_sparse_prime_base_series`: for any prime `ℓ`, strictly increasing
  exponent sequence `a : ℕ → ℕ`, and `δ > 0` such that `(1 + δ) * a n ≤ a (n + 1)`
  holds frequently, the series `∑' n : ℕ, ((ℓ : ℝ) ^ a n)⁻¹` is transcendental over `ℚ`.
- `transcendental_two_pow_inv_fib`: transcendence of `∑' n : ℕ, ((2 : ℝ) ^ Nat.fib (n + 2))⁻¹`
  as a corollary with `ℓ = 2` and `δ = 1 / 2`.
- `o3_geometric_two_rational`: O3 necessity control showing `(∑' n : ℕ, ((2 : ℝ) ^ n)⁻¹) = 2`
  when `a n = n` (without a `(1 + δ)` gap).
-/

namespace PiTower.Staging.W20B2SparsePrimeBaseSeries

noncomputable section

open Filter

/- Section 1: Monotonicity, Summability, and Prefix Approximants -/

private lemma strictMono_add_le {a : ℕ → ℕ} (ha : StrictMono a) (m k : ℕ) :
    a m + k ≤ a (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : a (m + k) < a (m + k + 1) := ha (Nat.lt_succ_self (m + k))
    rw [show m + (k + 1) = m + k + 1 by omega]
    omega

private lemma summable_prime_base_inv_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : ℕ → ℕ} (ha : StrictMono a) :
    Summable (fun n : ℕ => ((ℓ : ℝ) ^ a n)⁻¹) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hinv_nonneg : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := inv_nonneg.mpr hℓ_pos.le
  have hinv_lt_one : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < ℓ))
  have hgeom : Summable (fun n : ℕ => ((ℓ : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one hinv_nonneg hinv_lt_one
  refine Summable.of_nonneg_of_le (fun n => inv_nonneg.mpr (by positivity)) (fun n => ?_) hgeom
  have hpow : (ℓ : ℝ) ^ n ≤ (ℓ : ℝ) ^ a n := pow_le_pow_right₀ hℓ_ge1 (ha.id_le n)
  rw [inv_pow]
  exact inv_anti₀ (pow_pos hℓ_pos n) hpow

/-- Integer numerator of the `(N + 1)`-term prefix over the common denominator `ℓ ^ a N`. -/
def sparsePrefixNum (ℓ : ℕ) (a : ℕ → ℕ) (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (N + 1), (ℓ : ℤ) ^ (a N - a n)

private lemma sparsePrefixNum_div_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : ℕ → ℕ} (ha : StrictMono a) (N : ℕ) :
    (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N =
      ∑ n ∈ Finset.range (N + 1), ((ℓ : ℝ) ^ a n)⁻¹ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  unfold sparsePrefixNum
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_le : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have ha_le : a n ≤ a N := ha.monotone hn_le
  have hpow : (ℓ : ℝ) ^ a N = (ℓ : ℝ) ^ (a N - a n) * (ℓ : ℝ) ^ a n := by
    rw [← pow_add, Nat.sub_add_cancel ha_le]
  have hp1 : (ℓ : ℝ) ^ (a N - a n) ≠ 0 := pow_ne_zero _ hℓ_pos.ne'
  have hp2 : (ℓ : ℝ) ^ a n ≠ 0 := pow_ne_zero _ hℓ_pos.ne'
  rw [hpow]
  field_simp [hp1, hp2]

/- Section 2: Tail Bounds and Irrationality -/

private lemma sparse_tail_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : ℕ → ℕ} (ha : StrictMono a) (N : ℕ) :
    0 < (∑' n : ℕ, ((ℓ : ℝ) ^ a n)⁻¹) - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N ∧
      (∑' n : ℕ, ((ℓ : ℝ) ^ a n)⁻¹) - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N ≤
        2 / (ℓ : ℝ) ^ a (N + 1) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsum : Summable (fun n : ℕ => ((ℓ : ℝ) ^ a n)⁻¹) := summable_prime_base_inv_pow hℓ ha
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  rw [← sparsePrefixNum_div_eq hℓ ha N] at hsplit
  have hdiff :
      (∑' n : ℕ, ((ℓ : ℝ) ^ a n)⁻¹) - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N =
        ∑' k : ℕ, ((ℓ : ℝ) ^ a (k + (N + 1)))⁻¹ := by
    linarith
  rw [hdiff]
  have htail_sum : Summable (fun k : ℕ => ((ℓ : ℝ) ^ a (k + (N + 1)))⁻¹) :=
    (summable_nat_add_iff (N + 1)).mpr hsum
  have hpos : 0 < ∑' k : ℕ, ((ℓ : ℝ) ^ a (k + (N + 1)))⁻¹ := by
    have h0_pos : 0 < ((ℓ : ℝ) ^ a (0 + (N + 1)))⁻¹ := inv_pos.mpr (pow_pos hℓ_pos _)
    have h0_le : ((ℓ : ℝ) ^ a (0 + (N + 1)))⁻¹ ≤ ∑' k : ℕ, ((ℓ : ℝ) ^ a (k + (N + 1)))⁻¹ :=
      htail_sum.le_tsum 0 (fun k _ => inv_nonneg.mpr (by positivity))
    exact lt_of_lt_of_le h0_pos h0_le
  refine ⟨hpos, ?_⟩
  have hinv_nonneg : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := inv_nonneg.mpr hℓ_pos.le
  have hinv_lt_one : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < ℓ))
  have hgeom : Summable (fun k : ℕ => ((ℓ : ℝ) ^ a (N + 1))⁻¹ * ((ℓ : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt_one).mul_left _
  have hterm : ∀ k : ℕ,
      ((ℓ : ℝ) ^ a (k + (N + 1)))⁻¹ ≤ ((ℓ : ℝ) ^ a (N + 1))⁻¹ * ((ℓ : ℝ)⁻¹) ^ k := by
    intro k
    have hexp : a (N + 1) + k ≤ a (k + (N + 1)) := by
      rw [Nat.add_comm k (N + 1)]
      exact strictMono_add_le ha (N + 1) k
    have hpow : (ℓ : ℝ) ^ a (N + 1) * (ℓ : ℝ) ^ k ≤ (ℓ : ℝ) ^ a (k + (N + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hℓ_ge1 hexp
    have hmul_pos : 0 < (ℓ : ℝ) ^ a (N + 1) * (ℓ : ℝ) ^ k := mul_pos (pow_pos hℓ_pos _) (pow_pos hℓ_pos _)
    have hinv_le := inv_anti₀ hmul_pos hpow
    rw [mul_inv] at hinv_le
    simpa [inv_pow] using hinv_le
  have htsum_le :
      (∑' k : ℕ, ((ℓ : ℝ) ^ a (k + (N + 1)))⁻¹) ≤
        ((ℓ : ℝ) ^ a (N + 1))⁻¹ * (1 - (ℓ : ℝ)⁻¹)⁻¹ := by
    calc
      (∑' k : ℕ, ((ℓ : ℝ) ^ a (k + (N + 1)))⁻¹)
          ≤ ∑' k : ℕ, ((ℓ : ℝ) ^ a (N + 1))⁻¹ * ((ℓ : ℝ)⁻¹) ^ k :=
            htail_sum.tsum_le_tsum hterm hgeom
      _ = ((ℓ : ℝ) ^ a (N + 1))⁻¹ * ∑' k : ℕ, ((ℓ : ℝ)⁻¹) ^ k := tsum_mul_left
      _ = ((ℓ : ℝ) ^ a (N + 1))⁻¹ * (1 - (ℓ : ℝ)⁻¹)⁻¹ := by
            rw [tsum_geometric_of_lt_one hinv_nonneg hinv_lt_one]
  have hinv_le_half : (ℓ : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hℓ_ge2
  have hsub_ge_half : (1 / 2 : ℝ) ≤ 1 - (ℓ : ℝ)⁻¹ := by linarith
  have hgeom_le_two : (1 - (ℓ : ℝ)⁻¹)⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsub_ge_half
    norm_num at h
    exact h
  have hfin : ((ℓ : ℝ) ^ a (N + 1))⁻¹ * (1 - (ℓ : ℝ)⁻¹)⁻¹ ≤ 2 / (ℓ : ℝ) ^ a (N + 1) := by
    calc
      ((ℓ : ℝ) ^ a (N + 1))⁻¹ * (1 - (ℓ : ℝ)⁻¹)⁻¹
          ≤ ((ℓ : ℝ) ^ a (N + 1))⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left hgeom_le_two (inv_nonneg.mpr (by positivity))
      _ = 2 / (ℓ : ℝ) ^ a (N + 1) := by rw [div_eq_inv_mul, mul_comm]
  exact htsum_le.trans hfin

private lemma irrational_sparse_prime_base_series
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : ℕ → ℕ} (ha : StrictMono a)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∃ᶠ n in Filter.atTop, (1 + δ) * (a n : ℝ) ≤ (a (n + 1) : ℝ)) :
    Irrational (∑' n : ℕ, ((ℓ : ℝ) ^ a n)⁻¹) := by
  set x : ℝ := ∑' n : ℕ, ((ℓ : ℝ) ^ a n)⁻¹
  rintro ⟨q, hq⟩
  let P : ℤ := q.num
  let Q : ℕ := q.den
  have hQ_pos : 0 < Q := q.pos
  have hx_eq : x = (P : ℝ) / (Q : ℝ) := by
    rw [← hq]
    exact_mod_cast (Rat.num_div_den q).symm
  let N₀ : ℕ := Nat.ceil ((2 * (Q : ℝ)) / δ)
  obtain ⟨N, hgapN, hN_ge⟩ := (hgap.and_eventually (Filter.eventually_ge_atTop N₀)).exists
  obtain ⟨hpos, hle⟩ := sparse_tail_bounds hℓ ha N
  change 0 < x - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N at hpos
  change x - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N ≤ 2 / (ℓ : ℝ) ^ a (N + 1) at hle
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hQ_real : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hden_pos : (0 : ℝ) < (Q : ℝ) * (ℓ : ℝ) ^ a N := mul_pos hQ_real (pow_pos hℓ_pos _)
  let diffInt : ℤ := P * (ℓ : ℤ) ^ a N - (Q : ℤ) * sparsePrefixNum ℓ a N
  have hdiff_eq :
      (diffInt : ℝ) =
        (Q : ℝ) * (ℓ : ℝ) ^ a N * (x - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N) := by
    dsimp [diffInt]
    rw [hx_eq]
    push_cast
    have hp_ne : (ℓ : ℝ) ^ a N ≠ 0 := pow_ne_zero _ hℓ_pos.ne'
    field_simp [hQ_real.ne', hp_ne]
  have hdiff_pos : (0 : ℝ) < (diffInt : ℝ) := by
    rw [hdiff_eq]
    exact mul_pos hden_pos hpos
  have hdiff_int_ge1 : (1 : ℤ) ≤ diffInt := by
    have : (0 : ℤ) < diffInt := by exact_mod_cast hdiff_pos
    omega
  have hdiff_ge1 : (1 : ℝ) ≤ (diffInt : ℝ) := by exact_mod_cast hdiff_int_ge1
  have ha_le : a N ≤ a (N + 1) := ha.monotone (Nat.le_succ N)
  have hpow_split : (ℓ : ℝ) ^ a (N + 1) = (ℓ : ℝ) ^ a N * (ℓ : ℝ) ^ (a (N + 1) - a N) := by
    rw [← pow_add, Nat.add_sub_of_le ha_le]
  have hbound : (1 : ℝ) ≤ 2 * (Q : ℝ) / (ℓ : ℝ) ^ (a (N + 1) - a N) := by
    calc
      (1 : ℝ) ≤ (diffInt : ℝ) := hdiff_ge1
      _ = (Q : ℝ) * (ℓ : ℝ) ^ a N * (x - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N) := hdiff_eq
      _ ≤ (Q : ℝ) * (ℓ : ℝ) ^ a N * (2 / (ℓ : ℝ) ^ a (N + 1)) :=
            mul_le_mul_of_nonneg_left hle hden_pos.le
      _ = 2 * (Q : ℝ) / (ℓ : ℝ) ^ (a (N + 1) - a N) := by
            rw [hpow_split]
            have hp1 : (ℓ : ℝ) ^ a N ≠ 0 := pow_ne_zero _ hℓ_pos.ne'
            have hp2 : (ℓ : ℝ) ^ (a (N + 1) - a N) ≠ 0 := pow_ne_zero _ hℓ_pos.ne'
            field_simp [hp1, hp2]
  have hpow_le_2Q : (ℓ : ℝ) ^ (a (N + 1) - a N) ≤ 2 * (Q : ℝ) := by
    rwa [le_div_iff₀ (pow_pos hℓ_pos _), one_mul] at hbound
  have hN_ge' : Nat.ceil ((2 * (Q : ℝ)) / δ) ≤ N := hN_ge
  have hN_real : 2 * (Q : ℝ) / δ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN_ge')
  have hδN : 2 * (Q : ℝ) ≤ δ * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hN_real hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  have hδa : δ * (N : ℝ) ≤ δ * (a N : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast ha.id_le N) hδ.le
  have hgap_sub : δ * (a N : ℝ) ≤ ((a (N + 1) - a N : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha_le]
    linarith
  have h2Q_le_nat : 2 * Q ≤ a (N + 1) - a N := by
    exact_mod_cast hδN.trans (hδa.trans hgap_sub)
  have h2Q_lt_pow : 2 * Q < ℓ ^ (a (N + 1) - a N) := by
    calc
      2 * Q < 2 ^ (2 * Q) := Nat.lt_two_pow_self
      _ ≤ ℓ ^ (2 * Q) := Nat.pow_le_pow_left hℓ (2 * Q)
      _ ≤ ℓ ^ (a (N + 1) - a N) := Nat.pow_le_pow_right (by omega : 0 < ℓ) h2Q_le_nat
  have h2Q_lt_real : 2 * (Q : ℝ) < (ℓ : ℝ) ^ (a (N + 1) - a N) := by
    exact_mod_cast h2Q_lt_pow
  linarith

/- Section 3: Transcendence via Ridout's Prime-Power Theorem -/

/-- For any prime `ℓ` and strictly increasing `a` satisfying `(1 + δ) * a n ≤ a (n + 1)`
frequently, the series `∑' n : ℕ, ((ℓ : ℝ) ^ a n)⁻¹` is transcendental over `ℚ`. -/
theorem transcendental_sparse_prime_base_series
    (ℓ : ℕ) (hℓ : ℓ.Prime) (a : ℕ → ℕ) (ha : StrictMono a)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∃ᶠ n in Filter.atTop, (1 + δ) * (a n : ℝ) ≤ (a (n + 1) : ℝ)) :
    Transcendental ℚ (∑' n : ℕ, ((ℓ : ℝ) ^ a n)⁻¹) := by
  set x : ℝ := ∑' n : ℕ, ((ℓ : ℝ) ^ a n)⁻¹
  have hirr : Irrational x := irrational_sparse_prime_base_series hℓ.two_le ha hδ hgap
  intro hAlg
  have hnot_rat : x ∉ (algebraMap ℚ ℝ).range := by
    rintro ⟨q, hq⟩
    exact hirr ⟨q, by simpa using hq⟩
  have hdeg : 2 ≤ (minpoly ℚ x).natDegree :=
    (minpoly.two_le_natDegree_iff hAlg.isIntegral).mpr hnot_rat
  have hfin := PiTower.Round8RidoutPrimePower.ridout_prime_power x hAlg hdeg ℓ hℓ (δ / 2) (by linarith)
  set S : Set (ℤ × ℕ) :=
    {z : ℤ × ℕ | |x - (z.1 : ℝ) / (ℓ : ℝ) ^ z.2| < ((ℓ : ℝ) ^ z.2) ^ (-(1 + δ / 2))}
  obtain ⟨M, hM⟩ := (hfin.image Prod.snd).bddAbove
  let N₀ : ℕ := max (M + 1) (Nat.ceil (4 / δ))
  obtain ⟨N, hgapN, hN_ge⟩ := (hgap.and_eventually (Filter.eventually_ge_atTop N₀)).exists
  have hN_M : M + 1 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_δ : Nat.ceil (4 / δ) ≤ N := (le_max_right _ _).trans hN_ge
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_lt.le
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
  have haN_ge_N : (N : ℝ) ≤ (a N : ℝ) := by exact_mod_cast ha.id_le N
  have h2_le_half_δa : 2 ≤ (δ / 2) * (a N : ℝ) := by
    have h1 : 4 / δ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_δ)
    have h2 : 4 ≤ δ * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    linarith [mul_le_mul_of_nonneg_left haN_ge_N (by linarith : 0 ≤ δ / 2)]
  have htwo_lt_rpow : (2 : ℝ) < (ℓ : ℝ) ^ ((δ / 2) * (a N : ℝ)) := by
    have h1 : (2 : ℝ) < (ℓ : ℝ) ^ (2 : ℝ) := by
      have hsq : (ℓ : ℝ) ^ (2 : ℝ) = (ℓ : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [hsq]
      nlinarith
    have h2 : (ℓ : ℝ) ^ (2 : ℝ) ≤ (ℓ : ℝ) ^ ((δ / 2) * (a N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hℓ_ge1 h2_le_half_δa
    exact h1.trans_le h2
  have hrpow_next : (ℓ : ℝ) ^ ((1 + δ) * (a N : ℝ)) ≤ (ℓ : ℝ) ^ (a (N + 1) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hℓ_ge1 hgapN
  have hrpow_split :
      (ℓ : ℝ) ^ ((1 + δ) * (a N : ℝ)) =
        (ℓ : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) * (ℓ : ℝ) ^ ((δ / 2) * (a N : ℝ)) := by
    rw [← Real.rpow_add hℓ_pos]
    congr 1
    ring
  have hpow_next_pos : 0 < (ℓ : ℝ) ^ (a (N + 1) : ℝ) := Real.rpow_pos_of_pos hℓ_pos _
  have hpow_half_pos : 0 < (ℓ : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) := Real.rpow_pos_of_pos hℓ_pos _
  have h2_lt_ratio :
      2 * (ℓ : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) < (ℓ : ℝ) ^ (a (N + 1) : ℝ) := by
    calc
      2 * (ℓ : ℝ) ^ ((1 + δ / 2) * (a N : ℝ))
          = (ℓ : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) * 2 := mul_comm _ _
      _ < (ℓ : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)) * (ℓ : ℝ) ^ ((δ / 2) * (a N : ℝ)) :=
            mul_lt_mul_of_pos_left htwo_lt_rpow hpow_half_pos
      _ = (ℓ : ℝ) ^ ((1 + δ) * (a N : ℝ)) := hrpow_split.symm
      _ ≤ (ℓ : ℝ) ^ (a (N + 1) : ℝ) := hrpow_next
  have h2_div_lt :
      2 / (ℓ : ℝ) ^ a (N + 1) < ((ℓ : ℝ) ^ a N) ^ (-(1 + δ / 2)) := by
    have h1 : (ℓ : ℝ) ^ a (N + 1) = (ℓ : ℝ) ^ (a (N + 1) : ℝ) := (Real.rpow_natCast _ _).symm
    have h2 : ((ℓ : ℝ) ^ a N) ^ (-(1 + δ / 2)) = ((ℓ : ℝ) ^ ((1 + δ / 2) * (a N : ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast (ℓ : ℝ) (a N), ← Real.rpow_mul hℓ_pos.le,
        show (a N : ℝ) * -(1 + δ / 2) = -((1 + δ / 2) * (a N : ℝ)) by ring,
        Real.rpow_neg hℓ_pos.le]
    rw [h1, h2, inv_eq_one_div, div_lt_div_iff₀ hpow_next_pos hpow_half_pos, one_mul]
    exact h2_lt_ratio
  obtain ⟨hpos, hle⟩ := sparse_tail_bounds hℓ.two_le ha N
  change 0 < x - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N at hpos
  change x - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N ≤ 2 / (ℓ : ℝ) ^ a (N + 1) at hle
  have hmem : (sparsePrefixNum ℓ a N, a N) ∈ S := by
    change |x - (sparsePrefixNum ℓ a N : ℝ) / (ℓ : ℝ) ^ a N| < ((ℓ : ℝ) ^ a N) ^ (-(1 + δ / 2))
    rw [abs_of_pos hpos]
    exact hle.trans_lt h2_div_lt
  have haN_le_M : a N ≤ M := hM ⟨(sparsePrefixNum ℓ a N, a N), hmem, rfl⟩
  have hcontra : M + 1 ≤ M := hN_M.trans ((ha.id_le N).trans haN_le_M)
  omega

/- Section 4: Reciprocal Fibonacci Power Series and O3 Control -/

/-- The reciprocal Fibonacci power series `∑' n : ℕ, ((2 : ℝ) ^ Nat.fib (n + 2))⁻¹`
is transcendental over `ℚ`. -/
theorem transcendental_two_pow_inv_fib :
    Transcendental ℚ (∑' n : ℕ, ((2 : ℝ) ^ Nat.fib (n + 2))⁻¹) := by
  refine transcendental_sparse_prime_base_series 2 Nat.prime_two
    (fun n => Nat.fib (n + 2)) Nat.fib_add_two_strictMono (1 / 2) (by norm_num) ?_
  refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_)
  have hle : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_le_fib_succ
  have hrec : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    rw [show n + 1 + 2 = (n + 1) + 2 by omega, Nat.fib_add_two]
  have hle_nat : 3 * Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1 + 2) := by
    have h0 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have h1 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
    omega
  have hle_real : (3 : ℝ) * (Nat.fib (n + 2) : ℝ) ≤ 2 * (Nat.fib (n + 1 + 2) : ℝ) := by
    exact_mod_cast hle_nat
  linarith

/-- O3 necessity control: without a `1 + δ` gap (`a n = n`), the binary series sums to `2`. -/
theorem o3_geometric_two_rational :
    (∑' n : ℕ, ((2 : ℝ) ^ n)⁻¹) = 2 := by
  have h : (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) = fun n : ℕ => (2 : ℝ)⁻¹ ^ n := by
    ext n
    rw [inv_pow]
  rw [h]
  exact tsum_geometric_inv_two

end

end PiTower.Staging.W20B2SparsePrimeBaseSeries
