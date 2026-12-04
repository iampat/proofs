import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-
# Wave 30 Leaf B4: Partial-Fraction Series Evaluation (`tsum_partial_fractions`)

Establishes summability and exact evaluation of the Ball–Rivoal partial-fraction
series when the degree-1 residue sum vanishes, together with the O3 divergence control
showing that the residue-zero hypothesis cannot be dropped.
-/

namespace PiTower.Staging.W30B4TsumPartialFractions

open Filter Finset
open scoped Topology

/-- The real zeta value `ζ(i) = ∑_{k ≥ 0} 1 / (k + 1)^i` as a real series. -/
noncomputable def zetaR (i : ℕ) : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ i)

private lemma summable_zetaR_term {i : ℕ} (hi : 2 ≤ i) :
    Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ i) := by
  have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ i) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hshift : Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ i) :=
    (summable_nat_add_iff 1).mpr hp
  simpa [Nat.cast_add, Nat.cast_one] using hshift

private lemma sum_range_shift_eq_Icc (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range k, f (m + 1) = ∑ l ∈ Finset.Icc 1 k, f l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private lemma hasSum_shifted_pow {i : ℕ} (hi : 2 ≤ i) (k : ℕ) :
    HasSum (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1 + k) ^ i)
      (zetaR i - ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i) := by
  have hsum : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ i) :=
    summable_zetaR_term hi
  have hshifted : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1 + k) ^ i) := by
    have h1 : Summable (fun m : ℕ => (1 : ℝ) / (((m + k : ℕ) : ℝ) + 1) ^ i) :=
      (summable_nat_add_iff k).mpr hsum
    refine h1.congr (fun m => ?_)
    push_cast
    ring
  have hsplit := Summable.sum_add_tsum_nat_add k hsum
  have htail :
      (∑' m : ℕ, (1 : ℝ) / (((m + k : ℕ) : ℝ) + 1) ^ i) =
        ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1 + k) ^ i := by
    refine tsum_congr (fun m => ?_)
    push_cast
    ring
  have hhead :
      (∑ m ∈ Finset.range k, (1 : ℝ) / ((m : ℝ) + 1) ^ i) =
        ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i := by
    have hcast :
        (∑ m ∈ Finset.range k, (1 : ℝ) / ((m : ℝ) + 1) ^ i) =
          ∑ m ∈ Finset.range k, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ i := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      push_cast
      rfl
    rw [hcast]
    exact sum_range_shift_eq_Icc (fun l => (1 : ℝ) / (l : ℝ) ^ i) k
  rw [htail, hhead] at hsplit
  change (∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i) +
      ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1 + k) ^ i = zetaR i at hsplit
  exact (hshifted.hasSum_iff).mpr (eq_sub_of_add_eq' hsplit)

private lemma partial_sum_harmonic_diff (N k : ℕ) :
    ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1 + k) - 1 / ((m : ℝ) + 1)) =
      (∑ j ∈ Finset.range k, 1 / ((N : ℝ) + 1 + j)) -
        ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add]
    have h0 :
        (∑ j ∈ Finset.range k, (1 : ℝ) / (1 + j)) =
          ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) := by
      have hcast :
          (∑ j ∈ Finset.range k, (1 : ℝ) / (1 + j)) =
            ∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        push_cast
        ring
      rw [hcast]
      exact sum_range_shift_eq_Icc (fun l => (1 : ℝ) / (l : ℝ)) k
    rw [h0, sub_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hsucc :
        (∑ j ∈ Finset.range k, (1 : ℝ) / (((N + 1 : ℕ) : ℝ) + 1 + j)) +
            1 / ((N : ℝ) + 1) =
          (∑ j ∈ Finset.range k, 1 / ((N : ℝ) + 1 + j)) +
            1 / ((N : ℝ) + 1 + k) := by
      have h1 :
          ∑ j ∈ Finset.range (k + 1), 1 / ((N : ℝ) + 1 + j) =
            (∑ j ∈ Finset.range k, 1 / ((N : ℝ) + 1 + ((j + 1 : ℕ) : ℝ))) +
              1 / ((N : ℝ) + 1) := by
        simpa using Finset.sum_range_succ' (fun j => 1 / ((N : ℝ) + 1 + j)) k
      have h2 :
          ∑ j ∈ Finset.range (k + 1), 1 / ((N : ℝ) + 1 + j) =
            (∑ j ∈ Finset.range k, 1 / ((N : ℝ) + 1 + j)) +
              1 / ((N : ℝ) + 1 + k) := by
        simpa using Finset.sum_range_succ (fun j => 1 / ((N : ℝ) + 1 + j)) k
      have hcongr :
          ∑ j ∈ Finset.range k, 1 / ((N : ℝ) + 1 + ((j + 1 : ℕ) : ℝ)) =
            ∑ j ∈ Finset.range k, (1 : ℝ) / (((N + 1 : ℕ) : ℝ) + 1 + j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        push_cast
        ring
      rw [hcongr] at h1
      linarith
    linarith

private lemma tendsto_harmonic_diff_tail (k : ℕ) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range k, 1 / ((N : ℝ) + 1 + j))
      atTop (nhds 0) := by
  have hbase : Tendsto (fun N : ℕ => (k : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) := by
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    refine ht.congr (fun N => ?_)
    dsimp [Function.comp]
    push_cast
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase ?_ ?_
  · intro N
    refine Finset.sum_nonneg (fun j _ => by positivity)
  · intro N
    calc
      ∑ j ∈ Finset.range k, 1 / ((N : ℝ) + 1 + j)
          ≤ ∑ _j ∈ Finset.range k, 1 / ((N : ℝ) + 1) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            refine one_div_le_one_div_of_le (by positivity) ?_
            linarith [Nat.cast_nonneg (α := ℝ) j]
      _ = (k : ℝ) / ((N : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

private lemma summable_norm_harmonic_diff (k : ℕ) :
    Summable (fun m : ℕ => ‖1 / ((m : ℝ) + 1 + k) - 1 / ((m : ℝ) + 1)‖) := by
  have hmaj : Summable (fun m : ℕ => (k : ℝ) * (1 / ((m : ℝ) + 1) ^ 2)) :=
    (summable_zetaR_term (by decide : 2 ≤ 2)).mul_left (k : ℝ)
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hmaj
  have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (m : ℝ) + 1 + k := by positivity
  have hdiff :
      1 / ((m : ℝ) + 1 + k) - 1 / ((m : ℝ) + 1) =
        -(k : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 1 + k)) := by
    field_simp [hpos1.ne', hpos2.ne']
    ring
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg k),
    abs_of_pos (mul_pos hpos1 hpos2), mul_one_div]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg k) (sq_pos_of_pos hpos1) ?_
  rw [sq]
  refine mul_le_mul_of_nonneg_left ?_ hpos1.le
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma hasSum_harmonic_diff (k : ℕ) :
    HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1 + k) - 1 / ((m : ℝ) + 1))
      (- ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_harmonic_diff k)]
  have hcongr :
      (fun N : ℕ => ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1 + k) - 1 / ((m : ℝ) + 1))) =
        (fun N : ℕ =>
          (∑ j ∈ Finset.range k, 1 / ((N : ℝ) + 1 + j)) -
            ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ)) := by
    ext N
    exact partial_sum_harmonic_diff N k
  rw [hcongr]
  have hlim := (tendsto_harmonic_diff_tail k).sub_const (∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ))
  simpa using hlim

private lemma hasSum_i_eq_one (n : ℕ) (c : ℕ → ℕ → ℝ)
    (h1 : ∑ k ∈ Finset.range (n + 1), c 1 k = 0) :
    HasSum (fun m : ℕ => ∑ k ∈ Finset.range (n + 1), c 1 k / ((m : ℝ) + 1 + k))
      (- ∑ k ∈ Finset.range (n + 1), c 1 k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ)) := by
  have hsum :
      HasSum
        (fun m : ℕ =>
          ∑ k ∈ Finset.range (n + 1), c 1 k * (1 / ((m : ℝ) + 1 + k) - 1 / ((m : ℝ) + 1)))
        (∑ k ∈ Finset.range (n + 1), c 1 k * (- ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ))) :=
    hasSum_sum (fun k _ => (hasSum_harmonic_diff k).mul_left (c 1 k))
  have hfun :
      (fun m : ℕ =>
          ∑ k ∈ Finset.range (n + 1), c 1 k * (1 / ((m : ℝ) + 1 + k) - 1 / ((m : ℝ) + 1))) =
        (fun m : ℕ => ∑ k ∈ Finset.range (n + 1), c 1 k / ((m : ℝ) + 1 + k)) := by
    ext m
    calc
      ∑ k ∈ Finset.range (n + 1), c 1 k * (1 / ((m : ℝ) + 1 + k) - 1 / ((m : ℝ) + 1))
          = ∑ k ∈ Finset.range (n + 1),
              (c 1 k / ((m : ℝ) + 1 + k) - c 1 k * (1 / ((m : ℝ) + 1))) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            ring
      _ = (∑ k ∈ Finset.range (n + 1), c 1 k / ((m : ℝ) + 1 + k)) -
            (∑ k ∈ Finset.range (n + 1), c 1 k) * (1 / ((m : ℝ) + 1)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ k ∈ Finset.range (n + 1), c 1 k / ((m : ℝ) + 1 + k) := by
            rw [h1, zero_mul, sub_zero]
  have hval :
      (∑ k ∈ Finset.range (n + 1), c 1 k * (- ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ))) =
        - ∑ k ∈ Finset.range (n + 1), c 1 k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [hfun, hval] at hsum
  exact hsum

private lemma Icc_one_eq_insert (a : ℕ) (ha : 2 ≤ a) :
    Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

/-- Partial-fraction expansion of the Ball–Rivoal series when the `i = 1` residue sum vanishes. -/
theorem tsum_partial_fractions (n a : ℕ) (ha : 2 ≤ a) (c : ℕ → ℕ → ℝ)
    (h1 : ∑ k ∈ Finset.range (n + 1), c 1 k = 0) :
    Summable (fun m : ℕ => ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a,
      c i k / ((m : ℝ) + 1 + k) ^ i) ∧
    ∑' m : ℕ, ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a, c i k / ((m : ℝ) + 1 + k) ^ i
      = ∑ i ∈ Finset.Icc 2 a, (∑ k ∈ Finset.range (n + 1), c i k) * zetaR i
        - ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a,
            c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i := by
  have hIcc := Icc_one_eq_insert a ha
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 a := by simp
  have hone :
      HasSum (fun m : ℕ => ∑ k ∈ Finset.range (n + 1), c 1 k / ((m : ℝ) + 1 + k))
        (- ∑ k ∈ Finset.range (n + 1), c 1 k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ)) :=
    hasSum_i_eq_one n c h1
  have htail :
      HasSum
        (fun m : ℕ => ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 a,
          c i k / ((m : ℝ) + 1 + k) ^ i)
        (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 a,
          c i k * (zetaR i - ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i)) := by
    refine hasSum_sum (fun k _ => hasSum_sum (fun i hi => ?_))
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hsingle := (hasSum_shifted_pow hi2 k).mul_left (c i k)
    simpa only [mul_one_div] using hsingle
  have hcomb := hone.add htail
  have hfun :
      (fun m : ℕ =>
          (∑ k ∈ Finset.range (n + 1), c 1 k / ((m : ℝ) + 1 + k)) +
            ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 a,
              c i k / ((m : ℝ) + 1 + k) ^ i) =
        (fun m : ℕ => ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a,
          c i k / ((m : ℝ) + 1 + k) ^ i) := by
    ext m
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hIcc, Finset.sum_insert hnot, pow_one]
  have hval :
      (- ∑ k ∈ Finset.range (n + 1), c 1 k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ)) +
          (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 a,
            c i k * (zetaR i - ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i)) =
        ∑ i ∈ Finset.Icc 2 a, (∑ k ∈ Finset.range (n + 1), c i k) * zetaR i -
          ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a,
            c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i := by
    have hsplit_inner :
        (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 a,
          c i k * (zetaR i - ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i)) =
          (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 a, c i k * zetaR i) -
            (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 a,
              c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have hswap :
        (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 a, c i k * zetaR i) =
          ∑ i ∈ Finset.Icc 2 a, (∑ k ∈ Finset.range (n + 1), c i k) * zetaR i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
    have htail_merge :
        (∑ k ∈ Finset.range (n + 1), c 1 k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ)) +
            (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 a,
              c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i) =
          ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 a,
            c i k * ∑ l ∈ Finset.Icc 1 k, 1 / (l : ℝ) ^ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hIcc, Finset.sum_insert hnot]
      simp only [pow_one]
    rw [hsplit_inner, hswap]
    linarith
  rw [hfun, hval] at hcomb
  exact ⟨hcomb.summable, hcomb.tsum_eq⟩

/-- O3 control for B4: without `∑_k c 1 k = 0` the series diverges (harmonic series). -/
theorem o3_tsum_partial_fractions_needs_residue_zero :
    ¬ Summable (fun m : ℕ => ∑ k ∈ Finset.range (0 + 1), ∑ i ∈ Finset.Icc 1 2,
      (if i = 1 then (1 : ℝ) else 0) / ((m : ℝ) + 1 + k) ^ i) := by
  intro hsum
  have hcongr :
      (fun m : ℕ => ∑ k ∈ Finset.range (0 + 1), ∑ i ∈ Finset.Icc 1 2,
        (if i = 1 then (1 : ℝ) else 0) / ((m : ℝ) + 1 + k) ^ i) =
        (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    ext m
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [Finset.sum_congr rfl (fun _ _ => by rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)])]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    push_cast
    norm_num
  rw [hcongr] at hsum
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff 1).mp hsum
  exact Real.not_summable_one_div_natCast hharm

end PiTower.Staging.W30B4TsumPartialFractions
