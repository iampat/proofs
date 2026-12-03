import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-
# Ball-Rivoal Kernel Bounds and Chebyshev LCM Upper Bound

Elementary upper and lower bounds for the Ball-Rivoal kernel `R_n(t)` and series `S_n`,
together with the Chebyshev bound `Nat.lcmUpto n ≤ 220 ^ n` and the small-positive-integer
vanishing control `o3_brKernel_vanishes_at_small_pos`.
-/

namespace PiTower.Round8BallRivoalKernelBounds

/-- The Ball-Rivoal kernel `R_n(t)`. -/
noncomputable def brKernel (a r n : ℕ) (t : ℝ) : ℝ :=
  (n.factorial : ℝ) ^ (a - 2 * r) * (∏ j ∈ Finset.Icc 1 (r * n), (t - j)) *
    (∏ j ∈ Finset.Icc 1 (r * n), (t + n + j)) / (∏ j ∈ Finset.range (n + 1), (t + j)) ^ a

/-- The Ball-Rivoal sum `S_n = ∑_{k ≥ 1} R_n(k)`. -/
noncomputable def brSum (a r n : ℕ) : ℝ := ∑' k : ℕ, brKernel a r n (k + 1)

/-- O3 control: every term at positive integer `k + 1 ≤ r * n` vanishes because the
first numerator product contains the zero factor `(k + 1) - (k + 1)`. -/
theorem o3_brKernel_vanishes_at_small_pos (a r n k : ℕ) (hk : k + 1 ≤ r * n) :
    brKernel a r n ((k : ℝ) + 1) = 0 := by
  have hmem : k + 1 ∈ Finset.Icc 1 (r * n) := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
  have hzero : ((k : ℝ) + 1) - ((k + 1 : ℕ) : ℝ) = 0 := by
    push_cast
    ring
  have hprod : ∏ j ∈ Finset.Icc 1 (r * n), (((k : ℝ) + 1) - (j : ℝ)) = 0 :=
    Finset.prod_eq_zero hmem hzero
  simp [brKernel, hprod]

/-- Nonnegativity of the Ball-Rivoal kernel at every positive integer `k + 1`. -/
theorem brKernel_nonneg (a r n k : ℕ) : 0 ≤ brKernel a r n ((k : ℝ) + 1) := by
  by_cases hk : k + 1 ≤ r * n
  · rw [o3_brKernel_vanishes_at_small_pos a r n k hk]
  · have hlt : r * n < k + 1 := Nat.lt_of_not_le hk
    unfold brKernel
    refine div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ?_) ?_) ?_
    · refine Finset.prod_nonneg fun j hj => ?_
      have hjle : j ≤ r * n := (Finset.mem_Icc.mp hj).2
      have hjk : (j : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast (hjle.trans hlt.le)
      linarith
    · exact Finset.prod_nonneg fun j _ => by positivity
    · exact pow_nonneg (Finset.prod_nonneg fun j _ => by positivity) _

private lemma prod_range_add_one_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.range n, ((j : ℝ) + 1) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring

private lemma sum_inv_add_two_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hpos1 : (0 : ℝ) < ((N : ℝ) + 1) * ((N : ℝ) + 2) := by positivity
      have hle_den : ((N : ℝ) + 1) * ((N : ℝ) + 2) ≤ ((N : ℝ) + 2) ^ 2 := by
        nlinarith
      have hstep :
          (1 : ℝ) / ((N : ℝ) + 2) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) := by
        have hdiff :
            (1 : ℝ) / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) =
              1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
          field_simp
          ring
        rw [hdiff]
        exact one_div_le_one_div_of_le hpos1 hle_den
      have hcast : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by
        push_cast
        ring
      rw [hcast]
      linarith [ih, hstep]

private lemma sum_inv_add_one_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  cases N with
  | zero => simp
  | succ M =>
      rw [Finset.sum_range_succ']
      have hshift :
          (∑ k ∈ Finset.range M, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) =
            ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        ring
      rw [hshift]
      simp only [Nat.cast_zero, zero_add, one_pow, div_one]
      have hbound := sum_inv_add_two_sq_le M
      have hinv : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
      linarith [hbound, hinv]

private lemma brKernel_le_const_mul_inv_pow (a r n k : ℕ) (hr : 1 ≤ r) (hra : 2 * r < a) :
    brKernel a r n ((k : ℝ) + 1) ≤
      ((3 : ℝ) ^ r / (r : ℝ) ^ (a - 2 * r)) ^ n * (1 / ((k : ℝ) + 1 + (n : ℝ)) ^ a) := by
  by_cases hk : k + 1 ≤ r * n
  · rw [o3_brKernel_vanishes_at_small_pos a r n k hk]
    positivity
  · have hlt : r * n < k + 1 := Nat.lt_of_not_le hk
    set t : ℝ := (k : ℝ) + 1
    set P : ℝ := ∏ j ∈ Finset.range n, (t + (j : ℝ))
    have ht_pos : 0 < t := by positivity
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
    have hrn_le_t : (r : ℝ) * (n : ℝ) ≤ t := by
      dsimp [t]
      exact_mod_cast hlt.le
    have hn_le_rn : n ≤ r * n := by
      simpa [one_mul] using Nat.mul_le_mul_right n hr
    have hn_le_t : (n : ℝ) ≤ t := by
      dsimp [t]
      exact_mod_cast (hn_le_rn.trans hlt.le)
    have hP_pos : 0 < P := Finset.prod_pos fun j _ => by positivity
    have hprod1 : ∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ)) ≤ t ^ (r * n) := by
      have hsub :
          ∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ)) ≤ ∏ _j ∈ Finset.Icc 1 (r * n), t := by
        refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j _ => ?_)
        · have hjle : j ≤ r * n := (Finset.mem_Icc.mp hj).2
          have hj_le_t : (j : ℝ) ≤ t := by
            dsimp [t]
            exact_mod_cast (hjle.trans hlt.le)
          linarith [hj_le_t]
        · have hjpos : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith [hjpos]
      simpa [Finset.prod_const, Nat.card_Icc] using hsub
    have htn_le_P : t ^ n ≤ P := by
      have hsub : ∏ _j ∈ Finset.range n, t ≤ ∏ j ∈ Finset.range n, (t + (j : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ => ht_pos.le) (fun j _ => by
          have hjnonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith [hjnonneg])
      simpa [Finset.prod_const, Finset.card_range] using hsub
    have htrn_le_Pr : t ^ (r * n) ≤ P ^ r := by
      have hpow := pow_le_pow_left₀ (pow_nonneg ht_pos.le n) htn_le_P r
      rwa [← pow_mul, mul_comm n r] at hpow
    have hprod1_P : ∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ)) ≤ P ^ r :=
      hprod1.trans htrn_le_Pr
    have hprod2 :
        ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)) ≤ (3 : ℝ) ^ (r * n) * t ^ (r * n) := by
      have hsub :
          ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)) ≤
            ∏ _j ∈ Finset.Icc 1 (r * n), (3 * t) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => ?_)
        have hjle : j ≤ r * n := (Finset.mem_Icc.mp hj).2
        have hj_le_t : (j : ℝ) ≤ t := by
          dsimp [t]
          exact_mod_cast (hjle.trans hlt.le)
        linarith [hn_le_t, hj_le_t]
      calc
        ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)) ≤ (3 * t) ^ (r * n) := by
          simpa [Finset.prod_const, Nat.card_Icc] using hsub
        _ = (3 : ℝ) ^ (r * n) * t ^ (r * n) := mul_pow 3 t (r * n)
    have hprod2_P :
        ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)) ≤ (3 : ℝ) ^ (r * n) * P ^ r :=
      hprod2.trans (mul_le_mul_of_nonneg_left htrn_le_Pr (by positivity))
    have hfact_le : (r : ℝ) ^ n * (n.factorial : ℝ) ≤ P := by
      have hrewrite :
          (r : ℝ) ^ n * (n.factorial : ℝ) =
            ∏ j ∈ Finset.range n, (r : ℝ) * ((j : ℝ) + 1) := by
        rw [← prod_range_add_one_eq_factorial, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range]
      rw [hrewrite]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => ?_)
      have hjlt : j + 1 ≤ n := Finset.mem_range.mp hj
      have hjmul : (r : ℝ) * ((j : ℝ) + 1) ≤ (r : ℝ) * (n : ℝ) := by
        have hnat : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjlt
        exact mul_le_mul_of_nonneg_left hnat hr_pos.le
      have hjnonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith [hrn_le_t, hjmul, hjnonneg]
    have hfact_div : (n.factorial : ℝ) ≤ P / (r : ℝ) ^ n := by
      rw [le_div_iff₀ (pow_pos hr_pos n)]
      linarith [hfact_le]
    have hfact_pow :
        (n.factorial : ℝ) ^ (a - 2 * r) ≤ (P / (r : ℝ) ^ n) ^ (a - 2 * r) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hfact_div (a - 2 * r)
    have hnum :
        (n.factorial : ℝ) ^ (a - 2 * r) *
            (∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ))) *
            (∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ))) ≤
          (P / (r : ℝ) ^ n) ^ (a - 2 * r) * (P ^ r * ((3 : ℝ) ^ (r * n) * P ^ r)) := by
      have hprod1_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ)) := by
        refine Finset.prod_nonneg fun j hj => ?_
        have hjle : j ≤ r * n := (Finset.mem_Icc.mp hj).2
        have hj_le_t : (j : ℝ) ≤ t := by
          dsimp [t]
          exact_mod_cast (hjle.trans hlt.le)
        linarith [hj_le_t]
      have hprod2_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have h12 :
          (∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ))) *
              (∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ))) ≤
            P ^ r * ((3 : ℝ) ^ (r * n) * P ^ r) :=
        mul_le_mul hprod1_P hprod2_P hprod2_nonneg (pow_nonneg hP_pos.le r)
      rw [mul_assoc]
      exact mul_le_mul hfact_pow h12 (mul_nonneg hprod1_nonneg hprod2_nonneg)
        (pow_nonneg (div_nonneg hP_pos.le (pow_nonneg hr_pos.le n)) (a - 2 * r))
    have hden_eq :
        (∏ j ∈ Finset.range (n + 1), (t + (j : ℝ))) ^ a = P ^ a * (t + (n : ℝ)) ^ a := by
      rw [Finset.prod_range_succ, mul_pow]
    have hden_pos : 0 < (∏ j ∈ Finset.range (n + 1), (t + (j : ℝ))) ^ a := by
      rw [hden_eq]
      exact mul_pos (pow_pos hP_pos a) (pow_pos (by positivity) a)
    have hrhs_eq :
        ((P / (r : ℝ) ^ n) ^ (a - 2 * r) * (P ^ r * ((3 : ℝ) ^ (r * n) * P ^ r))) /
            (P ^ a * (t + (n : ℝ)) ^ a) =
          ((3 : ℝ) ^ r / (r : ℝ) ^ (a - 2 * r)) ^ n * (1 / (t + (n : ℝ)) ^ a) := by
      have hPa_ne : P ^ a ≠ 0 := (pow_pos hP_pos a).ne'
      have hra_le : 2 * r ≤ a := hra.le
      have hP_exp : P ^ (a - 2 * r) * (P ^ r) ^ 2 = P ^ a := by
        rw [← pow_mul, ← pow_add, mul_comm r 2, Nat.sub_add_cancel hra_le]
      have h3 : (3 : ℝ) ^ (r * n) = ((3 : ℝ) ^ r) ^ n := by rw [pow_mul]
      have hrn : ((r : ℝ) ^ n) ^ (a - 2 * r) = ((r : ℝ) ^ (a - 2 * r)) ^ n := by
        rw [← pow_mul, mul_comm n (a - 2 * r), pow_mul]
      rw [div_pow, div_pow, h3, hrn]
      have hrn_ne : ((r : ℝ) ^ (a - 2 * r)) ^ n ≠ 0 :=
        (pow_pos (pow_pos hr_pos (a - 2 * r)) n).ne'
      have htn_ne : (t + (n : ℝ)) ^ a ≠ 0 := (pow_pos (by positivity) a).ne'
      field_simp [hPa_ne, hrn_ne, htn_ne]
      exact hP_exp
    unfold brKernel
    calc
      (n.factorial : ℝ) ^ (a - 2 * r) * (∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ))) *
            (∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ))) /
          (∏ j ∈ Finset.range (n + 1), (t + (j : ℝ))) ^ a ≤
        ((P / (r : ℝ) ^ n) ^ (a - 2 * r) * (P ^ r * ((3 : ℝ) ^ (r * n) * P ^ r))) /
          (∏ j ∈ Finset.range (n + 1), (t + (j : ℝ))) ^ a :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = ((3 : ℝ) ^ r / (r : ℝ) ^ (a - 2 * r)) ^ n * (1 / (t + (n : ℝ)) ^ a) := by
          rw [hden_eq, hrhs_eq]

/-- Summability of the Ball-Rivoal series `k ↦ R_n(k + 1)` for `1 ≤ r` and `2 * r < a`. -/
theorem summable_brKernel (a r n : ℕ) (hr : 1 ≤ r) (hra : 2 * r < a) :
    Summable (fun k : ℕ => brKernel a r n ((k : ℝ) + 1)) := by
  refine summable_of_sum_range_le
    (c := (((3 : ℝ) ^ r / (r : ℝ) ^ (a - 2 * r)) ^ n) * 2)
    (fun k => brKernel_nonneg a r n k) (fun N => ?_)
  set C : ℝ := ((3 : ℝ) ^ r / (r : ℝ) ^ (a - 2 * r)) ^ n
  have hC_nonneg : 0 ≤ C := by positivity
  have ha2 : 2 ≤ a := by omega
  have hterm : ∀ k : ℕ, brKernel a r n ((k : ℝ) + 1) ≤ C * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [hk0]
    have hpow2_le : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1 + (n : ℝ)) ^ a := by
      have h1 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ a := pow_le_pow_right₀ hk1 ha2
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h2 : ((k : ℝ) + 1) ^ a ≤ ((k : ℝ) + 1 + (n : ℝ)) ^ a :=
        pow_le_pow_left₀ (by positivity) (by linarith [hn0]) a
      exact h1.trans h2
    have hinv_le : 1 / ((k : ℝ) + 1 + (n : ℝ)) ^ a ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hpow2_le
    exact (brKernel_le_const_mul_inv_pow a r n k hr hra).trans
      (mul_le_mul_of_nonneg_left hinv_le hC_nonneg)
  calc
    ∑ k ∈ Finset.range N, brKernel a r n ((k : ℝ) + 1) ≤
        ∑ k ∈ Finset.range N, C * (1 / ((k : ℝ) + 1) ^ 2) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = C * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_inv_add_one_sq_le_two N) hC_nonneg

/-- Elementary exponential upper bound on the Ball-Rivoal sum `S_n`. -/
theorem brSum_upper (a r n : ℕ) (hr : 1 ≤ r) (hra : 2 * r < a) (hn : 1 ≤ n) :
    brSum a r n ≤ 2 * ((3 : ℝ) ^ r / (r : ℝ) ^ (a - 2 * r)) ^ n := by
  unfold brSum
  refine Real.tsum_le_of_sum_range_le (fun k => brKernel_nonneg a r n k) (fun N => ?_)
  set C : ℝ := ((3 : ℝ) ^ r / (r : ℝ) ^ (a - 2 * r)) ^ n
  have hC_nonneg : 0 ≤ C := by positivity
  have ha2 : 2 ≤ a := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hterm : ∀ k : ℕ, brKernel a r n ((k : ℝ) + 1) ≤ C * (1 / ((k : ℝ) + 2) ^ 2) := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [hk0]
    have hpow2_le : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 1 + (n : ℝ)) ^ a := by
      have h1 : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 2) ^ a := pow_le_pow_right₀ hk2 ha2
      have h2 : ((k : ℝ) + 2) ^ a ≤ ((k : ℝ) + 1 + (n : ℝ)) ^ a :=
        pow_le_pow_left₀ (by positivity) (by linarith [hn1]) a
      exact h1.trans h2
    have hinv_le : 1 / ((k : ℝ) + 1 + (n : ℝ)) ^ a ≤ 1 / ((k : ℝ) + 2) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hpow2_le
    exact (brKernel_le_const_mul_inv_pow a r n k hr hra).trans
      (mul_le_mul_of_nonneg_left hinv_le hC_nonneg)
  have hsum_le : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 := by
    have h1 := sum_inv_add_two_sq_le N
    have h2 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith [h1, h2]
  calc
    ∑ k ∈ Finset.range N, brKernel a r n ((k : ℝ) + 1) ≤
        ∑ k ∈ Finset.range N, C * (1 / ((k : ℝ) + 2) ^ 2) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = C * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hsum_le hC_nonneg
    _ ≤ 2 * C := by linarith [hC_nonneg]

private lemma pow_self_le_three_pow_mul_factorial (n : ℕ) :
    (n : ℝ) ^ n ≤ (3 : ℝ) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      cases n with
      | zero => norm_num
      | succ m =>
          set k : ℕ := m + 1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hexp1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
            simpa [add_comm] using Real.add_one_le_exp (1 / (k : ℝ))
          have hexp_pow : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
            calc
              (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
                pow_le_pow_left₀ (by positivity) hexp1 k
              _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul (1 / (k : ℝ)) k).symm
              _ = Real.exp 1 := by
                rw [mul_one_div_cancel hk_pos.ne']
          have hthree : (1 + 1 / (k : ℝ)) ^ k ≤ 3 :=
            hexp_pow.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
          have hk1_pow : ((k : ℝ) + 1) ^ k ≤ 3 * (k : ℝ) ^ k := by
            have hdecomp : (k : ℝ) + 1 = (1 + 1 / (k : ℝ)) * (k : ℝ) := by
              field_simp [hk_pos.ne']
            calc
              ((k : ℝ) + 1) ^ k = ((1 + 1 / (k : ℝ)) * (k : ℝ)) ^ k := by rw [hdecomp]
              _ = (1 + 1 / (k : ℝ)) ^ k * (k : ℝ) ^ k := mul_pow _ _ k
              _ ≤ 3 * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right hthree (pow_nonneg hk_pos.le k)
          have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
          have hpow3 : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := pow_succ' 3 k
          have hstep :
              ((k : ℝ) + 1) ^ (k + 1) ≤ (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
            calc
              ((k : ℝ) + 1) ^ (k + 1) = ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1) := pow_succ _ k
              _ ≤ (3 * (k : ℝ) ^ k) * ((k : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right hk1_pow (by positivity)
              _ ≤ (3 * ((3 : ℝ) ^ k * (k.factorial : ℝ))) * ((k : ℝ) + 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left ih (by norm_num)
              _ = (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
                rw [hfac, hpow3]
                ring
          simpa [k] using hstep

/-- Elementary exponential lower bound on the Ball-Rivoal sum `S_n` from the single term
`t = 2 * r * n`. -/
theorem brSum_lower (a r n : ℕ) (hr : 1 ≤ r) (hra : 2 * r < a) (hn : 1 ≤ n) :
    (1 / (2 * (r : ℝ) + 1)) ^ a * ((1 / (18 * (r : ℝ))) ^ a) ^ n ≤ brSum a r n := by
  have hrn_pos : 1 ≤ 2 * r * n := by nlinarith [hr, hn]
  set k0 : ℕ := 2 * r * n - 1
  have hk0_succ : k0 + 1 = 2 * r * n := Nat.sub_add_cancel hrn_pos
  have hk0_real : (k0 : ℝ) + 1 = 2 * (r : ℝ) * (n : ℝ) := by
    exact_mod_cast hk0_succ
  have hle_sum : brKernel a r n ((k0 : ℝ) + 1) ≤ brSum a r n := by
    unfold brSum
    exact Summable.le_tsum (summable_brKernel a r n hr hra) k0 (fun m _ => brKernel_nonneg a r n m)
  suffices hsingle :
      (1 / (2 * (r : ℝ) + 1)) ^ a * ((1 / (18 * (r : ℝ))) ^ a) ^ n ≤
        brKernel a r n (2 * (r : ℝ) * (n : ℝ)) by
    rw [hk0_real] at hle_sum
    exact hsingle.trans hle_sum
  set t : ℝ := 2 * (r : ℝ) * (n : ℝ)
  set N : ℝ :=
    (n.factorial : ℝ) ^ (a - 2 * r) * (∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ))) *
      (∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)))
  set D : ℝ := (∏ j ∈ Finset.range (n + 1), (t + (j : ℝ))) ^ a
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have h1_le_3pow : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hpow_fact :
      ((n : ℝ) ^ n) ^ (a - 2 * r) ≤ ((3 : ℝ) ^ n) ^ a * (n.factorial : ℝ) ^ (a - 2 * r) := by
    have h1 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg n) n)
      (pow_self_le_three_pow_mul_factorial n) (a - 2 * r)
    rw [mul_pow] at h1
    have h3 : ((3 : ℝ) ^ n) ^ (a - 2 * r) ≤ ((3 : ℝ) ^ n) ^ a :=
      pow_le_pow_right₀ h1_le_3pow (Nat.sub_le a (2 * r))
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg (Nat.cast_nonneg _) (a - 2 * r)))
  have hprod1_lower : ((n : ℝ) ^ n) ^ r ≤ ∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ)) := by
    have hsub :
        ∏ _j ∈ Finset.Icc 1 (r * n), (n : ℝ) ≤
          ∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg n) (fun j hj => ?_)
      have hjle : j ≤ r * n := (Finset.mem_Icc.mp hj).2
      have hj_real : (j : ℝ) ≤ (r : ℝ) * (n : ℝ) := by exact_mod_cast hjle
      have hrn_ge_n : (n : ℝ) ≤ (r : ℝ) * (n : ℝ) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hr_ge1 (Nat.cast_nonneg n)
      dsimp [t]
      linarith [hj_real, hrn_ge_n]
    calc
      ((n : ℝ) ^ n) ^ r = (n : ℝ) ^ (r * n) := by rw [← pow_mul, mul_comm n r]
      _ = ∏ _j ∈ Finset.Icc 1 (r * n), (n : ℝ) := by simp [Finset.prod_const, Nat.card_Icc]
      _ ≤ ∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ)) := hsub
  have hprod2_lower : ((n : ℝ) ^ n) ^ r ≤ ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)) := by
    have hsub :
        ∏ _j ∈ Finset.Icc 1 (r * n), (n : ℝ) ≤
          ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg n) (fun j _ => ?_)
      have ht_nonneg : 0 ≤ t := by positivity
      have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith [ht_nonneg, hj_nonneg]
    calc
      ((n : ℝ) ^ n) ^ r = (n : ℝ) ^ (r * n) := by rw [← pow_mul, mul_comm n r]
      _ = ∏ _j ∈ Finset.Icc 1 (r * n), (n : ℝ) := by simp [Finset.prod_const, Nat.card_Icc]
      _ ≤ ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)) := hsub
  have hnum_lower : ((n : ℝ) ^ n) ^ a ≤ ((3 : ℝ) ^ n) ^ a * N := by
    have h12 :
        ((n : ℝ) ^ n) ^ (a - 2 * r) * (((n : ℝ) ^ n) ^ r * ((n : ℝ) ^ n) ^ r) ≤
          (((3 : ℝ) ^ n) ^ a * (n.factorial : ℝ) ^ (a - 2 * r)) *
            ((∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℝ))) *
              (∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℝ) + (j : ℝ)))) :=
      mul_le_mul hpow_fact
        (mul_le_mul hprod1_lower hprod2_lower (by positivity)
          ((by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ n) ^ r).trans hprod1_lower))
        (by positivity) (by positivity)
    have hpow_sum :
        ((n : ℝ) ^ n) ^ (a - 2 * r) * (((n : ℝ) ^ n) ^ r * ((n : ℝ) ^ n) ^ r) =
          ((n : ℝ) ^ n) ^ a := by
      rw [← pow_add, ← pow_add, ← add_assoc]
      have hexp : (a - 2 * r) + r + r = a := by omega
      rw [hexp]
    rw [hpow_sum] at h12
    refine h12.trans_eq ?_
    dsimp [N]
    ring
  have hden_prod :
      ∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ≤ ((2 * (r : ℝ) + 1) * (n : ℝ)) ^ (n + 1) := by
    have hsub :
        ∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ≤
          ∏ _j ∈ Finset.range (n + 1), ((2 * (r : ℝ) + 1) * (n : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => ?_)
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj_real : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjle
      dsimp [t]
      linarith [hj_real]
    simpa [Finset.prod_const, Finset.card_range] using hsub
  have hn_lt_two_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h3_le_9r : 3 * (2 * (r : ℝ) + 1) ≤ 9 * (r : ℝ) := by linarith [hr_ge1]
  have hden_scaled :
      (3 : ℝ) ^ n * ∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ≤
        (2 * (r : ℝ) + 1) * (18 * (r : ℝ)) ^ n * (n : ℝ) ^ n := by
    have h1 :
        (3 : ℝ) ^ n * ∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ≤
          (3 : ℝ) ^ n * ((2 * (r : ℝ) + 1) * (n : ℝ)) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hden_prod (by positivity)
    have h2 :
        (3 : ℝ) ^ n * ((2 * (r : ℝ) + 1) * (n : ℝ)) ^ (n + 1) =
          (2 * (r : ℝ) + 1) * ((n : ℝ) * (3 * (2 * (r : ℝ) + 1)) ^ n) * (n : ℝ) ^ n := by
      rw [pow_succ, mul_pow, mul_pow]
      ring
    have h3 :
        (n : ℝ) * (3 * (2 * (r : ℝ) + 1)) ^ n ≤ (2 : ℝ) ^ n * (9 * (r : ℝ)) ^ n :=
      mul_le_mul hn_lt_two_pow (pow_le_pow_left₀ (by positivity) h3_le_9r n)
        (by positivity) (by positivity)
    have h4 : (2 : ℝ) ^ n * (9 * (r : ℝ)) ^ n = (18 * (r : ℝ)) ^ n := by
      rw [← mul_pow, ← mul_assoc]
      norm_num
    rw [h4] at h3
    calc
      (3 : ℝ) ^ n * ∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ≤
          (2 * (r : ℝ) + 1) * ((n : ℝ) * (3 * (2 * (r : ℝ) + 1)) ^ n) * (n : ℝ) ^ n := by
        linarith [h1, h2]
      _ ≤ (2 * (r : ℝ) + 1) * (18 * (r : ℝ)) ^ n * (n : ℝ) ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
  set B : ℝ := (2 * (r : ℝ) + 1) ^ a * ((18 * (r : ℝ)) ^ a) ^ n
  have hden_pow : ((3 : ℝ) ^ n) ^ a * D ≤ B * ((n : ℝ) ^ n) ^ a := by
    have hpow := pow_le_pow_left₀ (by positivity) hden_scaled a
    rw [mul_pow, mul_pow, mul_pow, pow_right_comm (18 * (r : ℝ)) n a] at hpow
    simpa [D, B] using hpow
  have hcomb : ((3 : ℝ) ^ n) ^ a * D ≤ ((3 : ℝ) ^ n) ^ a * (B * N) := by
    have hB_nonneg : 0 ≤ B := by positivity
    calc
      ((3 : ℝ) ^ n) ^ a * D ≤ B * ((n : ℝ) ^ n) ^ a := hden_pow
      _ ≤ B * (((3 : ℝ) ^ n) ^ a * N) := mul_le_mul_of_nonneg_left hnum_lower hB_nonneg
      _ = ((3 : ℝ) ^ n) ^ a * (B * N) := by ring
  have hD_le_BN : D ≤ B * N := le_of_mul_le_mul_left hcomb (by positivity)
  have hB_pos : 0 < B :=
    mul_pos (pow_pos (by linarith [hr_ge1]) a) (pow_pos (pow_pos (by linarith [hr_ge1]) a) n)
  have hD_pos : 0 < D := by
    have ht_pos : 0 < t :=
      mul_pos (mul_pos (by norm_num) (by linarith [hr_ge1])) (Nat.cast_pos.mpr hn)
    refine pow_pos (Finset.prod_pos fun j _ => ?_) a
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith [ht_pos, hj_nonneg]
  have hlhs_eq :
      (1 / (2 * (r : ℝ) + 1)) ^ a * ((1 / (18 * (r : ℝ))) ^ a) ^ n = 1 / B := by
    rw [one_div_pow, one_div_pow, one_div_pow, one_div_mul_one_div]
  rw [hlhs_eq]
  change 1 / B ≤ N / D
  rw [div_le_div_iff₀ hB_pos hD_pos]
  linarith [hD_le_BN]

/-- Chebyshev exponential upper bound `Nat.lcmUpto n ≤ 220 ^ n` for all `n : ℕ`. -/
theorem lcmUpto_le_220_pow (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ (220 : ℝ) ^ n := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos n)
  have hlog : Real.log (Nat.lcmUpto n : ℝ) ≤ (Real.log 4 + 4) * (n : ℝ) := by
    rw [← Chebyshev.psi_eq_log_lcmUpto n]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hexp : (Nat.lcmUpto n : ℝ) ≤ Real.exp ((Real.log 4 + 4) * (n : ℝ)) := by
    calc
      (Nat.lcmUpto n : ℝ) = Real.exp (Real.log (Nat.lcmUpto n : ℝ)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp ((Real.log 4 + 4) * (n : ℝ)) := Real.exp_le_exp.mpr hlog
  have hexp_eq : Real.exp ((Real.log 4 + 4) * (n : ℝ)) = (4 * Real.exp 4) ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have hexp4_le : Real.exp 4 ≤ (2.72 : ℝ) ^ 4 := by
    have h1 : Real.exp 1 ≤ (2.72 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      have hcast : (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 := by norm_num
      rw [hcast, Real.exp_nat_mul]
    rw [h4]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
  have hbase : 4 * Real.exp 4 ≤ (220 : ℝ) := by
    have hnum : (4 : ℝ) * (2.72 : ℝ) ^ 4 ≤ 220 := by norm_num
    linarith [hexp4_le, hnum]
  calc
    (Nat.lcmUpto n : ℝ) ≤ (4 * Real.exp 4) ^ n := by rwa [← hexp_eq]
    _ ≤ (220 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbase n

end PiTower.Round8BallRivoalKernelBounds
