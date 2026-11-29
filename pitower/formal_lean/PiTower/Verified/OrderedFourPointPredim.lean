import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import PiTower.Verified.ExponentialFieldBarrier

/-!
# Ordered cut consistency and the generic four-point real tower (`PiTower.Verified.OrderedFourPointPredim`)

Clean-room formalization of two finite ingredients of Theorem B (the ordered involutive ELA
barrier) in `curriculum_memory/ORDERED_EXP_BARRIER_STUDY.md` §6.

1. **AM-GM and cut consistency (§6.2, steps `(e_ℝ)` and `(l_ℝ)`).**
   * `real_weighted_am_gm`: `∏ uᵢ ^ wᵢ ≤ ∑ wᵢ uᵢ` over `ℝ`, via `log t ≤ t - 1`.
   * `two_point_am_gm`: `u^p v^q ≤ ((p u + q v)/(p+q))^(p+q)` in **any** ordered field, strict
     when `q ≥ 1` and `u ≠ v` (Bernoulli induction; no roots or logarithms needed).
   * `ordered_cut_exp_consistency(_pow)` and `ordered_cut_log_consistency`: for an ordered partial
     exponential `E` on a `ℚ`-subspace `D` of an ordered field (`E 0 = 1`, homomorphism on `D`,
     strict Taylor bound `1 + x < E x` for `x ≠ 0`), every lower bound of the cut defining a free
     real `E`-value (resp. real logarithm) lies strictly below every upper bound.
   The study applies these in a non-archimedean real closed field, so they are stated over a general
   ordered field rather than deduced from the real AM-GM.
2. **Generic four-point real tower (§6.1, Claim 2 and Prop 1.2).** With `x = (ℓ, w₁, w₂, L)` and
   `L = w₃ ℓ`, the real points are `y = (ℓ, w₁ℓ, w₂ℓ, L)` and their exponentials are
   `z = (w₁, w₂, L/ℓ, N)`. If `x` is algebraically independent, then for **every** `k` and
   **every** `ℚ`-independent `q : Fin k → Fin 4 → ℚ` (no excluded subspace) and any integer
   exponents `a`, `k ≤ trdeg B(F_s, G_s)` with `F_s = ∑ q s j yⱼ` and `G_s = ∏ zⱼ ^ a s j`
   (`generic_real_tower_predim_nonneg`). The whole real span has `δ = 0`
   (`generic_real_tower_full_trdeg_eq_four`).

**Scope.** The rank bound in part 2 comes from the linear coordinates alone: the gradients of `y`
form a triangular matrix with determinant `X₀²`, so the `G_s` rows are never needed. This is the
routine "free configuration" statement. It does **not** prove Claim 2 (genericity of the
non-archimedean point `η`), realisation of the cuts by compactness, the closure of §6.3, or anything
about the actual real super-root `t_N`. O3 witnesses show that `a ∉ D` and algebraic independence
cannot be dropped.
-/

namespace PiTower.OrderedFourPointPredim

open PiTower.ExponentialFieldBarrier
open scoped Cardinal


/-! ## Section 1: weighted AM-GM and ordered cut consistency -/

section RealAMGM

/-- **Weighted real AM-GM** (elementary proof via `log t ≤ t - 1`): for weights `w i ≥ 0`
summing to `1` and `u i > 0`, `∏ uᵢ ^ wᵢ ≤ ∑ wᵢ uᵢ`. -/
theorem real_weighted_am_gm {ι : Type*} [Fintype ι] (w u : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hu : ∀ i, 0 < u i) :
    ∏ i, u i ^ w i ≤ ∑ i, w i * u i := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, w i * u i := ⟨_, rfl⟩
  rw [← hS]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ w i * u i := fun i _ => mul_nonneg (hw i) (hu i).le
  have hS_pos : 0 < S := by
    rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
    · rw [hS]; exact h
    · exfalso
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h.symm
      have hw0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i hi => by
        rcases mul_eq_zero.mp (h0 i hi) with h' | h'
        · exact h'
        · exact absurd h' (hu i).ne'
      rw [hw1] at hw0
      exact one_ne_zero hw0
  have hlog : ∑ i, w i * Real.log (u i) ≤ Real.log S := by
    have key : ∀ i ∈ Finset.univ, w i * Real.log (u i / S) ≤ w i * (u i / S - 1) := fun i _ =>
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hu i) hS_pos)) (hw i)
    have hsum := Finset.sum_le_sum key
    have hR : ∑ i, w i * (u i / S - 1) = 0 := by
      have h1 : ∑ i, w i * (u i / S - 1) = (∑ i, w i * u i) / S - ∑ i, w i := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hw1, ← hS, div_self hS_pos.ne', sub_self]
    have hL : ∑ i, w i * Real.log (u i / S) = ∑ i, w i * Real.log (u i) - Real.log S := by
      have h1 : ∀ i, w i * Real.log (u i / S) = w i * Real.log (u i) - w i * Real.log S :=
        fun i => by rw [Real.log_div (hu i).ne' hS_pos.ne']; ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    linarith
  have hprod : ∏ i, u i ^ w i = Real.exp (∑ i, w i * Real.log (u i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hu i), mul_comm]
  rw [hprod, ← Real.exp_log hS_pos]
  exact Real.exp_le_exp.mpr hlog

end RealAMGM

section OrderedAMGM

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Strict Bernoulli step: `1 + (n+1)(t-1) < t^(n+1)` for `t ≥ 0`, `t ≠ 1`, `n ≥ 1`. -/
theorem one_add_succ_mul_sub_lt_pow {t : R} (ht : 0 ≤ t) (ht1 : t ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    1 + ((n + 1 : ℕ) : R) * (t - 1) < t ^ (n + 1) := by
  have hB := one_add_mul_sub_le_pow (by linarith : (-1 : R) ≤ t) n
  have hmul : t * (1 + (n : R) * (t - 1)) ≤ t * t ^ n := mul_le_mul_of_nonneg_left hB ht
  have hsq : 0 < (t - 1) ^ 2 := by
    have : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    positivity
  have hn' : (1 : R) ≤ n := by exact_mod_cast hn
  have hid : t * (1 + (n : R) * (t - 1)) =
      1 + ((n + 1 : ℕ) : R) * (t - 1) + (n : R) * (t - 1) ^ 2 := by
    push_cast; ring
  rw [pow_succ, mul_comm (t ^ n) t]
  nlinarith

/-- **AM-GM core step:** `a^n * v ≤ ((n a + v)/(n+1))^(n+1)` for `a > 0`, `v ≥ 0`. -/
theorem amgm_step (n : ℕ) {a v : R} (ha : 0 < a) (hv : 0 ≤ v) :
    a ^ n * v ≤ ((n * a + v) / (n + 1)) ^ (n + 1) := by
  have hn1 : (0 : R) < n + 1 := by positivity
  set b : R := (n * a + v) / (n + 1) with hb
  have hb0 : 0 ≤ b := by positivity
  have hv_eq : v = (n + 1) * b - n * a := by
    rw [hb]; field_simp; ring
  have hB := one_add_mul_sub_le_pow (by
    have : 0 ≤ b / a := div_nonneg hb0 ha.le
    linarith : (-1 : R) ≤ b / a) (n + 1)
  have hpos : 0 ≤ a ^ (n + 1) := (pow_pos ha _).le
  have hmul := mul_le_mul_of_nonneg_left hB hpos
  have e1 : a ^ (n + 1) * (b / a) ^ (n + 1) = b ^ (n + 1) := by
    rw [← mul_pow, mul_div_cancel₀ b ha.ne']
  have e2 : a ^ (n + 1) * (1 + ((n + 1 : ℕ) : R) * (b / a - 1)) = a ^ n * v := by
    rw [hv_eq]; field_simp; push_cast; ring
  rw [← e2, ← e1]
  exact hmul

/-- Strict AM-GM core step when `v ≠ a` and `n ≥ 1`. -/
theorem amgm_step_strict {n : ℕ} (hn : 1 ≤ n) {a v : R} (ha : 0 < a) (hv : 0 ≤ v)
    (hva : v ≠ a) :
    a ^ n * v < ((n * a + v) / (n + 1)) ^ (n + 1) := by
  have hn1 : (0 : R) < n + 1 := by positivity
  set b : R := (n * a + v) / (n + 1) with hb
  have hb0 : 0 ≤ b := by positivity
  have hv_eq : v = (n + 1) * b - n * a := by
    rw [hb]; field_simp; ring
  have hba : b / a ≠ 1 := by
    intro h
    have hb_eq : b = a := by
      have := (div_eq_one_iff_eq ha.ne').mp h
      exact this
    apply hva
    rw [hv_eq, hb_eq]; ring
  have hB := one_add_succ_mul_sub_lt_pow (div_nonneg hb0 ha.le) hba hn
  have hpos : 0 < a ^ (n + 1) := pow_pos ha _
  have hmul := mul_lt_mul_of_pos_left hB hpos
  have e1 : a ^ (n + 1) * (b / a) ^ (n + 1) = b ^ (n + 1) := by
    rw [← mul_pow, mul_div_cancel₀ b ha.ne']
  have e2 : a ^ (n + 1) * (1 + ((n + 1 : ℕ) : R) * (b / a - 1)) = a ^ n * v := by
    rw [hv_eq]; field_simp; push_cast; ring
  rw [← e2, ← e1]
  exact hmul

/-- **Two-point weighted AM-GM in any ordered field** (natural weights `p ≥ 1`, `q`):
`u^p v^q ≤ ((p u + q v)/(p+q))^(p+q)`, strictly if `q ≥ 1` and `u ≠ v`. -/
theorem two_point_am_gm {p : ℕ} (hp : 1 ≤ p) {u v : R} (hu : 0 < u) (hv : 0 < v) (q : ℕ) :
    u ^ p * v ^ q ≤ ((p * u + q * v) / (p + q)) ^ (p + q) ∧
      (1 ≤ q → u ≠ v → u ^ p * v ^ q < ((p * u + q * v) / (p + q)) ^ (p + q)) := by
  have hp0 : (0 : R) < p := by exact_mod_cast hp
  induction q with
  | zero =>
    refine ⟨?_, fun h => absurd h (by norm_num)⟩
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
    rw [mul_div_cancel_left₀ u hp0.ne']
  | succ q ih =>
    have hpq : (0 : R) < p + q := by positivity
    set M : R := (p * u + q * v) / (p + q) with hM
    have hM_pos : 0 < M := by positivity
    have hnext : ((p * u + ((q + 1 : ℕ) : R) * v) / (p + ((q + 1 : ℕ) : R))) =
        (((p + q : ℕ) : R) * M + v) / (((p + q : ℕ) : R) + 1) := by
      rw [hM]; push_cast; field_simp; ring
    have hexp : p + (q + 1) = (p + q) + 1 := by omega
    have hsplit : u ^ p * v ^ (q + 1) = (u ^ p * v ^ q) * v := by ring
    have hstep_le : M ^ (p + q) * v ≤ ((((p + q : ℕ) : R) * M + v) / (((p + q : ℕ) : R) + 1)) ^
        ((p + q) + 1) := amgm_step (p + q) hM_pos hv.le
    have hIH_le : u ^ p * v ^ q * v ≤ M ^ (p + q) * v :=
      mul_le_mul_of_nonneg_right ih.1 hv.le
    rw [hsplit, hnext, hexp]
    refine ⟨hIH_le.trans hstep_le, fun _ huv => ?_⟩
    have hvM : v ≠ M := by
      intro h
      apply huv
      have h' : v * (p + q) = p * u + q * v := by
        have h2 : v = (p * u + q * v) / (p + q) := h.trans hM
        rwa [eq_div_iff hpq.ne'] at h2
      have : (p : R) * v = p * u := by linarith
      exact (mul_left_cancel₀ hp0.ne' this).symm
    have hstep_lt := amgm_step_strict (by omega : 1 ≤ p + q) hM_pos hv.le hvM
    exact hIH_le.trans_lt hstep_lt

end OrderedAMGM

section OrderedCut

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- An *ordered partial exponential* on a `ℚ`-subspace `D ≤ R`: a homomorphism on `D` with
`E 0 = 1` and the strict real Taylor bound `1 + x < E x` for `0 ≠ x ∈ D`
(`ORDERED_EXP_BARRIER_STUDY.md` §6.2, real part). -/
structure IsOrderedPartialExp (D : Submodule ℚ R) (E : R → R) : Prop where
  map_add : ∀ x ∈ D, ∀ y ∈ D, E (x + y) = E x * E y
  map_zero : E 0 = 1
  taylor : ∀ x ∈ D, x ≠ 0 → 1 + x < E x

variable {D : Submodule ℚ R} {E : R → R}

theorem ratCast_mul_mem (c : ℚ) {x : R} (hx : x ∈ D) : (c : R) * x ∈ D := by
  have h := D.smul_mem c hx
  rwa [Rat.smul_def] at h

theorem natCast_mul_mem (n : ℕ) {x : R} (hx : x ∈ D) : (n : R) * x ∈ D := by
  have h := ratCast_mul_mem (D := D) (n : ℚ) hx
  rwa [Rat.cast_natCast] at h

namespace IsOrderedPartialExp

theorem taylor_le (hE : IsOrderedPartialExp D E) {x : R} (hx : x ∈ D) : 1 + x ≤ E x := by
  by_cases h0 : x = 0
  · rw [h0, hE.map_zero, add_zero]
  · exact (hE.taylor x hx h0).le

theorem map_nat_mul (hE : IsOrderedPartialExp D E) {x : R} (hx : x ∈ D) (n : ℕ) :
    E ((n : R) * x) = E x ^ n := by
  induction n with
  | zero => simp [hE.map_zero]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : R) * x = (n : R) * x + x := by push_cast; ring
    rw [h1, hE.map_add _ (natCast_mul_mem n hx) _ hx, ih, pow_succ]

theorem map_neg_mul (hE : IsOrderedPartialExp D E) {x : R} (hx : x ∈ D) :
    E x * E (-x) = 1 := by
  rw [← hE.map_add _ hx _ (D.neg_mem hx), add_neg_cancel, hE.map_zero]

theorem pos (hE : IsOrderedPartialExp D E) {x : R} (hx : x ∈ D) : 0 < E x := by
  have hhalf : ((1 / 2 : ℚ) : R) * x ∈ D := ratCast_mul_mem _ hx
  have hsq : E x = E (((1 / 2 : ℚ) : R) * x) ^ 2 := by
    rw [sq, ← hE.map_add _ hhalf _ hhalf]
    congr 1
    push_cast; ring
  have hne : E x ≠ 0 := by
    intro h0
    have := hE.map_neg_mul hx
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  exact lt_of_le_of_ne (hsq ▸ sq_nonneg _) (Ne.symm hne)

/-- `E(p d) E(q d')`-identity: `E d ^ p * E d' ^ q = E c ^ (p+q)` with `c = (p d + q d')/(p+q)`. -/
theorem pow_mul_pow_eq (hE : IsOrderedPartialExp D E) {d d' : R} (hd : d ∈ D) (hd' : d' ∈ D)
    {p q : ℕ} (hpq : 0 < p + q) :
    ((p * d + q * d') / (p + q) : R) ∈ D ∧
      E d ^ p * E d' ^ q = E ((p * d + q * d') / (p + q)) ^ (p + q) := by
  have hpqR : (p + q : R) ≠ 0 := by
    have : (0 : R) < p + q := by exact_mod_cast hpq
    exact this.ne'
  have hsum : (p : R) * d + q * d' ∈ D := D.add_mem (natCast_mul_mem p hd) (natCast_mul_mem q hd')
  have hc : ((p * d + q * d') / (p + q) : R) ∈ D := by
    have h := ratCast_mul_mem (D := D) ((1 : ℚ) / ((p : ℚ) + q)) hsum
    have heq : (((1 : ℚ) / ((p : ℚ) + q) : ℚ) : R) * ((p : R) * d + q * d') =
        ((p * d + q * d') / (p + q) : R) := by
      push_cast; field_simp
    rwa [heq] at h
  refine ⟨hc, ?_⟩
  rw [← hE.map_nat_mul hd, ← hE.map_nat_mul hd', ← hE.map_add _ (natCast_mul_mem p hd) _
    (natCast_mul_mem q hd'), ← hE.map_nat_mul hc]
  congr 1
  push_cast
  field_simp

end IsOrderedPartialExp

/-- **Ordered exponential cut consistency (product form, step `(e_ℝ)` of §6.2).** For
`a ∉ D`, lower data `(d, q)` and upper data `(d', p)` with `u = 1 + d + q a > 0` and
`v = 1 + d' - p a > 0`: `u^p v^q < E(d)^p E(d')^q`. -/
theorem ordered_cut_exp_consistency_pow (hE : IsOrderedPartialExp D E) {d d' a : R}
    (hd : d ∈ D) (hd' : d' ∈ D) (ha : a ∉ D) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : 0 < 1 + d + q * a) (hv : 0 < 1 + d' - p * a) :
    (1 + d + q * a) ^ p * (1 + d' - p * a) ^ q < E d ^ p * E d' ^ q := by
  obtain ⟨hc, hEq⟩ := hE.pow_mul_pow_eq hd hd' (p := p) (q := q) (by omega)
  set c : R := (p * d + q * d') / (p + q) with hc_def
  set u : R := 1 + d + q * a with hu_def
  set v : R := 1 + d' - p * a with hv_def
  have hpq : (0 : R) < p + q := by
    have : (0 : R) < p := by exact_mod_cast hp
    positivity
  have hM : (p * u + q * v) / (p + q) = 1 + c := by
    rw [hu_def, hv_def, hc_def]; field_simp; ring
  have hM_pos : 0 < 1 + c := by rw [← hM]; positivity
  obtain ⟨hamgm_le, hamgm_lt⟩ := two_point_am_gm hp hu hv q
  rw [hM] at hamgm_le hamgm_lt
  rw [hEq]
  have hpq0 : p + q ≠ 0 := by omega
  by_cases huv : u = v
  · -- then `u = 1 + c`, and `c ≠ 0` since otherwise `a = -d/q ∈ D`
    have hu_eq : u = 1 + c := by
      rw [← hM, ← huv]; field_simp
    have hc0 : c ≠ 0 := by
      intro hc0
      apply ha
      have hqa : (q : R) * a = -d := by
        have h1 : u = 1 := by rw [hu_eq, hc0, add_zero]
        rw [hu_def] at h1; linarith
      have hq0 : (q : R) ≠ 0 := by
        have : (0 : R) < q := by exact_mod_cast hq
        exact this.ne'
      have ha_eq : a = (((-1 : ℚ) / q : ℚ) : R) * d := by
        push_cast; field_simp; linarith
      rw [ha_eq]
      exact ratCast_mul_mem _ hd
    have hT := hE.taylor c hc hc0
    exact hamgm_le.trans_lt (pow_lt_pow_left₀ hT hM_pos.le hpq0)
  · exact (hamgm_lt hq huv).trans_le (pow_le_pow_left₀ hM_pos.le (hE.taylor_le hc) _)

/-- **Ordered cut consistency, root form:** every lower endpoint `λ` of the cut of step `(e_ℝ)`
(`λ^q = u / E d`) lies strictly below every upper endpoint `μ` (`μ^p = E d' / v`). So the cut is
consistent and has no repeated endpoint. -/
theorem ordered_cut_exp_consistency (hE : IsOrderedPartialExp D E) {d d' a : R}
    (hd : d ∈ D) (hd' : d' ∈ D) (ha : a ∉ D) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : 0 < 1 + d + q * a) (hv : 0 < 1 + d' - p * a) {lo hi : R} (hlo : 0 ≤ lo)
    (hhi : 0 ≤ hi) (hlo_pow : lo ^ q = (1 + d + q * a) / E d)
    (hhi_pow : hi ^ p = E d' / (1 + d' - p * a)) :
    lo < hi := by
  have hEd := hE.pos hd
  have hEd' := hE.pos hd'
  have hmain := ordered_cut_exp_consistency_pow hE hd hd' ha hp hq hu hv
  have hpq0 : q * p ≠ 0 := by positivity
  rw [← pow_lt_pow_iff_left₀ hlo hhi hpq0]
  have e1 : lo ^ (q * p) = ((1 + d + q * a) / E d) ^ p := by rw [pow_mul, hlo_pow]
  have e2 : hi ^ (q * p) = (E d' / (1 + d' - p * a)) ^ q := by rw [mul_comm, pow_mul, hhi_pow]
  rw [e1, e2, div_pow, div_pow, div_lt_div_iff₀ (pow_pos hEd p) (pow_pos hv q)]
  linarith

/-- **Ordered logarithmic cut consistency (step `(l_ℝ)` of §6.2).** For `b > 0` with
`b ∉ E(D)`: `(p+q) + p d + q d' < p (E d b^q) + q (E d' b^(-p))`, i.e. every lower bound
`(1 + d' - E d' b^(-p))/p` of the cut lies strictly below every upper bound
`(E d b^q - 1 - d)/q`. -/
theorem ordered_cut_log_consistency (hE : IsOrderedPartialExp D E) {d d' b : R}
    (hd : d ∈ D) (hd' : d' ∈ D) (hb : 0 < b) (hbE : ∀ x ∈ D, E x ≠ b) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (p + q : R) + p * d + q * d' < p * (E d * b ^ q) + q * (E d' * (b ^ p)⁻¹) := by
  obtain ⟨hc, hEq⟩ := hE.pow_mul_pow_eq hd hd' (p := p) (q := q) (by omega)
  set c : R := (p * d + q * d') / (p + q) with hc_def
  set X : R := E d * b ^ q with hX
  set Y : R := E d' * (b ^ p)⁻¹ with hY
  have hX_pos : 0 < X := mul_pos (hE.pos hd) (pow_pos hb q)
  have hY_pos : 0 < Y := mul_pos (hE.pos hd') (inv_pos.mpr (pow_pos hb p))
  have hpq : (0 : R) < p + q := by
    have : (0 : R) < p := by exact_mod_cast hp
    positivity
  have hpq0 : p + q ≠ 0 := by omega
  have hXY : X ^ p * Y ^ q = E c ^ (p + q) := by
    rw [← hEq, hX, hY, mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm q p]
    have hbpq : b ^ (p * q) ≠ 0 := pow_ne_zero _ hb.ne'
    field_simp
  set M : R := (p * X + q * Y) / (p + q) with hM
  have hM_pos : 0 < M := by positivity
  have hEc_pos := hE.pos hc
  obtain ⟨hamgm_le, hamgm_lt⟩ := two_point_am_gm hp hX_pos hY_pos q
  rw [hXY] at hamgm_le hamgm_lt
  have hgoal_of : 1 + c < M → (p + q : R) + p * d + q * d' < p * X + q * Y := by
    intro h
    have h1 : (p + q : R) * (1 + c) = (p + q : R) + p * d + q * d' := by
      rw [hc_def]; field_simp; ring
    have h2 : (p + q : R) * M = p * X + q * Y := by
      rw [hM]; field_simp
    rw [← h1, ← h2]
    exact mul_lt_mul_of_pos_left h hpq
  apply hgoal_of
  by_cases hXY_eq : X = Y
  · have hc0 : c ≠ 0 := by
      intro hc0
      apply hbE ((((-1 : ℚ) / q : ℚ) : R) * d) (ratCast_mul_mem _ hd)
      -- `X = Y` and `c = 0` force `X = 1`, i.e. `b ^ q = E(-d)`
      have hX1 : X = 1 := by
        have h1 : X ^ (p + q) = 1 ^ (p + q) := by
          have := hXY
          rw [← hXY_eq, ← pow_add, hc0, hE.map_zero, one_pow] at this
          rw [one_pow]
          exact this
        exact (pow_left_inj₀ hX_pos.le zero_le_one hpq0).mp h1
      have hq0 : (q : R) ≠ 0 := by
        have : (0 : R) < q := by exact_mod_cast hq
        exact this.ne'
      have hm : (((-1 : ℚ) / q : ℚ) : R) * d ∈ D := ratCast_mul_mem _ hd
      have hpow : E ((((-1 : ℚ) / q : ℚ) : R) * d) ^ q = b ^ q := by
        rw [← hE.map_nat_mul hm]
        have h1 : (q : R) * ((((-1 : ℚ) / q : ℚ) : R) * d) = -d := by
          push_cast; field_simp
        rw [h1]
        have h2 := hE.map_neg_mul hd
        have h3 : E d * b ^ q = 1 := hX1
        have hEd := (hE.pos hd).ne'
        calc E (-d) = E d * E (-d) / E d := by field_simp
          _ = 1 / E d := by rw [h2]
          _ = E d * b ^ q / E d := by rw [h3]
          _ = b ^ q := by field_simp
      exact (pow_left_inj₀ (hE.pos hm).le hb.le (by omega : q ≠ 0)).mp hpow
    have hT := hE.taylor c hc hc0
    have hEcM : E c ≤ M := (pow_le_pow_iff_left₀ hEc_pos.le hM_pos.le hpq0).mp hamgm_le
    exact hT.trans_le hEcM
  · have hEcM : E c < M :=
      (pow_lt_pow_iff_left₀ hEc_pos.le hM_pos.le hpq0).mp (hamgm_lt hq hXY_eq)
    exact (hE.taylor_le hc).trans_lt hEcM

end OrderedCut

/-! ## Section 2: the generic four-point real tower -/

section GenericFourPoint

/-- Local copy of the fraction field `B(X₀, X₁, X₂, X₃)` used by
`PiTower.ExponentialFieldBarrier.pderivFrac`. -/
abbrev Frac4 (B : Type) [Field B] : Type := FractionRing (MvPolynomial (Fin 4) B)

/-- The four generic indeterminates `X₀ = ℓ`, `X₁ = w₁`, `X₂ = w₂`, `X₃ = L` in `Frac4 B`. -/
noncomputable def genX (B : Type) [Field B] (j : Fin 4) : Frac4 B :=
  algebraMap (MvPolynomial (Fin 4) B) (Frac4 B) (MvPolynomial.X j)

/-- The four real tower points `y = (ℓ, w₁ℓ, w₂ℓ, L)` built from `x = (ℓ, w₁, w₂, L)`. -/
def towerY {Ω : Type} [Field Ω] (x : Fin 4 → Ω) : Fin 4 → Ω :=
  ![x 0, x 1 * x 0, x 2 * x 0, x 3]

/-- Their exponentials `z = (w₁, w₂, w₃ = L/ℓ, N)`. -/
noncomputable def towerZ {Ω : Type} [Field Ω] (N : ℕ) (x : Fin 4 → Ω) : Fin 4 → Ω :=
  ![x 1, x 2, x 3 / x 0, (N : Ω)]

/-- The linear forms `F_s = ∑ⱼ q s j • yⱼ`. -/
def towerF {Ω : Type} [Field Ω] (x : Fin 4 → Ω) {k : ℕ} (q : Fin k → Fin 4 → ℚ) :
    Fin k → Ω :=
  fun s => ∑ j : Fin 4, (q s j : Ω) * towerY x j

/-- The multiplicative lifts `G_s = ∏ⱼ zⱼ ^ a s j` (any integer exponents). -/
noncomputable def towerG {Ω : Type} [Field Ω] (N : ℕ) (x : Fin 4 → Ω) {k : ℕ}
    (a : Fin k → Fin 4 → ℤ) : Fin k → Ω :=
  fun s => ∏ j : Fin 4, towerZ N x j ^ a s j

variable {B : Type} [Field B]

theorem genX_ne_zero (j : Fin 4) : genX B j ≠ 0 := by
  intro h0
  simp [genX] at h0

theorem pderivFrac_genX (r s : Fin 4) :
    pderivFrac r (genX B s) = if r = s then 1 else 0 :=
  pderivFrac_X r s

theorem pderivFrac_ratCast (r : Fin 4) (c : ℚ) : pderivFrac r (c : Frac4 B) = 0 := by
  have h : (c : Frac4 B) = algebraMap B (Frac4 B) (c : B) := by simp
  rw [h, Derivation.map_algebraMap]

/-- Gradient of a linear form `F_s` in the generic coordinates. -/
theorem pderivFrac_towerF {k : ℕ} (q : Fin k → Fin 4 → ℚ) (s : Fin k) (r : Fin 4) :
    pderivFrac r (towerF (genX B) q s) =
      ![(q s 0 : Frac4 B) + (q s 1 : Frac4 B) * genX B 1 + (q s 2 : Frac4 B) * genX B 2,
        (q s 1 : Frac4 B) * genX B 0, (q s 2 : Frac4 B) * genX B 0, (q s 3 : Frac4 B)] r := by
  simp only [towerF, Fin.sum_univ_four, map_add, Derivation.leibniz, smul_eq_mul,
    pderivFrac_ratCast, mul_zero, add_zero, towerY]
  fin_cases r <;> simp [pderivFrac_genX]

/-- The `ℚ`-independent rational rows stay independent over `Frac4 B` (char 0). -/
theorem linearIndependent_ratCast [CharZero B] {k : ℕ} (q : Fin k → Fin 4 → ℚ)
    (hq : LinearIndependent ℚ q) :
    LinearIndependent (Frac4 B) (fun s => fun j => (q s j : Frac4 B)) := by
  have h := (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := Frac4 B) (v := q)).mpr hq
  convert h using 2 with s
  funext j
  simp

/-- **Core rank lemma:** the gradients of the `k` linear forms `F_s` are `Frac4 B`-independent. -/
theorem linearIndependent_grad_towerF [CharZero B] {k : ℕ} (q : Fin k → Fin 4 → ℚ)
    (hq : LinearIndependent ℚ q) :
    LinearIndependent (Frac4 B)
      (fun s : Fin k => fun r : Fin 4 => pderivFrac r (towerF (genX B) q s)) := by
  have hq' := linearIndependent_ratCast (B := B) q hq
  rw [Fintype.linearIndependent_iff] at hq' ⊢
  intro c hc
  have hcoord : ∀ r : Fin 4,
      ∑ s : Fin k, c s * pderivFrac r (towerF (genX B) q s) = 0 := by
    intro r
    have := congrFun hc r
    simpa [Finset.sum_apply] using this
  have hX0 := genX_ne_zero (B := B) 0
  have hj : ∀ j : Fin 4, ∑ s : Fin k, c s * (q s j : Frac4 B) = 0 := by
    have h1 : ∑ s : Fin k, c s * (q s 1 : Frac4 B) = 0 := by
      have h := hcoord 1
      simp only [pderivFrac_towerF] at h
      have h' : (∑ s : Fin k, c s * (q s 1 : Frac4 B)) * genX B 0 = 0 := by
        rw [Finset.sum_mul]
        simpa [mul_assoc] using h
      exact (mul_eq_zero.mp h').resolve_right hX0
    have h2 : ∑ s : Fin k, c s * (q s 2 : Frac4 B) = 0 := by
      have h := hcoord 2
      simp only [pderivFrac_towerF] at h
      have h' : (∑ s : Fin k, c s * (q s 2 : Frac4 B)) * genX B 0 = 0 := by
        rw [Finset.sum_mul]
        simpa [mul_assoc] using h
      exact (mul_eq_zero.mp h').resolve_right hX0
    have h3 : ∑ s : Fin k, c s * (q s 3 : Frac4 B) = 0 := by
      simpa [pderivFrac_towerF] using hcoord 3
    have h0 : ∑ s : Fin k, c s * (q s 0 : Frac4 B) = 0 := by
      have h := hcoord 0
      simp only [pderivFrac_towerF] at h
      have hexp : ∑ s : Fin k, c s * ((q s 0 : Frac4 B) + (q s 1 : Frac4 B) * genX B 1 +
            (q s 2 : Frac4 B) * genX B 2) =
          ∑ s : Fin k, c s * (q s 0 : Frac4 B) +
            (∑ s : Fin k, c s * (q s 1 : Frac4 B)) * genX B 1 +
            (∑ s : Fin k, c s * (q s 2 : Frac4 B)) * genX B 2 := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      have h' := h
      simp only [Matrix.cons_val_zero] at h'
      rw [hexp, h1, h2] at h'
      simpa using h'
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  refine hq' c ?_
  funext j
  simpa [Finset.sum_apply] using hj j

/-- The Jacobian row space of the `F_s` alone has dimension exactly `k`. -/
theorem finrank_span_grad_towerF [CharZero B] {k : ℕ} (q : Fin k → Fin 4 → ℚ)
    (hq : LinearIndependent ℚ q) :
    Module.finrank (Frac4 B) (Submodule.span (Frac4 B)
      (Set.range fun s : Fin k => fun r : Fin 4 => pderivFrac r (towerF (genX B) q s))) = k := by
  rw [finrank_span_eq_card (linearIndependent_grad_towerF q hq), Fintype.card_fin]

/-- **Generic four-point Jacobian rank bound:** for every `k` and every `ℚ`-independent
`q : Fin k → Fin 4 → ℚ` (no excluded subspace), and every integer exponent matrix `a`, the
`2k` functions `(F_s, G_s)` have Jacobian rank `≥ k` over `Frac4 B`. -/
theorem generic_four_point_jacobian_rank_ge [CharZero B] (N : ℕ) {k : ℕ}
    (q : Fin k → Fin 4 → ℚ) (hq : LinearIndependent ℚ q) (a : Fin k → Fin 4 → ℤ) :
    k ≤ Module.finrank (Frac4 B) (Submodule.span (Frac4 B)
      (Set.range fun idx : Fin (k + k) => fun r : Fin 4 =>
        pderivFrac r (Fin.append (towerF (genX B) q) (towerG N (genX B) a) idx))) := by
  refine (finrank_span_grad_towerF (B := B) q hq).symm.le.trans ?_
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨s, rfl⟩
  refine ⟨Fin.castAdd k s, ?_⟩
  simp only [Fin.append_left]

/-- **Generic predimension bound in `Frac4 B`:** `k ≤ trdeg_B B(F_s, G_s)`. -/
theorem generic_four_point_trdeg_ge_finrank [CharZero B] (N : ℕ) {k : ℕ}
    (q : Fin k → Fin 4 → ℚ) (hq : LinearIndependent ℚ q) (a : Fin k → Fin 4 → ℤ) :
    (k : Cardinal) ≤ Algebra.trdeg B (IntermediateField.adjoin B
      (Set.range (Fin.append (towerF (genX B) q) (towerG N (genX B) a)))) :=
  (Nat.cast_le.mpr (generic_four_point_jacobian_rank_ge N q hq a)).trans
    (jacobian_rank_le_trdeg _)

end GenericFourPoint

/-! ## Section 3: transfer to any field with algebraically independent tower data -/

section Transfer

variable {B Ω : Type} [Field B] [Field Ω] [Algebra B Ω]

/-- For algebraically independent `x = (ℓ, w₁, w₂, L)` in `Ω`, the `B`-embedding
`Frac4 B → Ω` sending `Xⱼ ↦ xⱼ`. -/
noncomputable def genericEmbedding {x : Fin 4 → Ω} (hx : AlgebraicIndependent B x) :
    Frac4 B →ₐ[B] Ω :=
  IsFractionRing.liftAlgHom (g := MvPolynomial.aeval x)
    (algebraicIndependent_iff_injective_aeval.mp hx)

theorem genericEmbedding_genX {x : Fin 4 → Ω} (hx : AlgebraicIndependent B x) (j : Fin 4) :
    genericEmbedding hx (genX B j) = x j := by
  simp [genericEmbedding, IsFractionRing.liftAlgHom_apply, genX]

theorem genericEmbedding_comp_genX {x : Fin 4 → Ω} (hx : AlgebraicIndependent B x) :
    (genericEmbedding hx : Frac4 B → Ω) ∘ genX B = x :=
  funext (genericEmbedding_genX hx)

theorem map_towerY (φ : Frac4 B →ₐ[B] Ω) (x' : Fin 4 → Frac4 B) (j : Fin 4) :
    φ (towerY x' j) = towerY (φ ∘ x') j := by
  fin_cases j <;> simp [towerY]

theorem map_towerF (φ : Frac4 B →ₐ[B] Ω) (x' : Fin 4 → Frac4 B) {k : ℕ}
    (q : Fin k → Fin 4 → ℚ) (s : Fin k) :
    φ (towerF x' q s) = towerF (φ ∘ x') q s := by
  simp only [towerF, map_sum, map_mul, map_ratCast, map_towerY]

theorem map_towerG (φ : Frac4 B →ₐ[B] Ω) (N : ℕ) (x' : Fin 4 → Frac4 B) {k : ℕ}
    (a : Fin k → Fin 4 → ℤ) (s : Fin k) :
    φ (towerG N x' a s) = towerG N (φ ∘ x') a s := by
  simp only [towerG, map_prod, map_zpow₀]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  fin_cases j <;> simp [towerZ]

/-- **Predimension non-negativity on every subspace (generic real tower).** If
`x = (ℓ, w₁, w₂, L)` is algebraically independent over `B`, then for every `k` and every
`ℚ`-independent `q : Fin k → Fin 4 → ℚ` (no excluded subspace) and every integer exponents `a`,
`k ≤ trdeg_B B(F_s, G_s)`. With `W = span(F_s)` this is `δ(W) ≥ 0`. -/
theorem generic_real_tower_predim_nonneg [CharZero B] (N : ℕ) {x : Fin 4 → Ω}
    (hx : AlgebraicIndependent B x) {k : ℕ} (q : Fin k → Fin 4 → ℚ)
    (hq : LinearIndependent ℚ q) (a : Fin k → Fin 4 → ℤ) :
    (k : Cardinal) ≤ Algebra.trdeg B (IntermediateField.adjoin B
      (Set.range (towerF x q) ∪ Set.range (towerG N x a))) := by
  let φ := genericEmbedding hx
  have hφx : (φ : Frac4 B → Ω) ∘ genX B = x := genericEmbedding_comp_genX hx
  let h_all := Fin.append (towerF (genX B) q) (towerG N (genX B) a)
  let K : IntermediateField B (Frac4 B) := IntermediateField.adjoin B (Set.range h_all)
  let L_W : IntermediateField B Ω :=
    IntermediateField.adjoin B (Set.range (towerF x q) ∪ Set.range (towerG N x a))
  have hsub : K ≤ L_W.comap φ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨idx, rfl⟩
    change φ (h_all idx) ∈ L_W
    refine Fin.addCases ?_ ?_ idx
    · intro s
      rw [show h_all (Fin.castAdd k s) = towerF (genX B) q s from Fin.append_left _ _ s,
        map_towerF, hφx]
      exact IntermediateField.subset_adjoin B _ (Or.inl ⟨s, rfl⟩)
    · intro s
      rw [show h_all (Fin.natAdd k s) = towerG N (genX B) a s from Fin.append_right _ _ s,
        map_towerG, hφx]
      exact IntermediateField.subset_adjoin B _ (Or.inr ⟨s, rfl⟩)
  have hmap_le : K.map φ ≤ L_W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hsub hy
  let ψ : ↥K →ₐ[B] ↥L_W :=
    (IntermediateField.inclusion hmap_le).comp (K.equivMap φ).toAlgHom
  have hψ_inj : Function.Injective ψ :=
    (IntermediateField.inclusion_injective hmap_le).comp (K.equivMap φ).injective
  exact (generic_four_point_trdeg_ge_finrank N q hq a).trans (trdeg_le_of_injective ψ hψ_inj)

/-- Alias with the Round 4 brief's name for the Jacobian bound. -/
theorem generic_real_tower_jacobian_rank_ge [CharZero B] (N : ℕ) {k : ℕ}
    (q : Fin k → Fin 4 → ℚ) (hq : LinearIndependent ℚ q) (a : Fin k → Fin 4 → ℤ) :
    k ≤ Module.finrank (Frac4 B) (Submodule.span (Frac4 B)
      (Set.range fun idx : Fin (k + k) => fun r : Fin 4 =>
        pderivFrac r (Fin.append (towerF (genX B) q) (towerG N (genX B) a) idx))) :=
  generic_four_point_jacobian_rank_ge N q hq a

/-- Transcendence degree is monotone along inclusions of intermediate fields. -/
theorem trdeg_mono {K₁ K₂ : IntermediateField B Ω} (h : K₁ ≤ K₂) :
    Algebra.trdeg B ↥K₁ ≤ Algebra.trdeg B ↥K₂ :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h)

/-- `F_s` for the standard basis is the `s`-th tower point. -/
theorem towerF_basisFun (x : Fin 4 → Ω) (s : Fin 4) :
    towerF x (fun s => (Pi.basisFun ℚ (Fin 4)) s) s = towerY x s := by
  simp only [towerF, Pi.basisFun_apply, Pi.single_apply]
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- **Full predimension `δ(D_ℝ) = 0`:** the graph `ℚ(y, z)` of the four real tower points has
transcendence degree exactly `4` over `B` (no subspace drops below `0`, and the whole real span
sits at `0`; compare `ORDERED_EXP_BARRIER_STUDY.md` Prop 1.2). -/
theorem generic_real_tower_full_trdeg_eq_four [CharZero B] (N : ℕ) {x : Fin 4 → Ω}
    (hx : AlgebraicIndependent B x) :
    Algebra.trdeg B (IntermediateField.adjoin B
      (Set.range (towerY x) ∪ Set.range (towerZ N x))) = 4 := by
  let L : IntermediateField B Ω :=
    IntermediateField.adjoin B (Set.range (towerY x) ∪ Set.range (towerZ N x))
  have hx_mem : ∀ j, x j ∈ IntermediateField.adjoin B (Set.range x) :=
    fun j => IntermediateField.subset_adjoin B _ ⟨j, rfl⟩
  have hup : L ≤ IntermediateField.adjoin B (Set.range x) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j <;> simp [towerY, mul_mem, hx_mem]
    · fin_cases j
      · simpa [towerZ] using hx_mem 1
      · simpa [towerZ] using hx_mem 2
      · simpa [towerZ] using div_mem (hx_mem 3) (hx_mem 0)
      · simp [towerZ]
  have hle4 : Algebra.trdeg B ↥L ≤ 4 := by
    refine (trdeg_mono hup).trans ((trdeg_adjoin_le_card (Set.range x)).trans ?_)
    refine (Cardinal.mk_range_le (f := x)).trans ?_
    simp
  have hge4 : (4 : Cardinal) ≤ Algebra.trdeg B ↥L := by
    have h := generic_real_tower_predim_nonneg (B := B) N hx
      (fun s => (Pi.basisFun ℚ (Fin 4)) s) (Pi.basisFun ℚ (Fin 4)).linearIndependent
      (0 : Fin 4 → Fin 4 → ℤ)
    have hsubL : IntermediateField.adjoin B
        (Set.range (towerF x (fun s => (Pi.basisFun ℚ (Fin 4)) s)) ∪
          Set.range (towerG N x (0 : Fin 4 → Fin 4 → ℤ))) ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · rw [towerF_basisFun]
        exact IntermediateField.subset_adjoin B _ (Or.inl ⟨s, rfl⟩)
      · simp [towerG]
    have h4 : ((4 : ℕ) : Cardinal) = 4 := by norm_num
    rw [← h4]
    exact h.trans (trdeg_mono hsubL)
  exact le_antisymm hle4 hge4

end Transfer

/-! ## Section 4: O3 hypothesis-necessity witnesses -/

section Witnesses

/-- **O3 witness (cut lemma):** dropping `a ∉ D` breaks strictness. On `D = ⊥ ≤ ℚ` with
`E ≡ 1` (an ordered partial exponential), `a = d = d' = 0`, `p = q = 1` gives equality. -/
theorem W_cut_needs_notMem :
    IsOrderedPartialExp (⊥ : Submodule ℚ ℚ) (fun _ => (1 : ℚ)) ∧
      ¬ ((1 + 0 + ((1 : ℕ) : ℚ) * 0) ^ 1 * (1 + 0 - ((1 : ℕ) : ℚ) * 0) ^ 1 <
        (fun _ => (1 : ℚ)) 0 ^ 1 * (fun _ => (1 : ℚ)) 0 ^ 1) := by
  refine ⟨⟨fun _ _ _ _ => by norm_num, rfl, fun x hx hx0 => ?_⟩, by norm_num⟩
  exact absurd ((Submodule.mem_bot ℚ).mp hx) hx0

/-- **O3 witness (predimension):** dropping algebraic independence breaks the bound. With the
constant data `x ≡ 1` in `Ω = ℚ` and `k = 1`, the graph field has transcendence degree `0`. -/
theorem W_predim_needs_algIndep :
    ¬ ((1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range (towerF (fun _ : Fin 4 => (1 : ℚ)) (fun _ : Fin 1 => (Pi.basisFun ℚ (Fin 4)) 0)) ∪
        Set.range (towerG 2 (fun _ : Fin 4 => (1 : ℚ)) (0 : Fin 1 → Fin 4 → ℤ)))) := by
  have : Algebra.IsAlgebraic ℚ ↥(IntermediateField.adjoin ℚ
      (Set.range (towerF (fun _ : Fin 4 => (1 : ℚ)) (fun _ : Fin 1 => (Pi.basisFun ℚ (Fin 4)) 0)) ∪
        Set.range (towerG 2 (fun _ : Fin 4 => (1 : ℚ)) (0 : Fin 1 → Fin 4 → ℤ)))) :=
    ⟨fun z => by
      have h := isAlgebraic_algebraMap (R := ℚ) (A := ↥(IntermediateField.adjoin ℚ
        (Set.range (towerF (fun _ : Fin 4 => (1 : ℚ)) (fun _ : Fin 1 => (Pi.basisFun ℚ (Fin 4)) 0)) ∪
          Set.range (towerG 2 (fun _ : Fin 4 => (1 : ℚ)) (0 : Fin 1 → Fin 4 → ℤ))))) (z : ℚ)
      convert h
      exact Subtype.ext rfl⟩
  rw [trdeg_eq_zero]
  simp

end Witnesses

end PiTower.OrderedFourPointPredim
