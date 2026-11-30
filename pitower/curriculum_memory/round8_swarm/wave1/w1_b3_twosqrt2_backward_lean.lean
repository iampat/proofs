import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.MoonshotFourExpAndTowerReductions

/-!
# Round 8 Wave 1 (`w1_b3_twosqrt2_backward_lean`): Backward Reductions for `Irrational (2 ^ (2 ^ √2))`

Track B (`two_pow_two_sqrt2_irrational`), Niche `N1_backward_reduction`.

Establishes clean kernel-verified backward reductions `P → Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`
(and `Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`):

1. **Single-Subspace Real Schanuel Reduction on `V = span_ℚ {log 2, √2 · log 2, 2^{√2} · log 2}`:**
   - Unconditionally proves `Module.finrank ℚ twoTowerSqrt2Subspace = 3` using the unconditional
     Gelfond–Schneider theorem `transcendental_two_rpow_sqrt_two` (`2^{√2}` is transcendental over `ℚ`).
   - Proves that the single-subspace real Schanuel inequality
     `(Module.finrank ℚ twoTowerSqrt2Subspace : Cardinal) ≤ Algebra.trdeg ℚ twoTowerSqrt2SchanuelField`
     implies `Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))` and
     `Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`.

2. **Non-Schanuel Equivalent Forms & Rational-Approximation / Irrationality-Criterion Bridges:**
   - Exact logarithmic-difference characterization:
     `Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) ↔
       ∀ p q : ℕ, 0 < p → 0 < q → (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 ≠ Real.log (p : ℝ) - Real.log (q : ℝ)`.
   - Base-2 logarithmic quotient characterization:
     `Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) ↔
       ∀ p q : ℕ, 0 < p → 0 < q → (2 : ℝ) ^ Real.sqrt 2 ≠ (Real.log (p : ℝ) - Real.log (q : ℝ)) / Real.log 2`.
   - Quantitative logarithmic linear-form lower-bound criterion and vanishing linear-form
     rational-approximation criterion (`Tendsto (fun n => q n * 2^{2^{√2}} - p n) atTop (nhds 0)`).
-/

namespace PiTower.Staging.W1B3TwoSqrt2Backward

open scoped Cardinal
open Filter
open PiTower.MoonshotFourExpAndTowerReductions

/-! ## Section 1: Single-Subspace Real Schanuel Reduction (`dim_ℚ V = 3` Unconditionally) -/

/-- The canonical `ℚ`-subspace `V = span_ℚ {log 2, √2 · log 2, 2^{√2} · log 2} ⊆ ℝ`. -/
noncomputable def twoTowerSqrt2Subspace : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range twoTowerSqrt2Exponents)

/-- The real Schanuel field `ℚ(log 2, √2 · log 2, 2^{√2} · log 2, 2, 2^{√2}, 2^{2^{√2}})`
associated to `twoTowerSqrt2Subspace`. -/
noncomputable def twoTowerSqrt2SchanuelField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ
    (Set.range twoTowerSqrt2Exponents ∪ Set.range (Real.exp ∘ twoTowerSqrt2Exponents))

/-- Explicit set characterization of `twoTowerSqrt2Subspace`. -/
theorem twoTowerSqrt2Subspace_eq_span_set :
    twoTowerSqrt2Subspace =
      Submodule.span ℚ
        ({Real.log 2, Real.sqrt 2 * Real.log 2, ((2 : ℝ) ^ Real.sqrt 2) * Real.log 2} : Set ℝ) := by
  unfold twoTowerSqrt2Subspace
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- **Unconditional 3-Dimensionality of `V`:**
By unconditional Gelfond–Schneider (`PiTower.transcendental_two_rpow_sqrt_two`),
`V = span_ℚ {log 2, √2 · log 2, 2^{√2} · log 2}` has `ℚ`-dimension `finrank ℚ V = 3`. -/
theorem finrank_twoTowerSqrt2Subspace :
    Module.finrank ℚ twoTowerSqrt2Subspace = 3 := by
  unfold twoTowerSqrt2Subspace
  simpa using finrank_span_eq_card linIndep_twoTowerSqrt2Exponents

/-- Every element of the `ℚ`-subspace `twoTowerSqrt2Subspace` lies in `twoTowerSqrt2SchanuelField`. -/
theorem twoTowerSqrt2Subspace_subset_schanuelField :
    (twoTowerSqrt2Subspace : Set ℝ) ⊆ (twoTowerSqrt2SchanuelField : Set ℝ) := by
  intro x hx
  unfold twoTowerSqrt2Subspace at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)
  · exact twoTowerSqrt2SchanuelField.zero_mem
  · intro a b _ _ ha hb
    exact twoTowerSqrt2SchanuelField.add_mem ha hb
  · intro q a _ ha
    rw [Rat.smul_def]
    exact twoTowerSqrt2SchanuelField.mul_mem (twoTowerSqrt2SchanuelField.algebraMap_mem q) ha

/-- **Single-Subspace Real Schanuel Hypothesis on `V = span_ℚ {log 2, √2 · log 2, 2^{√2} · log 2}`:**
The transcendence degree over `ℚ` of `twoTowerSqrt2SchanuelField` is at least `finrank ℚ V`. -/
def SingleSubspaceRealSchanuel : Prop :=
  (Module.finrank ℚ twoTowerSqrt2Subspace : Cardinal) ≤
    Algebra.trdeg ℚ twoTowerSqrt2SchanuelField

/-- Because `finrank ℚ V = 3` unconditionally, `SingleSubspaceRealSchanuel` is unconditionally
equivalent to `RealSchanuelAt twoTowerSqrt2Exponents`. -/
theorem singleSubspaceRealSchanuel_iff_realSchanuelAt :
    SingleSubspaceRealSchanuel ↔ RealSchanuelAt twoTowerSqrt2Exponents := by
  unfold SingleSubspaceRealSchanuel RealSchanuelAt twoTowerSqrt2SchanuelField
  rw [finrank_twoTowerSqrt2Subspace]
  constructor
  · intro h _
    exact h
  · intro h
    exact h linIndep_twoTowerSqrt2Exponents

/-- **Backward Reduction 1A (Subspace Real Schanuel ⇒ Transcendence of `2^{2^{√2}}`):**
The single-subspace real Schanuel inequality on `V = span_ℚ {log 2, √2 · log 2, 2^{√2} · log 2}`
implies `Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`. -/
theorem transcendental_two_pow_two_sqrt2_of_singleSubspaceRealSchanuel
    (hS : SingleSubspaceRealSchanuel) :
    Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) :=
  realSchanuelAt3_implies_transcendental_two_tower_sqrt2
    (singleSubspaceRealSchanuel_iff_realSchanuelAt.mp hS)

/-- **Backward Reduction 1B (Subspace Real Schanuel ⇒ Irrationality of `2^{2^{√2}}`):**
The single-subspace real Schanuel inequality on `V = span_ℚ {log 2, √2 · log 2, 2^{√2} · log 2}`
implies `Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`. -/
theorem irrational_two_pow_two_sqrt2_of_singleSubspaceRealSchanuel
    (hS : SingleSubspaceRealSchanuel) :
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) :=
  (transcendental_two_pow_two_sqrt2_of_singleSubspaceRealSchanuel hS).irrational

/-! ## Section 2: Clean Non-Schanuel Equivalent Forms & Irrationality-Criterion Bridges -/

/-- Basic positivity of `(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)`. -/
theorem two_pow_two_sqrt2_pos : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Natural logarithm of `(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)`. -/
theorem log_two_pow_two_sqrt2 :
    Real.log ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) =
      (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp, mul_comm]

/-- **Backward Reduction 2A (Logarithmic Difference Exclusion ⇒ Irrationality of `2^{2^{√2}}`):**
If `(2 : ℝ) ^ Real.sqrt 2 * Real.log 2 ≠ Real.log p - Real.log q` for all positive naturals `p, q`,
then `Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`. -/
theorem irrational_two_pow_two_sqrt2_of_log_diff_ne
    (h : ∀ p q : ℕ, 0 < p → 0 < q →
      (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 ≠ Real.log (p : ℝ) - Real.log (q : ℝ)) :
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) := by
  rintro ⟨r, hr⟩
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := by
    rw [hr]
    exact two_pow_two_sqrt2_pos
  have hr_pos : (0 : ℚ) < r := Rat.cast_pos.mp hr_pos_R
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  let p : ℕ := r.num.toNat
  let q : ℕ := r.den
  have hp_pos : 0 < p := Int.lt_toNat.mpr hnum_pos
  have hq_pos : 0 < q := r.pos
  have hp_cast : (p : ℝ) = (r.num : ℝ) := by
    have h1 : (p : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast h1
  have hr_eq_div : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [hp_cast, ← Rat.cast_def]
  have hlog : (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 = Real.log (p : ℝ) - Real.log (q : ℝ) := by
    have h1 := congrArg Real.log hr.symm
    rw [log_two_pow_two_sqrt2, hr_eq_div,
      Real.log_div (Nat.cast_ne_zero.mpr hp_pos.ne') (Nat.cast_ne_zero.mpr hq_pos.ne')] at h1
    exact h1
  exact h p q hp_pos hq_pos hlog

/-- **Exact Non-Schanuel Equivalence 2B (Logarithmic Difference Form):**
`Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))` holds if and only if
`∀ p q : ℕ, 0 < p → 0 < q → (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 ≠ Real.log p - Real.log q`. -/
theorem irrational_two_pow_two_sqrt2_iff_log_diff_ne :
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) ↔
      ∀ p q : ℕ, 0 < p → 0 < q →
        (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 ≠ Real.log (p : ℝ) - Real.log (q : ℝ) := by
  constructor
  · intro hirr p q hp hq heq
    apply hirr
    refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hexp := congrArg Real.exp heq
    rw [← log_two_pow_two_sqrt2, Real.exp_log two_pow_two_sqrt2_pos,
      Real.exp_sub, Real.exp_log hpR, Real.exp_log hqR] at hexp
    push_cast
    exact hexp.symm
  · exact irrational_two_pow_two_sqrt2_of_log_diff_ne

/-- **Exact Non-Schanuel Equivalence 2C (Positive Rational Logarithm Form):**
`Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))` holds if and only if
`∀ r : ℚ, 0 < r → (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 ≠ Real.log (r : ℝ)`. -/
theorem irrational_two_pow_two_sqrt2_iff_forall_pos_rat_log_ne :
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) ↔
      ∀ r : ℚ, 0 < r → (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 ≠ Real.log (r : ℝ) := by
  constructor
  · intro hirr r hr heq
    apply hirr
    refine ⟨r, ?_⟩
    have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
    have hexp := congrArg Real.exp heq
    rw [← log_two_pow_two_sqrt2, Real.exp_log two_pow_two_sqrt2_pos, Real.exp_log hrR] at hexp
    exact hexp.symm
  · intro h
    apply irrational_two_pow_two_sqrt2_of_log_diff_ne
    intro p q hp hq heq
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hrat_pos : (0 : ℚ) < (p : ℚ) / (q : ℚ) :=
      div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
    apply h ((p : ℚ) / (q : ℚ)) hrat_pos
    push_cast
    rw [Real.log_div hpR.ne' hqR.ne']
    exact heq

/-- **Exact Non-Schanuel Equivalence 2D (Base-2 Logarithmic Quotient Form):**
`Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))` holds if and only if
`∀ p q : ℕ, 0 < p → 0 < q → (2 : ℝ) ^ Real.sqrt 2 ≠ (Real.log p - Real.log q) / Real.log 2`. -/
theorem irrational_two_pow_two_sqrt2_iff_rpow_ne_log_div_log2 :
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) ↔
      ∀ p q : ℕ, 0 < p → 0 < q →
        (2 : ℝ) ^ Real.sqrt 2 ≠ (Real.log (p : ℝ) - Real.log (q : ℝ)) / Real.log 2 := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [irrational_two_pow_two_sqrt2_iff_log_diff_ne]
  constructor
  · intro h p q hp hq heq
    apply h p q hp hq
    rw [heq, div_mul_cancel₀ _ hlog2_ne]
  · intro h p q hp hq heq
    apply h p q hp hq
    rw [← heq, mul_div_cancel_right₀ _ hlog2_ne]

/-- **Backward Reduction 2E (Quantitative Logarithmic Linear-Form Lower Bound ⇒ Irrationality):**
If for every pair of positive naturals `p, q > 0` there is a strictly positive lower bound `δ > 0`
on `|(2 : ℝ) ^ Real.sqrt 2 * Real.log 2 - (Real.log p - Real.log q)|`, then
`Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`. -/
theorem irrational_two_pow_two_sqrt2_of_log_linear_form_pos_lower_bound
    (h : ∀ p q : ℕ, 0 < p → 0 < q →
      ∃ δ : ℝ, 0 < δ ∧
        δ ≤ |(2 : ℝ) ^ Real.sqrt 2 * Real.log 2 - (Real.log (p : ℝ) - Real.log (q : ℝ))|) :
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) := by
  apply irrational_two_pow_two_sqrt2_of_log_diff_ne
  intro p q hp hq heq
  obtain ⟨δ, hδ_pos, hδ_le⟩ := h p q hp hq
  rw [heq, sub_self, abs_zero] at hδ_le
  linarith

/-- **Backward Reduction 2F (Vanishing Nonzero Rational-Approximation Linear Forms ⇒ Irrationality):**
If there exist integer sequences `p, q : ℕ → ℤ` such that the linear forms
`L n = (q n : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) - (p n : ℝ)` are non-vanishing for all `n`
and tend to `0` as `n → ∞`, then `Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))`. -/
theorem irrational_two_pow_two_sqrt2_of_vanishing_linear_forms
    (p q : ℕ → ℤ)
    (hne : ∀ n : ℕ, (q n : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) - (p n : ℝ) ≠ 0)
    (htend : Tendsto
      (fun n : ℕ => (q n : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) - (p n : ℝ))
      atTop (nhds 0)) :
    Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)) := by
  rintro ⟨r, hr⟩
  have hd_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hd_ne : (r.den : ℝ) ≠ 0 := hd_pos.ne'
  -- Every term `|q n * r - p n|` is at least `1 / r.den`.
  have hlow : ∀ n : ℕ,
      (1 : ℝ) / (r.den : ℝ) ≤ |(q n : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) - (p n : ℝ)| := by
    intro n
    have hne_n := hne n
    rw [← hr] at hne_n ⊢
    let m : ℤ := q n * r.num - p n * (r.den : ℤ)
    have hm_eq : (m : ℝ) = ((q n : ℝ) * (r : ℝ) - (p n : ℝ)) * (r.den : ℝ) := by
      have hrat : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
        rw [mul_comm]
        exact_mod_cast Rat.den_mul_eq_num r
      push_cast [m]
      calc (q n : ℝ) * (r.num : ℝ) - (p n : ℝ) * (r.den : ℝ)
          = (q n : ℝ) * ((r : ℝ) * (r.den : ℝ)) - (p n : ℝ) * (r.den : ℝ) := by rw [hrat]
        _ = ((q n : ℝ) * (r : ℝ) - (p n : ℝ)) * (r.den : ℝ) := by ring
    have hm_ne : m ≠ 0 := by
      intro hm0
      have h0 : (m : ℝ) = 0 := by exact_mod_cast hm0
      rw [hm_eq] at h0
      exact hne_n ((mul_eq_zero.mp h0).resolve_right hd_ne)
    have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
      exact_mod_cast h1
    rw [hm_eq, abs_mul, abs_of_pos hd_pos, ← div_le_iff₀ hd_pos] at hm_ge1
    exact hm_ge1
  -- Yet `|q n * 2^{2^{√2}} - p n| → 0`, so eventually `< 1 / r.den`.
  have hnhds : Metric.ball (0 : ℝ) ((1 : ℝ) / (r.den : ℝ)) ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (div_pos one_pos hd_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually hnhds)
  have hlt : |(q N : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) - (p N : ℝ)| < (1 : ℝ) / (r.den : ℝ) := by
    simpa [Metric.mem_ball, Real.dist_eq] using hN N le_rfl
  linarith [hlow N]

end PiTower.Staging.W1B3TwoSqrt2Backward
