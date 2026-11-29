import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Irrationality criteria and effective measure bounds from `2 × 2` integer cocycles
(`PiTower.Verified.IrrationalityMeasureCertificate`)

Round 4 bridge from the CMF / Apéry-style search tracks to Lean.

Main results:
- `irrational_of_linear_forms`: if integer linear forms `q n * θ - p n` are nonzero infinitely
  often and tend to `0`, then `θ` is irrational.
- `rows_not_both_zero_int`, `cmf_wronskian_det_ne_zero`: if an integer `2 × 2` matrix has
  nonzero determinant, its two rows cannot both annihilate the same point `(a, b) ≠ 0`, and
  their linear forms at any real `θ` cannot both vanish.
- `cmf_matrix_chain_det_ne_zero`, `cmf_chain_row_bound`: a cocycle product of nonsingular
  integer matrices is nonsingular, so at every step some row gives
  `1 / b ≤ |q * (a / b) - p|` for any rational `a / b`. This replaces a lower bound on a single
  linear form.
- `cmf_irrational_of_pos_tau`: exponentially decaying rows of a nonsingular cocycle force
  irrationality.
- `cmf_irrationality_measure_bound`: with `|q| ≤ C_q e^{σ n}` and `|q θ - p| ≤ C_r e^{-τ n}`,
  `|θ - a / b| ≥ c * b ^ (-(1 + σ / τ))` with the explicit constant
  `c = 1 / (2 C_q e^σ (2 C_r)^(σ / τ))`, for every `a / b` with `1 ≤ 2 C_r b`.
- `cmf_irrationality_measure_le`: for each `ε > 0`, the denominators of approximations with
  `|θ - a / b| < b ^ (-(1 + σ / τ + ε))` are bounded (irrationality measure `≤ 1 + σ / τ`).
- `exponent_le_of_interval`, `cmf_measure_le_interval`, `apery_zeta3_exponent_formula`,
  `apery_zeta2_exponent_formula`: interval monotonicity of the exponent `1 + σ / τ`. These are
  arithmetic only; no hypothesis of the bridge theorem is discharged for `ζ(2)` or `ζ(3)` here.
- `log_one_add_sqrt_two_mem`, `log_goldenRatio_mem`, `apery_zeta3_constants_certified`,
  `apery_zeta2_constants_certified`: Taylor-certified enclosures of `log(1 + √2)` and `log φ`, so
  the Apéry constants `σ, τ` lie in the intervals above (exponents `< 13.426` and `< 11.852`).
- Witnesses: `o3_tau_pos_necessary` and `o3_det_necessary` show the hypotheses `0 < τ` and
  `det ≠ 0` cannot be dropped; `pell_satisfies_bridge` shows the full hypothesis set is
  satisfiable (for `θ = 1 + √2`), giving `one_add_sqrt_two_measure_le`.
-/

namespace PiTower.IrrationalityMeasureCertificate

open Filter Real

/-! ## Elementary integer facts -/

lemma one_le_abs_intCast {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have h : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
  have h' : ((1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := Int.cast_le.mpr h
  simpa [Int.cast_abs] using h'

/-! ## 1. The basic irrationality criterion -/

/-- **Irrationality criterion.** Integer linear forms in `θ` that are nonzero infinitely often
and tend to `0` force `θ` irrational. -/
theorem irrational_of_linear_forms (θ : ℝ) (p q : ℕ → ℤ)
    (hne : ∀ N : ℕ, ∃ n ≥ N, (q n : ℝ) * θ - (p n : ℝ) ≠ 0)
    (hlim : Tendsto (fun n => |(q n : ℝ) * θ - (p n : ℝ)|) atTop (nhds 0)) :
    Irrational θ := by
  rintro ⟨r, rfl⟩
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (inv_pos.mpr hden)))
  obtain ⟨n, hn, hne'⟩ := hne N
  have key : (r.den : ℝ) * ((q n : ℝ) * (r : ℝ) - p n)
      = ((q n * r.num - p n * r.den : ℤ) : ℝ) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  have hz : (q n * r.num - p n * r.den : ℤ) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at key
    exact hne' ((mul_eq_zero.mp key).resolve_left hden.ne')
  have h1 := one_le_abs_intCast hz
  rw [← key, abs_mul, abs_of_pos hden] at h1
  have h2 := hN n hn
  have : (r.den : ℝ) * |(q n : ℝ) * (r : ℝ) - p n| < r.den * (r.den : ℝ)⁻¹ :=
    mul_lt_mul_of_pos_left h2 hden
  rw [mul_inv_cancel₀ hden.ne'] at this
  linarith

/-! ## 2. Wronskian non-proportionality for `2 × 2` integer matrices -/

/-- The two rows of a nonsingular integer `2 × 2` matrix cannot both annihilate a nonzero
integer vector `(a, b)` (row `i` acting as `P i 1 * a - P i 0 * b`). -/
theorem rows_not_both_zero_int (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det ≠ 0) (a b : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    P 0 1 * a - P 0 0 * b ≠ 0 ∨ P 1 1 * a - P 1 0 * b ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  rw [Matrix.det_fin_two] at hP
  rcases hab with ha | hb
  · apply hP
    apply mul_left_cancel₀ ha
    linear_combination P 0 0 * h1 - P 1 0 * h0
  · apply hP
    apply mul_left_cancel₀ hb
    linear_combination (-P 1 1) * h0 + P 0 1 * h1

/-- The variant with the roles of `a` and `b` exchanged (`b ≠ 0`). -/
theorem two_row_non_zero_on_target (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det ≠ 0) (a b : ℤ)
    (hb : b ≠ 0) :
    P 0 1 * b - P 0 0 * a ≠ 0 ∨ P 1 1 * b - P 1 0 * a ≠ 0 :=
  rows_not_both_zero_int P hP b a (Or.inl hb)

/-- **Wronskian lemma.** For a nonsingular integer `2 × 2` matrix and any real `θ`, the two
row linear forms `P i 1 * θ - P i 0` cannot both vanish. -/
theorem cmf_wronskian_det_ne_zero (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det ≠ 0) (θ : ℝ) :
    (P 0 1 : ℝ) * θ - (P 0 0 : ℝ) ≠ 0 ∨ (P 1 1 : ℝ) * θ - (P 1 0 : ℝ) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  rw [Matrix.det_fin_two] at hP
  have hR : ((P 0 0 * P 1 1 - P 0 1 * P 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hP
  apply hR
  push_cast
  linear_combination (-(P 1 1 : ℝ)) * h0 + (P 0 1 : ℝ) * h1

/-- A cocycle product of nonsingular integer matrices is nonsingular. -/
theorem cmf_matrix_chain_det_ne_zero (M P : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (hM : ∀ k, (M k).det ≠ 0) (h0 : P 0 = 1) (hs : ∀ n, P (n + 1) = M n * P n) :
    ∀ n, (P n).det ≠ 0 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hs, Matrix.det_mul]
    exact mul_ne_zero (hM n) ih

/-- For a nonsingular integer matrix and any `a / b` with `0 < b`, some row satisfies
`1 ≤ |P i 1 * a - P i 0 * b|` and `1 / b ≤ |P i 1 * (a / b) - P i 0|`. -/
theorem exists_row_one_le (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det ≠ 0) (a : ℤ) (b : ℕ)
    (hb : 0 < b) :
    ∃ i : Fin 2, 1 ≤ |(P i 1 : ℝ) * (a : ℝ) - (P i 0 : ℝ) * (b : ℝ)| ∧
      1 / (b : ℝ) ≤ |(P i 1 : ℝ) * ((a : ℝ) / (b : ℝ)) - (P i 0 : ℝ)| := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hbZ : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have row : ∀ i : Fin 2, P i 1 * a - P i 0 * (b : ℤ) ≠ 0 →
      1 ≤ |(P i 1 : ℝ) * (a : ℝ) - (P i 0 : ℝ) * (b : ℝ)| ∧
      1 / (b : ℝ) ≤ |(P i 1 : ℝ) * ((a : ℝ) / (b : ℝ)) - (P i 0 : ℝ)| := by
    intro i hi
    have h1 := one_le_abs_intCast hi
    push_cast at h1
    refine ⟨h1, ?_⟩
    have e : (P i 1 : ℝ) * ((a : ℝ) / (b : ℝ)) - (P i 0 : ℝ)
        = ((P i 1 : ℝ) * (a : ℝ) - (P i 0 : ℝ) * (b : ℝ)) / b := by
      field_simp
    rw [e, abs_div, abs_of_pos hbR]
    exact div_le_div_of_nonneg_right h1 hbR.le
  rcases rows_not_both_zero_int P hP a b (Or.inr hbZ) with h | h
  · exact ⟨0, row 0 h⟩
  · exact ⟨1, row 1 h⟩

/-- **Cocycle row bound.** Along a cocycle of nonsingular integer matrices, at every step `n`
and for every rational `a / b` (`0 < b`), some row of `P n` stays at distance `≥ 1 / b`. -/
theorem cmf_chain_row_bound (M P : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (hM : ∀ k, (M k).det ≠ 0) (h0 : P 0 = 1) (hs : ∀ n, P (n + 1) = M n * P n)
    (n : ℕ) (a : ℤ) (b : ℕ) (hb : 0 < b) :
    ∃ i : Fin 2, 1 ≤ |(P n i 1 : ℝ) * (a : ℝ) - (P n i 0 : ℝ) * (b : ℝ)| ∧
      1 / (b : ℝ) ≤ |(P n i 1 : ℝ) * ((a : ℝ) / (b : ℝ)) - (P n i 0 : ℝ)| :=
  exists_row_one_le (P n) (cmf_matrix_chain_det_ne_zero M P hM h0 hs n) a b hb

/-! ## 3. Quantitative bridge: exponential growth and decay give an effective measure -/

/-- Core step for one nonsingular matrix: row denominators `≤ Q` and row remainders
`≤ R ≤ 1 / (2b)` give `1 / (2b) ≤ Q * |θ - a / b|` (triangle inequality on a non-vanishing
row). -/
theorem core_row_bound (θ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det ≠ 0) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (Q R : ℝ) (hQ : ∀ i, |(P i 1 : ℝ)| ≤ Q)
    (hR : ∀ i, |(P i 1 : ℝ) * θ - (P i 0 : ℝ)| ≤ R) (hRb : R ≤ 1 / (2 * (b : ℝ))) :
    1 / (2 * (b : ℝ)) ≤ Q * |θ - (a : ℝ) / (b : ℝ)| := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨i, -, hi⟩ := exists_row_one_le P hP a b hb
  have e : (P i 1 : ℝ) * ((a : ℝ) / (b : ℝ)) - (P i 0 : ℝ)
      = ((P i 1 : ℝ) * θ - (P i 0 : ℝ)) - (P i 1 : ℝ) * (θ - (a : ℝ) / (b : ℝ)) := by ring
  rw [e] at hi
  have h1 := abs_sub ((P i 1 : ℝ) * θ - (P i 0 : ℝ)) ((P i 1 : ℝ) * (θ - (a : ℝ) / (b : ℝ)))
  rw [abs_mul] at h1
  have h2 : |(P i 1 : ℝ)| * |θ - (a : ℝ) / (b : ℝ)| ≤ Q * |θ - (a : ℝ) / (b : ℝ)| :=
    mul_le_mul_of_nonneg_right (hQ i) (abs_nonneg _)
  have h3 : 1 / (b : ℝ) = 2 * (1 / (2 * (b : ℝ))) := by field_simp
  linarith [hR i]

/-- Exponential decay eventually beats any positive threshold. -/
lemma exists_decay_lt (τ C : ℝ) (hτ : 0 < τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, C * Real.exp (-τ * n) < ε := by
  have h1 : Tendsto (fun n : ℕ => τ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hτ
  have h2 : Tendsto (fun n : ℕ => Real.exp (-τ * n)) atTop (nhds 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa [Function.comp_def, neg_mul] using this
  have h3 := h2.const_mul C
  rw [mul_zero] at h3
  exact (h3.eventually (gt_mem_nhds hε)).exists

/-- **Irrationality from a nonsingular cocycle with exponentially decaying rows.** -/
theorem cmf_irrational_of_pos_tau (θ : ℝ) (P : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (τ C_r : ℝ)
    (hτ : 0 < τ) (hdet : ∀ n, (P n).det ≠ 0)
    (hrem : ∀ n (i : Fin 2), |(P n i 1 : ℝ) * θ - (P n i 0 : ℝ)| ≤ C_r * Real.exp (-τ * n)) :
    Irrational θ := by
  rintro ⟨r, hr⟩
  have hbpos : 0 < r.den := r.den_pos
  have hbR : (0 : ℝ) < r.den := by exact_mod_cast hbpos
  have hthr : (0 : ℝ) < 1 / (2 * (r.den : ℝ)) := by positivity
  obtain ⟨n, hn⟩ := exists_decay_lt τ C_r hτ _ hthr
  have hQ : ∀ i : Fin 2, |(P n i 1 : ℝ)| ≤ |(P n 0 1 : ℝ)| + |(P n 1 1 : ℝ)| := by
    rw [Fin.forall_fin_two]
    exact ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)⟩
  have key := core_row_bound θ (P n) (hdet n) r.num r.den hbpos _ _ hQ (hrem n) hn.le
  rw [← hr, Rat.cast_def, sub_self, abs_zero, mul_zero] at key
  linarith

/-- **Quantitative CMF bridge.** With `|q| ≤ C_q e^{σ n}` and `|q θ - p| ≤ C_r e^{-τ n}` on both
rows of a nonsingular integer cocycle, every rational `a / b` with `1 ≤ 2 C_r b` satisfies
`|θ - a / b| ≥ c * b ^ (-(1 + σ / τ))` with `c = 1 / (2 C_q e^σ (2 C_r)^(σ / τ))`. The step used
is `n = ⌊log (2 C_r b) / τ⌋₊ + 1`. -/
theorem cmf_irrationality_measure_bound (θ : ℝ) (P : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (σ τ C_q C_r : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hdet : ∀ n, (P n).det ≠ 0)
    (hden : ∀ n (i : Fin 2), |(P n i 1 : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n (i : Fin 2), |(P n i 1 : ℝ) * θ - (P n i 0 : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (a : ℤ) (b : ℕ) (hb : 0 < b) (hbig : 1 ≤ 2 * C_r * b) :
    (1 / (2 * C_q * Real.exp σ * (2 * C_r) ^ (σ / τ))) * (b : ℝ) ^ (-(1 + σ / τ))
      ≤ |θ - (a : ℝ) / (b : ℝ)| := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hL0 : 0 ≤ Real.log (2 * C_r * b) := Real.log_nonneg hbig
  set L := Real.log (2 * C_r * b) with hL
  set n : ℕ := ⌊L / τ⌋₊ + 1 with hn
  have hn_gt : L / τ < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ L / τ + 1 := by
    rw [hn]; push_cast; linarith [Nat.floor_le (div_nonneg hL0 hτ.le)]
  have hτn : L < τ * n := by
    have := (div_lt_iff₀ hτ).mp hn_gt
    linarith [mul_comm (n : ℝ) τ]
  have hexp1 : Real.exp (-τ * n) ≤ 1 / (2 * C_r * b) := by
    calc Real.exp (-τ * n) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (2 * C_r * b) := by
        rw [Real.exp_neg, hL, Real.exp_log (by positivity), one_div]
  have hR : C_r * Real.exp (-τ * n) ≤ 1 / (2 * (b : ℝ)) := by
    calc C_r * Real.exp (-τ * n) ≤ C_r * (1 / (2 * C_r * b)) :=
          mul_le_mul_of_nonneg_left hexp1 hCr.le
      _ = 1 / (2 * (b : ℝ)) := by field_simp
  have hexp2 : Real.exp (σ * n) ≤ Real.exp σ * (2 * C_r * b) ^ (σ / τ) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : σ * n ≤ σ * (L / τ + 1) := mul_le_mul_of_nonneg_left hn_le hσ.le
    have e : σ * (L / τ + 1) = σ + L * (σ / τ) := by field_simp; ring
    linarith
  have core := core_row_bound θ (P n) (hdet n) a b hb (C_q * Real.exp (σ * n))
    (C_r * Real.exp (-τ * n)) (hden n) (hrem n) hR
  have hx0 : 0 ≤ |θ - (a : ℝ) / (b : ℝ)| := abs_nonneg _
  have step : 1 / (2 * (b : ℝ))
      ≤ C_q * (Real.exp σ * (2 * C_r * b) ^ (σ / τ)) * |θ - (a : ℝ) / (b : ℝ)| :=
    le_trans core (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp2 (by linarith)) hx0)
  rw [Real.mul_rpow (by positivity) hbR.le] at step
  have hbs : (0 : ℝ) < (b : ℝ) ^ (σ / τ) := Real.rpow_pos_of_pos hbR _
  have hcs : (0 : ℝ) < (2 * C_r) ^ (σ / τ) := Real.rpow_pos_of_pos (by positivity) _
  have hpow : (b : ℝ) ^ (-(1 + σ / τ)) = 1 / (b * (b : ℝ) ^ (σ / τ)) := by
    rw [Real.rpow_neg hbR.le, Real.rpow_add hbR, Real.rpow_one, one_div]
  rw [hpow, div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left step (by positivity : (0 : ℝ) ≤ 2 * b)
  rw [show 2 * (b : ℝ) * (1 / (2 * b)) = 1 by field_simp] at h2
  calc (1 : ℝ) ≤ _ := h2
    _ = |θ - (a : ℝ) / (b : ℝ)| *
        (2 * C_q * Real.exp σ * (2 * C_r) ^ (σ / τ) * (b * (b : ℝ) ^ (σ / τ))) := by ring

/-- **Irrationality measure `≤ 1 + σ / τ`.** Under the bridge hypotheses, for every `ε > 0` the
denominators `b` of rationals with `|θ - a / b| < b ^ (-(1 + σ / τ + ε))` are bounded. -/
theorem cmf_irrationality_measure_le (θ : ℝ) (P : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (σ τ C_q C_r : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hdet : ∀ n, (P n).det ≠ 0)
    (hden : ∀ n (i : Fin 2), |(P n i 1 : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n (i : Fin 2), |(P n i 1 : ℝ) * θ - (P n i 0 : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + σ / τ + ε)) → (b : ℝ) ≤ B := by
  set K := 2 * C_q * Real.exp σ * (2 * C_r) ^ (σ / τ) with hK
  have hKpos : 0 < K := by
    have : (0 : ℝ) < (2 * C_r) ^ (σ / τ) := Real.rpow_pos_of_pos (by positivity) _
    have : (0 : ℝ) < C_q := by linarith
    positivity
  refine ⟨max (1 / (2 * C_r)) (K ^ (1 / ε)), ?_⟩
  intro a b hb happrox
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases hsmall : (b : ℝ) < 1 / (2 * C_r)
  · exact le_max_of_le_left hsmall.le
  · push Not at hsmall
    have hbig : 1 ≤ 2 * C_r * b := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C_r)).mp hsmall
      linarith [mul_comm (b : ℝ) (2 * C_r)]
    have hlow := cmf_irrationality_measure_bound θ P σ τ C_q C_r hσ hτ hCq hCr hdet hden hrem
      a b hb hbig
    have hsplit : (b : ℝ) ^ (-(1 + σ / τ + ε))
        = (b : ℝ) ^ (-(1 + σ / τ)) * (b : ℝ) ^ (-ε) := by
      rw [← Real.rpow_add hbR]; ring_nf
    rw [hsplit] at happrox
    have hlt := lt_of_le_of_lt hlow happrox
    have hpos : (0 : ℝ) < (b : ℝ) ^ (-(1 + σ / τ)) := Real.rpow_pos_of_pos hbR _
    rw [mul_comm] at hlt
    have h1 : 1 / K < (b : ℝ) ^ (-ε) := lt_of_mul_lt_mul_left hlt hpos.le
    have hbe : (0 : ℝ) < (b : ℝ) ^ ε := Real.rpow_pos_of_pos hbR ε
    rw [Real.rpow_neg hbR.le, one_div, inv_lt_inv₀ hKpos hbe] at h1
    have h3 : (b : ℝ) = ((b : ℝ) ^ ε) ^ (1 / ε) := by
      rw [← Real.rpow_mul hbR.le, mul_one_div_cancel hε.ne', Real.rpow_one]
    have h4 : ((b : ℝ) ^ ε) ^ (1 / ε) < K ^ (1 / ε) :=
      Real.rpow_lt_rpow hbe.le h1 (by positivity)
    rw [← h3] at h4
    exact le_max_of_le_right h4.le

/-! ## 4. Certified-interval exponents -/

/-- Interval monotonicity of the exponent: `σ ≤ σ_hi` and `τ_lo ≤ τ` (`0 ≤ σ`, `0 < τ_lo`)
give `1 + σ / τ ≤ 1 + σ_hi / τ_lo`. -/
theorem exponent_le_of_interval (σ τ σ_hi τ_lo : ℝ) (hσ0 : 0 ≤ σ) (hσ : σ ≤ σ_hi)
    (hτlo : 0 < τ_lo) (hτ : τ_lo ≤ τ) :
    1 + σ / τ ≤ 1 + σ_hi / τ_lo := by
  have h1 : σ / τ ≤ σ / τ_lo := div_le_div_of_nonneg_left hσ0 hτlo hτ
  have h2 : σ / τ_lo ≤ σ_hi / τ_lo := div_le_div_of_nonneg_right hσ hτlo.le
  linarith

/-- The same with closed-interval membership, as produced by dual-interval enclosures. -/
theorem exponent_le_of_mem_Icc (σ τ σ_lo σ_hi τ_lo τ_hi : ℝ) (hσlo : 0 ≤ σ_lo)
    (hτlo : 0 < τ_lo) (hσ : σ ∈ Set.Icc σ_lo σ_hi) (hτ : τ ∈ Set.Icc τ_lo τ_hi) :
    1 + σ / τ ≤ 1 + σ_hi / τ_lo :=
  exponent_le_of_interval σ τ σ_hi τ_lo (hσlo.trans hσ.1) hσ.2 hτlo hτ.1

/-- **Measure bound from interval enclosures.** The bridge hypotheses with `σ ≤ σ_hi` and
`τ_lo ≤ τ` give irrationality measure `≤ 1 + σ_hi / τ_lo`. -/
theorem cmf_measure_le_interval (θ : ℝ) (P : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (σ τ C_q C_r σ_hi τ_lo : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hσhi : σ ≤ σ_hi) (hτlo0 : 0 < τ_lo) (hτlo : τ_lo ≤ τ)
    (hdet : ∀ n, (P n).det ≠ 0)
    (hden : ∀ n (i : Fin 2), |(P n i 1 : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n (i : Fin 2), |(P n i 1 : ℝ) * θ - (P n i 0 : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + σ_hi / τ_lo + ε)) → (b : ℝ) ≤ B := by
  obtain ⟨B, hB⟩ :=
    cmf_irrationality_measure_le θ P σ τ C_q C_r hσ hτ hCq hCr hdet hden hrem ε hε
  refine ⟨B, fun a b hb happrox => hB a b hb (lt_of_lt_of_le happrox ?_)⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  apply Real.rpow_le_rpow_of_exponent_le hb1
  linarith [exponent_le_of_interval σ τ σ_hi τ_lo hσ.le hσhi hτlo0 hτlo]

/-- Apéry `ζ(3)` exponent arithmetic: with `σ ≤ 6.5256` and `0.5252 ≤ τ` (enclosures of
`3 + 4 log(1 + √2)` and `4 log(1 + √2) - 3`), the exponent is `≤ 1 + 6.5256 / 0.5252 < 13.426`.
Pure interval arithmetic; the Apéry growth and decay estimates are not proved here. -/
theorem apery_zeta3_exponent_formula (σ τ : ℝ) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 65256 / 10000)
    (hτ : 5252 / 10000 ≤ τ) :
    1 + σ / τ ≤ 1 + (65256 / 10000) / (5252 / 10000) ∧
      1 + ((65256 : ℝ) / 10000) / (5252 / 10000) < 13426 / 1000 :=
  ⟨exponent_le_of_interval σ τ _ _ hσ0 hσ (by norm_num) hτ, by norm_num⟩

/-- Apéry `ζ(2)` exponent arithmetic: with `σ ≤ 4.4061` and `0.40605 ≤ τ` (enclosures of
`5 log φ + 2` and `5 log φ - 2`), the exponent is `≤ 1 + 4.4061 / 0.40605 < 11.852`.
Pure interval arithmetic; the Apéry growth and decay estimates are not proved here. -/
theorem apery_zeta2_exponent_formula (σ τ : ℝ) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 44061 / 10000)
    (hτ : 40605 / 100000 ≤ τ) :
    1 + σ / τ ≤ 1 + (44061 / 10000) / (40605 / 100000) ∧
      1 + ((44061 : ℝ) / 10000) / (40605 / 100000) < 11852 / 1000 :=
  ⟨exponent_le_of_interval σ τ _ _ hσ0 hσ (by norm_num) hτ, by norm_num⟩

/-! ### Certified enclosures of the Apéry constants -/

/-- Two-sided Taylor enclosure of `exp x` for `|x| ≤ 1` (from `Real.exp_bound`). -/
lemma exp_mem_of_bound (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) - |x| ^ n * (n.succ / (n.factorial * n))
        ≤ Real.exp x ∧
      Real.exp x ≤ (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ))
        + |x| ^ n * (n.succ / (n.factorial * n)) := by
  have h := Real.exp_bound hx hn
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma sqrt_two_mem : (141421356 : ℝ) / 10 ^ 8 < √2 ∧ √2 < 141421357 / 10 ^ 8 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma log_one_add_sqrt_two_mem :
    (8813 : ℝ) / 10000 < Real.log (1 + √2) ∧ Real.log (1 + √2) < 8814 / 10000 := by
  obtain ⟨s1, s2⟩ := sqrt_two_mem
  have hpos : (0 : ℝ) < 1 + √2 := by linarith
  constructor
  · rw [Real.lt_log_iff_exp_lt hpos]
    have := (exp_mem_of_bound (8813 / 10000) (by rw [abs_le]; constructor <;> norm_num) 10
      (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  · rw [Real.log_lt_iff_lt_exp hpos]
    have := (exp_mem_of_bound (8814 / 10000) (by rw [abs_le]; constructor <;> norm_num) 10
      (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith

lemma sqrt_five_mem : (22360679 : ℝ) / 10 ^ 7 < √5 ∧ √5 < 22360680 / 10 ^ 7 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma log_goldenRatio_mem :
    (48121 : ℝ) / 100000 < Real.log goldenRatio ∧ Real.log goldenRatio < 48122 / 100000 := by
  obtain ⟨s1, s2⟩ := sqrt_five_mem
  have hpos : (0 : ℝ) < goldenRatio := goldenRatio_pos
  have hφ : goldenRatio = (1 + √5) / 2 := rfl
  constructor
  · rw [Real.lt_log_iff_exp_lt hpos, hφ]
    have := (exp_mem_of_bound (48121 / 100000) (by rw [abs_le]; constructor <;> norm_num) 8
      (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  · rw [Real.log_lt_iff_lt_exp hpos, hφ]
    have := (exp_mem_of_bound (48122 / 100000) (by rw [abs_le]; constructor <;> norm_num) 8
      (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith

/-- Certified enclosure of Apéry's `ζ(3)` constants `σ = 3 + 4 log(1 + √2)` and
`τ = 4 log(1 + √2) - 3`, and the resulting exponent `1 + σ / τ < 13.426`. This certifies only the
numbers; Apéry's growth and decay estimates for the `ζ(3)` linear forms are not proved here. -/
theorem apery_zeta3_constants_certified :
    0 ≤ 3 + 4 * Real.log (1 + √2) ∧ 3 + 4 * Real.log (1 + √2) ≤ 65256 / 10000 ∧
      5252 / 10000 ≤ 4 * Real.log (1 + √2) - 3 ∧
      1 + (3 + 4 * Real.log (1 + √2)) / (4 * Real.log (1 + √2) - 3) < 13426 / 1000 := by
  obtain ⟨l1, l2⟩ := log_one_add_sqrt_two_mem
  have hσ0 : 0 ≤ 3 + 4 * Real.log (1 + √2) := by linarith
  have hσ : 3 + 4 * Real.log (1 + √2) ≤ 65256 / 10000 := by linarith
  have hτ : 5252 / 10000 ≤ 4 * Real.log (1 + √2) - 3 := by linarith
  obtain ⟨h1, h2⟩ := apery_zeta3_exponent_formula _ _ hσ0 hσ hτ
  exact ⟨hσ0, hσ, hτ, lt_of_le_of_lt h1 h2⟩

/-- Certified enclosure of Apéry's `ζ(2)` constants `σ = 5 log φ + 2` and `τ = 5 log φ - 2`,
and the resulting exponent `1 + σ / τ < 11.852`. This certifies only the numbers; the growth and
decay estimates for the `ζ(2)` linear forms are not proved here. -/
theorem apery_zeta2_constants_certified :
    0 ≤ 5 * Real.log goldenRatio + 2 ∧ 5 * Real.log goldenRatio + 2 ≤ 44061 / 10000 ∧
      40605 / 100000 ≤ 5 * Real.log goldenRatio - 2 ∧
      1 + (5 * Real.log goldenRatio + 2) / (5 * Real.log goldenRatio - 2) < 11852 / 1000 := by
  obtain ⟨l1, l2⟩ := log_goldenRatio_mem
  have hσ0 : 0 ≤ 5 * Real.log goldenRatio + 2 := by linarith
  have hσ : 5 * Real.log goldenRatio + 2 ≤ 44061 / 10000 := by linarith
  have hτ : 40605 / 100000 ≤ 5 * Real.log goldenRatio - 2 := by linarith
  obtain ⟨h1, h2⟩ := apery_zeta2_exponent_formula _ _ hσ0 hσ hτ
  exact ⟨hσ0, hσ, hτ, lt_of_le_of_lt h1 h2⟩

/-! ## 5. Hypothesis-necessity and non-vacuity witnesses -/

/-- `0 < τ` cannot be dropped: `θ = 0`, `P n = 1`, `τ = 0` satisfy every other hypothesis of
`cmf_irrationality_measure_bound` (with `σ = C_q = C_r = 1`), yet `θ` is rational. -/
theorem o3_tau_pos_necessary :
    (∀ n : ℕ, ((fun _ : ℕ => (1 : Matrix (Fin 2) (Fin 2) ℤ)) n).det ≠ 0) ∧
    (∀ (n : ℕ) (i : Fin 2), |(((fun _ : ℕ => (1 : Matrix (Fin 2) (Fin 2) ℤ)) n) i 1 : ℝ)|
        ≤ 1 * Real.exp (1 * n)) ∧
    (∀ (n : ℕ) (i : Fin 2),
        |(((fun _ : ℕ => (1 : Matrix (Fin 2) (Fin 2) ℤ)) n) i 1 : ℝ) * 0
          - (((fun _ : ℕ => (1 : Matrix (Fin 2) (Fin 2) ℤ)) n) i 0 : ℝ)|
        ≤ 1 * Real.exp (-0 * n)) ∧
    ¬ Irrational (0 : ℝ) := by
  refine ⟨fun n => by simp, ?_, ?_, by simp⟩
  · intro n i
    have h1 : (1 : ℝ) ≤ Real.exp (1 * n) := Real.one_le_exp (by positivity)
    fin_cases i <;> simp [Matrix.one_apply]
    linarith [Real.exp_pos (n : ℝ)]
  · intro n i
    fin_cases i <;> simp [Matrix.one_apply]

/-- `det ≠ 0` cannot be dropped: `θ = 0`, `P n = 0` satisfy every other hypothesis of
`cmf_irrationality_measure_bound` (with `σ = τ = C_q = C_r = 1`), yet `θ` is rational. -/
theorem o3_det_necessary :
    (∀ (n : ℕ) (i : Fin 2), |(((fun _ : ℕ => (0 : Matrix (Fin 2) (Fin 2) ℤ)) n) i 1 : ℝ)|
        ≤ 1 * Real.exp (1 * n)) ∧
    (∀ (n : ℕ) (i : Fin 2),
        |(((fun _ : ℕ => (0 : Matrix (Fin 2) (Fin 2) ℤ)) n) i 1 : ℝ) * 0
          - (((fun _ : ℕ => (0 : Matrix (Fin 2) (Fin 2) ℤ)) n) i 0 : ℝ)|
        ≤ 1 * Real.exp (-1 * n)) ∧
    ¬ Irrational (0 : ℝ) := by
  refine ⟨fun n i => by simp; positivity, fun n i => by simp; positivity, by simp⟩

/-- The Pell step matrix `!![2, 1; 1, 0]` (determinant `-1`). -/
def pellStep : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 0]

/-- The Pell cocycle `P 0 = 1`, `P (n + 1) = pellStep * P n`; row `0` of `P n` is
`(p_n, q_n)` for the convergents `p_n / q_n` of `1 + √2`. -/
def pellChain : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | n + 1 => pellStep * pellChain n

lemma pellStep_det : pellStep.det = -1 := by
  simp [pellStep, Matrix.det_fin_two]

lemma pellChain_det_ne_zero (n : ℕ) : (pellChain n).det ≠ 0 :=
  cmf_matrix_chain_det_ne_zero (fun _ => pellStep) pellChain
    (fun _ => by rw [pellStep_det]; norm_num) rfl (fun _ => rfl) n

lemma pellChain_succ_apply (n : ℕ) (j : Fin 2) :
    pellChain (n + 1) 0 j = 2 * pellChain n 0 j + pellChain n 1 j ∧
      pellChain (n + 1) 1 j = pellChain n 0 j := by
  simp [pellChain, pellStep, Matrix.mul_apply, Fin.sum_univ_two]

lemma pellChain_abs_le (n : ℕ) : ∀ i j : Fin 2, |pellChain n i j| ≤ 3 ^ n := by
  induction n with
  | zero =>
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pellChain]
  | succ n ih =>
    intro i j
    obtain ⟨h0, h1⟩ := pellChain_succ_apply n j
    have a0 := ih 0 j
    have a1 := ih 1 j
    have h3 : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
    have hpos : (0 : ℤ) ≤ 3 ^ n := by positivity
    fin_cases i
    · simp only [Fin.zero_eta] at *
      rw [h0, h3]
      calc |2 * pellChain n 0 j + pellChain n 1 j|
          ≤ |2 * pellChain n 0 j| + |pellChain n 1 j| := abs_add_le _ _
        _ = 2 * |pellChain n 0 j| + |pellChain n 1 j| := by rw [abs_mul]; norm_num
        _ ≤ 3 * 3 ^ n := by linarith
    · simp only [Fin.mk_one] at *
      rw [h1, h3]
      linarith

/-- Closed form of the Pell remainders: with `θ = 1 + √2` and `ψ = 1 - √2`, row `0` gives
`-ψ^n` and row `1` gives `θ ψ^n`. -/
lemma pellChain_rem (n : ℕ) :
    (pellChain n 0 1 : ℝ) * (1 + √2) - (pellChain n 0 0 : ℝ) = -(1 - √2) ^ n ∧
      (pellChain n 1 1 : ℝ) * (1 + √2) - (pellChain n 1 0 : ℝ) = (1 + √2) * (1 - √2) ^ n := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  induction n with
  | zero => simp [pellChain]
  | succ n ih =>
    obtain ⟨ih0, ih1⟩ := ih
    obtain ⟨e00, e10⟩ := pellChain_succ_apply n 0
    obtain ⟨e01, e11⟩ := pellChain_succ_apply n 1
    rw [e00, e10, e01, e11]
    push_cast
    constructor
    · linear_combination 2 * ih0 + ih1
    · linear_combination ih0 + (1 - √2) ^ n * hs

lemma one_lt_one_add_sqrt_two : 1 < 1 + √2 := by
  have : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

lemma inv_one_add_sqrt_two : (1 + √2)⁻¹ = √2 - 1 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  exact inv_eq_of_mul_eq_one_right (by linear_combination hs)

lemma abs_one_sub_sqrt_two : |1 - √2| = (1 + √2)⁻¹ := by
  have h1 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_of_neg (by linarith), inv_one_add_sqrt_two]
  ring

lemma exp_neg_log_mul (x : ℝ) (hx : 0 < x) (n : ℕ) :
    Real.exp (-Real.log x * n) = (x⁻¹) ^ n := by
  rw [show -Real.log x * n = n * Real.log x⁻¹ by rw [Real.log_inv]; ring, Real.exp_nat_mul,
    Real.exp_log (inv_pos.mpr hx)]

lemma exp_log_mul (x : ℝ) (hx : 0 < x) (n : ℕ) : Real.exp (Real.log x * n) = x ^ n := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hx]

/-- **Non-vacuity.** The Pell cocycle satisfies every hypothesis of
`cmf_irrationality_measure_bound` for `θ = 1 + √2` with `σ = log 3`, `τ = log (1 + √2)`,
`C_q = 1`, `C_r = 1 + √2`. -/
theorem pell_satisfies_bridge :
    0 < Real.log 3 ∧ 0 < Real.log (1 + √2) ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 + √2 ∧
    (∀ n, (pellChain n).det ≠ 0) ∧
    (∀ n (i : Fin 2), |(pellChain n i 1 : ℝ)| ≤ 1 * Real.exp (Real.log 3 * n)) ∧
    (∀ n (i : Fin 2), |(pellChain n i 1 : ℝ) * (1 + √2) - (pellChain n i 0 : ℝ)|
        ≤ (1 + √2) * Real.exp (-Real.log (1 + √2) * n)) := by
  have hθ := one_lt_one_add_sqrt_two
  have hθ0 : (0 : ℝ) < 1 + √2 := zero_lt_one.trans hθ
  refine ⟨Real.log_pos (by norm_num), Real.log_pos hθ, le_rfl, hθ0, pellChain_det_ne_zero,
    ?_, ?_⟩
  · intro n i
    rw [one_mul, exp_log_mul 3 (by norm_num)]
    have h := pellChain_abs_le n i 1
    have h' : ((|pellChain n i 1| : ℤ) : ℝ) ≤ ((3 ^ n : ℤ) : ℝ) := Int.cast_le.mpr h
    push_cast at h'
    exact h'
  · intro n i
    rw [exp_neg_log_mul _ hθ0, ← abs_one_sub_sqrt_two, ← abs_pow]
    obtain ⟨r0, r1⟩ := pellChain_rem n
    have hp : 0 ≤ |(1 - √2) ^ n| := abs_nonneg _
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [r0, abs_neg]
      nlinarith
    · simp only [Fin.mk_one]
      rw [r1, abs_mul, abs_of_pos hθ0]

/-- Concrete output of the bridge: `μ(1 + √2) ≤ 1 + log 3 / log (1 + √2)` (the true value is
`2`; this checks the pipeline end to end, it is not a new result). -/
theorem one_add_sqrt_two_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |(1 + √2) - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + Real.log 3 / Real.log (1 + √2) + ε)) →
        (b : ℝ) ≤ B := by
  obtain ⟨hσ, hτ, hCq, hCr, hdet, hden, hrem⟩ := pell_satisfies_bridge
  exact cmf_irrationality_measure_le (1 + √2) pellChain _ _ _ _ hσ hτ hCq hCr hdet hden hrem
    ε hε

/-- The bridge also re-derives `Irrational (1 + √2)` from the Pell cocycle. -/
theorem one_add_sqrt_two_irrational_via_cocycle : Irrational (1 + √2) := by
  obtain ⟨-, hτ, -, -, hdet, -, hrem⟩ := pell_satisfies_bridge
  exact cmf_irrational_of_pos_tau _ pellChain _ _ hτ hdet hrem

end PiTower.IrrationalityMeasureCertificate
