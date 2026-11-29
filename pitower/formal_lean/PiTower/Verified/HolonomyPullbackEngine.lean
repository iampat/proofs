import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import PiTower.Verified.BorelDworkRationality

/-!
# Shifted-Hankel Denominator Engine (`S3`) & General Holomorphic Pullback Engine (`S4-Pullback`)
(`PiTower.Verified.HolonomyPullbackEngine`)

Clean-room Lean 4 formalization of the two remaining analytic/algebraic engines from
Calegari–Dimitrov–Tang (`arXiv:2510.04156`, §2–§3) and `HOLONOMY_TRANSCENDENCE_BLUEPRINT.md` §2:

1. **`S3` — Exact Shifted-Hankel Determinant Denominators, Kronecker's Theorem (`S2_kronecker`)
   & Sequence-Form Borel–Dwork Rationality (`S3_borel_dwork`, `S3_sequence_borel_dwork_rationality`):**
   - `hankelMat a n k`: the `(k + 1) × (k + 1)` shifted Hankel matrix `(a (n + i + j))`.
   - `hankel_det_row_denom_int`: for divisibility-monotone denominator-clearing `d : ℕ → ℕ`,
     `(∏ i : Fin (k + 1), (d (n + i + k) : ℚ)) * (hankelMat a n k).det ∈ ℤ`.
   - `hankel_det_eq_zero_of_lt_one` & `hankel_det_eq_zero_of_exp_bound`: sharp Hankel vanishing
     when `|det| * ∏ d < 1` and explicit exponential-denominator cutoff `hankelCutoff`.
   - `S2_kronecker`: full unconditional Kronecker theorem proving that vanishing shifted Hankel
     determinants (`∀ n ≥ n₀, (hankelMat a n k).det = 0`) imply a nonzero rational linear
     recurrence of order `≤ k`, via companion-matrix propagation and minimal-order
     block-lower-triangular determinant contradiction.
   - `S3_borel_dwork`: verbatim Blueprint sequence-form Borel–Dwork theorem for integer sequences
     via unitriangular column reduction, exponential growth, Leibniz bound, and `S2_kronecker`.
   - `S3_sequence_borel_dwork_rationality`: connects exponential-denominator Hankel decay through
     `S2_kronecker` and `BorelDworkRationality.poly_mul_eq_poly_iff_hankel_kernel` to full
     analytic rationality `Q(z) * f(z) = P(z)` on `Metric.ball 0 r`.

2. **`S4-Pullback` — General Holomorphic Pullback `φ : D(0, R) → ℂ` Overconvergent Vanishing Engine:**
   - `pullback_iteratedDeriv_at_first_nonzero` / `pullback_leading_deriv_eq`: for analytic
     `F, φ, Φ` at `0` with `φ 0 = 0` and `∀ m < n, iteratedDeriv m F 0 = 0`,
     `iteratedDeriv n (fun z => Φ z * F (φ z)) 0 = Φ 0 * (deriv φ 0) ^ n * iteratedDeriv n F 0`
     (proved cleanly via `AnalyticAt.exists_eq_sum_add_pow_mul` + `dslope` with zero combinatorics).
   - `pullback_overconvergent_vanishing` & `pullback_overconvergent_vanishing_on_connected`:
     general-pullback CDT / André–Bombieri strong-induction vanishing theorem with pole-clearing
     multiplier `Φ` (`Φ 0 ≠ 0`) and effective conformal radius `‖deriv φ 0‖ * R`.
   - `pullback_overconvergent_vanishing_conformal` & `pullback_overconvergent_vanishing_exp_denom`:
     unit-conformal-radius (`deriv φ 0 = 1`, matching CDT's `φ` and `ψ`) and exponential-denominator
     specializations.
   - `pullback_holonomy_linear_relation` & `pullback_holonomy_linear_relation_on_connected`:
     multi-series CDT linear-relation corollary for `F w = ∑ j : Fin m, (P j).eval w * f j w`.
-/

namespace PiTower.HolonomyPullbackEngine

open scoped Polynomial
open Complex Metric Finset Filter Matrix

/-! ## Section 1: Shifted Hankel Matrices & Row-Denominator Integrality (`S3` Part A) -/

/-- The `(k + 1) × (k + 1)` shifted Hankel matrix `(a (n + i + j))_{i, j : Fin (k + 1)}`
over `ℚ`. -/
def hankelMat (a : ℕ → ℚ) (n k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
  fun i j => a (n + i.val + j.val)

/-- **Exact Shifted-Hankel Row-Denominator Integrality:**
If `d : ℕ → ℕ` is divisibility-monotone (`m ≤ n → d m ∣ d n`) and clears the denominators of
`a : ℕ → ℚ` (`(d n : ℚ) * a n ∈ ℤ`), then multiplying `(hankelMat a n k).det` by the product of
the row-maximum denominators `∏ i : Fin (k + 1), d (n + i + k)` yields an integer. -/
theorem hankel_det_row_denom_int {a : ℕ → ℚ} {d : ℕ → ℕ}
    (hd_mono : ∀ m n : ℕ, m ≤ n → d m ∣ d n)
    (ha_denom : ∀ n : ℕ, ∃ z : ℤ, (d n : ℚ) * a n = (z : ℚ))
    (n k : ℕ) :
    ∃ Z : ℤ, (∏ i : Fin (k + 1), (d (n + i.val + k) : ℚ)) * (hankelMat a n k).det = (Z : ℚ) := by
  have hentry : ∀ i j : Fin (k + 1),
      ∃ z : ℤ, (d (n + i.val + k) : ℚ) * hankelMat a n k i j = (z : ℚ) := by
    intro i j
    have hle : n + i.val + j.val ≤ n + i.val + k := Nat.add_le_add_left (Nat.lt_succ_iff.mp j.2) _
    obtain ⟨q, hq⟩ := hd_mono (n + i.val + j.val) (n + i.val + k) hle
    obtain ⟨z, hz⟩ := ha_denom (n + i.val + j.val)
    refine ⟨(q : ℤ) * z, ?_⟩
    simp only [hankelMat, hq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    calc ((d (n + i.val + j.val) : ℚ) * (q : ℚ)) * a (n + i.val + j.val)
        = (q : ℚ) * ((d (n + i.val + j.val) : ℚ) * a (n + i.val + j.val)) := by ring
      _ = (q : ℚ) * (z : ℚ) := by rw [hz]
  choose M_fn hM_fn using hentry
  let M_int : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of M_fn
  refine ⟨M_int.det, ?_⟩
  have hmap : M_int.map (Int.castRingHom ℚ) =
      Matrix.of (fun i j : Fin (k + 1) => (d (n + i.val + k) : ℚ) * hankelMat a n k i j) := by
    ext i j
    exact (hM_fn i j).symm
  have hdet_map : ((M_int.det : ℤ) : ℚ) = (M_int.map (Int.castRingHom ℚ)).det :=
    (Int.castRingHom ℚ).map_det M_int
  rw [hdet_map, hmap, Matrix.det_mul_column]

/-- **Sharp Hankel Vanishing Below One:**
Under positive divisibility-monotone denominator clearing `d`, if
`|(hankelMat a n k).det| * ∏ i, d (n + i + k) < 1`, then `(hankelMat a n k).det = 0`. -/
theorem hankel_det_eq_zero_of_lt_one {a : ℕ → ℚ} {d : ℕ → ℕ}
    (hd_pos : ∀ m : ℕ, 1 ≤ d m)
    (hd_mono : ∀ m n : ℕ, m ≤ n → d m ∣ d n)
    (ha_denom : ∀ n : ℕ, ∃ z : ℤ, (d n : ℚ) * a n = (z : ℚ))
    {n k : ℕ}
    (hlt : |((hankelMat a n k).det : ℝ)| *
      (∏ i : Fin (k + 1), (d (n + i.val + k) : ℝ)) < 1) :
    (hankelMat a n k).det = 0 := by
  obtain ⟨Z, hZ⟩ := hankel_det_row_denom_int hd_mono ha_denom n k
  have hZ_real : (∏ i : Fin (k + 1), (d (n + i.val + k) : ℝ)) *
      ((hankelMat a n k).det : ℝ) = (Z : ℝ) := by
    exact_mod_cast hZ
  have hprod_nonneg : (0 : ℝ) ≤ ∏ i : Fin (k + 1), (d (n + i.val + k) : ℝ) :=
    Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have habs_Z : |(Z : ℝ)| < 1 := by
    rw [← hZ_real, abs_mul, abs_of_nonneg hprod_nonneg, mul_comm]
    exact hlt
  have hZ0 : Z = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  rw [hZ0, Int.cast_zero] at hZ
  have hprod_ne : (∏ i : Fin (k + 1), (d (n + i.val + k) : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one (hd_pos _)))
  exact (mul_eq_zero.mp hZ).resolve_left hprod_ne

/-- Explicit cutoff index beyond which exponential denominators `d m ≤ C * D^m` and Hankel decay
`|(hankelMat a n k).det| ≤ M * R ^ (-(k + 1) * n)` with `D < R` force `(hankelMat a n k).det = 0`. -/
noncomputable def hankelCutoff (R D C M : ℝ) (k N₀ : ℕ) : ℕ :=
  max N₀
    (Nat.floor
      (Real.log (M * C ^ (k + 1) * ∏ i : Fin (k + 1), D ^ (i.val + k)) /
        Real.log ((R / D) ^ (k + 1))) + 1)

/-- **Exponential-Denominator Shifted-Hankel Determinant Vanishing:**
If `1 ≤ d m ≤ C * D^m` (`0 < D`, `0 < R`, `D^(k+1) < R^(k+1)`, `0 < C`, `0 < M`) is
divisibility-monotone and clears denominators of `a : ℕ → ℚ`, and
`|(hankelMat a n k).det| ≤ M / R ^ ((k + 1) * n)` for all `n ≥ N₀`, then
`(hankelMat a n k).det = 0` for all `n ≥ hankelCutoff R D C M k N₀`. -/
theorem hankel_det_eq_zero_of_exp_bound {a : ℕ → ℚ} {d : ℕ → ℕ}
    {R D C M : ℝ} {k N₀ : ℕ}
    (hd_pos : ∀ m : ℕ, 1 ≤ d m)
    (hd_mono : ∀ m n : ℕ, m ≤ n → d m ∣ d n)
    (ha_denom : ∀ n : ℕ, ∃ z : ℤ, (d n : ℚ) * a n = (z : ℚ))
    (hD : 0 < D) (hR : 0 < R) (hDR_pow : D ^ (k + 1) < R ^ (k + 1))
    (hC : 0 < C) (hM : 0 < M)
    (hd_growth : ∀ m : ℕ, (d m : ℝ) ≤ C * D ^ m)
    (hdet_bound : ∀ n : ℕ, N₀ ≤ n →
      |((hankelMat a n k).det : ℝ)| ≤ M / R ^ ((k + 1) * n)) :
    ∀ n : ℕ, hankelCutoff R D C M k N₀ ≤ n → (hankelMat a n k).det = 0 := by
  intro n hn
  have hDR : D < R := by
    by_contra hnot
    push Not at hnot
    have hpow : R ^ (k + 1) ≤ D ^ (k + 1) := pow_le_pow_left₀ hR.le hnot (k + 1)
    linarith
  have hN₀_le : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hfloor_le :
      Nat.floor
        (Real.log (M * C ^ (k + 1) * ∏ i : Fin (k + 1), D ^ (i.val + k)) /
          Real.log ((R / D) ^ (k + 1))) + 1 ≤ n :=
    le_trans (le_max_right _ _) hn
  have hRD_gt : 1 < R / D := (one_lt_div hD).mpr hDR
  have hratio_gt : 1 < (R / D) ^ (k + 1) := one_lt_pow₀ hRD_gt (Nat.succ_ne_zero k)
  let K_D : ℝ := ∏ i : Fin (k + 1), D ^ (i.val + k)
  have hKD_pos : 0 < K_D := Finset.prod_pos fun i _ => pow_pos hD _
  have hB_pos : 0 < M * C ^ (k + 1) * K_D :=
    mul_pos (mul_pos hM (pow_pos hC (k + 1))) hKD_pos
  have hpow_gt : M * C ^ (k + 1) * K_D < ((R / D) ^ (k + 1)) ^ n :=
    PiTower.HolonomyDimensionBound.lt_pow_of_floor_log_div_add_one_le hratio_gt hB_pos hfloor_le
  have hprod_le : (∏ i : Fin (k + 1), (d (n + i.val + k) : ℝ)) ≤
      C ^ (k + 1) * D ^ ((k + 1) * n) * K_D := by
    calc (∏ i : Fin (k + 1), (d (n + i.val + k) : ℝ))
        ≤ ∏ i : Fin (k + 1), (C * D ^ (n + i.val + k)) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hd_growth _)
      _ = (∏ _i : Fin (k + 1), C) * (∏ i : Fin (k + 1), D ^ (n + (i.val + k))) := by
          rw [Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ => by rw [Nat.add_assoc]
      _ = C ^ (k + 1) * (∏ i : Fin (k + 1), (D ^ n * D ^ (i.val + k))) := by
          simp [pow_add]
      _ = C ^ (k + 1) * ((∏ _i : Fin (k + 1), D ^ n) * K_D) := by
          rw [Finset.prod_mul_distrib]
      _ = C ^ (k + 1) * D ^ ((k + 1) * n) * K_D := by
          simp [pow_mul', mul_assoc]
  have hprod_nonneg : (0 : ℝ) ≤ ∏ i : Fin (k + 1), (d (n + i.val + k) : ℝ) :=
    Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have hRn_pos : (0 : ℝ) < R ^ ((k + 1) * n) := pow_pos hR _
  have hDn_pos : (0 : ℝ) < D ^ ((k + 1) * n) := pow_pos hD _
  have hlt_one : |((hankelMat a n k).det : ℝ)| *
      (∏ i : Fin (k + 1), (d (n + i.val + k) : ℝ)) < 1 := by
    have hmul_le : |((hankelMat a n k).det : ℝ)| *
        (∏ i : Fin (k + 1), (d (n + i.val + k) : ℝ)) ≤
        (M / R ^ ((k + 1) * n)) * (C ^ (k + 1) * D ^ ((k + 1) * n) * K_D) :=
      mul_le_mul (hdet_bound n hN₀_le) hprod_le hprod_nonneg (div_nonneg hM.le hRn_pos.le)
    have hrew : ((R / D) ^ (k + 1)) ^ n = R ^ ((k + 1) * n) / D ^ ((k + 1) * n) := by
      rw [← pow_mul, div_pow]
    rw [hrew, lt_div_iff₀ hDn_pos] at hpow_gt
    have hlt_R : (M / R ^ ((k + 1) * n)) * (C ^ (k + 1) * D ^ ((k + 1) * n) * K_D) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hRn_pos]
      linarith
    exact lt_of_le_of_lt hmul_le hlt_R
  exact hankel_det_eq_zero_of_lt_one hd_pos hd_mono ha_denom hlt_one

/-- `Real.rpow` wrapper for `hankel_det_eq_zero_of_exp_bound` using `M * R ^ (-((k + 1) * n : ℝ))`. -/
theorem hankel_det_eq_zero_of_exp_rpow_bound {a : ℕ → ℚ} {d : ℕ → ℕ}
    {R D C M : ℝ} {k N₀ : ℕ}
    (hd_pos : ∀ m : ℕ, 1 ≤ d m)
    (hd_mono : ∀ m n : ℕ, m ≤ n → d m ∣ d n)
    (ha_denom : ∀ n : ℕ, ∃ z : ℤ, (d n : ℚ) * a n = (z : ℚ))
    (hD : 0 < D) (hR : 0 < R) (hDR_pow : D ^ (k + 1) < R ^ (k + 1))
    (hC : 0 < C) (hM : 0 < M)
    (hd_growth : ∀ m : ℕ, (d m : ℝ) ≤ C * D ^ m)
    (hdet_bound : ∀ n : ℕ, N₀ ≤ n →
      |((hankelMat a n k).det : ℝ)| ≤ M * R ^ (-(((k + 1) * n : ℕ) : ℝ))) :
    ∀ n : ℕ, hankelCutoff R D C M k N₀ ≤ n → (hankelMat a n k).det = 0 := by
  refine hankel_det_eq_zero_of_exp_bound hd_pos hd_mono ha_denom hD hR hDR_pow hC hM hd_growth ?_
  intro n hn
  have h := hdet_bound n hn
  rw [Real.rpow_neg hR.le, Real.rpow_natCast, ← div_eq_mul_inv] at h
  exact h

/-! ## Section 2: Kronecker's Hankel Determinant Theorem (`S2_kronecker`) &
    Sequence-Form Borel–Dwork (`S3_borel_dwork`, `S3_sequence_borel_dwork_rationality`) -/

/-- Determinant of an anti-lower-triangular square matrix over a field: if `M i j = 0` for
`i + j < r - 1` and `M i j = δ ≠ 0` on the anti-diagonal `i + j = r - 1`, then `M.det ≠ 0`. -/
private theorem det_antiLowerTriangular_ne_zero {K : Type*} [Field K] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) K) (δ : K) (hδ : δ ≠ 0)
    (hzero : ∀ i j : Fin r, i.val + j.val + 1 < r → M i j = 0)
    (hdiag : ∀ i j : Fin r, i.val + j.val + 1 = r → M i j = δ) :
    M.det ≠ 0 := by
  let N : Matrix (Fin r) (Fin r) K := M.submatrix id Fin.revPerm
  have hN_lower : N.IsLowerTriangular := by
    intro i j hij
    change M i (Fin.revPerm j) = 0
    apply hzero
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hi : i.val < j.val := hij
    have hj : j.val < r := j.2
    omega
  have hN_diag : ∀ i : Fin r, N i i = δ := by
    intro i
    change M i (Fin.revPerm i) = δ
    apply hdiag
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hi : i.val < r := i.2
    omega
  have hN_det : N.det = δ ^ r := by
    rw [Matrix.det_of_isLowerTriangular N hN_lower]
    simp [hN_diag]
  have hperm : N.det = Equiv.Perm.sign Fin.revPerm * M.det := Matrix.det_permute' Fin.revPerm M
  intro hM0
  rw [hM0, mul_zero] at hperm
  exact pow_ne_zero r hδ (hN_det.symm.trans hperm)

/-- Companion matrix for a length-`(m + 1)` recurrence `u : Fin (m + 1) → ℚ`, mapping
`H(t, m)` to `H(t + 1, m)` on the right, with determinant `± u 0`. -/
private def companionMat {m : ℕ} (u : Fin (m + 1) → ℚ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  fun i j =>
    if j.val < m then
      if i.val = j.val + 1 then 1 else 0
    else
      u i

/-- The determinant of `companionMat u` is nonzero whenever `u 0 ≠ 0`. -/
private theorem companionMat_det_ne_zero {m : ℕ} {u : Fin (m + 1) → ℚ} (hu0 : u 0 ≠ 0) :
    (companionMat u).det ≠ 0 := by
  let σ : Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun j => if h : j.val < m then ⟨j.val + 1, by omega⟩ else ⟨0, Nat.zero_lt_succ m⟩
      invFun := fun i => if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else ⟨m, Nat.lt_succ_self m⟩
      left_inv := fun j => by
        ext
        by_cases h : j.val < m
        · simp [h]
        · have hj : j.val = m := by omega
          simp [hj]
      right_inv := fun i => by
        ext
        by_cases h : 0 < i.val
        · have hi : i.val - 1 < m := by omega
          simp [h, hi]
          omega
        · have hi : i.val = 0 := by omega
          simp [hi] }
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := (companionMat u).submatrix id σ.symm
  have hσ_pos : ∀ j : Fin (m + 1), 0 < j.val → (σ.symm j).val = j.val - 1 := by
    intro j hj
    change (if h : 0 < j.val then (⟨j.val - 1, by omega⟩ : Fin (m + 1)) else ⟨m, Nat.lt_succ_self m⟩).val = _
    simp only [hj, ↓reduceDIte]
  have hN_lower : N.IsLowerTriangular := by
    intro i j hij
    change companionMat u i (σ.symm j) = 0
    have hlt : i.val < j.val := hij
    have hj_pos : 0 < j.val := by omega
    have h1 : (σ.symm j).val = j.val - 1 := hσ_pos j hj_pos
    have h2 : (σ.symm j).val < m := by omega
    dsimp only [companionMat]
    rw [h1]
    have h2' : j.val - 1 < m := by omega
    have hne : i.val ≠ j.val - 1 + 1 := by omega
    simp only [h2', hne, ↓reduceIte]
  have hN_diag : ∀ i : Fin (m + 1), N i i = if i.val = 0 then u 0 else 1 := by
    intro i
    change companionMat u i (σ.symm i) = _
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      have h1 : (σ.symm 0).val = m := by
        change (if h : 0 < (0 : Fin (m + 1)).val then
          (⟨(0 : Fin (m + 1)).val - 1, by omega⟩ : Fin (m + 1)) else ⟨m, Nat.lt_succ_self m⟩).val = m
        simp
      have h2 : ¬ ((σ.symm 0).val < m) := by omega
      dsimp only [companionMat]
      simp only [h2, ↓reduceIte, Fin.val_zero]
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have h1 : (σ.symm i).val = i.val - 1 := hσ_pos i hi_pos
      have h2 : i.val - 1 < m := by omega
      have h3 : i.val - 1 + 1 = i.val := by omega
      dsimp only [companionMat]
      rw [h1, h3]
      simp only [h2, hi0, ↓reduceIte]
  have hN_det : N.det = u 0 := by
    rw [Matrix.det_of_isLowerTriangular N hN_lower]
    rw [Finset.prod_eq_single (0 : Fin (m + 1))]
    · simp [hN_diag]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hN_diag, hne]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  have hperm : N.det = Equiv.Perm.sign σ.symm * (companionMat u).det :=
    Matrix.det_permute' σ.symm (companionMat u)
  intro hC0
  rw [hC0, mul_zero] at hperm
  exact hu0 (hN_det.symm.trans hperm)

/-- Right-multiplying `hankelMat a t m` by `companionMat u` shifts the Hankel matrix to
`hankelMat a (t + 1) m` whenever `u` generates `a (t + i + m + 1)`. -/
private theorem hankelMat_mul_companionMat {a : ℕ → ℚ} {t m : ℕ} {u : Fin (m + 1) → ℚ}
    (hu : ∀ i : Fin (m + 1), a (t + i.val + (m + 1)) = ∑ l : Fin (m + 1), u l * a (t + i.val + l.val)) :
    hankelMat a t m * companionMat u = hankelMat a (t + 1) m := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hj : j.val < m
  · let k₀ : Fin (m + 1) := ⟨j.val + 1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · simp [companionMat, hj, k₀, hankelMat]
      congr 1; omega
    · intro k _ hk
      have hne : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
      simp [companionMat, hj, hne]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot
  · have hjm : j.val = m := by omega
    have hidx : t + 1 + i.val + m = t + i.val + (m + 1) := by omega
    simp only [hankelMat, hjm]
    rw [hidx, hu i]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [companionMat]
    simp only [hj, ↓reduceIte]
    ring

/-- When `H(t, m)` is nonsingular and `H(t, m + 1)` is singular, the last column of `H(t, m + 1)`
is a unique linear combination `u : Fin (m + 1) → ℚ` of the first `m + 1` columns. -/
private theorem hankelMat_unique_kernel_of_topLeft_ne_zero {a : ℕ → ℚ} {t m : ℕ}
    (hdet_m : (hankelMat a t m).det ≠ 0)
    (hdet_succ : (hankelMat a t (m + 1)).det = 0) :
    ∃ u : Fin (m + 1) → ℚ,
      (∀ i : Fin (m + 2),
        a (t + i.val + (m + 1)) = ∑ l : Fin (m + 1), u l * a (t + i.val + l.val)) ∧
      (∀ u' : Fin (m + 1) → ℚ,
        (∀ i : Fin (m + 1),
          a (t + i.val + (m + 1)) = ∑ l : Fin (m + 1), u' l * a (t + i.val + l.val)) →
        u' = u) := by
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_succ
  have hv_last : v (Fin.last (m + 1)) ≠ 0 := by
    intro hlast
    let v' : Fin (m + 1) → ℚ := fun j => v j.castSucc
    have hv'_ne : v' ≠ 0 := by
      intro h0
      apply hv_ne
      funext j
      refine Fin.lastCases hlast (fun k => ?_) j
      exact congrFun h0 k
    have hv'_ker : hankelMat a t m *ᵥ v' = 0 := by
      funext i
      have hrow := congrFun hv_ker i.castSucc
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
      rw [Fin.sum_univ_castSucc, hlast, mul_zero, add_zero] at hrow
      exact hrow
    exact hdet_m (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v', hv'_ne, hv'_ker⟩)
  let u : Fin (m + 1) → ℚ := fun l => -(v l.castSucc / v (Fin.last (m + 1)))
  have hu : ∀ i : Fin (m + 2),
      a (t + i.val + (m + 1)) = ∑ l : Fin (m + 1), u l * a (t + i.val + l.val) := by
    intro i
    have hrow := congrFun hv_ker i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hankelMat] at hrow
    rw [Fin.sum_univ_castSucc] at hrow
    simp only [Fin.val_last, Fin.val_castSucc] at hrow
    have h1 : a (t + i.val + (m + 1)) * v (Fin.last (m + 1)) =
        -(∑ l : Fin (m + 1), a (t + i.val + l.val) * v l.castSucc) := by
      linarith
    calc a (t + i.val + (m + 1))
        = (a (t + i.val + (m + 1)) * v (Fin.last (m + 1))) / v (Fin.last (m + 1)) :=
          (mul_div_cancel_right₀ _ hv_last).symm
      _ = -(∑ l : Fin (m + 1), a (t + i.val + l.val) * v l.castSucc) / v (Fin.last (m + 1)) := by
          rw [h1]
      _ = ∑ l : Fin (m + 1), (-(v l.castSucc / v (Fin.last (m + 1)))) * a (t + i.val + l.val) := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
  refine ⟨u, hu, fun u' hu' => ?_⟩
  have hdiff : hankelMat a t m *ᵥ (u' - u) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply, mul_sub,
      Finset.sum_sub_distrib, hankelMat]
    have h1 := hu' i
    have h2 := hu i.castSucc
    simp only [Fin.val_castSucc] at h2
    have hs1 : ∑ x : Fin (m + 1), a (t + i.val + x.val) * u' x = a (t + i.val + (m + 1)) := by
      rw [h1]; refine Finset.sum_congr rfl fun x _ => by ring
    have hs2 : ∑ x : Fin (m + 1), a (t + i.val + x.val) * u x = a (t + i.val + (m + 1)) := by
      rw [h2]; refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  by_contra hne
  have hsub_ne : u' - u ≠ 0 := sub_ne_zero.mpr hne
  exact hdet_m (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u' - u, hsub_ne, hdiff⟩)

/-- **Companion-Matrix Kernel Propagation:**
If `det H(t, m + 1) = 0` for all `t ≥ n`, `det H(n, m) ≠ 0`, and the unique kernel relation `u`
at `n` satisfies `u 0 ≠ 0`, then `u` propagates to ALL `t ≥ n`. -/
private theorem hankelMat_propagate_of_head_ne_zero {a : ℕ → ℚ} {n m : ℕ}
    (hdet_all : ∀ t : ℕ, n ≤ t → (hankelMat a t (m + 1)).det = 0)
    (hdet_n : (hankelMat a n m).det ≠ 0)
    {u : Fin (m + 1) → ℚ} (hu0 : u 0 ≠ 0)
    (hu_n : ∀ i : Fin (m + 2),
      a (n + i.val + (m + 1)) = ∑ l : Fin (m + 1), u l * a (n + i.val + l.val)) :
    ∀ t : ℕ, n ≤ t →
      a (t + (m + 1)) = ∑ l : Fin (m + 1), u l * a (t + l.val) := by
  have hstep : ∀ d : ℕ,
      (hankelMat a (n + d) m).det ≠ 0 ∧
      ∀ i : Fin (m + 2),
        a (n + d + i.val + (m + 1)) = ∑ l : Fin (m + 1), u l * a (n + d + i.val + l.val) := by
    intro d
    induction d with
    | zero => exact ⟨hdet_n, hu_n⟩
    | succ d ih =>
      obtain ⟨hdet_d, hu_d⟩ := ih
      have hmul : hankelMat a (n + d) m * companionMat u = hankelMat a (n + d + 1) m :=
        hankelMat_mul_companionMat fun i => by simpa [Fin.val_castSucc] using hu_d i.castSucc
      have hdet_next : (hankelMat a (n + d + 1) m).det ≠ 0 := by
        rw [← hmul, Matrix.det_mul]
        exact mul_ne_zero hdet_d (companionMat_det_ne_zero hu0)
      obtain ⟨u_next, hu_next, huniq⟩ :=
        hankelMat_unique_kernel_of_topLeft_ne_zero hdet_next (hdet_all (n + d + 1) (by omega))
      have hu_eq : u = u_next := huniq u fun i => by
        have h := hu_d i.succ
        simp only [Fin.val_succ] at h
        have h1 : n + d + 1 + i.val + (m + 1) = n + d + (i.val + 1) + (m + 1) := by omega
        rw [h1, h]
        refine Finset.sum_congr rfl fun l _ => by
          congr 1; congr 1; omega
      have hassoc : n + (d + 1) = n + d + 1 := (Nat.add_assoc n d 1).symm
      rw [hassoc]
      refine ⟨hdet_next, ?_⟩
      simpa [← hu_eq] using hu_next
  intro t ht
  have h := (hstep (t - n)).2 0
  have htn : n + (t - n) = t := Nat.add_sub_cancel' ht
  simpa [htn] using h

/-- **Block-Triangular Contradiction Lemma:**
If `det H(t, m + 1) = 0` for all `t ≥ n₀`, and on `[n + 1, s₀ + m - 1]` (`n ≥ n₀`, `s₀ ≥ n + m + 3`)
the sequence `a` obeys an order-`m` recurrence `u` which first fails at `s₀`, then `a` MUST obey
some nonzero recurrence of order `≤ m` from some index onward. -/
private theorem hankelMat_recurrence_of_order_m_window {a : ℕ → ℚ} {n₀ n m s₀ : ℕ}
    (hdet_all : ∀ t : ℕ, n₀ ≤ t → (hankelMat a t (m + 1)).det = 0)
    (hn : n₀ ≤ n) (hs₀ : n + m + 3 ≤ s₀)
    (u : Fin m → ℚ)
    (hu_win : ∀ s : ℕ, n + 1 ≤ s → s + m < s₀ + m →
      a (s + m) = ∑ l : Fin m, u l * a (s + l.val)) :
    ∃ (r : ℕ) (w : Fin r → ℚ) (N : ℕ), r ≤ m ∧
      ∀ s : ℕ, N ≤ s → a (s + r) = ∑ l : Fin r, w l * a (s + l.val) := by
  classical
  let P : ℕ → Prop := fun r =>
    r ≤ m ∧ ∃ q : ℕ, q ≤ m - r ∧ ∃ w : Fin r → ℚ,
      ∀ s : ℕ, n + 1 + q ≤ s → s + r < s₀ + m →
        a (s + r) = ∑ l : Fin r, w l * a (s + l.val)
  have hPm : P m := ⟨le_rfl, 0, by omega, u, fun s hs1 hs2 => hu_win s (by omega) hs2⟩
  let r₀ := Nat.find (⟨m, hPm⟩ : ∃ r, P r)
  have hr₀_spec : P r₀ := Nat.find_spec (⟨m, hPm⟩ : ∃ r, P r)
  obtain ⟨hr₀_le, q, hq_le, w, hw_win⟩ := hr₀_spec
  by_cases hall : ∀ s : ℕ, n + 1 + q ≤ s → a (s + r₀) = ∑ l : Fin r₀, w l * a (s + l.val)
  · exact ⟨r₀, w, n + 1 + q, hr₀_le, hall⟩
  · exfalso
    push Not at hall
    let s₁ := Nat.find hall
    obtain ⟨hs₁_ge, hs₁_ne⟩ := Nat.find_spec hall
    have hs₁_min : ∀ s : ℕ, n + 1 + q ≤ s → s < s₁ →
        a (s + r₀) = ∑ l : Fin r₀, w l * a (s + l.val) := by
      intro s hs_ge hs_lt
      by_contra hneq
      exact Nat.find_min hall hs_lt ⟨hs_ge, hneq⟩
    have hs₁_upper : s₀ + m ≤ s₁ + r₀ := by
      by_contra hlt
      push Not at hlt
      exact hs₁_ne (hw_win s₁ hs₁_ge hlt)
    let δ₁ : ℚ := a (s₁ + r₀) - ∑ l : Fin r₀, w l * a (s₁ + l.val)
    have hδ₁ : δ₁ ≠ 0 := sub_ne_zero.mpr hs₁_ne
    let t : ℕ := s₁ - (m + 1)
    have ht_eq : t + (m + 1) = s₁ := by omega
    have ht_ge_nq : n + 1 + q ≤ t := by omega
    have ht_ge_n₀ : n₀ ≤ t := by omega
    have hw0_ne : ∀ hpos : 0 < r₀, w ⟨0, hpos⟩ ≠ 0 := by
      intro hpos hw0
      have hlt : r₀ - 1 < r₀ := by omega
      apply Nat.find_min (⟨m, hPm⟩ : ∃ r, P r) hlt
      refine ⟨by omega, q + 1, by omega, fun l : Fin (r₀ - 1) => w ⟨l.val + 1, by omega⟩, ?_⟩
      intro s hs1 hs2
      have hsm1_ge : n + 1 + q ≤ s - 1 := by omega
      have hsm1_lt : (s - 1) + r₀ < s₀ + m := by omega
      have hstep := hw_win (s - 1) hsm1_ge hsm1_lt
      have hidx : s + (r₀ - 1) = (s - 1) + r₀ := by omega
      rw [hidx, hstep]
      have hr0_eq : r₀ = (r₀ - 1) + 1 := by omega
      let e : Fin ((r₀ - 1) + 1) ≃ Fin r₀ := finCongr hr0_eq.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      have he0 : e 0 = ⟨0, hpos⟩ := Fin.ext rfl
      rw [he0, hw0, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : (e l.succ).val = l.val + 1 := rfl
      have h2 : s - 1 + (l.val + 1) = s + l.val := by omega
      have h3 : e l.succ = ⟨l.val + 1, by omega⟩ := Fin.ext rfl
      rw [h3]
      dsimp only
      rw [h2]
    -- Show the top-left `r₀ × r₀` Hankel block `A` has nonzero determinant
    let A : Matrix (Fin r₀) (Fin r₀) ℚ := fun i j => a (t + i.val + j.val)
    have hA_det : A.det ≠ 0 := by
      by_cases hr0_zero : r₀ = 0
      · have : IsEmpty (Fin r₀) := by rw [hr0_zero]; infer_instance
        simp [Matrix.det_isEmpty]
      · have hr0_pos : 0 < r₀ := Nat.pos_of_ne_zero hr0_zero
        let r' := r₀ - 1
        intro hA0
        obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA0
        have hex_nz : ∃ i : Fin r₀, c i ≠ 0 := by
          by_contra hall0
          push Not at hall0
          exact hc_ne (funext hall0)
        let S_nz : Finset (Fin r₀) := Finset.univ.filter fun i => c i ≠ 0
        have hS_ne : S_nz.Nonempty := by
          obtain ⟨i, hi⟩ := hex_nz
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let i_max : Fin r₀ := S_nz.max' hS_ne
        let d' : ℕ := i_max.val
        have hd'_lt : d' < r₀ := i_max.2
        have hc_max : c i_max ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_ne)).2
        have hc_gt : ∀ j : Fin r₀, d' < j.val → c j = 0 := by
          intro j hj
          by_contra hcj
          have hmem : j ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
          have hle : j.val ≤ d' := Finset.le_max' S_nz j hmem
          omega
        let Q : ℕ → Prop := fun s => ∑ j : Fin r₀, c j * a (s + j.val) = 0
        have hQ_t : ∀ i : Fin r₀, Q (t + i.val) := by
          intro i
          have hrow := congrFun hc_ker i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A] at hrow
          change ∑ j : Fin r₀, c j * a (t + i.val + j.val) = 0
          rw [← hrow]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hQ_back : ∀ k : ℕ, k ≤ t - (n + 1 + q) →
            ∀ i : Fin r₀, Q (t - k + i.val) := by
          intro k
          induction k with
          | zero => intro _ i; simpa using hQ_t i
          | succ k ih =>
            intro hk i
            have ih' := ih (by omega)
            by_cases hi0 : i.val = 0
            · let s := t - (k + 1)
              have hs_ge : n + 1 + q ≤ s := by omega
              have hQ_succ : ∀ l : Fin r₀, Q (s + 1 + l.val) := by
                intro l
                have heq : s + 1 + l.val = t - k + l.val := by omega
                rw [heq]; exact ih' l
              have hstep_w : ∀ j : Fin r₀, c j * a (s + j.val + r₀) =
                  c j * ∑ l : Fin r₀, w l * a (s + j.val + l.val) := by
                intro j
                by_cases hjd : j.val ≤ d'
                · have hsj_lt : s + j.val < s₁ := by omega
                  rw [hs₁_min (s + j.val) (by omega) hsj_lt]
                · have hcj : c j = 0 := hc_gt j (by omega)
                  simp [hcj]
              have hsum_eq : ∑ j : Fin r₀, c j * a (s + j.val + r₀) =
                  ∑ l : Fin r₀, w l * ∑ j : Fin r₀, c j * a (s + l.val + j.val) := by
                calc ∑ j : Fin r₀, c j * a (s + j.val + r₀)
                    = ∑ j : Fin r₀, c j * ∑ l : Fin r₀, w l * a (s + j.val + l.val) :=
                      Finset.sum_congr rfl fun j _ => hstep_w j
                  _ = ∑ j : Fin r₀, ∑ l : Fin r₀, w l * (c j * a (s + l.val + j.val)) := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun l _ => by
                        have hidx : s + j.val + l.val = s + l.val + j.val := by omega
                        rw [hidx]; ring
                  _ = ∑ l : Fin r₀, w l * ∑ j : Fin r₀, c j * a (s + l.val + j.val) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm
              have hlhs0 : ∑ j : Fin r₀, c j * a (s + j.val + r₀) = 0 := by
                have hQ_r0 : Q (s + r₀) := by
                  have h := hQ_succ ⟨r', by omega⟩
                  have hidx : s + 1 + r' = s + r₀ := by omega
                  rwa [hidx] at h
                convert hQ_r0 using 1
                refine Finset.sum_congr rfl fun j _ => by
                  congr 1; congr 1; omega
              rw [hlhs0] at hsum_eq
              have hsplit : ∑ l : Fin r₀, w l * ∑ j : Fin r₀, c j * a (s + l.val + j.val) =
                  w ⟨0, hr0_pos⟩ * ∑ j : Fin r₀, c j * a (s + j.val) := by
                rw [Finset.sum_eq_single (⟨0, hr0_pos⟩ : Fin r₀)]
                · simp
                · intro l _ hl_ne
                  have hl_pos : 0 < l.val := Nat.pos_of_ne_zero fun h => hl_ne (Fin.ext h)
                  have hQl : Q (s + l.val) := by
                    have h := hQ_succ ⟨l.val - 1, by omega⟩
                    have hidx : s + 1 + (l.val - 1) = s + l.val := by omega
                    rwa [hidx] at h
                  simp [Q] at hQl
                  simp [hQl]
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
              rw [hsplit] at hsum_eq
              have hQs : Q s := (mul_eq_zero.mp hsum_eq.symm).resolve_left (hw0_ne hr0_pos)
              simpa [hi0, s] using hQs
            · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
              have h := ih' ⟨i.val - 1, by omega⟩
              have hidx : t - (k + 1) + i.val = t - k + (i.val - 1) := by omega
              rwa [hidx]
        have hQ_all : ∀ s : ℕ, n + 1 + q ≤ s → s + d' < s₁ + r₀ → Q s := by
          intro s
          induction s using Nat.strong_induction_on with
          | ind s ih =>
            intro hs_ge hs_lt
            by_cases hst : s < t + r₀
            · by_cases hs_le_t : s ≤ t
              · have h := hQ_back (t - s) (by omega) ⟨0, hr0_pos⟩
                have hidx : t - (t - s) + 0 = s := by omega
                rwa [hidx] at h
              · have h := hQ_t ⟨s - t, by omega⟩
                have hidx : t + (s - t) = s := by omega
                rwa [hidx] at h
            · let s_prev := s - r₀
              have hsp_ge : n + 1 + q ≤ s_prev := by omega
              have hstep_w : ∀ j : Fin r₀, c j * a (s + j.val) =
                  c j * ∑ l : Fin r₀, w l * a (s_prev + j.val + l.val) := by
                intro j
                by_cases hjd : j.val ≤ d'
                · have hidx : s + j.val = (s_prev + j.val) + r₀ := by omega
                  rw [hidx, hs₁_min (s_prev + j.val) (by omega) (by omega)]
                · have hcj : c j = 0 := hc_gt j (by omega)
                  simp [hcj]
              change ∑ j : Fin r₀, c j * a (s + j.val) = 0
              calc ∑ j : Fin r₀, c j * a (s + j.val)
                  = ∑ j : Fin r₀, c j * ∑ l : Fin r₀, w l * a (s_prev + j.val + l.val) :=
                    Finset.sum_congr rfl fun j _ => hstep_w j
                _ = ∑ j : Fin r₀, ∑ l : Fin r₀, w l * (c j * a (s_prev + l.val + j.val)) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun l _ => by
                      have hidx : s_prev + j.val + l.val = s_prev + l.val + j.val := by omega
                      rw [hidx]; ring
                _ = ∑ l : Fin r₀, w l * ∑ j : Fin r₀, c j * a (s_prev + l.val + j.val) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm
                _ = 0 := by
                    refine Finset.sum_eq_zero fun l _ => ?_
                    have hl_lt : l.val < r₀ := l.2
                    have hQ_prev : Q (s_prev + l.val) :=
                      ih (s_prev + l.val) (by omega) (by omega) (by omega)
                    simp [Q] at hQ_prev
                    simp [hQ_prev]
        apply Nat.find_min (⟨m, hPm⟩ : ∃ r, P r) hd'_lt
        refine ⟨by omega, q, by omega,
          fun l : Fin d' => -(c ⟨l.val, by omega⟩ / c i_max), ?_⟩
        intro s hs1 hs2
        have hQs : ∑ j : Fin r₀, c j * a (s + j.val) = 0 := hQ_all s hs1 (by omega)
        have hsplit : ∑ j : Fin r₀, c j * a (s + j.val) =
            c i_max * a (s + d') + ∑ l : Fin d', c ⟨l.val, by omega⟩ * a (s + l.val) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_max)]
          congr 1
          rw [← Finset.sum_filter_of_ne (p := fun j : Fin r₀ => j.val < d')]
          · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun l _ => ⟨⟨l.val, by omega⟩,
                Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp; have := l.2; omega), Finset.mem_univ _⟩,
                   by simp [l.2]⟩,
                Fin.ext rfl⟩)
              (fun _ _ => rfl)
          · intro j hj hnz
            have hne : j ≠ i_max := (Finset.mem_erase.mp hj).1
            have hval_ne : j.val ≠ d' := fun h => hne (Fin.ext h)
            by_contra hnot
            have hgt : d' < j.val := by omega
            exact hnz (by simp [hc_gt j hgt])
        rw [hsplit] at hQs
        have hsolve : c i_max * a (s + d') = -(∑ l : Fin d', c ⟨l.val, by omega⟩ * a (s + l.val)) := by
          linarith
        calc a (s + d')
            = (c i_max * a (s + d')) / c i_max := (mul_div_cancel_left₀ _ hc_max).symm
          _ = -(∑ l : Fin d', c ⟨l.val, by omega⟩ * a (s + l.val)) / c i_max := by rw [hsolve]
          _ = ∑ l : Fin d', (-(c ⟨l.val, by omega⟩ / c i_max)) * a (s + l.val) := by
              rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun l _ => by ring
    -- Construct upper-triangular `U` with `U.det = 1` and show `(H(t, m + 1) * U).det ≠ 0`
    let U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ := fun i j =>
      if i = j then 1
      else if h : r₀ ≤ j.val ∧ j.val - r₀ ≤ i.val ∧ i.val < j.val then
        -w ⟨i.val - (j.val - r₀), by omega⟩
      else 0
    have hU_upper : U.IsUpperTriangular := by
      intro i j hij
      have hgt : j.val < i.val := hij
      have hne : i ≠ j := fun h => by subst h; omega
      have hnot : ¬ (r₀ ≤ j.val ∧ j.val - r₀ ≤ i.val ∧ i.val < j.val) := by omega
      dsimp only [U]
      simp only [hne, hnot, ↓reduceIte, ↓reduceDIte]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_upper]
      simp [U]
    let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ := hankelMat a t (m + 1) * U
    have hM_left : ∀ (i j : Fin (m + 2)), j.val < r₀ → M i j = a (t + i.val + j.val) := by
      intro i j hj
      change ∑ k : Fin (m + 2), hankelMat a t (m + 1) i k * U k j = a (t + i.val + j.val)
      rw [Finset.sum_eq_single j]
      · simp [U, hankelMat]
      · intro k _ hk
        have hnot : ¬ (r₀ ≤ j.val ∧ j.val - r₀ ≤ k.val ∧ k.val < j.val) := by omega
        dsimp only [U]
        simp only [hk, hnot, ↓reduceIte, ↓reduceDIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hM_right : ∀ (i j : Fin (m + 2)), r₀ ≤ j.val →
        M i j = a (t + i.val + j.val) -
          ∑ l : Fin r₀, w l * a (t + i.val + (j.val - r₀ + l.val)) := by
      intro i j hj
      change ∑ k : Fin (m + 2), hankelMat a t (m + 1) i k * U k j = _
      have hsplit : ∑ k : Fin (m + 2), hankelMat a t (m + 1) i k * U k j =
          hankelMat a t (m + 1) i j * U j j +
            ∑ k ∈ Finset.univ.erase j, hankelMat a t (m + 1) i k * U k j :=
        (Finset.add_sum_erase Finset.univ
          (fun k => hankelMat a t (m + 1) i k * U k j) (Finset.mem_univ j)).symm
      rw [hsplit]
      have hUjj : U j j = 1 := by simp [U]
      rw [hUjj, mul_one, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin (m + 2) => j.val - r₀ ≤ k.val ∧ k.val < j.val)]
      · symm
        refine Finset.sum_bij
          (fun (l : Fin r₀) _ => (⟨j.val - r₀ + l.val, by have := j.2; have := l.2; omega⟩ : Fin (m + 2)))
          (fun l _ => Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp; have := l.2; omega), Finset.mem_univ _⟩,
             by simp; have := l.2; omega⟩)
          (fun l₁ _ l₂ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          (fun k hk => by
            have hk' := (Finset.mem_filter.mp hk).2
            refine ⟨⟨k.val - (j.val - r₀), by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
          (fun l _ => by
            have hl2 := l.2
            have hne : (⟨j.val - r₀ + l.val, by have := j.2; omega⟩ : Fin (m + 2)) ≠ j :=
              Fin.ne_of_val_ne (by simp; omega)
            have hcond : r₀ ≤ j.val ∧
                j.val - r₀ ≤ (⟨j.val - r₀ + l.val, by have := j.2; omega⟩ : Fin (m + 2)).val ∧
                (⟨j.val - r₀ + l.val, by have := j.2; omega⟩ : Fin (m + 2)).val < j.val := by
              simp; omega
            dsimp only [U]
            simp only [hne, hcond, and_self, ↓reduceIte, ↓reduceDIte]
            have hl_fin : (⟨j.val - r₀ + l.val - (j.val - r₀), by omega⟩ : Fin r₀) = l :=
              Fin.ext (by simp)
            rw [hl_fin]
            simp only [hankelMat]
            ring)
      · intro k hk hnz
        have hne : k ≠ j := (Finset.mem_erase.mp hk).1
        by_contra hnot
        have hcond : ¬ (r₀ ≤ j.val ∧ j.val - r₀ ≤ k.val ∧ k.val < j.val) := by omega
        apply hnz
        dsimp only [U]
        simp only [hne, hcond, ↓reduceIte, ↓reduceDIte, mul_zero]
    let d₂ : ℕ := m + 2 - r₀
    let e : Fin r₀ ⊕ Fin d₂ ≃ Fin (m + 2) :=
      finSumFinEquiv.trans (finCongr (by omega))
    let B : Matrix (Fin d₂) (Fin d₂) ℚ := fun i' j' => M (e (Sum.inr i')) (e (Sum.inr j'))
    let C : Matrix (Fin d₂) (Fin r₀) ℚ := fun i' j' => M (e (Sum.inr i')) (e (Sum.inl j'))
    have hM_blocks : M.submatrix e e = Matrix.fromBlocks A 0 C B := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, e, Equiv.trans_apply,
            finSumFinEquiv_apply_left, finCongr_apply, A]
          exact hM_left _ _ j.2
        | inr j' =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e,
            Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply]
          have hge : r₀ ≤ (Fin.cast (show r₀ + d₂ = m + 2 by omega) (Fin.natAdd r₀ j')).val := by simp
          rw [hM_right _ _ hge]
          simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
          have hi2 := i.2
          have hj2 := j'.2
          have hs_lt : t + i.val + (r₀ + j'.val - r₀) < s₁ := by omega
          have hs_ge : n + 1 + q ≤ t + i.val + (r₀ + j'.val - r₀) := by omega
          have hidx : t + i.val + (r₀ + j'.val) = (t + i.val + (r₀ + j'.val - r₀)) + r₀ := by omega
          rw [hidx, hs₁_min _ hs_ge hs_lt]
          have hsum : ∑ l : Fin r₀, w l * a (t + i.val + (r₀ + j'.val - r₀) + l.val) =
              ∑ l : Fin r₀, w l * a (t + i.val + (r₀ + j'.val - r₀ + l.val)) := by
            refine Finset.sum_congr rfl fun l _ => by congr 2; omega
          rw [hsum, sub_self]
      | inr i' =>
        cases y with
        | inl j => rfl
        | inr j' => rfl
    have hB_det : B.det ≠ 0 := by
      refine det_antiLowerTriangular_ne_zero B δ₁ hδ₁ ?_ ?_
      · intro i' j' hlt
        change M (e (Sum.inr i')) (e (Sum.inr j')) = 0
        have hge : r₀ ≤ (e (Sum.inr j')).val := by simp [e]
        rw [hM_right _ _ hge]
        have hi_val : (e (Sum.inr i')).val = r₀ + i'.val := by simp [e]
        have hj_val : (e (Sum.inr j')).val = r₀ + j'.val := by simp [e]
        rw [hi_val, hj_val]
        have hs_lt : t + (r₀ + i'.val) + (r₀ + j'.val - r₀) < s₁ := by omega
        have hs_ge : n + 1 + q ≤ t + (r₀ + i'.val) + (r₀ + j'.val - r₀) := by omega
        have hidx : t + (r₀ + i'.val) + (r₀ + j'.val) =
            (t + (r₀ + i'.val) + (r₀ + j'.val - r₀)) + r₀ := by omega
        rw [hidx, hs₁_min _ hs_ge hs_lt]
        have hsum : ∑ l : Fin r₀, w l * a (t + (r₀ + i'.val) + (r₀ + j'.val - r₀) + l.val) =
            ∑ l : Fin r₀, w l * a (t + (r₀ + i'.val) + (r₀ + j'.val - r₀ + l.val)) := by
          refine Finset.sum_congr rfl fun l _ => by congr 2; omega
        rw [hsum, sub_self]
      · intro i' j' heq
        change M (e (Sum.inr i')) (e (Sum.inr j')) = δ₁
        have hge : r₀ ≤ (e (Sum.inr j')).val := by simp [e]
        rw [hM_right _ _ hge]
        have hi_val : (e (Sum.inr i')).val = r₀ + i'.val := by simp [e]
        have hj_val : (e (Sum.inr j')).val = r₀ + j'.val := by simp [e]
        rw [hi_val, hj_val]
        have h1 : t + (r₀ + i'.val) + (r₀ + j'.val) = s₁ + r₀ := by omega
        have h2 : ∀ l : Fin r₀, t + (r₀ + i'.val) + (r₀ + j'.val - r₀ + l.val) = s₁ + l.val := by
          intro l; omega
        rw [h1]
        dsimp only [δ₁]
        congr 1
        refine Finset.sum_congr rfl fun l _ => by rw [h2 l]
    have hM_det : M.det ≠ 0 := by
      rw [← Matrix.det_submatrix_equiv_self e M, hM_blocks, Matrix.det_fromBlocks_zero₁₂]
      exact mul_ne_zero hA_det hB_det
    have hH_det0 : (hankelMat a t (m + 1)).det = 0 := hdet_all t ht_ge_n₀
    apply hM_det
    simp [M, Matrix.det_mul, hH_det0, hU_det]

/-- Helper turning a monic recurrence `a (n + r) = ∑ l : Fin r, w l * a (n + l)` (`r ≤ k`)
into a nonzero homogeneous recurrence vector `c : Fin (k + 1) → ℚ`. -/
private theorem recurrence_vec_of_monic {a : ℕ → ℚ} {k r N : ℕ} (hr : r ≤ k)
    (w : Fin r → ℚ) (hw : ∀ n : ℕ, N ≤ n → a (n + r) = ∑ l : Fin r, w l * a (n + l.val)) :
    ∃ c : Fin (k + 1) → ℚ, c ≠ 0 ∧ ∀ n : ℕ, N ≤ n → ∑ i : Fin (k + 1), c i * a (n + i.val) = 0 := by
  let c : Fin (k + 1) → ℚ := fun i =>
    if h : i.val < r then w ⟨i.val, h⟩
    else if i.val = r then -1
    else 0
  have hc_ne : c ≠ 0 := by
    intro h0
    have hr_val := congrFun h0 ⟨r, by omega⟩
    simp [c] at hr_val
  refine ⟨c, hc_ne, fun n hn => ?_⟩
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin (k + 1) => i.val ≤ r)]
  · let r_idx : Fin (k + 1) := ⟨r, by omega⟩
    have hr_mem : r_idx ∈ Finset.univ.filter (fun i : Fin (k + 1) => i.val ≤ r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have hcr : c r_idx = -1 := by simp [c, r_idx]
    rw [hcr, neg_one_mul]
    have hsum_w : ∑ i ∈ (Finset.univ.filter (fun i : Fin (k + 1) => i.val ≤ r)).erase r_idx,
        c i * a (n + i.val) = ∑ l : Fin r, w l * a (n + l.val) := by
      refine Finset.sum_bij
        (fun i hi => ⟨i.val, by
          have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have h2 := (Finset.mem_erase.mp hi).1
          have h3 : i.val ≠ r := fun h => h2 (Fin.ext h)
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun l _ => ⟨⟨l.val, by have := l.2; omega⟩,
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [r_idx]; have := l.2; omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [le_of_lt l.2]⟩⟩,
          Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.val < r := by
            have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
            have h2 := (Finset.mem_erase.mp hi).1
            have h3 : i.val ≠ r := fun h => h2 (Fin.ext h)
            omega
          simp [c, hlt])
    rw [hsum_w, ← hw n hn]
    simp [r_idx]
  · intro i _ hnz
    by_contra hnot
    have hgt : r < i.val := by omega
    have hnot_lt : ¬ (i.val < r) := by omega
    have hne : i.val ≠ r := by omega
    exact hnz (by simp [c, hnot_lt, hne])

/-- **Kronecker's Theorem (`S2_kronecker`, Blueprint §2 verbatim):**
If all `(k + 1) × (k + 1)` shifted Hankel determinants `(hankelMat a n k).det` vanish for
`n ≥ n₀`, then `a` satisfies a nonzero rational linear recurrence of order `≤ k` from some
index `N` onward. -/
theorem S2_kronecker (a : ℕ → ℚ) (k n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n → (hankelMat a n k).det = 0) :
    ∃ c : Fin (k + 1) → ℚ, c ≠ 0 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ i : Fin (k + 1), c i * a (n + i.val) = 0 := by
  induction k generalizing n₀ with
  | zero =>
    refine ⟨fun _ => 1, ?_, n₀, fun n hn => ?_⟩
    · intro h0; have := congrFun h0 0; norm_num at this
    · have hdet := h n hn
      have ha0 : a n = 0 := by
        simpa [hankelMat, Matrix.det_fin_one] using hdet
      simp [ha0]
  | succ m ih =>
    by_cases hlow : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → (hankelMat a n m).det = 0
    · obtain ⟨N₁, hN₁⟩ := hlow
      obtain ⟨c', hc'_ne, N, hN⟩ := ih N₁ hN₁
      let c : Fin (m + 2) → ℚ := fun i =>
        if hi : i.val < m + 1 then c' ⟨i.val, hi⟩ else 0
      have hc_ne : c ≠ 0 := by
        intro h0
        apply hc'_ne
        funext j
        have h1 := congrFun h0 j.castSucc
        simp only [c, Fin.val_castSucc, j.2, ↓reduceDIte, Pi.zero_apply] at h1
        exact h1
      refine ⟨c, hc_ne, N, fun n hn => ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hlast : c (Fin.last (m + 1)) = 0 := by simp [c]
      rw [hlast, zero_mul, add_zero]
      convert hN n hn using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c, Fin.val_castSucc, j.2, ↓reduceDIte]
    · push Not at hlow
      obtain ⟨n, hn_ge, hdet_m⟩ := hlow n₀
      obtain ⟨u, hu_all, _⟩ := hankelMat_unique_kernel_of_topLeft_ne_zero hdet_m (h n hn_ge)
      by_cases hu0 : u 0 ≠ 0
      · have hprop := hankelMat_propagate_of_head_ne_zero
          (fun t ht => h t (le_trans hn_ge ht)) hdet_m hu0 hu_all
        obtain ⟨c, hc_ne, hc_rec⟩ := recurrence_vec_of_monic (k := m + 1) le_rfl u hprop
        exact ⟨c, hc_ne, n, hc_rec⟩
      · push Not at hu0
        let u' : Fin m → ℚ := fun l => u l.succ
        have hu'_win : ∀ i : Fin (m + 2),
            a ((n + 1 + i.val) + m) = ∑ l : Fin m, u' l * a ((n + 1 + i.val) + l.val) := by
          intro i
          have h1 := hu_all i
          rw [Fin.sum_univ_succ, hu0, zero_mul, zero_add] at h1
          have hidx : n + 1 + i.val + m = n + i.val + (m + 1) := by omega
          rw [hidx, h1]
          refine Finset.sum_congr rfl fun l _ => by
            dsimp only [u']
            congr 2
            simp only [Fin.val_succ]
            omega
        by_cases hall_u' : ∀ s : ℕ, n + 1 ≤ s → a (s + m) = ∑ l : Fin m, u' l * a (s + l.val)
        · obtain ⟨c, hc_ne, hc_rec⟩ :=
            recurrence_vec_of_monic (k := m + 1) (Nat.le_succ m) u' hall_u'
          exact ⟨c, hc_ne, n + 1, hc_rec⟩
        · classical
          push Not at hall_u'
          let s₀ := Nat.find hall_u'
          obtain ⟨hs₀_ge, hs₀_ne⟩ := Nat.find_spec hall_u'
          have hs₀_min : ∀ s : ℕ, n + 1 ≤ s → s < s₀ →
              a (s + m) = ∑ l : Fin m, u' l * a (s + l.val) := by
            intro s hs1 hs2
            by_contra hneq
            exact Nat.find_min hall_u' hs2 ⟨hs1, hneq⟩
          have hs₀_lower : n + m + 3 ≤ s₀ := by
            by_contra hlt
            push Not at hlt
            have hidx : s₀ - (n + 1) < m + 2 := by omega
            have hok := hu'_win ⟨s₀ - (n + 1), hidx⟩
            have heq : n + 1 + (s₀ - (n + 1)) = s₀ := by omega
            rw [heq] at hok
            exact hs₀_ne hok
          obtain ⟨r, w, N, hr_le, hw_all⟩ :=
            hankelMat_recurrence_of_order_m_window h hn_ge hs₀_lower u'
              (fun s hs1 hs2 => hs₀_min s hs1 (by omega))
          obtain ⟨c, hc_ne, hc_rec⟩ :=
            recurrence_vec_of_monic (k := m + 1) (le_trans hr_le (Nat.le_succ m)) w hw_all
          exact ⟨c, hc_ne, N, hc_rec⟩

/-- Clearing denominators of a nonzero rational vector `c : Fin m → ℚ` yields a nonzero integer
vector `c_int : Fin m → ℤ` satisfying the same homogeneous linear equations. -/
private theorem clear_rat_vec_denoms {m : ℕ} (c : Fin m → ℚ) (hc : c ≠ 0) :
    ∃ (D : ℕ) (c_int : Fin m → ℤ), 0 < D ∧ c_int ≠ 0 ∧
      ∀ i : Fin m, (c_int i : ℚ) = (D : ℚ) * c i := by
  let D : ℕ := ∏ i : Fin m, (c i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).den_pos
  have hentry : ∀ i : Fin m, ∃ z : ℤ, (D : ℚ) * c i = (z : ℚ) := by
    intro i
    have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ℤ) * (c i).num, ?_⟩
    have hmul : ((c i).den : ℚ) * c i = ((c i).num : ℚ) := by
      rw [mul_comm]; exact Rat.mul_den_eq_num (c i)
    rw [hq]
    push_cast
    calc ((c i).den : ℚ) * (q : ℚ) * c i
        = (q : ℚ) * (((c i).den : ℚ) * c i) := by ring
      _ = (q : ℚ) * ((c i).num : ℚ) := by rw [hmul]
  choose c_int hc_int using hentry
  have hc_int_ne : c_int ≠ 0 := by
    intro h0
    apply hc
    funext i
    have hi := hc_int i
    rw [h0, Pi.zero_apply, Int.cast_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  exact ⟨D, c_int, hD_pos, hc_int_ne, fun i => (hc_int i).symm⟩

/-- Exponential growth bound for an integer sequence obeying a bounded perturbed linear recurrence. -/
private theorem seq_exp_growth_of_perturbed_rec (a : ℕ → ℤ) (k : ℕ) (q : Fin (k + 1) → ℂ)
    (hq : q 0 = 1) {R M : ℝ} (hR : 1 < R)
    (hg : ∀ n : ℕ, ‖∑ i : Fin (k + 1), q i * (a (n + (k - (i : ℕ))) : ℂ)‖ ≤ M * R ^ (-(n : ℝ))) :
    let M' : ℝ := max M 0 + 1
    let C : ℝ := 1 + ∑ i : Fin k, ‖q i.succ‖
    let A₀ : ℝ := max M' (∑ m ∈ Finset.range k, |(a m : ℝ)| + 1)
    ∀ m : ℕ, ‖(a m : ℂ)‖ ≤ A₀ * C ^ m := by
  intro M' C A₀ m
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hM'_pos : 0 < M' := by dsimp only [M']; linarith [le_max_right M 0]
  have hM_le_M' : M ≤ M' := by dsimp only [M']; linarith [le_max_left M 0]
  have hC_ge_one : 1 ≤ C := by
    dsimp only [C]
    have hnonneg : 0 ≤ ∑ i : Fin k, ‖q i.succ‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le hM'_pos (le_max_left _ _)
  have hM'_le_A₀ : M' ≤ A₀ := le_max_left _ _
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmk : m < k
    · have hle_sum : |(a m : ℝ)| ≤ ∑ j ∈ Finset.range k, |(a j : ℝ)| :=
        Finset.single_le_sum (f := fun j => |(a j : ℝ)|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.mpr hmk)
      have hle_A₀ : |(a m : ℝ)| ≤ A₀ := le_trans (by linarith) (le_max_right M' _)
      have h1_le_Cm : 1 ≤ C ^ m := one_le_pow₀ hC_ge_one
      rw [Complex.norm_intCast]
      calc |(a m : ℝ)| = |(a m : ℝ)| * 1 := (mul_one _).symm
        _ ≤ A₀ * C ^ m := mul_le_mul hle_A₀ h1_le_Cm zero_le_one hA₀_pos.le
    · let n := m - k
      have hmk_eq : n + k = m := by omega
      let b_n : ℂ := ∑ i : Fin (k + 1), q i * (a (n + (k - i.val)) : ℂ)
      have hb_eq : (a m : ℂ) = b_n - ∑ i : Fin k, q i.succ * (a (n + (k - i.succ.val)) : ℂ) := by
        dsimp only [b_n]
        rw [Fin.sum_univ_succ, hq, one_mul]
        simp only [Fin.val_zero, Nat.sub_zero, hmk_eq]
        ring
      have hb_norm : ‖b_n‖ ≤ M' := by
        have h1 := hg n
        have hRn_le : R ^ (-(n : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg hR_pos.le, Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hR.le)
        have hM_nonneg : 0 ≤ M := by
          have h0 := hg 0
          simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h0
          exact le_trans (norm_nonneg _) h0
        calc ‖b_n‖ ≤ M * R ^ (-(n : ℝ)) := h1
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left hRn_le hM_nonneg
          _ = M := mul_one M
          _ ≤ M' := hM_le_M'
      have hsum_norm : ‖∑ i : Fin k, q i.succ * (a (n + (k - i.succ.val)) : ℂ)‖ ≤
          (∑ i : Fin k, ‖q i.succ‖) * (A₀ * C ^ (m - 1)) := by
        calc ‖∑ i : Fin k, q i.succ * (a (n + (k - i.succ.val)) : ℂ)‖
            ≤ ∑ i : Fin k, ‖q i.succ * (a (n + (k - i.succ.val)) : ℂ)‖ := norm_sum_le _ _
          _ = ∑ i : Fin k, ‖q i.succ‖ * ‖(a (n + (k - i.succ.val)) : ℂ)‖ :=
              Finset.sum_congr rfl fun i _ => norm_mul _ _
          _ ≤ ∑ i : Fin k, ‖q i.succ‖ * (A₀ * C ^ (m - 1)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hidx_lt : n + (k - i.succ.val) < m := by simp only [Fin.val_succ]; omega
              have hidx_le : n + (k - i.succ.val) ≤ m - 1 := by omega
              have hstep := ih _ hidx_lt
              have hpow_le : C ^ (n + (k - i.succ.val)) ≤ C ^ (m - 1) :=
                pow_le_pow_right₀ hC_ge_one hidx_le
              exact mul_le_mul_of_nonneg_left
                (le_trans hstep (mul_le_mul_of_nonneg_left hpow_le hA₀_pos.le))
                (norm_nonneg _)
          _ = (∑ i : Fin k, ‖q i.succ‖) * (A₀ * C ^ (m - 1)) := (Finset.sum_mul ..).symm
      by_cases hm0 : m = 0
      · have hk0 : k = 0 := by omega
        subst hm0; subst hk0
        simp only [pow_zero, mul_one]
        have hb0 : (a 0 : ℂ) = b_n := by simpa using hb_eq
        rw [hb0]
        exact le_trans hb_norm hM'_le_A₀
      · have hCm_eq : C ^ m = C * C ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hA₀_le : M' ≤ A₀ * C ^ (m - 1) := by
          have h1_le : 1 ≤ C ^ (m - 1) := one_le_pow₀ hC_ge_one
          calc M' ≤ A₀ := hM'_le_A₀
            _ = A₀ * 1 := (mul_one _).symm
            _ ≤ A₀ * C ^ (m - 1) := mul_le_mul_of_nonneg_left h1_le hA₀_pos.le
        calc ‖(a m : ℂ)‖
            = ‖b_n - ∑ i : Fin k, q i.succ * (a (n + (k - i.succ.val)) : ℂ)‖ := by rw [hb_eq]
          _ ≤ ‖b_n‖ + ‖∑ i : Fin k, q i.succ * (a (n + (k - i.succ.val)) : ℂ)‖ := norm_sub_le _ _
          _ ≤ A₀ * C ^ (m - 1) + (∑ i : Fin k, ‖q i.succ‖) * (A₀ * C ^ (m - 1)) :=
              add_le_add (le_trans hb_norm hA₀_le) hsum_norm
          _ = (1 + ∑ i : Fin k, ‖q i.succ‖) * (A₀ * C ^ (m - 1)) := by ring
          _ = A₀ * (C * C ^ (m - 1)) := by dsimp only [C]; ring
          _ = A₀ * C ^ m := by rw [hCm_eq]

/-- Unitriangular column-reduction determinant bound for `S3_borel_dwork`: forces
`(hankelMat (fun m => (a m : ℚ)) n L).det = 0` for all sufficiently large `n`. -/
private theorem hankel_det_vanish_of_perturbed_rec (a : ℕ → ℤ) (k : ℕ) (q : Fin (k + 1) → ℂ)
    (hq : q 0 = 1) {R M A₀ C M' : ℝ} (hR : 1 < R) (hM_le : M ≤ M') (hM'_pos : 0 < M')
    (hC_ge : 1 ≤ C) (hA₀_pos : 0 < A₀)
    (ha_growth : ∀ m : ℕ, ‖(a m : ℂ)‖ ≤ A₀ * C ^ m)
    (hg : ∀ n : ℕ, ‖∑ i : Fin (k + 1), q i * (a (n + (k - (i : ℕ))) : ℂ)‖ ≤ M * R ^ (-(n : ℝ))) :
    ∃ (L N₀ : ℕ), ∀ n : ℕ, N₀ ≤ n → (hankelMat (fun m => (a m : ℚ)) n L).det = 0 := by
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge
  have hex_s : ∃ s : ℕ, 0 < s ∧ C ^ k < R ^ s :=
    ⟨Nat.floor (Real.log (C ^ k) / Real.log R) + 1, Nat.succ_pos _,
      PiTower.HolonomyDimensionBound.lt_pow_of_floor_log_div_add_one_le hR (pow_pos hC_pos k) le_rfl⟩
  obtain ⟨s, hs_pos, hCk_lt_Rs⟩ := hex_s
  have hex_L : ∃ L : ℕ, L + 1 = k + s := ⟨k + s - 1, by omega⟩
  obtain ⟨L, hLs_eq⟩ := hex_L
  let U_q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ := fun i j =>
    if i = j then 1
    else if h : k ≤ j.val ∧ j.val - k ≤ i.val ∧ i.val < j.val then
      q ⟨j.val - i.val, by omega⟩
    else 0
  have hU_upper : U_q.IsUpperTriangular := by
    intro i j hij
    have hgt : j.val < i.val := hij
    have hne : i ≠ j := fun h => by subst h; omega
    have hnot : ¬ (k ≤ j.val ∧ j.val - k ≤ i.val ∧ i.val < j.val) := by omega
    dsimp only [U_q]
    simp only [hne, hnot, ↓reduceIte, ↓reduceDIte]
  have hU_det : U_q.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    simp [U_q]
  let K_tot : ℝ := ((L + 1).factorial : ℝ) * ((A₀ * C ^ (L + k)) ^ k * M' ^ s)
  have hK_pos : 0 < K_tot :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (mul_pos (pow_pos (mul_pos hA₀_pos (pow_pos hC_pos _)) k) (pow_pos hM'_pos s))
  have hratio_gt : 1 < R ^ s / C ^ k := (one_lt_div (pow_pos hC_pos k)).mpr hCk_lt_Rs
  let N₀ : ℕ := Nat.floor (Real.log K_tot / Real.log (R ^ s / C ^ k)) + 1
  refine ⟨L, N₀, fun n hn => ?_⟩
  let H_Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℚ := hankelMat (fun m => (a m : ℚ)) n L
  let H_C : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ := H_Q.map (Rat.castHom ℂ)
  let M_C : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ := H_C * U_q
  have hMC_det : M_C.det = H_C.det := by simp [M_C, Matrix.det_mul, hU_det]
  have hHC_entry : ∀ i j : Fin (L + 1), H_C i j = (a (n + i.val + j.val) : ℂ) := by
    intro i j
    simp [H_C, H_Q, hankelMat]
  have hMC_left : ∀ (row col : Fin (L + 1)), col.val < k →
      ‖M_C row col‖ ≤ (A₀ * C ^ (L + k)) * C ^ n := by
    intro row col hcol
    have hentry : M_C row col = (a (n + row.val + col.val) : ℂ) := by
      change ∑ j : Fin (L + 1), H_C row j * U_q j col = _
      rw [Finset.sum_eq_single col]
      · simp [U_q, hHC_entry]
      · intro j _ hj
        have hnot : ¬ (k ≤ col.val ∧ col.val - k ≤ j.val ∧ j.val < col.val) := by omega
        dsimp only [U_q]
        simp only [hj, hnot, ↓reduceIte, ↓reduceDIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ col) hnot
    rw [hentry]
    have hrow2 := row.2
    have h1 := ha_growth (n + row.val + col.val)
    have hexp_le : n + row.val + col.val ≤ n + (L + k) := by omega
    have hpow_le : C ^ (n + row.val + col.val) ≤ C ^ (n + (L + k)) :=
      pow_le_pow_right₀ hC_ge hexp_le
    calc ‖(a (n + row.val + col.val) : ℂ)‖
        ≤ A₀ * C ^ (n + row.val + col.val) := h1
      _ ≤ A₀ * C ^ (n + (L + k)) := mul_le_mul_of_nonneg_left hpow_le hA₀_pos.le
      _ = (A₀ * C ^ (L + k)) * C ^ n := by rw [pow_add]; ring
  have hMC_right : ∀ (row col : Fin (L + 1)), k ≤ col.val →
      ‖M_C row col‖ ≤ M' / R ^ n := by
    intro row col hcol
    have hentry : M_C row col =
        ∑ r : Fin (k + 1), q r * (a ((n + row.val + col.val - k) + (k - r.val)) : ℂ) := by
      change ∑ j : Fin (L + 1), H_C row j * U_q j col = _
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin (L + 1) => col.val - k ≤ j.val ∧ j.val ≤ col.val)]
      · refine Finset.sum_bij
          (fun j hj => ⟨col.val - j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hv := congrArg Fin.val h
            simp at hv
            omega))
          (fun r _ => ⟨⟨col.val - r.val, by have := col.2; have := r.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; have := r.2; omega⟩,
            Fin.ext (by simp; have := r.2; omega)⟩)
          (fun j hj => by
            have hj' := (Finset.mem_filter.mp hj).2
            have hidx : n + row.val + j.val =
                (n + row.val + col.val - k) + (k - (col.val - j.val)) := by omega
            by_cases hjeq : j = col
            · subst hjeq
              have h0 : (⟨j.val - j.val, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
              dsimp only [U_q]
              simp only [↓reduceIte, hHC_entry, mul_one, h0, hq, one_mul]
              congr 1
              congr 1
            · have hjlt : j.val < col.val := by
                have hne : j.val ≠ col.val := fun h => hjeq (Fin.ext h)
                omega
              have hcond : k ≤ col.val ∧ col.val - k ≤ j.val ∧ j.val < col.val := by omega
              dsimp only [U_q]
              simp only [hjeq, hcond, and_self, ↓reduceIte, ↓reduceDIte, hHC_entry]
              rw [hidx, mul_comm])
      · intro j _ hnz
        by_contra hnot
        have hne : j ≠ col := fun h => by subst h; omega
        have hcond : ¬ (k ≤ col.val ∧ col.val - k ≤ j.val ∧ j.val < col.val) := by omega
        apply hnz
        dsimp only [U_q]
        simp only [hne, hcond, ↓reduceIte, ↓reduceDIte, mul_zero]
    rw [hentry]
    have h1 := hg (n + row.val + col.val - k)
    have hM_nonneg : 0 ≤ M := by
      have h0 := hg 0
      simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h0
      exact le_trans (norm_nonneg _) h0
    have hexp_ge : n ≤ n + row.val + col.val - k := by omega
    have hpow_le : R ^ (-((n + row.val + col.val - k : ℕ) : ℝ)) ≤ R ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg hR_pos.le, Real.rpow_neg hR_pos.le,
        Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hR_pos n) (pow_le_pow_right₀ hR.le hexp_ge)
    calc ‖∑ r : Fin (k + 1), q r * (a ((n + row.val + col.val - k) + (k - r.val)) : ℂ)‖
        ≤ M * R ^ (-((n + row.val + col.val - k : ℕ) : ℝ)) := h1
      _ ≤ M * R ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hM_nonneg
      _ ≤ M' * R ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hR_pos.le _)
      _ = M' / R ^ n := by rw [Real.rpow_neg hR_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  let S_lo : Finset (Fin (L + 1)) := Finset.univ.filter fun col => col.val < k
  let S_hi : Finset (Fin (L + 1)) := Finset.univ.filter fun col => k ≤ col.val
  have hdisj : Disjoint S_lo S_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : S_lo ∪ S_hi = Finset.univ := by
    ext col
    simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (lt_or_ge col.val k)
  have hcard_lo : S_lo.card = k := by
    let f_emb : Fin k → Fin (L + 1) := fun j => ⟨j.val, by have := j.2; omega⟩
    have hf_inj : Function.Injective f_emb := fun j₁ j₂ h =>
      Fin.ext (by simpa [f_emb] using congrArg Fin.val h)
    have hbij : S_lo = Finset.univ.image f_emb := by
      ext col
      simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt; exact ⟨⟨col.val, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [hbij, Finset.card_image_of_injective Finset.univ hf_inj]
    simp
  have hcard_hi : S_hi.card = s := by
    have hsum_card : S_lo.card + S_hi.card = L + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hprod_bound : ∀ σ : Equiv.Perm (Fin (L + 1)),
      ∏ col : Fin (L + 1), ‖M_C (σ col) col‖ ≤
        ((A₀ * C ^ (L + k)) ^ k * M' ^ s) * (C ^ k / R ^ s) ^ n := by
    intro σ
    have hsplit : ∏ col : Fin (L + 1), ‖M_C (σ col) col‖ =
        (∏ col ∈ S_lo, ‖M_C (σ col) col‖) * (∏ col ∈ S_hi, ‖M_C (σ col) col‖) := by
      rw [← Finset.prod_union hdisj, hunion]
    rw [hsplit]
    have hlo : ∏ col ∈ S_lo, ‖M_C (σ col) col‖ ≤ ((A₀ * C ^ (L + k)) * C ^ n) ^ k := by
      calc ∏ col ∈ S_lo, ‖M_C (σ col) col‖
          ≤ ∏ _col ∈ S_lo, ((A₀ * C ^ (L + k)) * C ^ n) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun col hcol => hMC_left (σ col) col (Finset.mem_filter.mp hcol).2)
        _ = ((A₀ * C ^ (L + k)) * C ^ n) ^ k := by rw [Finset.prod_const, hcard_lo]
    have hhi : ∏ col ∈ S_hi, ‖M_C (σ col) col‖ ≤ (M' / R ^ n) ^ s := by
      calc ∏ col ∈ S_hi, ‖M_C (σ col) col‖
          ≤ ∏ _col ∈ S_hi, (M' / R ^ n) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun col hcol => hMC_right (σ col) col (Finset.mem_filter.mp hcol).2)
        _ = (M' / R ^ n) ^ s := by rw [Finset.prod_const, hcard_hi]
    calc (∏ col ∈ S_lo, ‖M_C (σ col) col‖) * (∏ col ∈ S_hi, ‖M_C (σ col) col‖)
        ≤ ((A₀ * C ^ (L + k)) * C ^ n) ^ k * (M' / R ^ n) ^ s :=
          mul_le_mul hlo hhi (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (pow_nonneg (mul_nonneg (mul_nonneg hA₀_pos.le (pow_nonneg hC_pos.le _))
              (pow_nonneg hC_pos.le _)) _)
      _ = ((A₀ * C ^ (L + k)) ^ k * M' ^ s) * (C ^ k / R ^ s) ^ n := by
          rw [mul_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
            mul_comm n k, mul_comm n s]
          ring
  have hnorm_det : ‖H_C.det‖ < 1 := by
    rw [← hMC_det, Matrix.det_apply']
    have hle1 : ‖∑ σ : Equiv.Perm (Fin (L + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin (L + 1), M_C (σ i) i‖ ≤
        ∑ σ : Equiv.Perm (Fin (L + 1)), ∏ i : Fin (L + 1), ‖M_C (σ i) i‖ := by
      calc ‖∑ σ : Equiv.Perm (Fin (L + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin (L + 1), M_C (σ i) i‖
          ≤ ∑ σ : Equiv.Perm (Fin (L + 1)),
              ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin (L + 1), M_C (σ i) i‖ := norm_sum_le _ _
        _ = ∑ σ : Equiv.Perm (Fin (L + 1)), ∏ i : Fin (L + 1), ‖M_C (σ i) i‖ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [norm_mul, Complex.norm_intCast, norm_prod]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
    have hle2 : ∑ σ : Equiv.Perm (Fin (L + 1)), ∏ i : Fin (L + 1), ‖M_C (σ i) i‖ ≤
        K_tot * (C ^ k / R ^ s) ^ n := by
      calc ∑ σ : Equiv.Perm (Fin (L + 1)), ∏ i : Fin (L + 1), ‖M_C (σ i) i‖
          ≤ ∑ _σ : Equiv.Perm (Fin (L + 1)),
              (((A₀ * C ^ (L + k)) ^ k * M' ^ s) * (C ^ k / R ^ s) ^ n) :=
            Finset.sum_le_sum fun σ _ => hprod_bound σ
        _ = ((L + 1).factorial : ℝ) * (((A₀ * C ^ (L + k)) ^ k * M' ^ s) * (C ^ k / R ^ s) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        _ = K_tot * (C ^ k / R ^ s) ^ n := by dsimp only [K_tot]; ring
    have hpow_gt : K_tot < (R ^ s / C ^ k) ^ n :=
      PiTower.HolonomyDimensionBound.lt_pow_of_floor_log_div_add_one_le hratio_gt hK_pos hn
    have hlt_one : K_tot * (C ^ k / R ^ s) ^ n < 1 := by
      have hinv : (C ^ k / R ^ s) ^ n = ((R ^ s / C ^ k) ^ n)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv, ← div_eq_mul_inv, div_lt_one (pow_pos (lt_trans zero_lt_one hratio_gt) n)]
      exact hpow_gt
    exact lt_of_le_of_lt (le_trans hle1 hle2) hlt_one
  have hdet_lt : |(H_Q.det : ℝ)| < 1 := by
    have hmap : H_C.det = (H_Q.det : ℂ) := ((Rat.castHom ℂ).map_det H_Q).symm
    rw [hmap, Complex.norm_ratCast] at hnorm_det
    exact hnorm_det
  exact hankel_det_eq_zero_of_lt_one (a := fun m => (a m : ℚ)) (d := fun _ => 1) (n := n) (k := L)
    (fun _ => le_rfl) (fun _ _ _ => dvd_refl 1) (fun m => ⟨a m, by simp⟩) (by simpa [H_Q] using hdet_lt)

/-- **Sequence-Form Borel–Dwork Theorem (`S3_borel_dwork`, Blueprint §2 verbatim):**
If `a : ℕ → ℤ` satisfies an exponential-decay perturbed linear recurrence
`‖∑ i : Fin (k + 1), q i * a (n + (k - i))‖ ≤ M * R ^ (-n)` with `q 0 = 1` and `1 < R`,
then `a` satisfies an exact nonzero integer linear recurrence of some order `L` from some `N`
onward. -/
theorem S3_borel_dwork (a : ℕ → ℤ) (k : ℕ) (q : Fin (k + 1) → ℂ) (hq : q 0 = 1)
    (R M : ℝ) (hR : 1 < R)
    (hg : ∀ n : ℕ,
      ‖∑ i : Fin (k + 1), q i * (a (n + (k - (i : ℕ))) : ℂ)‖ ≤ M * R ^ (-(n : ℝ))) :
    ∃ L : ℕ, ∃ c : Fin (L + 1) → ℤ, c ≠ 0 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ i : Fin (L + 1), c i * a (n + i.val) = 0 := by
  let M' : ℝ := max M 0 + 1
  let C : ℝ := 1 + ∑ i : Fin k, ‖q i.succ‖
  let A₀ : ℝ := max M' (∑ m ∈ Finset.range k, |(a m : ℝ)| + 1)
  have hM'_pos : 0 < M' := by dsimp only [M']; linarith [le_max_right M 0]
  have hM_le : M ≤ M' := by dsimp only [M']; linarith [le_max_left M 0]
  have hC_ge : 1 ≤ C := by
    dsimp only [C]
    have hnonneg : 0 ≤ ∑ i : Fin k, ‖q i.succ‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le hM'_pos (le_max_left _ _)
  have ha_growth : ∀ m : ℕ, ‖(a m : ℂ)‖ ≤ A₀ * C ^ m :=
    seq_exp_growth_of_perturbed_rec a k q hq hR hg
  obtain ⟨L, N₀, hdet_zero⟩ :=
    hankel_det_vanish_of_perturbed_rec a k q hq hR hM_le hM'_pos hC_ge hA₀_pos ha_growth hg
  obtain ⟨c_rat, hc_rat_ne, N, hN⟩ := S2_kronecker (fun m => (a m : ℚ)) L N₀ hdet_zero
  obtain ⟨D, c_int, _hD_pos, hc_int_ne, hc_eq⟩ := clear_rat_vec_denoms c_rat hc_rat_ne
  refine ⟨L, c_int, hc_int_ne, N, fun n hn => ?_⟩
  have hQ0 : ((∑ i : Fin (L + 1), c_int i * a (n + i.val) : ℤ) : ℚ) = 0 := by
    push_cast
    calc ∑ i : Fin (L + 1), (c_int i : ℚ) * (a (n + i.val) : ℚ)
        = ∑ i : Fin (L + 1), ((D : ℚ) * c_rat i) * (a (n + i.val) : ℚ) :=
          Finset.sum_congr rfl fun i _ => by rw [hc_eq i]
      _ = (D : ℚ) * ∑ i : Fin (L + 1), c_rat i * (a (n + i.val) : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (D : ℚ) * 0 := by rw [hN n hn]
      _ = 0 := mul_zero _
  exact Int.cast_eq_zero.mp hQ0

/-- **Sequence-Form Borel–Dwork Analytic Rationality (`S3_sequence_borel_dwork_rationality`):**
Connects shifted-Hankel denominator integrality (`hankel_det_eq_zero_of_exp_bound`), Kronecker's
theorem (`S2_kronecker`), and `BorelDworkRationality.poly_mul_eq_poly_iff_hankel_kernel`:
if `f` is holomorphic on `Metric.ball 0 r` (`0 < r`) with rational Taylor coefficients `a n`
whose denominators satisfy `1 ≤ d m ≤ C * D^m` (`d` divisibility-monotone, `D^(k+1) < R^(k+1)`),
and `|(hankelMat a n k).det| ≤ M / R ^ ((k + 1) * n)` for `n ≥ N₀`, then:
1. `(hankelMat a n k).det = 0` for all `n ≥ hankelCutoff R D C M k N₀`,
2. `a` obeys a nonzero integer recurrence `∑ j : Fin (k + 1), (c j : ℚ) * a (n + j) = 0` (`n ≥ N`),
3. `f` is rational on `Metric.ball 0 r`: `∃ Q P : Polynomial ℂ, Q ≠ 0 ∧ (∀ m > k, Q.coeff m = 0) ∧
   ∀ z ∈ Metric.ball 0 r, Q.eval z * f z = P.eval z`. -/
theorem S3_sequence_borel_dwork_rationality {f : ℂ → ℂ} {a : ℕ → ℚ} {d : ℕ → ℕ}
    {r R D C M : ℝ} {k N₀ : ℕ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (ha_taylor : ∀ n : ℕ, (a n : ℂ) = ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0))
    (hd_pos : ∀ m : ℕ, 1 ≤ d m)
    (hd_mono : ∀ m n : ℕ, m ≤ n → d m ∣ d n)
    (ha_denom : ∀ n : ℕ, ∃ z : ℤ, (d n : ℚ) * a n = (z : ℚ))
    (hD : 0 < D) (hR : 0 < R) (hDR_pow : D ^ (k + 1) < R ^ (k + 1))
    (hC : 0 < C) (hM : 0 < M)
    (hd_growth : ∀ m : ℕ, (d m : ℝ) ≤ C * D ^ m)
    (hdet_bound : ∀ n : ℕ, N₀ ≤ n →
      |((hankelMat a n k).det : ℝ)| ≤ M / R ^ ((k + 1) * n)) :
    (∀ n : ℕ, hankelCutoff R D C M k N₀ ≤ n → (hankelMat a n k).det = 0) ∧
    (∃ (c : Fin (k + 1) → ℤ) (N : ℕ), c ≠ 0 ∧
      ∀ n : ℕ, N ≤ n → ∑ j : Fin (k + 1), (c j : ℚ) * a (n + j.val) = 0) ∧
    (∃ (Q P : Polynomial ℂ), Q ≠ 0 ∧ (∀ m : ℕ, k < m → Q.coeff m = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, Q.eval z * f z = P.eval z) := by
  have hvanish := hankel_det_eq_zero_of_exp_bound
    hd_pos hd_mono ha_denom hD hR hDR_pow hC hM hd_growth hdet_bound
  obtain ⟨c_rat, hc_rat_ne, N, hN⟩ := S2_kronecker a k (hankelCutoff R D C M k N₀) hvanish
  obtain ⟨Dc, c_int, _hDc_pos, hc_int_ne, hc_eq⟩ := clear_rat_vec_denoms c_rat hc_rat_ne
  have hc_rec : ∀ n : ℕ, N ≤ n → ∑ j : Fin (k + 1), (c_int j : ℚ) * a (n + j.val) = 0 := by
    intro n hn
    calc ∑ j : Fin (k + 1), (c_int j : ℚ) * a (n + j.val)
        = ∑ j : Fin (k + 1), ((Dc : ℚ) * c_rat j) * a (n + j.val) :=
          Finset.sum_congr rfl fun j _ => by rw [hc_eq j]
      _ = (Dc : ℚ) * ∑ j : Fin (k + 1), c_rat j * a (n + j.val) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hN n hn, mul_zero]
  let v : Fin (k + 1) → ℂ := fun j => (c_int j : ℂ)
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hc_int_ne
    funext j
    have hj := congrFun h0 j
    exact Int.cast_eq_zero.mp hj
  have hv_hankel : ∀ n : ℕ, N ≤ n →
      ∑ j : Fin (k + 1), v j * (((n + j.val).factorial : ℂ)⁻¹ * iteratedDeriv (n + j.val) f 0) = 0 := by
    intro n hn
    have h0 : ((∑ j : Fin (k + 1), (c_int j : ℚ) * a (n + j.val) : ℚ) : ℂ) = 0 := by
      rw [hc_rec n hn, Rat.cast_zero]
    push_cast at h0
    simpa [v, ha_taylor] using h0
  obtain ⟨Q, P, hQ_ne, hQ_deg, _, hEq⟩ :=
    (PiTower.BorelDworkRationality.poly_mul_eq_poly_iff_hankel_kernel (d := k) (N₀ := N) hr hf).mpr
      ⟨v, hv_ne, hv_hankel⟩
  exact ⟨hvanish, ⟨c_int, N, hc_int_ne, hc_rec⟩, ⟨Q, P, hQ_ne, hQ_deg, hEq⟩⟩

/-! ## Section 3: General Holomorphic Pullback Leading-Term Lemma (`S4-Pullback` Part A) -/

/-- For any function `H : ℂ → ℂ` analytic at `0`, the `n`-th derivative of `z ↦ z ^ n * H z`
at `0` equals `n! * H 0`. -/
theorem iteratedDeriv_pow_mul_zero {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => z ^ n * H z) 0 = (n.factorial : ℂ) * H 0 := by
  have hpow_smooth : ContDiffAt ℂ n (fun z : ℂ => z ^ n) 0 :=
    ((analyticAt_id (𝕜 := ℂ)).pow n).contDiffAt.of_le le_top
  have hH_smooth : ContDiffAt ℂ n H 0 := hH.contDiffAt.of_le le_top
  change iteratedDeriv n ((fun z : ℂ => z ^ n) * H) 0 = _
  rw [iteratedDeriv_mul (n := n) (x := (0 : ℂ)) hpow_smooth hH_smooth]
  have hpoly_eq : (fun z : ℂ => z ^ n) = fun z : ℂ => (Polynomial.X ^ n : Polynomial ℂ).eval z := by
    funext z; simp
  rw [Finset.sum_eq_single n]
  · rw [hpoly_eq, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero]
    simp [Polynomial.coeff_X_pow]
  · intro k _ hne
    rw [hpoly_eq, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero]
    simp [Polynomial.coeff_X_pow, hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- Factoring an analytic function vanishing to order `n` at `0`: if `AnalyticAt ℂ F 0` and
`∀ m < n, iteratedDeriv m F 0 = 0`, then `F w = w ^ n * G w` everywhere for an analytic `G`
at `0` with `iteratedDeriv n F 0 = n! * G 0`. -/
theorem analyticAt_eq_pow_mul_of_iteratedDeriv_eq_zero {F : ℂ → ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F 0) (hvan : ∀ m : ℕ, m < n → iteratedDeriv m F 0 = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      (∀ w : ℂ, F w = w ^ n * G w) ∧
      iteratedDeriv n F 0 = (n.factorial : ℂ) * G 0 := by
  obtain ⟨G, hG, hEq⟩ := hF.exists_eq_sum_add_pow_mul n
  have hF_eq : ∀ w : ℂ, F w = w ^ n * G w := by
    intro w
    have hsum0 : ∑ i ∈ Finset.range n, (w ^ i / (i.factorial : ℂ)) • iteratedDeriv i F 0 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hvan i (Finset.mem_range.mp hi), smul_zero]
    rw [hEq w, hsum0, zero_add, smul_eq_mul]
  refine ⟨G, hG, hF_eq, ?_⟩
  have hfun : F = fun w : ℂ => w ^ n * G w := funext hF_eq
  rw [hfun]
  exact iteratedDeriv_pow_mul_zero hG n

/-- **Key Pullback Leading-Term Lemma (`pullback_iteratedDeriv_at_first_nonzero`):**
For functions `F φ Φ : ℂ → ℂ` analytic at `0` with `φ 0 = 0`, if all derivatives of `F` of
order `< n` vanish at `0`, then
`iteratedDeriv n (fun z => Φ z * F (φ z)) 0 = Φ 0 * (deriv φ 0) ^ n * iteratedDeriv n F 0`. -/
theorem pullback_iteratedDeriv_at_first_nonzero {F φ Φ : ℂ → ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F 0) (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hvan : ∀ m : ℕ, m < n → iteratedDeriv m F 0 = 0) :
    iteratedDeriv n (fun z : ℂ => Φ z * F (φ z)) 0 =
      Φ 0 * (deriv φ 0) ^ n * iteratedDeriv n F 0 := by
  obtain ⟨G, hG, hF_eq, hF_deriv⟩ := analyticAt_eq_pow_mul_of_iteratedDeriv_eq_zero hF hvan
  let H : ℂ → ℂ := fun z => Φ z * (dslope φ 0 z) ^ n * G (φ z)
  have hφ_factor : ∀ z : ℂ, φ z = z * dslope φ 0 z := by
    intro z
    simpa [sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero hφ0 z).symm
  have hfun_eq : (fun z : ℂ => Φ z * F (φ z)) = fun z : ℂ => z ^ n * H z := by
    funext z
    calc Φ z * F (φ z)
        = Φ z * ((φ z) ^ n * G (φ z)) := by rw [hF_eq (φ z)]
      _ = Φ z * ((z * dslope φ 0 z) ^ n * G (φ z)) := by
          congr 2; rw [hφ_factor z]
      _ = z ^ n * (Φ z * (dslope φ 0 z) ^ n * G (φ z)) := by rw [mul_pow]; ring
  have hG_comp : AnalyticAt ℂ (fun z : ℂ => G (φ z)) 0 :=
    (hφ0.symm ▸ hG : AnalyticAt ℂ G (φ 0)).comp hφ
  have hH_an : AnalyticAt ℂ H 0 := (hΦ.mul ((hφ.dslope 0).pow n)).mul hG_comp
  rw [hfun_eq, iteratedDeriv_pow_mul_zero hH_an n]
  dsimp only [H]
  rw [dslope_same, hφ0, hF_deriv]
  ring

/-- Alias matching the blueprint naming `pullback_leading_deriv_eq`. -/
theorem pullback_leading_deriv_eq {F φ Φ : ℂ → ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F 0) (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hvan : ∀ m : ℕ, m < n → iteratedDeriv m F 0 = 0) :
    iteratedDeriv n (fun z : ℂ => Φ z * F (φ z)) 0 =
      Φ 0 * (deriv φ 0) ^ n * iteratedDeriv n F 0 :=
  pullback_iteratedDeriv_at_first_nonzero hF hφ hΦ hφ0 hvan

/-- Unweighted special case (`Φ = 1`): `iteratedDeriv n (F ∘ φ) 0 = (deriv φ 0)^n * iteratedDeriv n F 0`
at the first nonvanishing jet order `n`. -/
theorem pullback_iteratedDeriv_at_first_nonzero_unweighted {F φ : ℂ → ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F 0) (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = 0) (hvan : ∀ m : ℕ, m < n → iteratedDeriv m F 0 = 0) :
    iteratedDeriv n (fun z : ℂ => F (φ z)) 0 = (deriv φ 0) ^ n * iteratedDeriv n F 0 := by
  have h := pullback_iteratedDeriv_at_first_nonzero
    (Φ := fun _ : ℂ => (1 : ℂ)) hF hφ analyticAt_const hφ0 hvan
  simpa using h

/-! ## Section 4: General Holomorphic Pullback Overconvergent Vanishing Engine (`S4-Pullback` Part B) -/

/-- If `F : ℂ → ℂ` is analytic at `0` and all derivatives `iteratedDeriv n F 0` vanish, then
`F =ᶠ[nhds 0] 0`. -/
theorem analyticAt_eventuallyEq_zero_of_forall_iteratedDeriv_eq_zero {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hall : ∀ n : ℕ, iteratedDeriv n F 0 = 0) :
    F =ᶠ[nhds (0 : ℂ)] 0 := by
  have htop : analyticOrderAt F 0 = ⊤ := by
    by_contra hne
    lift analyticOrderAt F 0 to ℕ using hne with k hk
    have hle : ((k + 1 : ℕ) : ENat) ≤ analyticOrderAt F 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF).mpr fun m _ => hall m
    rw [← hk] at hle
    have hlt : k + 1 ≤ k := Nat.cast_le.mp hle
    omega
  exact analyticOrderAt_eq_top.mp htop

/-- **Main General-Pullback CDT / André–Bombieri Overconvergent Vanishing Theorem
(`pullback_overconvergent_vanishing`):**
Suppose `F φ Φ G_ext : ℂ → ℂ`, `d : ℕ → ℕ`, `R M_G : ℝ`, `K₀ : ℕ` satisfy:
- `AnalyticAt ℂ F 0`, `AnalyticAt ℂ φ 0`, `AnalyticAt ℂ Φ 0`, `φ 0 = 0`, `Φ 0 ≠ 0`, `deriv φ 0 ≠ 0`,
- `0 < R`, `0 ≤ M_G`,
- `G_ext =ᶠ[nhds 0] (fun z => Φ z * F (φ z))` extends to `DiffContOnCl ℂ G_ext (Metric.ball 0 R)`
  with `‖G_ext z‖ ≤ M_G` on `Metric.closedBall 0 R`,
- `1 ≤ d n` for `n ≥ K₀` and Taylor denominator integrality
  `(d n : ℂ) * (iteratedDeriv n F 0 / n!) ∈ ℤ`,
- initial jet vanishing `∀ n < K₀, iteratedDeriv n F 0 = 0`,
- overconvergent pullback slope bound `∀ n ≥ K₀, (d n : ℝ) * M_G < ‖Φ 0‖ * (‖deriv φ 0‖ * R) ^ n`.

Then by strong induction every derivative `iteratedDeriv n F 0` vanishes, and `F =ᶠ[nhds 0] 0`. -/
theorem pullback_overconvergent_vanishing {F φ Φ G_ext : ℂ → ℂ} {d : ℕ → ℕ}
    {R M_G : ℝ} {K₀ : ℕ}
    (hF : AnalyticAt ℂ F 0) (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (_hΦ0 : Φ 0 ≠ 0) (_hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (_hM : 0 ≤ M_G)
    (hG_eq : G_ext =ᶠ[nhds (0 : ℂ)] (fun z : ℂ => Φ z * F (φ z)))
    (hG_diff : DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R))
    (hG_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G_ext z‖ ≤ M_G)
    (hd_pos : ∀ n : ℕ, K₀ ≤ n → 1 ≤ d n)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n F 0 / (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ → iteratedDeriv n F 0 = 0)
    (hslope : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) * M_G < ‖Φ 0‖ * (‖deriv φ 0‖ * R) ^ n) :
    (∀ n : ℕ, iteratedDeriv n F 0 = 0) ∧ (F =ᶠ[nhds (0 : ℂ)] 0) := by
  have hall : ∀ n : ℕ, iteratedDeriv n F 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n K₀ with hlt | hge
      · exact hjet n hlt
      · have hlead : iteratedDeriv n G_ext 0 =
            Φ 0 * (deriv φ 0) ^ n * iteratedDeriv n F 0 := by
          rw [hG_eq.iteratedDeriv_eq n]
          exact pullback_iteratedDeriv_at_first_nonzero hF hφ hΦ hφ0 ih
        have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G_ext z‖ ≤ M_G :=
          fun z hz => hG_bound z (Metric.sphere_subset_closedBall hz)
        have hcauchy : ‖iteratedDeriv n G_ext 0‖ ≤ (n.factorial : ℝ) * M_G / R ^ n :=
          Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hG_diff hsphere
        rw [hlead, norm_mul, norm_mul, norm_pow] at hcauchy
        obtain ⟨z, hz⟩ := hF_int n
        have hdn_pos : (0 : ℕ) < d n := lt_of_lt_of_le Nat.zero_lt_one (hd_pos n hge)
        have hdn_ne : (d n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdn_pos.ne'
        have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hz0 : z = 0 := by
          by_contra hz_ne
          have h1_le : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
          have hnorm_z : |(z : ℝ)| = (d n : ℝ) * (‖iteratedDeriv n F 0‖ / (n.factorial : ℝ)) := by
            have h := congrArg norm hz
            simpa [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_intCast] using h.symm
          have hfac_le : (n.factorial : ℝ) ≤ (d n : ℝ) * ‖iteratedDeriv n F 0‖ := by
            rw [hnorm_z] at h1_le
            have hmul : (n.factorial : ℝ) * 1 ≤
                (n.factorial : ℝ) * ((d n : ℝ) * (‖iteratedDeriv n F 0‖ / (n.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left h1_le hfac_pos.le
            have hsimp : (n.factorial : ℝ) *
                ((d n : ℝ) * (‖iteratedDeriv n F 0‖ / (n.factorial : ℝ))) =
                (d n : ℝ) * ‖iteratedDeriv n F 0‖ := by
              field_simp [hfac_pos.ne']
            linarith
          have hscale_nonneg : 0 ≤ ‖Φ 0‖ * ‖deriv φ 0‖ ^ n :=
            mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) n)
          have hdn_nonneg : (0 : ℝ) ≤ (d n : ℝ) := Nat.cast_nonneg _
          have hRn_pos : (0 : ℝ) < R ^ n := pow_pos hR n
          have hstep1 : ‖Φ 0‖ * ‖deriv φ 0‖ ^ n * (n.factorial : ℝ) ≤
              (d n : ℝ) * ((n.factorial : ℝ) * M_G / R ^ n) := by
            calc ‖Φ 0‖ * ‖deriv φ 0‖ ^ n * (n.factorial : ℝ)
                ≤ ‖Φ 0‖ * ‖deriv φ 0‖ ^ n * ((d n : ℝ) * ‖iteratedDeriv n F 0‖) :=
                  mul_le_mul_of_nonneg_left hfac_le hscale_nonneg
              _ = (d n : ℝ) * (‖Φ 0‖ * ‖deriv φ 0‖ ^ n * ‖iteratedDeriv n F 0‖) := by ring
              _ ≤ (d n : ℝ) * ((n.factorial : ℝ) * M_G / R ^ n) :=
                  mul_le_mul_of_nonneg_left hcauchy hdn_nonneg
          have hstep2 : (n.factorial : ℝ) * (‖Φ 0‖ * (‖deriv φ 0‖ * R) ^ n) ≤
              (n.factorial : ℝ) * ((d n : ℝ) * M_G) := by
            have h1 : (‖Φ 0‖ * ‖deriv φ 0‖ ^ n * (n.factorial : ℝ)) * R ^ n ≤
                ((d n : ℝ) * ((n.factorial : ℝ) * M_G / R ^ n)) * R ^ n :=
              mul_le_mul_of_nonneg_right hstep1 hRn_pos.le
            have h2 : ((d n : ℝ) * ((n.factorial : ℝ) * M_G / R ^ n)) * R ^ n =
                (n.factorial : ℝ) * ((d n : ℝ) * M_G) := by
              field_simp [hRn_pos.ne']
            have h3 : (‖Φ 0‖ * ‖deriv φ 0‖ ^ n * (n.factorial : ℝ)) * R ^ n =
                (n.factorial : ℝ) * (‖Φ 0‖ * (‖deriv φ 0‖ * R) ^ n) := by
              rw [mul_pow]; ring
            linarith
          have hle_slope : ‖Φ 0‖ * (‖deriv φ 0‖ * R) ^ n ≤ (d n : ℝ) * M_G :=
            le_of_mul_le_mul_left hstep2 hfac_pos
          linarith [hslope n hge]
        rw [hz0, Int.cast_zero] at hz
        have hdiv0 : iteratedDeriv n F 0 / (n.factorial : ℂ) = 0 :=
          (mul_eq_zero.mp hz).resolve_left hdn_ne
        exact (div_eq_zero_iff.mp hdiv0).resolve_right hfac_ne
  exact ⟨hall, analyticAt_eventuallyEq_zero_of_forall_iteratedDeriv_eq_zero hF hall⟩

/-- **Global Identity-Theorem Extension on Connected Open Domains (`pullback_overconvergent_vanishing_on_connected`):**
Under the hypotheses of `pullback_overconvergent_vanishing`, if moreover `F` is analytic on a
connected (preconnected) open set `U` containing `0`, then `Set.EqOn F 0 U`. -/
theorem pullback_overconvergent_vanishing_on_connected {F φ Φ G_ext : ℂ → ℂ} {d : ℕ → ℕ}
    {R M_G : ℝ} {K₀ : ℕ} {U : Set ℂ}
    (hFU : AnalyticOnNhd ℂ F U) (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (hM : 0 ≤ M_G)
    (hG_eq : G_ext =ᶠ[nhds (0 : ℂ)] (fun z : ℂ => Φ z * F (φ z)))
    (hG_diff : DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R))
    (hG_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G_ext z‖ ≤ M_G)
    (hd_pos : ∀ n : ℕ, K₀ ≤ n → 1 ≤ d n)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n F 0 / (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ → iteratedDeriv n F 0 = 0)
    (hslope : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) * M_G < ‖Φ 0‖ * (‖deriv φ 0‖ * R) ^ n) :
    Set.EqOn F 0 U := by
  have hev := (pullback_overconvergent_vanishing (hFU 0 h0U) hφ hΦ hφ0 hΦ0 hdφ0
    hR hM hG_eq hG_diff hG_bound hd_pos hF_int hjet hslope).2
  exact hFU.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn h0U hev

/-- **Unit Conformal-Radius Pullback Specialization (`deriv φ 0 = 1`, e.g. CDT §3.3 `φ` and `ψ`):**
When `deriv φ 0 = 1`, the effective pullback radius is `R` and the slope bound simplifies to
`(d n : ℝ) * M_G < ‖Φ 0‖ * R ^ n`. -/
theorem pullback_overconvergent_vanishing_conformal {F φ Φ G_ext : ℂ → ℂ} {d : ℕ → ℕ}
    {R M_G : ℝ} {K₀ : ℕ}
    (hF : AnalyticAt ℂ F 0) (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 = 1)
    (hR : 0 < R) (hM : 0 ≤ M_G)
    (hG_eq : G_ext =ᶠ[nhds (0 : ℂ)] (fun z : ℂ => Φ z * F (φ z)))
    (hG_diff : DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R))
    (hG_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G_ext z‖ ≤ M_G)
    (hd_pos : ∀ n : ℕ, K₀ ≤ n → 1 ≤ d n)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n F 0 / (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ → iteratedDeriv n F 0 = 0)
    (hslope : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) * M_G < ‖Φ 0‖ * R ^ n) :
    (∀ n : ℕ, iteratedDeriv n F 0 = 0) ∧ (F =ᶠ[nhds (0 : ℂ)] 0) := by
  refine pullback_overconvergent_vanishing hF hφ hΦ hφ0 hΦ0
    (by simp [hdφ0]) hR hM hG_eq hG_diff hG_bound hd_pos hF_int hjet ?_
  intro n hn
  simpa [hdφ0] using hslope n hn

/-- **Exponential-Denominator General-Pullback Cutoff Theorem:**
When `d n ≤ C * D^n` with `0 < D < ‖deriv φ 0‖ * R` (effective conformal radius `R_eff = |φ'(0)| * R`),
`0 < C`, `0 < M_G`, and `K₀ ≥ denomCutoff (‖deriv φ 0‖ * R) D C (M_G / ‖Φ 0‖) 0`, initial jet
vanishing to order `K₀` forces `F` to vanish identically near `0`. -/
theorem pullback_overconvergent_vanishing_exp_denom {F φ Φ G_ext : ℂ → ℂ} {d : ℕ → ℕ}
    {R D C M_G : ℝ} {K₀ : ℕ}
    (hF : AnalyticAt ℂ F 0) (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (hD : 0 < D) (hDR : D < ‖deriv φ 0‖ * R) (hC : 0 < C) (hM : 0 < M_G)
    (hK₀ : PiTower.BorelDworkRationality.denomCutoff (‖deriv φ 0‖ * R) D C (M_G / ‖Φ 0‖) 0 ≤ K₀)
    (hG_eq : G_ext =ᶠ[nhds (0 : ℂ)] (fun z : ℂ => Φ z * F (φ z)))
    (hG_diff : DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R))
    (hG_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G_ext z‖ ≤ M_G)
    (hd_pos : ∀ n : ℕ, K₀ ≤ n → 1 ≤ d n)
    (hd_growth : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) ≤ C * D ^ n)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n F 0 / (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ → iteratedDeriv n F 0 = 0) :
    (∀ n : ℕ, iteratedDeriv n F 0 = 0) ∧ (F =ᶠ[nhds (0 : ℂ)] 0) := by
  have hΦ0_pos : 0 < ‖Φ 0‖ := norm_pos_iff.mpr hΦ0
  have hM_div_pos : 0 < M_G / ‖Φ 0‖ := div_pos hM hΦ0_pos
  refine pullback_overconvergent_vanishing hF hφ hΦ hφ0 hΦ0 hdφ0 hR hM.le
    hG_eq hG_diff hG_bound hd_pos hF_int hjet ?_
  intro n hn
  have hfloor : Nat.floor (Real.log (C * (M_G / ‖Φ 0‖)) / Real.log (‖deriv φ 0‖ * R / D)) + 1 ≤ n :=
    le_trans (le_max_right 0 _) (le_trans hK₀ hn)
  have hlt := PiTower.BorelDworkRationality.denom_mul_lt_pow
    hD hDR hC hM_div_pos (hd_growth n hn) hfloor
  have hmul : ((d n : ℝ) * (M_G / ‖Φ 0‖)) * ‖Φ 0‖ < (‖deriv φ 0‖ * R) ^ n * ‖Φ 0‖ :=
    mul_lt_mul_of_pos_right hlt hΦ0_pos
  have hsimp : ((d n : ℝ) * (M_G / ‖Φ 0‖)) * ‖Φ 0‖ = (d n : ℝ) * M_G := by
    field_simp [hΦ0_pos.ne']
  linarith

/-- **Multi-Series CDT Holonomy Linear-Relation Corollary (`pullback_holonomy_linear_relation`):**
For polynomial coefficients `P : Fin m → Polynomial ℂ` and functions `f : Fin m → ℂ → ℂ`
analytic at `0`, set `F w := ∑ j : Fin m, (P j).eval w * f j w`. If the pulled-back combination
`z ↦ Φ z * F (φ z)` extends to `G_ext` on `Metric.ball 0 R` obeying the overconvergent pullback
slope bound `(d n : ℝ) * M_G < ‖Φ 0‖ * (‖deriv φ 0‖ * R) ^ n` from `K₀` onward, then
`∑ j : Fin m, (P j).eval w * f j w` vanishes to all orders at `0` and identically near `0`. -/
theorem pullback_holonomy_linear_relation {m K₀ : ℕ}
    {P : Fin m → Polynomial ℂ} {f : Fin m → ℂ → ℂ} {φ Φ G_ext : ℂ → ℂ}
    {d : ℕ → ℕ} {R M_G : ℝ}
    (hf : ∀ j : Fin m, AnalyticAt ℂ (f j) 0)
    (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (hM : 0 ≤ M_G)
    (hG_eq : G_ext =ᶠ[nhds (0 : ℂ)]
      (fun z : ℂ => Φ z * ∑ j : Fin m, (P j).eval (φ z) * f j (φ z)))
    (hG_diff : DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R))
    (hG_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G_ext z‖ ≤ M_G)
    (hd_pos : ∀ n : ℕ, K₀ ≤ n → 1 ≤ d n)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 /
        (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ →
      iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 = 0)
    (hslope : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) * M_G < ‖Φ 0‖ * (‖deriv φ 0‖ * R) ^ n) :
    (∀ n : ℕ, iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 = 0) ∧
    ((fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) =ᶠ[nhds (0 : ℂ)] 0) := by
  have hF_an : AnalyticAt ℂ (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 := by
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    exact ((P j).differentiable.analyticAt 0).mul (hf j)
  exact pullback_overconvergent_vanishing hF_an hφ hΦ hφ0 hΦ0 hdφ0 hR hM
    hG_eq hG_diff hG_bound hd_pos hF_int hjet hslope

/-- **Global Multi-Series CDT Holonomy Linear Relation on Connected Open Domains:**
If each `f j` is analytic on a preconnected open set `U` containing `0`, then the linear
relation `∑ j : Fin m, (P j).eval w * f j w = 0` holds for every `w ∈ U`. -/
theorem pullback_holonomy_linear_relation_on_connected {m K₀ : ℕ}
    {P : Fin m → Polynomial ℂ} {f : Fin m → ℂ → ℂ} {φ Φ G_ext : ℂ → ℂ}
    {d : ℕ → ℕ} {R M_G : ℝ} {U : Set ℂ}
    (hfU : ∀ j : Fin m, AnalyticOnNhd ℂ (f j) U)
    (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (hM : 0 ≤ M_G)
    (hG_eq : G_ext =ᶠ[nhds (0 : ℂ)]
      (fun z : ℂ => Φ z * ∑ j : Fin m, (P j).eval (φ z) * f j (φ z)))
    (hG_diff : DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R))
    (hG_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G_ext z‖ ≤ M_G)
    (hd_pos : ∀ n : ℕ, K₀ ≤ n → 1 ≤ d n)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 /
        (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ →
      iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 = 0)
    (hslope : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) * M_G < ‖Φ 0‖ * (‖deriv φ 0‖ * R) ^ n) :
    ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * f j w = 0 := by
  have hFU : AnalyticOnNhd ℂ (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) U := by
    intro w hw
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    exact ((P j).differentiable.analyticAt w).mul (hfU j w hw)
  exact pullback_overconvergent_vanishing_on_connected hFU hU_conn h0U hφ hΦ hφ0 hΦ0 hdφ0
    hR hM hG_eq hG_diff hG_bound hd_pos hF_int hjet hslope

end PiTower.HolonomyPullbackEngine
