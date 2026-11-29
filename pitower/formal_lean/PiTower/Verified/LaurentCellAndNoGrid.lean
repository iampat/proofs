import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.BorelDworkRationality
import PiTower.Verified.CauchyRiemannAndDim3
import PiTower.Verified.CoupledComplexTowerRank4
import PiTower.Verified.Defs
import PiTower.Verified.HadamardDeterminantBound
import PiTower.Verified.HolonomyCauchyAndVandermonde
import PiTower.Verified.HolonomyPullbackEngine
import PiTower.Verified.PiTranscendental
import PiTower.Verified.SchanuelImpliesTet4
import PiTower.Verified.SixExponentials

/-!
# Laurent's Interpolation Determinant Lemma, Mixed Unit-Cell Order-6 vs. Order-4 Dichotomy,
`1 × 5` Free-Tower No-Grid Theorem & `π`-Free Coupled Six-Exponentials
(`PiTower.Verified.LaurentCellAndNoGrid`)

100% unconditional clean-room Lean 4 formalization of the four pillars identified in
`curriculum_memory/DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md` and `curriculum_memory/HOURLY_TOP10_GUIDELINES.md`
(Claude `#6` & Gemini `#6`, `#9`):

1. **Laurent's Interpolation Determinant Lemma (Section 1 — Hadamard & Leibniz forms):**
   - `laurent_eval_matrix_det_vanish_order`: for analytic functions `f : Fin L → ℂ → ℂ` at `0`
     and arbitrary evaluation points `ζ : Fin L → ℂ`, the dilated interpolation determinant
     `s ↦ (Matrix.of fun i j => f i (s * ζ j)).det` vanishes at `0` to order at least
     `L * (L - 1) / 2` (`∀ m < L * (L - 1) / 2, iteratedDeriv m Ψ 0 = 0`), proved by exact
     degree-`L(L-1)/2` Taylor splitting (`AnalyticAt.exists_eq_sum_add_pow_mul`), polynomial
     determinant multilinearity, and the triangular sum lower bound for injective maps
     `Fin L → ℕ`.
   - `laurent_interpolation_determinant_hadamard_bound` (sharper Hadamard constant `√(L^L)`)
     and `laurent_interpolation_determinant_leibniz_bound` (classic `L!` constant):
     for `DiffContOnCl ℂ (f i) (Metric.ball 0 R)` with sphere bounds `M i` and `‖ζ j‖ ≤ r ≤ R`,
     `‖det (f i (ζ j))‖ ≤ (r / R) ^ (L * (L - 1) / 2) * √(L ^ L) * ∏ i, M i`
     (and `≤ (r / R) ^ (L * (L - 1) / 2) * L! * ∏ i, M i`).

2. **Mixed Unit-Cell Order-6 vs. Order-4 Holomorphic Dichotomy (Section 2):**
   - On the `2 × 2` mixed unit cell `ζ = ![0, λ, iτ, λ + iτ]` (`λ, τ : ℝ`) with basis
     `(1, z, E_b(z), z * E_b(z))` where `E_b = CauchyRiemannAndDim3.anisoExp b`:
     - Exact closed form `Ψ_b(s) = s² (λ² u (v - 1)² + τ² v (u - 1)²)` (`u = exp(λ s)`,
       `v = exp(i b τ s)`), matching literal `anisoExp b ((s : ℂ) * ζ j)` for every real `s : ℝ`.
     - `unitCellDet_iteratedDeriv_eq_zero_lt_four` & `unitCellDet_iteratedDeriv_four`:
       `iteratedDeriv m Ψ_b 0 = 0` for `m < 4` and
       `iteratedDeriv 4 Ψ_b 0 / 24 = λ² τ² (1 - b²)`, nonzero iff `b² ≠ 1` (for `λ, τ ≠ 0`).
     - `unitCellDet_holomorphic_vanish_lt_six` & `unitCellDet_holomorphic_iteratedDeriv_six`:
       at `b = 1` (holomorphic `Complex.exp`), `iteratedDeriv m Ψ_1 0 = 0` for `m < 6` and
       `iteratedDeriv 6 Ψ_1 0 / 720 = (1 / 12) λ² τ² (λ² + τ²) ≠ 0` (for real `λ, τ ≠ 0`).
     - `unitCellDet_violates_order6_schwarz_of_sq_ne_one` & `unitCellDet_decoy_order4_vs_pi_order6`:
       for every `b² ≠ 1` (in particular every decoy base `t > 0, t ≠ π` with `b = π / t`),
       `Ψ_b` violates every order-6 Schwarz bound `‖Ψ_b s‖ ≤ C s⁶` for all sufficiently small `s > 0`.
     - Real-only (`![0, λ, 2λ, 3λ]`) and imaginary-only (`![0, iτ, 2iτ, 3iτ]`) contrast
       theorems: both vanish to order `6` for EVERY `b : ℝ` (`realFourDet` is literally
       independent of `b`), demonstrating that mixed complex cells are essential.
     - `3 × 3` triangle `{0, λ, iτ}` with `(1, z, E_b)`:
       `iteratedDeriv 2 / 2 = i λ τ (b - 1)`, vanishing iff `b = 1` (separating even `b = -1`).

3. **`1 × 5` Free-Tower No-Grid Theorem (Section 3):**
   - Over `MvPolynomial (Fin 4) ℂ` (`X 0 = p`, `X 1 = l`, `X 2 = w₂`, `X 3 = w₃`), let
     `freeTowerSubspace = span_ℚ {I * p, l, p * l, w₂ * l, w₃ * l}`.
   - `free_tower_matrix_det_ne_zero` (Theorem 3.1): every `2 × 2` matrix `M` over
     `freeTowerSubspace` with `ℚ`-independent rows and `ℚ`-independent columns has `M.det ≠ 0`
     (proved cleanly via the elementary symmetric-tensor rank-1 lemma, zero UFD machinery).
   - `no_product_grid_in_free_tower_subspace`: no `2 × 2` product grid `x i * y j ∈ freeTowerSubspace`
     can have both `x` and `y` `ℚ`-linearly independent.
   - `product_grid_in_coupled_pi_tower_implies_trdeg_le_three` (Corollary 3.2): any `2 × 2`
     product grid inside `span_ℚ(coupledTowerLogs Real.pi)` forces
     `¬ AlgebraicIndependent ℚ ![π, log π, ^2 π, ^3 π]` and
     `Algebra.trdeg ℚ ℚ(π, log π, ^2 π, ^3 π) ≤ 3`.

4. **Unconditional Rank-2 Non-Trivial Tower & `π`-Free Coupled Six-Exponentials (Section 4):**
   - `finrank_nontrivial_tower_ge_two` & `finrank_nontrivial_tower_ge_two_of_transcendental`:
     for every non-integer real `t > 1` (in particular every transcendental `t > 1` and `t = π`),
     `2 ≤ Module.finrank ℚ (Submodule.span ℚ ({t, t ^ t, t ^ (t ^ t)} : Set ℝ))`.
   - `pi_free_coupled_six_exponentials_exists`, `pi_free_coupled_six_exponentials_tower`, and
     `pi_free_coupled_six_exponentials_pi`: pairing an extracted 2-element `ℚ`-independent
     subtuple of `{t * log t, (t^t) * log t, (t^(t^t)) * log t}` with `![1, I, t]` via
     `SixExponentials.t1_4a` yields an unconditional 6-value (and explicit 9-value) transcendence
     disjunction containing **neither `t` nor `-1`**.
   - `real_six_exponentials_nontrivial_tower_of_transcendental`: purely real `π`-free / `I`-free
     6-value tower disjunction for every transcendental `t > 1` using `![1, t, t ^ 2]`.

5. **O3 Hypothesis-Necessity Witnesses (Section 5):**
   - `o3_unit_cell_holomorphic_kills_order4`, `o3_unit_cell_real_points_miss_anisotropy`,
     `o3_free_tower_dep_rows_allow_zero_det`, `o3_free_tower_I_coupling_necessary`,
     `o3_transcendental_needed_for_nontrivial_finrank` (`finrank = 1 < 2` at `t = 2`),
     `o3_irrational_needed_for_one_I_t`.
-/

namespace PiTower.LaurentCellAndNoGrid

open Complex Metric Finset Filter
open scoped Polynomial Cardinal Matrix
open PiTower.HolonomyCauchyAndVandermonde PiTower.HadamardDeterminantBound

/-! ## Section 1: Laurent's Interpolation Determinant Lemma (`Claude #6`) -/

/-- Double triangular sum identity `2 * ∑ k : Fin L, k = L * (L - 1)`. -/
private theorem two_mul_sum_fin_val (L : ℕ) :
    2 * ∑ k : Fin L, (k : ℕ) = L * (L - 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

/-- Sum of `Fin L` indices equals the triangular number `L * (L - 1) / 2`. -/
theorem sum_fin_val_eq_triangular (L : ℕ) :
    ∑ k : Fin L, (k : ℕ) = L * (L - 1) / 2 := by
  have h := two_mul_sum_fin_val L
  omega

/-- Any `L` pairwise distinct natural numbers sum to at least `L * (L - 1) / 2`. -/
theorem sum_fin_ge_triangular {L : ℕ} {α : Fin L → ℕ} (hα : Function.Injective α) :
    L * (L - 1) / 2 ≤ ∑ i : Fin L, α i := by
  classical
  let S : Finset ℕ := Finset.univ.image α
  have hcard : S.card = L := by
    rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
  have hsum_eq : ∑ i : Fin L, α i = ∑ x ∈ S, x :=
    (Finset.sum_image (f := id) (fun a _ b _ h => hα h)).symm
  let e : Fin L ↪o ℕ := S.orderEmbOfFin hcard
  have hsum_e : ∑ k : Fin L, e k = ∑ x ∈ S, x := by
    refine Finset.sum_bij (fun k _ => e k)
      (fun k _ => Finset.orderEmbOfFin_mem S hcard k)
      (fun a _ b _ h => e.injective h)
      (fun x hx => ?_)
      (fun _ _ => rfl)
    have hx_range : x ∈ Set.range (S.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin S hcard]
      exact hx
    obtain ⟨k, hk⟩ := hx_range
    exact ⟨k, Finset.mem_univ k, hk⟩
  have hle : ∀ k : Fin L, (k : ℕ) ≤ e k := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : e ⟨k, Nat.lt_of_succ_lt hk⟩ < e ⟨k + 1, hk⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have ih' := ih (Nat.lt_of_succ_lt hk)
      dsimp only at ih' ⊢
      omega
  rw [← sum_fin_val_eq_triangular L, hsum_eq, ← hsum_e]
  exact Finset.sum_le_sum fun k _ => hle k

/-- If `H : ℂ → ℂ` is analytic at `0` and `k < N`, then the `k`-th derivative of
`s ↦ s ^ N * H s` at `0` vanishes. -/
theorem iteratedDeriv_pow_mul_eq_zero_of_lt {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    {N k : ℕ} (hk : k < N) :
    iteratedDeriv k (fun s : ℂ => s ^ N * H s) 0 = 0 := by
  have hpow_smooth : ContDiffAt ℂ k (fun s : ℂ => s ^ N) 0 :=
    ((analyticAt_id (𝕜 := ℂ)).pow N).contDiffAt.of_le le_top
  have hH_smooth : ContDiffAt ℂ k H 0 := hH.contDiffAt.of_le le_top
  change iteratedDeriv k ((fun s : ℂ => s ^ N) * H) 0 = 0
  rw [iteratedDeriv_mul (n := k) (x := (0 : ℂ)) hpow_smooth hH_smooth]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_lt : j < N := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk
  have hpoly : (fun s : ℂ => s ^ N) = fun s : ℂ => (Polynomial.X ^ N : ℂ[X]).eval s := by
    funext s; simp
  rw [hpoly, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
    Polynomial.coeff_X_pow]
  simp [hj_lt.ne]

/-- Expanding a finite product `∏ i ∈ S, (A i s + s ^ N * B i s)` splits off an analytic
multiple of `s ^ N`. -/
private theorem prod_add_pow_mul_analytic {ι : Type*} (S : Finset ι) (N : ℕ)
    (A B : ι → ℂ → ℂ) (hA : ∀ i ∈ S, AnalyticAt ℂ (A i) 0)
    (hB : ∀ i ∈ S, AnalyticAt ℂ (B i) 0) :
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W 0 ∧
      ∀ s : ℂ, ∏ i ∈ S, (A i s + s ^ N * B i s) = (∏ i ∈ S, A i s) + s ^ N * W s := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨fun _ => 0, analyticAt_const, fun s => by simp⟩
  | @insert a T ha ih =>
    have hAT : ∀ i ∈ T, AnalyticAt ℂ (A i) 0 := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hBT : ∀ i ∈ T, AnalyticAt ℂ (B i) 0 := fun i hi => hB i (Finset.mem_insert_of_mem hi)
    obtain ⟨WT, hWT, hEqT⟩ := ih hAT hBT
    have hAa : AnalyticAt ℂ (A a) 0 := hA a (Finset.mem_insert_self a T)
    have hBa : AnalyticAt ℂ (B a) 0 := hB a (Finset.mem_insert_self a T)
    have hProdA : AnalyticAt ℂ (fun s => ∏ i ∈ T, A i s) 0 := by
      have : (fun s => ∏ i ∈ T, A i s) = ∏ i ∈ T, A i := by
        funext s; simp [Finset.prod_apply]
      rw [this]
      exact Finset.analyticAt_prod T hAT
    let W : ℂ → ℂ := fun s =>
      A a s * WT s + B a s * (∏ i ∈ T, A i s) + s ^ N * (B a s * WT s)
    have hW : AnalyticAt ℂ W 0 :=
      ((hAa.mul hWT).add (hBa.mul hProdA)).add (((analyticAt_id (𝕜 := ℂ)).pow N).mul (hBa.mul hWT))
    refine ⟨W, hW, fun s => ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hEqT s]
    dsimp only [W]
    ring

/-- Polynomial determinant vanishing below `L * (L - 1) / 2`: for any `L × L` matrix whose
`(i, j)` entry is `∑ n < N, a i n * (ζ j * X) ^ n`, every coefficient of degree `< L*(L-1)/2`
in the determinant is `0`. -/
theorem laurent_poly_det_coeff_eq_zero {L N : ℕ} (a : Fin L → ℕ → ℂ) (ζ : Fin L → ℂ) :
    ∀ k : ℕ, k < L * (L - 1) / 2 →
      (Matrix.of fun i j : Fin L =>
        ∑ n : Fin N, Polynomial.C (a i n * ζ j ^ (n : ℕ)) * Polynomial.X ^ (n : ℕ)).det.coeff k = 0 := by
  intro k hk
  let Q : Matrix (Fin L) (Fin L) ℂ[X] :=
    Matrix.of fun i j : Fin L =>
      ∑ n : Fin N, Polynomial.C (a i n * ζ j ^ (n : ℕ)) * Polynomial.X ^ (n : ℕ)
  have hdet_eq :
      Q.det =
        ∑ α : Fin L → Fin N,
          Polynomial.C ((∏ i : Fin L, a i (α i)) *
            (Matrix.of fun j i : Fin L => ζ j ^ (α i : ℕ)).det) *
            Polynomial.X ^ (∑ i : Fin L, (α i : ℕ)) := by
    rw [← Matrix.det_transpose Q, Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin L),
        (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin L, Qᵀ (σ i) i) =
          ∑ α : Fin L → Fin N,
            Polynomial.C ((∏ i : Fin L, a i (α i)) *
              ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin L, ζ (σ i) ^ (α i : ℕ))) *
              Polynomial.X ^ (∑ i : Fin L, (α i : ℕ)) := by
      intro σ
      have hprod :
          ∏ i : Fin L, Qᵀ (σ i) i =
            ∑ α : Fin L → Fin N,
              Polynomial.C ((∏ i : Fin L, a i (α i)) * ∏ i : Fin L, ζ (σ i) ^ (α i : ℕ)) *
                Polynomial.X ^ (∑ i : Fin L, (α i : ℕ)) := by
        have hqt : ∀ i : Fin L,
            Qᵀ (σ i) i =
              ∑ n : Fin N, Polynomial.C (a i n * ζ (σ i) ^ (n : ℕ)) * Polynomial.X ^ (n : ℕ) :=
          fun _ => rfl
        rw [Finset.prod_congr rfl fun i _ => hqt i, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]
      rw [hprod, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← Polynomial.C_eq_intCast, ← map_mul]
      congr 2
      ring
    have hsum_term :
        ∑ σ : Equiv.Perm (Fin L), Equiv.Perm.sign σ • ∏ i : Fin L, Qᵀ (σ i) i =
          ∑ σ : Equiv.Perm (Fin L),
            ∑ α : Fin L → Fin N,
              Polynomial.C ((∏ i : Fin L, a i (α i)) *
                ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin L, ζ (σ i) ^ (α i : ℕ))) *
                Polynomial.X ^ (∑ i : Fin L, (α i : ℕ)) :=
      Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def]; exact hterm σ
    rw [hsum_term]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, Matrix.det_apply]
    congr 2
  change Q.det.coeff k = 0
  rw [hdet_eq]
  have hsum_coeff :
      (∑ α : Fin L → Fin N,
          Polynomial.C ((∏ i : Fin L, a i (α i)) *
            (Matrix.of fun j i : Fin L => ζ j ^ (α i : ℕ)).det) *
            Polynomial.X ^ (∑ i : Fin L, (α i : ℕ))).coeff k =
        ∑ α : Fin L → Fin N,
          (Polynomial.C ((∏ i : Fin L, a i (α i)) *
            (Matrix.of fun j i : Fin L => ζ j ^ (α i : ℕ)).det) *
            Polynomial.X ^ (∑ i : Fin L, (α i : ℕ))).coeff k :=
    map_sum (Polynomial.lcoeff ℂ k) _ Finset.univ
  rw [hsum_coeff]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hkeq
  · by_cases hinj : Function.Injective (fun i : Fin L => (α i : ℕ))
    · have hge := sum_fin_ge_triangular hinj
      omega
    · have hnot : ¬ Function.Injective α := fun h => hinj (Fin.val_injective.comp h)
      unfold Function.Injective at hnot
      push Not at hnot
      obtain ⟨i₁, i₂, hαeq, hne⟩ := hnot
      have hcol : ∀ j : Fin L,
          (Matrix.of fun j i : Fin L => ζ j ^ (α i : ℕ)) j i₁ =
            (Matrix.of fun j i : Fin L => ζ j ^ (α i : ℕ)) j i₂ := by
        intro j
        simp [hαeq]
      rw [Matrix.det_zero_of_column_eq hne hcol, mul_zero]
  · rfl

/-- Helper: every complex polynomial evaluates to an analytic function at `0`. -/
private theorem polynomial_eval_analyticAt (p : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => p.eval s) z := by
  have hd : Differentiable ℂ (fun s : ℂ => p.eval s) := p.differentiable
  exact hd.analyticAt z

/-- **Laurent's Vanishing-Order Theorem:**
For any `L` functions `f : Fin L → ℂ → ℂ` analytic at `0` and any evaluation points
`ζ : Fin L → ℂ`, the dilated interpolation determinant
`Ψ(s) = det (f i (s * ζ j))` vanishes at `s = 0` to order at least `L * (L - 1) / 2`. -/
theorem laurent_eval_matrix_det_vanish_order {L : ℕ} {f : Fin L → ℂ → ℂ}
    (hf : ∀ i : Fin L, AnalyticAt ℂ (f i) 0) (ζ : Fin L → ℂ) :
    ∀ m : ℕ, m < L * (L - 1) / 2 →
      iteratedDeriv m (fun s : ℂ => (Matrix.of fun i j : Fin L => f i (s * ζ j)).det) 0 = 0 := by
  let N : ℕ := L * (L - 1) / 2
  have hex : ∀ i : Fin L, ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      ∀ w : ℂ, f i w =
        (∑ n ∈ Finset.range N, (w ^ n / (n.factorial : ℂ)) • iteratedDeriv n (f i) 0) +
          w ^ N • R w := fun i => (hf i).exists_eq_sum_add_pow_mul N
  choose R hR hRf using hex
  let a : Fin L → ℕ → ℂ := fun i n => iteratedDeriv n (f i) 0 / (n.factorial : ℂ)
  let Q : Matrix (Fin L) (Fin L) ℂ[X] :=
    Matrix.of fun i j : Fin L =>
      ∑ n : Fin N, Polynomial.C (a i n * ζ j ^ (n : ℕ)) * Polynomial.X ^ (n : ℕ)
  have hentry : ∀ (i j : Fin L) (s : ℂ),
      f i (s * ζ j) = (Q i j).eval s + s ^ N * (ζ j ^ N * R i (s * ζ j)) := by
    intro i j s
    rw [hRf i (s * ζ j)]
    have hsum :
        (∑ n ∈ Finset.range N, ((s * ζ j) ^ n / (n.factorial : ℂ)) • iteratedDeriv n (f i) 0) =
          (Q i j).eval s := by
      simp only [Q, Matrix.of_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, a]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [smul_eq_mul, mul_pow]
      ring
    rw [hsum, smul_eq_mul, mul_pow]
    ring
  have hperm_rem : ∀ σ : Equiv.Perm (Fin L),
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W 0 ∧
        ∀ s : ℂ, ∏ i : Fin L, f (σ i) (s * ζ i) =
          (∏ i : Fin L, (Q (σ i) i).eval s) + s ^ N * W s := by
    intro σ
    let A : Fin L → ℂ → ℂ := fun i s => (Q (σ i) i).eval s
    let B : Fin L → ℂ → ℂ := fun i s => ζ i ^ N * R (σ i) (s * ζ i)
    have hA : ∀ i ∈ (Finset.univ : Finset (Fin L)), AnalyticAt ℂ (A i) 0 := fun i _ =>
      polynomial_eval_analyticAt (Q (σ i) i) 0
    have hB : ∀ i ∈ (Finset.univ : Finset (Fin L)), AnalyticAt ℂ (B i) 0 := fun i _ => by
      have hlin : AnalyticAt ℂ (fun s : ℂ => s * ζ i) 0 :=
        (analyticAt_id (𝕜 := ℂ)).mul analyticAt_const
      have hR0 : AnalyticAt ℂ (R (σ i)) ((fun s : ℂ => s * ζ i) 0) := by
        simpa using hR (σ i)
      have hcomp : AnalyticAt ℂ (fun s : ℂ => R (σ i) (s * ζ i)) 0 :=
        AnalyticAt.comp hR0 hlin
      exact analyticAt_const.mul hcomp
    obtain ⟨W, hW, hEq⟩ := prod_add_pow_mul_analytic Finset.univ N A B hA hB
    refine ⟨W, hW, fun s => ?_⟩
    have hprod_eq :
        ∏ i : Fin L, f (σ i) (s * ζ i) = ∏ i : Fin L, (A i s + s ^ N * B i s) :=
      Finset.prod_congr rfl fun i _ => hentry (σ i) i s
    rw [hprod_eq, hEq s]
  choose W hW hW_eq using hperm_rem
  let Wtot : ℂ → ℂ := fun s =>
    ∑ σ : Equiv.Perm (Fin L), (Equiv.Perm.sign σ : ℤ) • W σ s
  have hWtot : AnalyticAt ℂ Wtot 0 := by
    have : Wtot = ∑ σ : Equiv.Perm (Fin L), (fun s => ((Equiv.Perm.sign σ : ℤ) : ℂ) * W σ s) := by
      funext s
      simp [Wtot, zsmul_eq_mul]
    rw [this]
    exact Finset.analyticAt_sum Finset.univ fun σ _ => analyticAt_const.mul (hW σ)
  have hPsi_split :
      (fun s : ℂ => (Matrix.of fun i j : Fin L => f i (s * ζ j)).det) =
        (fun s : ℂ => Q.det.eval s) + (fun s : ℂ => s ^ N * Wtot s) := by
    funext s
    simp only [Pi.add_apply]
    have hQeval : Q.det.eval s =
        ∑ σ : Equiv.Perm (Fin L), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin L, (Q (σ i) i).eval s := by
      rw [Matrix.det_apply, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_intCast,
        Polynomial.eval_prod]
    rw [hQeval, Matrix.det_apply]
    have h1 :
        ∑ σ : Equiv.Perm (Fin L), Equiv.Perm.sign σ • ∏ i : Fin L,
            (Matrix.of fun i j : Fin L => f i (s * ζ j)) (σ i) i =
          ∑ σ : Equiv.Perm (Fin L),
            ((Equiv.Perm.sign σ : ℤ) • (∏ i : Fin L, (Q (σ i) i).eval s) +
              (Equiv.Perm.sign σ : ℤ) • (s ^ N * W σ s)) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def]
      have hpeq : (∏ i : Fin L, (Matrix.of fun i j : Fin L => f i (s * ζ j)) (σ i) i) =
          ∏ i : Fin L, f (σ i) (s * ζ i) :=
        Finset.prod_congr rfl fun i _ => rfl
      rw [hpeq, hW_eq σ s, smul_add]
    rw [h1, Finset.sum_add_distrib]
    congr 1
    dsimp only [Wtot]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring
  intro m hm
  rw [hPsi_split]
  have hQ_smooth : ContDiffAt ℂ m (fun s : ℂ => Q.det.eval s) 0 :=
    (polynomial_eval_analyticAt Q.det 0).contDiffAt.of_le le_top
  have hrem_smooth : ContDiffAt ℂ m (fun s : ℂ => s ^ N * Wtot s) 0 :=
    (((analyticAt_id (𝕜 := ℂ)).pow N).mul hWtot).contDiffAt.of_le le_top
  rw [iteratedDeriv_add hQ_smooth hrem_smooth,
    PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
    laurent_poly_det_coeff_eq_zero a ζ m hm,
    iteratedDeriv_pow_mul_eq_zero_of_lt hWtot hm]
  simp

/-- **Laurent's Interpolation Determinant Lemma (Hadamard-Sharpened Form):**
For `L` functions `f : Fin L → ℂ → ℂ` `DiffContOnCl` on `Metric.ball 0 R` (`0 < R`) with
sphere bounds `∀ z ∈ sphere 0 R, ‖f i z‖ ≤ M i`, and evaluation points `ζ : Fin L → ℂ` in
`closedBall 0 r` (`0 ≤ r ≤ R`),
`‖det (f i (ζ j))‖ ≤ (r / R) ^ (L * (L - 1) / 2) * (√(L ^ L) * ∏ i, M i)`. -/
theorem laurent_interpolation_determinant_hadamard_bound {L : ℕ} {f : Fin L → ℂ → ℂ}
    {M : Fin L → ℝ} {ζ : Fin L → ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (hrR : r ≤ R)
    (hf : ∀ i : Fin L, DiffContOnCl ℂ (f i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i : Fin L, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f i z‖ ≤ M i)
    (hζ : ∀ j : Fin L, ‖ζ j‖ ≤ r) :
    ‖(Matrix.of fun i j : Fin L => f i (ζ j)).det‖ ≤
      (r / R) ^ (L * (L - 1) / 2) * (Real.sqrt ((L : ℝ) ^ L) * ∏ i : Fin L, M i) := by
  have hM_nonneg : ∀ i : Fin L, 0 ≤ M i := fun i => by
    have hmem : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
      simp [abs_of_pos hR]
    exact (norm_nonneg _).trans (hM i (R : ℂ) hmem)
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · -- Degenerate case `r = 0`: every `ζ j = 0`.
    have hζ0 : ∀ j : Fin L, ζ j = 0 := fun j => norm_le_zero_iff.mp (hζ j)
    match L with
    | 0 => simp
    | 1 =>
      have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
        simp [Metric.mem_closedBall, hR.le]
      have hbound0 : ‖f 0 0‖ ≤ M 0 :=
        norm_le_of_sphere_bound hR (hf 0) (hM 0) 0 h0mem
      simpa [hζ0 0] using hbound0
    | L + 2 =>
      have hcol : ∀ i : Fin (L + 2),
          (Matrix.of fun i j : Fin (L + 2) => f i (ζ j)) i 0 =
            (Matrix.of fun i j : Fin (L + 2) => f i (ζ j)) i 1 := by
        intro i
        simp [hζ0 0, hζ0 1]
      have hne : (0 : Fin (L + 2)) ≠ 1 := Fin.zero_ne_one
      rw [Matrix.det_zero_of_column_eq hne hcol, norm_zero]
      exact mul_nonneg (pow_nonneg (div_nonneg le_rfl hR.le) _)
        (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun i _ => hM_nonneg i))
  · -- Main case `0 < r ≤ R`: apply higher-order Schwarz bound on `ball 0 (R / r)` at `s = 1`.
    let S : ℝ := R / r
    have hS_pos : 0 < S := div_pos hR hr_pos
    have h1_le_S : 1 ≤ S := (one_le_div hr_pos).mpr hrR
    let Ψ : ℂ → ℂ := fun s => (Matrix.of fun i j : Fin L => f i (s * ζ j)).det
    have hentry_diff : ∀ i j : Fin L,
        DiffContOnCl ℂ (fun s : ℂ => f i (s * ζ j)) (Metric.ball (0 : ℂ) S) := by
      intro i j
      refine ⟨?_, ?_⟩
      · have hmaps : Set.MapsTo (fun s : ℂ => s * ζ j) (Metric.ball (0 : ℂ) S)
            (Metric.ball (0 : ℂ) R) := by
          intro s hs
          rw [Metric.mem_ball, dist_zero_right] at hs ⊢
          rw [norm_mul]
          calc ‖s‖ * ‖ζ j‖ ≤ ‖s‖ * r := mul_le_mul_of_nonneg_left (hζ j) (norm_nonneg s)
            _ < S * r := mul_lt_mul_of_pos_right hs hr_pos
            _ = R := div_mul_cancel₀ R hr_pos.ne'
        exact (hf i).differentiableOn.comp (differentiableOn_id.mul_const (ζ j)) hmaps
      · have hmaps : Set.MapsTo (fun s : ℂ => s * ζ j)
            (closure (Metric.ball (0 : ℂ) S)) (closure (Metric.ball (0 : ℂ) R)) := by
          intro s hs
          rw [closure_ball (0 : ℂ) hS_pos.ne', Metric.mem_closedBall, dist_zero_right] at hs
          rw [closure_ball (0 : ℂ) hR.ne', Metric.mem_closedBall, dist_zero_right, norm_mul]
          calc ‖s‖ * ‖ζ j‖ ≤ S * r := mul_le_mul hs (hζ j) (norm_nonneg _) hS_pos.le
            _ = R := div_mul_cancel₀ R hr_pos.ne'
        exact (hf i).continuousOn.comp (continuousOn_id.mul continuousOn_const) hmaps
    have hΨ_diff : DiffContOnCl ℂ Ψ (Metric.ball (0 : ℂ) S) := by
      have hΨ_eq : Ψ = fun s : ℂ =>
          ∑ σ : Equiv.Perm (Fin L), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin L, f (σ i) (s * ζ i) := by
        funext s
        simp only [Ψ, Matrix.det_apply, Matrix.of_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
      rw [hΨ_eq]
      have hprod_diff : ∀ σ : Equiv.Perm (Fin L),
          DifferentiableOn ℂ (fun s : ℂ => ∏ i : Fin L, f (σ i) (s * ζ i)) (Metric.ball (0 : ℂ) S) := by
        intro σ
        have : ∀ T : Finset (Fin L),
            DifferentiableOn ℂ (fun s : ℂ => ∏ i ∈ T, f (σ i) (s * ζ i)) (Metric.ball (0 : ℂ) S) := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | @insert a T ha ih =>
            have hfun : (fun s : ℂ => ∏ i ∈ insert a T, f (σ i) (s * ζ i)) =
                fun s : ℂ => f (σ a) (s * ζ a) * ∏ i ∈ T, f (σ i) (s * ζ i) := by
              funext s; exact Finset.prod_insert ha
            rw [hfun]
            exact (hentry_diff (σ a) a).differentiableOn.mul ih
        exact this Finset.univ
      have hprod_cont : ∀ σ : Equiv.Perm (Fin L),
          ContinuousOn (fun s : ℂ => ∏ i : Fin L, f (σ i) (s * ζ i))
            (closure (Metric.ball (0 : ℂ) S)) := by
        intro σ
        have : ∀ T : Finset (Fin L),
            ContinuousOn (fun s : ℂ => ∏ i ∈ T, f (σ i) (s * ζ i))
              (closure (Metric.ball (0 : ℂ) S)) := by
          intro T
          induction T using Finset.induction with
          | empty => simpa using continuousOn_const
          | @insert a T ha ih =>
            have hfun : (fun s : ℂ => ∏ i ∈ insert a T, f (σ i) (s * ζ i)) =
                fun s : ℂ => f (σ a) (s * ζ a) * ∏ i ∈ T, f (σ i) (s * ζ i) := by
              funext s; exact Finset.prod_insert ha
            rw [hfun]
            exact (hentry_diff (σ a) a).continuousOn.mul ih
        exact this Finset.univ
      have hsum_cont : ∀ U : Finset (Equiv.Perm (Fin L)),
          ContinuousOn
            (fun s : ℂ => ∑ σ ∈ U, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin L, f (σ i) (s * ζ i))
            (closure (Metric.ball (0 : ℂ) S)) := by
        intro U
        induction U using Finset.induction with
        | empty => simpa using continuousOn_const
        | @insert a T ha ih =>
          have hfun :
              (fun s : ℂ =>
                ∑ σ ∈ insert a T, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin L, f (σ i) (s * ζ i)) =
              fun s : ℂ =>
                ((Equiv.Perm.sign a : ℤ) : ℂ) * ∏ i : Fin L, f (a i) (s * ζ i) +
                  ∑ σ ∈ T, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin L, f (σ i) (s * ζ i) := by
            funext s; exact Finset.sum_insert ha
          rw [hfun]
          exact (continuousOn_const.mul (hprod_cont a)).add ih
      refine ⟨?_, ?_⟩
      · exact DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul (hprod_diff σ)
      · exact hsum_cont Finset.univ
    have hΨ_sphere : ∀ s ∈ Metric.sphere (0 : ℂ) S,
        ‖Ψ s‖ ≤ Real.sqrt ((L : ℝ) ^ L) * ∏ i : Fin L, M i := by
      intro s hs
      have hs_norm : ‖s‖ = S := by simpa using hs
      refine hadamard_det_norm_le_row_entry_bounds (Matrix.of fun i j : Fin L => f i (s * ζ j))
        (B := M) fun i j => ?_
      rw [Matrix.of_apply]
      have hmem : s * ζ j ∈ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hs_norm]
        calc S * ‖ζ j‖ ≤ S * r := mul_le_mul_of_nonneg_left (hζ j) hS_pos.le
          _ = R := div_mul_cancel₀ R hr_pos.ne'
      exact norm_le_of_sphere_bound hR (hf i) (hM i) (s * ζ j) hmem
    have hf0 : ∀ i : Fin L, AnalyticAt ℂ (f i) 0 := fun i =>
      (hf i).differentiableOn.analyticAt (Metric.ball_mem_nhds 0 hR)
    have hvan : ∀ m : ℕ, m < L * (L - 1) / 2 → iteratedDeriv m Ψ 0 = 0 :=
      laurent_eval_matrix_det_vanish_order hf0 ζ
    have hschwarz := schwarz_pow_bound_of_iteratedDeriv_eq_zero hS_pos hΨ_diff hΨ_sphere hvan
      h1_le_S (1 : ℂ) (by simp [Metric.mem_closedBall])
    have hΨ1 : Ψ 1 = (Matrix.of fun i j : Fin L => f i (ζ j)).det := by
      simp [Ψ]
    have hratio : (1 : ℝ) / S = r / R := by
      dsimp only [S]
      field_simp [hr_pos.ne', hR.ne']
    rw [hΨ1, hratio, mul_comm] at hschwarz
    exact hschwarz

/-- **Laurent's Interpolation Determinant Lemma (Classic Leibniz `L!` Form):**
Direct corollary of `laurent_interpolation_determinant_hadamard_bound` using
`√(L ^ L) ≤ L!` (`HadamardDeterminantBound.pow_self_le_factorial_sq`). -/
theorem laurent_interpolation_determinant_leibniz_bound {L : ℕ} {f : Fin L → ℂ → ℂ}
    {M : Fin L → ℝ} {ζ : Fin L → ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (hrR : r ≤ R)
    (hf : ∀ i : Fin L, DiffContOnCl ℂ (f i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i : Fin L, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f i z‖ ≤ M i)
    (hζ : ∀ j : Fin L, ‖ζ j‖ ≤ r) :
    ‖(Matrix.of fun i j : Fin L => f i (ζ j)).det‖ ≤
      (r / R) ^ (L * (L - 1) / 2) * ((L.factorial : ℝ) * ∏ i : Fin L, M i) := by
  have hM_nonneg : ∀ i : Fin L, 0 ≤ M i := fun i => by
    have hmem : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
      simp [abs_of_pos hR]
    exact (norm_nonneg _).trans (hM i (R : ℂ) hmem)
  have hsqrt_le : Real.sqrt ((L : ℝ) ^ L) ≤ (L.factorial : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast PiTower.HadamardDeterminantBound.pow_self_le_factorial_sq L
  have h1 := laurent_interpolation_determinant_hadamard_bound hr hR hrR hf hM hζ
  exact h1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsqrt_le (Finset.prod_nonneg fun i _ => hM_nonneg i))
    (pow_nonneg (div_nonneg hr hR.le) _))

/-- Uniform sphere-bound specialization of `laurent_interpolation_determinant_hadamard_bound`. -/
theorem laurent_interpolation_determinant_uniform_bound {L : ℕ} {f : Fin L → ℂ → ℂ}
    {M : ℝ} {ζ : Fin L → ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (hrR : r ≤ R)
    (hf : ∀ i : Fin L, DiffContOnCl ℂ (f i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i : Fin L, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f i z‖ ≤ M)
    (hζ : ∀ j : Fin L, ‖ζ j‖ ≤ r) :
    ‖(Matrix.of fun i j : Fin L => f i (ζ j)).det‖ ≤
      (r / R) ^ (L * (L - 1) / 2) * (Real.sqrt ((L : ℝ) ^ L) * M ^ L) := by
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    laurent_interpolation_determinant_hadamard_bound (M := fun _ => M) hr hR hrR hf hM hζ

/-! ## Section 2: Mixed Unit-Cell Order-6 vs. Order-4 Holomorphic Dichotomy (`Claude #6` & `Gemini #6`) -/

/-- The `ℝ`-linear exponent map `ℓ_b(x + i y) = x + i b y` underlying `CauchyRiemannAndDim3.anisoExp b`. -/
noncomputable def anisoLin (b : ℝ) (z : ℂ) : ℂ :=
  (z.re : ℂ) + Complex.I * (b : ℂ) * (z.im : ℂ)

/-- Real dilation compatibility: for every real `s : ℝ`, `anisoExp b (s * z) = exp (s * ℓ_b(z))`. -/
theorem anisoExp_real_mul (b s : ℝ) (z : ℂ) :
    PiTower.CauchyRiemannAndDim3.anisoExp b ((s : ℂ) * z) =
      Complex.exp ((s : ℂ) * anisoLin b z) := by
  unfold PiTower.CauchyRiemannAndDim3.anisoExp anisoLin
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, Complex.ofReal_mul]
  ring

/-- The 4-element mixed unit-cell point tuple `![0, λ, iτ, λ + iτ]` (`λ, τ : ℝ`). -/
noncomputable def unitCellPts (lam tau : ℝ) : Fin 4 → ℂ :=
  ![0, (lam : ℂ), Complex.I * (tau : ℂ), (lam : ℂ) + Complex.I * (tau : ℂ)]

/-- The 4-element real-only point tuple `![0, λ, 2λ, 3λ]` (`λ : ℝ`). -/
noncomputable def realFourPts (lam : ℝ) : Fin 4 → ℂ :=
  ![0, (lam : ℂ), ((2 * lam : ℝ) : ℂ), ((3 * lam : ℝ) : ℂ)]

/-- The 4-element purely imaginary point tuple `![0, iτ, 2iτ, 3iτ]` (`τ : ℝ`). -/
noncomputable def imagFourPts (tau : ℝ) : Fin 4 → ℂ :=
  ![0, Complex.I * (tau : ℂ), Complex.I * ((2 * tau : ℝ) : ℂ), Complex.I * ((3 * tau : ℝ) : ℂ)]

/-- The 3-element mixed triangle `![0, λ, iτ]` (`λ, τ : ℝ`). -/
noncomputable def trianglePts (lam tau : ℝ) : Fin 3 → ℂ :=
  ![0, (lam : ℂ), Complex.I * (tau : ℂ)]

/-- The 4-function anisotropic basis `(1, z, E_b(z), z * E_b(z))`. -/
noncomputable def anisoBasis4 (b : ℝ) : Fin 4 → ℂ → ℂ :=
  ![fun _ => 1,
    fun z => z,
    PiTower.CauchyRiemannAndDim3.anisoExp b,
    fun z => z * PiTower.CauchyRiemannAndDim3.anisoExp b z]

/-- The 3-function anisotropic basis `(1, z, E_b(z))`. -/
noncomputable def anisoBasis3 (b : ℝ) : Fin 3 → ℂ → ℂ :=
  ![fun _ => 1,
    fun z => z,
    PiTower.CauchyRiemannAndDim3.anisoExp b]

/-- The entire dilated `4 × 4` determinant `Ψ_b(s) = det ((s ζ_j)^a exp(k s ℓ_b(ζ_j)))` for
any point family `ζ : Fin 4 → ℂ`. -/
noncomputable def dilatedAnisoDet4 (b : ℝ) (ζ : Fin 4 → ℂ) (s : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin 4 =>
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => s * ζ j
    | ⟨2, _⟩ => Complex.exp (s * anisoLin b (ζ j))
    | ⟨3, _⟩ => (s * ζ j) * Complex.exp (s * anisoLin b (ζ j))).det

/-- The entire dilated `3 × 3` determinant `det (1, s ζ_j, exp(s ℓ_b(ζ_j)))`. -/
noncomputable def dilatedAnisoDet3 (b : ℝ) (ζ : Fin 3 → ℂ) (s : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin 3 =>
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => s * ζ j
    | ⟨2, _⟩ => Complex.exp (s * anisoLin b (ζ j))).det

/-- Dilated unit-cell determinant `Ψ_b(s)` on `![0, λ, iτ, λ + iτ]`. -/
noncomputable def unitCellDet (b lam tau : ℝ) (s : ℂ) : ℂ :=
  dilatedAnisoDet4 b (unitCellPts lam tau) s

/-- Dilated real-only 4-point determinant on `![0, λ, 2λ, 3λ]`. -/
noncomputable def realFourDet (b lam : ℝ) (s : ℂ) : ℂ :=
  dilatedAnisoDet4 b (realFourPts lam) s

/-- Dilated imaginary-only 4-point determinant on `![0, iτ, 2iτ, 3iτ]`. -/
noncomputable def imagFourDet (b tau : ℝ) (s : ℂ) : ℂ :=
  dilatedAnisoDet4 b (imagFourPts tau) s

/-- Dilated triangle determinant on `![0, λ, iτ]`. -/
noncomputable def triangleDet (b lam tau : ℝ) (s : ℂ) : ℂ :=
  dilatedAnisoDet3 b (trianglePts lam tau) s

/-- For every real `s : ℝ`, `dilatedAnisoDet4 b ζ (s : ℂ)` literally equals the evaluation
determinant of `anisoBasis4 b` at `(s : ℂ) * ζ j`. -/
theorem dilatedAnisoDet4_ofReal (b : ℝ) (ζ : Fin 4 → ℂ) (s : ℝ) :
    dilatedAnisoDet4 b ζ (s : ℂ) =
      (Matrix.of fun i j : Fin 4 => anisoBasis4 b i ((s : ℂ) * ζ j)).det := by
  unfold dilatedAnisoDet4
  congr 1
  ext i j
  fin_cases i
  · rfl
  · rfl
  · exact (anisoExp_real_mul b s (ζ j)).symm
  · simp [anisoBasis4, anisoExp_real_mul]

/-- Real-dilation bridge for `unitCellDet`. -/
theorem unitCellDet_ofReal (b lam tau s : ℝ) :
    unitCellDet b lam tau (s : ℂ) =
      (Matrix.of fun i j : Fin 4 => anisoBasis4 b i ((s : ℂ) * unitCellPts lam tau j)).det :=
  dilatedAnisoDet4_ofReal b (unitCellPts lam tau) s

/-- Real-dilation bridge for `dilatedAnisoDet3`. -/
theorem dilatedAnisoDet3_ofReal (b : ℝ) (ζ : Fin 3 → ℂ) (s : ℝ) :
    dilatedAnisoDet3 b ζ (s : ℂ) =
      (Matrix.of fun i j : Fin 3 => anisoBasis3 b i ((s : ℂ) * ζ j)).det := by
  unfold dilatedAnisoDet3
  congr 1
  ext i j
  fin_cases i
  · rfl
  · rfl
  · exact (anisoExp_real_mul b s (ζ j)).symm

/-- `n`-th complex derivative of `z ↦ Complex.exp (α * z)`. -/
private theorem iteratedDeriv_cexp_const_mul (α : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => Complex.exp (α * z)) =
      fun z : ℂ => α ^ n * Complex.exp (α * z) := by
  induction n with
  | zero =>
    funext z; simp
  | succ n ih =>
    funext z
    rw [iteratedDeriv_succ, ih]
    have hlin : HasDerivAt (fun w : ℂ => α * w) α z := by
      simpa using (hasDerivAt_id z).const_mul α
    have hexp : HasDerivAt (fun w : ℂ => Complex.exp (α * w)) (Complex.exp (α * z) * α) z :=
      hlin.cexp
    have hmul := hexp.const_mul (α ^ n)
    rw [hmul.deriv]
    ring

/-- At `0`, `iteratedDeriv n (fun z => c * Complex.exp (α * z)) 0 = c * α ^ n`. -/
private theorem iteratedDeriv_const_mul_cexp_zero (c α : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => c * Complex.exp (α * z)) 0 = c * α ^ n := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  simp

/-- Derivative formula for `s ↦ s ^ 2 * G s` at `0`:
`iteratedDeriv (k + 2) (fun s => s ^ 2 * G s) 0 = (k + 2) * (k + 1) * iteratedDeriv k G 0`. -/
private theorem iteratedDeriv_sq_mul_zero {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (k : ℕ) :
    iteratedDeriv (k + 2) (fun s : ℂ => s ^ 2 * G s) 0 =
      ((k + 2 : ℂ) * (k + 1 : ℂ)) * iteratedDeriv k G 0 := by
  have hsq : ContDiffAt ℂ (k + 2) (fun s : ℂ => s ^ 2) 0 :=
    ((analyticAt_id (𝕜 := ℂ)).pow 2).contDiffAt.of_le le_top
  have hGs : ContDiffAt ℂ (k + 2) G 0 := hG.contDiffAt.of_le le_top
  change iteratedDeriv (k + 2) ((fun s : ℂ => s ^ 2) * G) 0 = _
  rw [iteratedDeriv_mul (n := k + 2) (x := (0 : ℂ)) hsq hGs]
  have hpoly : (fun s : ℂ => s ^ 2) = fun s : ℂ => (Polynomial.X ^ 2 : ℂ[X]).eval s := by
    funext s; simp
  rw [Finset.sum_eq_single 2]
  · rw [hpoly, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
      Polynomial.coeff_X_pow]
    have hchoose : ((k + 2).choose 2 : ℂ) * 2 = (k + 2 : ℂ) * (k + 1 : ℂ) := by
      have hnat : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
        rw [Nat.choose_two_right]
        have hdiv : 2 ∣ (k + 2) * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
          · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
        exact Nat.div_mul_cancel hdiv
      exact_mod_cast hnat
    simp only [↓reduceIte, mul_one, Nat.add_sub_cancel, Nat.factorial_two, Nat.cast_ofNat]
    linear_combination (iteratedDeriv k G 0) * hchoose
  · intro j _ hjne
    rw [hpoly, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
      Polynomial.coeff_X_pow]
    simp [hjne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Helper: `iteratedDeriv k` distributes over lambda sums `fun s => f s + g s`. -/
private theorem iteratedDeriv_fun_add {f g : ℂ → ℂ} {k : ℕ}
    (hf : ContDiffAt ℂ k f 0) (hg : ContDiffAt ℂ k g 0) :
    iteratedDeriv k (fun s : ℂ => f s + g s) 0 =
      iteratedDeriv k f 0 + iteratedDeriv k g 0 :=
  iteratedDeriv_add hf hg

/-- Derivative formula for `s ↦ s * G s` at `0`:
`iteratedDeriv (k + 1) (fun s => s * G s) 0 = (k + 1) * iteratedDeriv k G 0`. -/
private theorem iteratedDeriv_id_mul_zero {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun s : ℂ => s * G s) 0 =
      (k + 1 : ℂ) * iteratedDeriv k G 0 := by
  have hid : ContDiffAt ℂ (k + 1) (fun s : ℂ => s) 0 :=
    (analyticAt_id (𝕜 := ℂ)).contDiffAt.of_le le_top
  have hGs : ContDiffAt ℂ (k + 1) G 0 := hG.contDiffAt.of_le le_top
  change iteratedDeriv (k + 1) ((fun s : ℂ => s) * G) 0 = _
  rw [iteratedDeriv_mul (n := k + 1) (x := (0 : ℂ)) hid hGs]
  have hpoly : (fun s : ℂ => s) = fun s : ℂ => (Polynomial.X : ℂ[X]).eval s := by
    funext s; simp
  rw [Finset.sum_eq_single 1]
  · rw [hpoly, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
      Polynomial.coeff_X]
    simp [Nat.choose_one_right]
  · intro j _ hjne
    rw [hpoly, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
      Polynomial.coeff_X]
    simp [hjne.symm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Real-restriction derivative bridge: for any entire function `f : ℂ → ℂ`, the `n`-th real
derivative of `t ↦ f (t : ℂ)` at `x : ℝ` equals `iteratedDeriv n f (x : ℂ)`. -/
theorem iteratedDeriv_comp_ofReal {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ => f (t : ℂ)) x = iteratedDeriv n f (x : ℂ) := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hderiv : deriv (fun t : ℝ => f (t : ℂ)) = fun t : ℝ => deriv f (t : ℂ) := by
      funext t
      exact (hf (t : ℂ)).hasDerivAt.comp_ofReal.deriv
    rw [hderiv]
    exact ih hf.deriv x

/-- Exact closed form of the `4 × 4` dilated unit-cell determinant `unitCellDet b lam tau s`
as `s ^ 2` times a 5-term exponential sum. -/
theorem unitCellDet_closed_form (b lam tau : ℝ) (s : ℂ) :
    unitCellDet b lam tau s =
      s ^ 2 *
        ((lam : ℂ) ^ 2 * Complex.exp (((lam : ℂ) + 2 * Complex.I * (b : ℂ) * (tau : ℂ)) * s) +
          (-2 * ((lam : ℂ) ^ 2 + (tau : ℂ) ^ 2)) *
            Complex.exp (((lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) * s) +
          (lam : ℂ) ^ 2 * Complex.exp ((lam : ℂ) * s) +
          (tau : ℂ) ^ 2 * Complex.exp ((2 * (lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) * s) +
          (tau : ℂ) ^ 2 * Complex.exp ((Complex.I * (b : ℂ) * (tau : ℂ)) * s)) := by
  have hl0 : anisoLin b (unitCellPts lam tau 0) = 0 := by
    simp [anisoLin, unitCellPts]
  have hl1 : anisoLin b (unitCellPts lam tau 1) = (lam : ℂ) := by
    simp [anisoLin, unitCellPts]
  have hl2 : anisoLin b (unitCellPts lam tau 2) = Complex.I * (b : ℂ) * (tau : ℂ) := by
    simp [anisoLin, unitCellPts]
  have hl3 : anisoLin b (unitCellPts lam tau 3) = (lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ) := by
    simp [anisoLin, unitCellPts]
  unfold unitCellDet dilatedAnisoDet4
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove_zero, Fin.isValue, pow_zero, pow_one, one_mul, neg_one_sq]
  simp only [show (Fin.succAbove (1 : Fin 4) (0 : Fin 3) : Fin 4) = 0 by decide,
    show (Fin.succAbove (1 : Fin 4) (1 : Fin 3) : Fin 4) = 2 by decide,
    show (Fin.succAbove (1 : Fin 4) (2 : Fin 3) : Fin 4) = 3 by decide,
    show (Fin.succAbove (2 : Fin 4) (0 : Fin 3) : Fin 4) = 0 by decide,
    show (Fin.succAbove (2 : Fin 4) (1 : Fin 3) : Fin 4) = 1 by decide,
    show (Fin.succAbove (2 : Fin 4) (2 : Fin 3) : Fin 4) = 3 by decide,
    show (Fin.succAbove (3 : Fin 4) (0 : Fin 3) : Fin 4) = 0 by decide,
    show (Fin.succAbove (3 : Fin 4) (1 : Fin 3) : Fin 4) = 1 by decide,
    show (Fin.succAbove (3 : Fin 4) (2 : Fin 3) : Fin 4) = 2 by decide,
    show (Fin.succ (2 : Fin 3) : Fin 4) = 3 by decide,
    show (3 : Fin 4).val = 3 by decide,
    hl0, hl1, hl2, hl3]
  simp only [unitCellPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, Complex.exp_zero]
  set u : ℂ := Complex.exp ((lam : ℂ) * s)
  set v : ℂ := Complex.exp (Complex.I * (b : ℂ) * (tau : ℂ) * s)
  have hu : Complex.exp (s * (lam : ℂ)) = u := by
    dsimp only [u]; congr 1; ring
  have hv : Complex.exp (s * (Complex.I * (b : ℂ) * (tau : ℂ))) = v := by
    dsimp only [v]; congr 1; ring
  have huv : Complex.exp (s * ((lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ))) = u * v := by
    dsimp only [u, v]; rw [← Complex.exp_add]; congr 1; ring
  have huv' : Complex.exp (((lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) * s) = u * v := by
    dsimp only [u, v]; rw [← Complex.exp_add]; congr 1; ring
  have hu2v : Complex.exp ((2 * (lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) * s) = u * u * v := by
    dsimp only [u, v]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have huv2 : Complex.exp (((lam : ℂ) + 2 * Complex.I * (b : ℂ) * (tau : ℂ)) * s) = u * v * v := by
    dsimp only [u, v]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hu, hv, huv, huv', hu2v, huv2]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI2]
  ring

/-- The 5-term exponential factor `G` in `unitCellDet b lam tau s = s ^ 2 * G s`. -/
private noncomputable def unitCellExpPart (b lam tau : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ 2 * Complex.exp (((lam : ℂ) + 2 * Complex.I * (b : ℂ) * (tau : ℂ)) * s) +
    (-2 * ((lam : ℂ) ^ 2 + (tau : ℂ) ^ 2)) *
      Complex.exp (((lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) * s) +
    (lam : ℂ) ^ 2 * Complex.exp ((lam : ℂ) * s) +
    (tau : ℂ) ^ 2 * Complex.exp ((2 * (lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) * s) +
    (tau : ℂ) ^ 2 * Complex.exp ((Complex.I * (b : ℂ) * (tau : ℂ)) * s)

private theorem unitCellExpPart_differentiable (b lam tau : ℝ) :
    Differentiable ℂ (unitCellExpPart b lam tau) := by
  unfold unitCellExpPart
  fun_prop

theorem unitCellDet_differentiable (b lam tau : ℝ) :
    Differentiable ℂ (unitCellDet b lam tau) := by
  have h : unitCellDet b lam tau = fun s => s ^ 2 * unitCellExpPart b lam tau s := by
    funext s; exact unitCellDet_closed_form b lam tau s
  rw [h]
  exact (differentiable_pow 2).mul (unitCellExpPart_differentiable b lam tau)

/-- Exact `k`-th derivative of `unitCellExpPart b lam tau` at `0`. -/
private theorem iteratedDeriv_unitCellExpPart_zero (b lam tau : ℝ) (k : ℕ) :
    iteratedDeriv k (unitCellExpPart b lam tau) 0 =
      (lam : ℂ) ^ 2 * ((lam : ℂ) + 2 * Complex.I * (b : ℂ) * (tau : ℂ)) ^ k +
        (-2 * ((lam : ℂ) ^ 2 + (tau : ℂ) ^ 2)) *
          ((lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) ^ k +
        (lam : ℂ) ^ 2 * (lam : ℂ) ^ k +
        (tau : ℂ) ^ 2 * (2 * (lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) ^ k +
        (tau : ℂ) ^ 2 * (Complex.I * (b : ℂ) * (tau : ℂ)) ^ k := by
  have hcd : ∀ c α : ℂ, ContDiffAt ℂ k (fun s : ℂ => c * Complex.exp (α * s)) 0 := fun c α => by
    have hd : Differentiable ℂ (fun s : ℂ => c * Complex.exp (α * s)) := by fun_prop
    exact (hd.contDiff.contDiffAt).of_le le_top
  unfold unitCellExpPart
  rw [iteratedDeriv_fun_add (((((hcd _ _).add (hcd _ _)).add (hcd _ _)).add (hcd _ _))) (hcd _ _),
    iteratedDeriv_fun_add ((((hcd _ _).add (hcd _ _)).add (hcd _ _))) (hcd _ _),
    iteratedDeriv_fun_add (((hcd _ _).add (hcd _ _))) (hcd _ _),
    iteratedDeriv_fun_add (hcd _ _) (hcd _ _)]
  simp only [iteratedDeriv_const_mul_cexp_zero]

/-- Exact formula for `iteratedDeriv (k + 2) (unitCellDet b lam tau) 0`. -/
theorem unitCellDet_iteratedDeriv_add_two (b lam tau : ℝ) (k : ℕ) :
    iteratedDeriv (k + 2) (unitCellDet b lam tau) 0 =
      ((k + 2 : ℂ) * (k + 1 : ℂ)) *
        ((lam : ℂ) ^ 2 * ((lam : ℂ) + 2 * Complex.I * (b : ℂ) * (tau : ℂ)) ^ k +
          (-2 * ((lam : ℂ) ^ 2 + (tau : ℂ) ^ 2)) *
            ((lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) ^ k +
          (lam : ℂ) ^ 2 * (lam : ℂ) ^ k +
          (tau : ℂ) ^ 2 * (2 * (lam : ℂ) + Complex.I * (b : ℂ) * (tau : ℂ)) ^ k +
          (tau : ℂ) ^ 2 * (Complex.I * (b : ℂ) * (tau : ℂ)) ^ k) := by
  have hfun : unitCellDet b lam tau = fun s => s ^ 2 * unitCellExpPart b lam tau s := by
    funext s; exact unitCellDet_closed_form b lam tau s
  rw [hfun, iteratedDeriv_sq_mul_zero ((unitCellExpPart_differentiable b lam tau).analyticAt 0) k,
    iteratedDeriv_unitCellExpPart_zero]

/-- For EVERY anisotropy parameter `b : ℝ`, `unitCellDet b lam tau` vanishes to order at least `4`
at `0`. -/
theorem unitCellDet_iteratedDeriv_eq_zero_lt_four (b lam tau : ℝ) :
    ∀ m : ℕ, m < 4 → iteratedDeriv m (unitCellDet b lam tau) 0 = 0 := by
  have hfun : unitCellDet b lam tau = fun s => s ^ 2 * unitCellExpPart b lam tau s := by
    funext s; exact unitCellDet_closed_form b lam tau s
  have hG : AnalyticAt ℂ (unitCellExpPart b lam tau) 0 :=
    (unitCellExpPart_differentiable b lam tau).analyticAt 0
  intro m hm
  interval_cases m
  · rw [hfun]; exact iteratedDeriv_pow_mul_eq_zero_of_lt hG (by decide)
  · rw [hfun]; exact iteratedDeriv_pow_mul_eq_zero_of_lt hG (by decide)
  · rw [unitCellDet_iteratedDeriv_add_two b lam tau 0]; ring
  · rw [unitCellDet_iteratedDeriv_add_two b lam tau 1]; ring

/-- **Exact Order-4 Taylor Coefficient of the Anisotropic Unit-Cell Determinant:**
`iteratedDeriv 4 (unitCellDet b lam tau) 0 = 24 * λ² * τ² * (1 - b²)` and
`iteratedDeriv 4 (unitCellDet b lam tau) 0 / 24 = λ² * τ² * (1 - b²)`. -/
theorem unitCellDet_iteratedDeriv_four (b lam tau : ℝ) :
    iteratedDeriv 4 (unitCellDet b lam tau) 0 =
      24 * (lam : ℂ) ^ 2 * (tau : ℂ) ^ 2 * (1 - (b : ℂ) ^ 2) := by
  rw [unitCellDet_iteratedDeriv_add_two b lam tau 2]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI2]
  ring

theorem unitCellDet_taylor_coeff_four (b lam tau : ℝ) :
    iteratedDeriv 4 (unitCellDet b lam tau) 0 / 24 =
      (lam : ℂ) ^ 2 * (tau : ℂ) ^ 2 * (1 - (b : ℂ) ^ 2) := by
  rw [unitCellDet_iteratedDeriv_four]
  ring

/-- Exact vanishing criterion for the order-4 coefficient when `lam ≠ 0` and `tau ≠ 0`:
it is nonzero if and only if `b ^ 2 ≠ 1` (i.e. `b ≠ 1 ∧ b ≠ -1`). -/
theorem unitCellDet_iteratedDeriv_four_ne_zero_iff {b lam tau : ℝ}
    (hlam : lam ≠ 0) (htau : tau ≠ 0) :
    iteratedDeriv 4 (unitCellDet b lam tau) 0 ≠ 0 ↔ b ^ 2 ≠ 1 := by
  rw [unitCellDet_iteratedDeriv_four]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have htauC : (tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htau
  have h24 : (24 : ℂ) ≠ 0 := by norm_num
  have hfac : (24 : ℂ) * (lam : ℂ) ^ 2 * (tau : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h24 (pow_ne_zero 2 hlamC)) (pow_ne_zero 2 htauC)
  constructor
  · intro hne hb2
    apply hne
    have hb2C : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb2
    rw [hb2C, sub_self, mul_zero]
  · intro hb2 hzero
    have hsub : (1 : ℂ) - (b : ℂ) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hfac
    have hb2C : (b : ℂ) ^ 2 = 1 := (sub_eq_zero.mp hsub).symm
    have hb2R : ((b ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using hb2C
    exact hb2 (Complex.ofReal_injective hb2R)

/-- **Holomorphic Order-6 Vanishing (`b = 1`):**
At `b = 1` (`anisoExp 1 = Complex.exp`), `unitCellDet 1 lam tau` vanishes to order at least `6`
at `0`. -/
theorem unitCellDet_holomorphic_vanish_lt_six (lam tau : ℝ) :
    ∀ m : ℕ, m < 6 → iteratedDeriv m (unitCellDet 1 lam tau) 0 = 0 := by
  intro m hm
  rcases lt_or_ge m 4 with hm4 | hm4
  · exact unitCellDet_iteratedDeriv_eq_zero_lt_four 1 lam tau m hm4
  · interval_cases m
    · rw [unitCellDet_iteratedDeriv_four]; norm_num
    · rw [unitCellDet_iteratedDeriv_add_two 1 lam tau 3]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
      simp only [Complex.ofReal_one]
      ring_nf
      simp only [hI2, hI3]
      ring

/-- **Exact Order-6 Taylor Coefficient of the Holomorphic Unit-Cell Determinant (`b = 1`):**
`iteratedDeriv 6 (unitCellDet 1 lam tau) 0 = 60 * λ² * τ² * (λ² + τ²)` and
`iteratedDeriv 6 (unitCellDet 1 lam tau) 0 / 720 = (1 / 12) * λ² * τ² * (λ² + τ²)`. -/
theorem unitCellDet_holomorphic_iteratedDeriv_six (lam tau : ℝ) :
    iteratedDeriv 6 (unitCellDet 1 lam tau) 0 =
      60 * (lam : ℂ) ^ 2 * (tau : ℂ) ^ 2 * ((lam : ℂ) ^ 2 + (tau : ℂ) ^ 2) := by
  rw [unitCellDet_iteratedDeriv_add_two 1 lam tau 4]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  simp only [Complex.ofReal_one]
  ring_nf
  simp only [hI2, hI3, hI4]
  ring

theorem unitCellDet_holomorphic_taylor_coeff_six (lam tau : ℝ) :
    iteratedDeriv 6 (unitCellDet 1 lam tau) 0 / 720 =
      ((1 : ℂ) / 12) * (lam : ℂ) ^ 2 * (tau : ℂ) ^ 2 * ((lam : ℂ) ^ 2 + (tau : ℂ) ^ 2) := by
  rw [unitCellDet_holomorphic_iteratedDeriv_six]
  ring

/-- For nonzero real `λ, τ`, the holomorphic order-6 coefficient at `b = 1` is strictly nonzero
(since `λ² + τ² > 0` for real `λ, τ`). -/
theorem unitCellDet_holomorphic_iteratedDeriv_six_ne_zero {lam tau : ℝ}
    (hlam : lam ≠ 0) (htau : tau ≠ 0) :
    iteratedDeriv 6 (unitCellDet 1 lam tau) 0 ≠ 0 := by
  rw [unitCellDet_holomorphic_iteratedDeriv_six]
  have hsum_pos : (0 : ℝ) < lam ^ 2 + tau ^ 2 := by positivity
  have hsumC : ((lam : ℂ) ^ 2 + (tau : ℂ) ^ 2) ≠ 0 := by
    have : ((lam ^ 2 + tau ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_pos.ne'
    simpa using this
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hlam)))
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr htau)))
    hsumC

/-- Real-dilation version of the order-4 and order-6 dichotomy for the literal real-dilated
determinant `s : ℝ ↦ det (anisoBasis4 b i ((s : ℂ) * unitCellPts lam tau j))`. -/
theorem unitCellDetReal_dichotomy {lam tau : ℝ} (hlam : lam ≠ 0) (htau : tau ≠ 0) :
    (∀ m : ℕ, m < 6 →
      iteratedDeriv m
        (fun s : ℝ =>
          (Matrix.of fun i j : Fin 4 => anisoBasis4 1 i ((s : ℂ) * unitCellPts lam tau j)).det) 0 =
        0) ∧
    iteratedDeriv 6
      (fun s : ℝ =>
        (Matrix.of fun i j : Fin 4 => anisoBasis4 1 i ((s : ℂ) * unitCellPts lam tau j)).det) 0 /
        720 =
      ((1 : ℂ) / 12) * (lam : ℂ) ^ 2 * (tau : ℂ) ^ 2 * ((lam : ℂ) ^ 2 + (tau : ℂ) ^ 2) ∧
    (∀ b : ℝ, b ^ 2 ≠ 1 →
      (∀ m : ℕ, m < 4 →
        iteratedDeriv m
          (fun s : ℝ =>
            (Matrix.of fun i j : Fin 4 => anisoBasis4 b i ((s : ℂ) * unitCellPts lam tau j)).det)
          0 = 0) ∧
      iteratedDeriv 4
        (fun s : ℝ =>
          (Matrix.of fun i j : Fin 4 => anisoBasis4 b i ((s : ℂ) * unitCellPts lam tau j)).det) 0 /
          24 =
        (lam : ℂ) ^ 2 * (tau : ℂ) ^ 2 * (1 - (b : ℂ) ^ 2) ∧
      iteratedDeriv 4
        (fun s : ℝ =>
          (Matrix.of fun i j : Fin 4 => anisoBasis4 b i ((s : ℂ) * unitCellPts lam tau j)).det) 0 ≠
        0) := by
  have hreal_eq : ∀ b : ℝ,
      (fun s : ℝ =>
        (Matrix.of fun i j : Fin 4 => anisoBasis4 b i ((s : ℂ) * unitCellPts lam tau j)).det) =
      (fun s : ℝ => unitCellDet b lam tau (s : ℂ)) := fun b => by
    funext s; exact (unitCellDet_ofReal b lam tau s).symm
  refine ⟨fun m hm => ?_, ?_, fun b hb => ⟨fun m hm => ?_, ?_, ?_⟩⟩
  · rw [hreal_eq 1, iteratedDeriv_comp_ofReal (unitCellDet_differentiable 1 lam tau) m 0]
    exact unitCellDet_holomorphic_vanish_lt_six lam tau m hm
  · rw [hreal_eq 1, iteratedDeriv_comp_ofReal (unitCellDet_differentiable 1 lam tau) 6 0]
    exact unitCellDet_holomorphic_taylor_coeff_six lam tau
  · rw [hreal_eq b, iteratedDeriv_comp_ofReal (unitCellDet_differentiable b lam tau) m 0]
    exact unitCellDet_iteratedDeriv_eq_zero_lt_four b lam tau m hm
  · rw [hreal_eq b, iteratedDeriv_comp_ofReal (unitCellDet_differentiable b lam tau) 4 0]
    exact unitCellDet_taylor_coeff_four b lam tau
  · rw [hreal_eq b, iteratedDeriv_comp_ofReal (unitCellDet_differentiable b lam tau) 4 0]
    exact (unitCellDet_iteratedDeriv_four_ne_zero_iff hlam htau).mpr hb

/-- **Asymptotic Violation of Every Order-6 Schwarz Bound by Every Anisotropic Decoy (`b² ≠ 1`):**
Whenever `lam ≠ 0`, `tau ≠ 0`, and `b ^ 2 ≠ 1`, for every constant `C : ℝ` there exists `s₀ > 0`
such that `C * s ^ 6 < ‖unitCellDet b lam tau (s : ℂ)‖` for all `0 < s < s₀`. -/
theorem unitCellDet_violates_order6_schwarz_of_sq_ne_one {b lam tau : ℝ}
    (hlam : lam ≠ 0) (htau : tau ≠ 0) (hb : b ^ 2 ≠ 1) (C : ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      C * s ^ 6 < ‖unitCellDet b lam tau (s : ℂ)‖ := by
  have hΨ_an : AnalyticAt ℂ (unitCellDet b lam tau) 0 :=
    (unitCellDet_differentiable b lam tau).analyticAt 0
  obtain ⟨H, hH_an, hH_eq, hH_deriv⟩ :=
    PiTower.HolonomyPullbackEngine.analyticAt_eq_pow_mul_of_iteratedDeriv_eq_zero hΨ_an
      (unitCellDet_iteratedDeriv_eq_zero_lt_four b lam tau)
  have hH0_ne : H 0 ≠ 0 := by
    intro h0
    have hd4 : iteratedDeriv 4 (unitCellDet b lam tau) 0 = 0 := by
      rw [hH_deriv, h0, mul_zero]
    exact (unitCellDet_iteratedDeriv_four_ne_zero_iff hlam htau).mpr hb hd4
  have hc_pos : 0 < ‖H 0‖ := norm_pos_iff.mpr hH0_ne
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hH_an.continuousAt (‖H 0‖ / 2) (half_pos hc_pos)
  let K : ℝ := |C| + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith [abs_nonneg C]
  let s₀ : ℝ := min δ (Real.sqrt (‖H 0‖ / (2 * K)))
  have hs₀_pos : 0 < s₀ := lt_min hδ_pos (Real.sqrt_pos.mpr (div_pos hc_pos (by positivity)))
  refine ⟨s₀, hs₀_pos, fun s hs_pos hs_lt => ?_⟩
  have hs_lt_δ : s < δ := lt_of_lt_of_le hs_lt (min_le_left _ _)
  have hs_lt_sq : s < Real.sqrt (‖H 0‖ / (2 * K)) := lt_of_lt_of_le hs_lt (min_le_right _ _)
  have hdist : dist (s : ℂ) 0 < δ := by
    simpa [dist_zero_right, Complex.norm_real, abs_of_pos hs_pos] using hs_lt_δ
  have hH_close : ‖H (s : ℂ) - H 0‖ < ‖H 0‖ / 2 := by
    simpa [dist_eq_norm] using hδ hdist
  have hH_lb : ‖H 0‖ / 2 < ‖H (s : ℂ)‖ := by
    have htri := norm_sub_norm_le (H 0) (H (s : ℂ))
    rw [norm_sub_rev] at htri
    linarith
  have hs_sq_lt : s ^ 2 < ‖H 0‖ / (2 * K) := by
    have hnonneg : 0 ≤ ‖H 0‖ / (2 * K) := (div_pos hc_pos (by positivity)).le
    have h := pow_lt_pow_left₀ hs_lt_sq hs_pos.le (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hnonneg] at h
  have hCs2_lt : C * s ^ 2 < ‖H 0‖ / 2 := by
    have hKs2 : K * s ^ 2 < ‖H 0‖ / 2 := by
      have hmul := mul_lt_mul_of_pos_left hs_sq_lt hK_pos
      have hsimp : K * (‖H 0‖ / (2 * K)) = ‖H 0‖ / 2 := by
        field_simp [hK_pos.ne']
      linarith
    have hC_le : C ≤ K := by dsimp only [K]; linarith [le_abs_self C]
    have h1 : C * s ^ 2 ≤ K * s ^ 2 := mul_le_mul_of_nonneg_right hC_le (sq_nonneg s)
    linarith
  have hnorm_Ψ : ‖unitCellDet b lam tau (s : ℂ)‖ = s ^ 4 * ‖H (s : ℂ)‖ := by
    rw [hH_eq (s : ℂ), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
  rw [hnorm_Ψ]
  have hs4_pos : 0 < s ^ 4 := pow_pos hs_pos 4
  calc C * s ^ 6 = s ^ 4 * (C * s ^ 2) := by ring
    _ < s ^ 4 * (‖H 0‖ / 2) := mul_lt_mul_of_pos_left hCs2_lt hs4_pos
    _ < s ^ 4 * ‖H (s : ℂ)‖ := mul_lt_mul_of_pos_left hH_lb hs4_pos

/-- **Decoy-Base Separation Corollary (`t ≠ π` vs. `t = π`):**
For every positive real decoy base `t > 0` with `t ≠ Real.pi` (in particular every fourth
super-root `t_N ∈ (3, 4)` with `t_N ≠ π`), setting `b = Real.pi / t` yields `b ^ 2 ≠ 1`, so
`unitCellDet (Real.pi / t) lam tau` has nonzero order-4 derivative and breaks every order-6
Schwarz bound near `0`. -/
theorem unitCellDet_decoy_order4_vs_pi_order6 {t lam tau : ℝ}
    (ht_pos : 0 < t) (ht_ne_pi : t ≠ Real.pi) (hlam : lam ≠ 0) (htau : tau ≠ 0) :
    iteratedDeriv 4 (unitCellDet (Real.pi / t) lam tau) 0 ≠ 0 ∧
      (∀ C : ℝ, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
        C * s ^ 6 < ‖unitCellDet (Real.pi / t) lam tau (s : ℂ)‖) := by
  have hb_pos : 0 < Real.pi / t := div_pos Real.pi_pos ht_pos
  have hb_ne1 : Real.pi / t ≠ 1 := by
    intro h
    exact ht_ne_pi ((div_eq_one_iff_eq ht_pos.ne').mp h).symm
  have hb_sq : (Real.pi / t) ^ 2 ≠ 1 := by
    intro h
    have hfac : (Real.pi / t - 1) * (Real.pi / t + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hb_ne1 (sub_eq_zero.mp h1)
    · linarith
  exact ⟨(unitCellDet_iteratedDeriv_four_ne_zero_iff hlam htau).mpr hb_sq,
    fun C => unitCellDet_violates_order6_schwarz_of_sq_ne_one hlam htau hb_sq C⟩

/-- **Real-Only Contrast Theorem:**
On the 4 real points `![0, λ, 2λ, 3λ]`, `realFourDet b lam s` is completely independent of `b`
and equals `λ² s² (exp(λ s) - 1)⁴ exp(λ s)`. -/
theorem realFourDet_closed_form (b lam : ℝ) (s : ℂ) :
    realFourDet b lam s =
      (lam : ℂ) ^ 2 * s ^ 2 * (Complex.exp ((lam : ℂ) * s) - 1) ^ 4 *
        Complex.exp ((lam : ℂ) * s) := by
  have hl0 : anisoLin b (realFourPts lam 0) = 0 := by simp [anisoLin, realFourPts]
  have hl1 : anisoLin b (realFourPts lam 1) = (lam : ℂ) := by simp [anisoLin, realFourPts]
  have hl2 : anisoLin b (realFourPts lam 2) = 2 * (lam : ℂ) := by
    simp [anisoLin, realFourPts]
  have hl3 : anisoLin b (realFourPts lam 3) = 3 * (lam : ℂ) := by
    simp [anisoLin, realFourPts]
  unfold realFourDet dilatedAnisoDet4
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove_zero, Fin.isValue, pow_zero, pow_one, one_mul, neg_one_sq]
  simp only [show (Fin.succAbove (1 : Fin 4) (0 : Fin 3) : Fin 4) = 0 by decide,
    show (Fin.succAbove (1 : Fin 4) (1 : Fin 3) : Fin 4) = 2 by decide,
    show (Fin.succAbove (1 : Fin 4) (2 : Fin 3) : Fin 4) = 3 by decide,
    show (Fin.succAbove (2 : Fin 4) (0 : Fin 3) : Fin 4) = 0 by decide,
    show (Fin.succAbove (2 : Fin 4) (1 : Fin 3) : Fin 4) = 1 by decide,
    show (Fin.succAbove (2 : Fin 4) (2 : Fin 3) : Fin 4) = 3 by decide,
    show (Fin.succAbove (3 : Fin 4) (0 : Fin 3) : Fin 4) = 0 by decide,
    show (Fin.succAbove (3 : Fin 4) (1 : Fin 3) : Fin 4) = 1 by decide,
    show (Fin.succAbove (3 : Fin 4) (2 : Fin 3) : Fin 4) = 2 by decide,
    show (Fin.succ (2 : Fin 3) : Fin 4) = 3 by decide,
    show (3 : Fin 4).val = 3 by decide,
    hl0, hl1, hl2, hl3]
  simp only [realFourPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, Complex.exp_zero,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  set u : ℂ := Complex.exp ((lam : ℂ) * s)
  have hu1 : Complex.exp (s * (lam : ℂ)) = u := by dsimp only [u]; congr 1; ring
  have hu2 : Complex.exp (s * (2 * (lam : ℂ))) = u ^ 2 := by
    dsimp only [u]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hu3 : Complex.exp (s * (3 * (lam : ℂ))) = u ^ 3 := by
    dsimp only [u]; rw [pow_three, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hu1, hu2, hu3]
  ring

theorem realFourDet_indep_of_b (b₁ b₂ lam : ℝ) (s : ℂ) :
    realFourDet b₁ lam s = realFourDet b₂ lam s := by
  rw [realFourDet_closed_form, realFourDet_closed_form]

/-- Helper for `s ↦ c * s ^ 2 * (exp (α * s) - 1) ^ 4 * exp (α * s)`: vanishes for `m < 6` and
has `6`-th derivative `720 * c * α ^ 4` at `0`. -/
private theorem iteratedDeriv_sq_exp_sub_one_pow_four (c α : ℂ) :
    (∀ m : ℕ, m < 6 →
      iteratedDeriv m (fun s : ℂ => c * s ^ 2 * (Complex.exp (α * s) - 1) ^ 4 * Complex.exp (α * s))
        0 = 0) ∧
    iteratedDeriv 6 (fun s : ℂ => c * s ^ 2 * (Complex.exp (α * s) - 1) ^ 4 * Complex.exp (α * s))
        0 = 720 * c * α ^ 4 := by
  let G : ℂ → ℂ := fun s =>
    c * Complex.exp ((5 * α) * s) + (-4 * c) * Complex.exp ((4 * α) * s) +
      (6 * c) * Complex.exp ((3 * α) * s) + (-4 * c) * Complex.exp ((2 * α) * s) +
      c * Complex.exp (α * s)
  have hfun :
      (fun s : ℂ => c * s ^ 2 * (Complex.exp (α * s) - 1) ^ 4 * Complex.exp (α * s)) =
        fun s : ℂ => s ^ 2 * G s := by
    funext s
    dsimp only [G]
    set u : ℂ := Complex.exp (α * s)
    have h2 : Complex.exp ((2 * α) * s) = u ^ 2 := by
      dsimp only [u]; rw [sq, ← Complex.exp_add]; congr 1; ring
    have h3 : Complex.exp ((3 * α) * s) = u ^ 3 := by
      dsimp only [u]; rw [pow_three, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have h4 : Complex.exp ((4 * α) * s) = u ^ 4 := by
      dsimp only [u]
      have : u ^ 4 = u * u * u * u := by ring
      rw [this, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have h5 : Complex.exp ((5 * α) * s) = u ^ 5 := by
      dsimp only [u]
      have : u ^ 5 = u * u * u * u * u := by ring
      rw [this, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    rw [h2, h3, h4, h5]
    ring
  have hG_diff : Differentiable ℂ G := by dsimp only [G]; fun_prop
  have hG_an : AnalyticAt ℂ G 0 := hG_diff.analyticAt 0
  have hG_deriv : ∀ k : ℕ,
      iteratedDeriv k G 0 =
        c * (5 * α) ^ k + (-4 * c) * (4 * α) ^ k + (6 * c) * (3 * α) ^ k +
          (-4 * c) * (2 * α) ^ k + c * α ^ k := by
    intro k
    have hcd : ∀ d β : ℂ, ContDiffAt ℂ k (fun s : ℂ => d * Complex.exp (β * s)) 0 := fun d β => by
      have hd : Differentiable ℂ (fun s : ℂ => d * Complex.exp (β * s)) := by fun_prop
      exact (hd.contDiff.contDiffAt).of_le le_top
    dsimp only [G]
    rw [iteratedDeriv_fun_add ((((hcd _ _).add (hcd _ _)).add (hcd _ _)).add (hcd _ _)) (hcd _ _),
      iteratedDeriv_fun_add (((hcd _ _).add (hcd _ _)).add (hcd _ _)) (hcd _ _),
      iteratedDeriv_fun_add ((hcd _ _).add (hcd _ _)) (hcd _ _),
      iteratedDeriv_fun_add (hcd _ _) (hcd _ _)]
    simp only [iteratedDeriv_const_mul_cexp_zero]
  rw [hfun]
  refine ⟨fun m hm => ?_, ?_⟩
  · interval_cases m
    · exact iteratedDeriv_pow_mul_eq_zero_of_lt hG_an (by decide)
    · exact iteratedDeriv_pow_mul_eq_zero_of_lt hG_an (by decide)
    · rw [iteratedDeriv_sq_mul_zero hG_an 0, hG_deriv 0]; ring
    · rw [iteratedDeriv_sq_mul_zero hG_an 1, hG_deriv 1]; ring
    · rw [iteratedDeriv_sq_mul_zero hG_an 2, hG_deriv 2]; ring
    · rw [iteratedDeriv_sq_mul_zero hG_an 3, hG_deriv 3]; ring
  · rw [iteratedDeriv_sq_mul_zero hG_an 4, hG_deriv 4]
    ring

/-- On 4 real points, `realFourDet b lam` vanishes to order `6` for EVERY `b : ℝ` (including
every anisotropic decoy `b ≠ ±1`), with exact 6th Taylor coefficient `λ⁶`. -/
theorem realFourDet_vanish_order_six (b lam : ℝ) :
    (∀ m : ℕ, m < 6 → iteratedDeriv m (realFourDet b lam) 0 = 0) ∧
    iteratedDeriv 6 (realFourDet b lam) 0 / 720 = (lam : ℂ) ^ 6 := by
  have hfun : realFourDet b lam =
      fun s => (lam : ℂ) ^ 2 * s ^ 2 * (Complex.exp ((lam : ℂ) * s) - 1) ^ 4 *
        Complex.exp ((lam : ℂ) * s) := by
    funext s; exact realFourDet_closed_form b lam s
  rw [hfun]
  obtain ⟨hvan, h6⟩ := iteratedDeriv_sq_exp_sub_one_pow_four ((lam : ℂ) ^ 2) (lam : ℂ)
  refine ⟨hvan, ?_⟩
  rw [h6]
  ring

/-- **Imaginary-Only Contrast Theorem:**
On 4 purely imaginary points `![0, iτ, 2iτ, 3iτ]`, `imagFourDet b tau` ALSO vanishes to order `6`
for EVERY `b : ℝ`, with exact 6th Taylor coefficient `-b⁴ τ⁶`. -/
theorem imagFourDet_closed_form (b tau : ℝ) (s : ℂ) :
    imagFourDet b tau s =
      (-(tau : ℂ) ^ 2) * s ^ 2 * (Complex.exp ((Complex.I * (b : ℂ) * (tau : ℂ)) * s) - 1) ^ 4 *
        Complex.exp ((Complex.I * (b : ℂ) * (tau : ℂ)) * s) := by
  have hl0 : anisoLin b (imagFourPts tau 0) = 0 := by simp [anisoLin, imagFourPts]
  have hl1 : anisoLin b (imagFourPts tau 1) = Complex.I * (b : ℂ) * (tau : ℂ) := by
    simp [anisoLin, imagFourPts]
  have hl2 : anisoLin b (imagFourPts tau 2) = 2 * (Complex.I * (b : ℂ) * (tau : ℂ)) := by
    simp [anisoLin, imagFourPts]; ring
  have hl3 : anisoLin b (imagFourPts tau 3) = 3 * (Complex.I * (b : ℂ) * (tau : ℂ)) := by
    simp [anisoLin, imagFourPts]; ring
  unfold imagFourDet dilatedAnisoDet4
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove_zero, Fin.isValue, pow_zero, pow_one, one_mul, neg_one_sq]
  simp only [show (Fin.succAbove (1 : Fin 4) (0 : Fin 3) : Fin 4) = 0 by decide,
    show (Fin.succAbove (1 : Fin 4) (1 : Fin 3) : Fin 4) = 2 by decide,
    show (Fin.succAbove (1 : Fin 4) (2 : Fin 3) : Fin 4) = 3 by decide,
    show (Fin.succAbove (2 : Fin 4) (0 : Fin 3) : Fin 4) = 0 by decide,
    show (Fin.succAbove (2 : Fin 4) (1 : Fin 3) : Fin 4) = 1 by decide,
    show (Fin.succAbove (2 : Fin 4) (2 : Fin 3) : Fin 4) = 3 by decide,
    show (Fin.succAbove (3 : Fin 4) (0 : Fin 3) : Fin 4) = 0 by decide,
    show (Fin.succAbove (3 : Fin 4) (1 : Fin 3) : Fin 4) = 1 by decide,
    show (Fin.succAbove (3 : Fin 4) (2 : Fin 3) : Fin 4) = 2 by decide,
    show (Fin.succ (2 : Fin 3) : Fin 4) = 3 by decide,
    show (3 : Fin 4).val = 3 by decide,
    hl0, hl1, hl2, hl3]
  simp only [imagFourPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, Complex.exp_zero,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  set v : ℂ := Complex.exp ((Complex.I * (b : ℂ) * (tau : ℂ)) * s)
  have hv1 : Complex.exp (s * (Complex.I * (b : ℂ) * (tau : ℂ))) = v := by
    dsimp only [v]; congr 1; ring
  have hv2 : Complex.exp (s * (2 * (Complex.I * (b : ℂ) * (tau : ℂ)))) = v ^ 2 := by
    dsimp only [v]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hv3 : Complex.exp (s * (3 * (Complex.I * (b : ℂ) * (tau : ℂ)))) = v ^ 3 := by
    dsimp only [v]; rw [pow_three, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hv1, hv2, hv3]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI2]
  ring

theorem imagFourDet_vanish_order_six (b tau : ℝ) :
    (∀ m : ℕ, m < 6 → iteratedDeriv m (imagFourDet b tau) 0 = 0) ∧
    iteratedDeriv 6 (imagFourDet b tau) 0 / 720 = -((b : ℂ) ^ 4 * (tau : ℂ) ^ 6) := by
  have hfun : imagFourDet b tau =
      fun s => (-(tau : ℂ) ^ 2) * s ^ 2 *
        (Complex.exp ((Complex.I * (b : ℂ) * (tau : ℂ)) * s) - 1) ^ 4 *
        Complex.exp ((Complex.I * (b : ℂ) * (tau : ℂ)) * s) := by
    funext s; exact imagFourDet_closed_form b tau s
  rw [hfun]
  obtain ⟨hvan, h6⟩ :=
    iteratedDeriv_sq_exp_sub_one_pow_four (-(tau : ℂ) ^ 2) (Complex.I * (b : ℂ) * (tau : ℂ))
  refine ⟨hvan, ?_⟩
  rw [h6]
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  ring_nf
  simp only [hI4]
  ring

/-- **`3 × 3` Triangle Cauchy–Riemann Determinant Theorem:**
On `{0, λ, iτ}` with `(1, z, E_b)`, `triangleDet b lam tau s = s * (λ exp(i b τ s) - λ - i τ exp(λ s) + i τ)`
vanishes to order `≥ 2` and has exact 2nd derivative `2 * i * λ * τ * (b - 1)`, which vanishes
(for `λ, τ ≠ 0`) if and only if `b = 1` (distinguishing holomorphy even from conjugation `b = -1`). -/
theorem triangleDet_closed_form (b lam tau : ℝ) (s : ℂ) :
    triangleDet b lam tau s =
      s * ((lam : ℂ) * Complex.exp ((Complex.I * (b : ℂ) * (tau : ℂ)) * s) +
        (-(Complex.I * (tau : ℂ))) * Complex.exp ((lam : ℂ) * s) +
        (Complex.I * (tau : ℂ) - (lam : ℂ))) := by
  have hl0 : anisoLin b (trianglePts lam tau 0) = 0 := by simp [anisoLin, trianglePts]
  have hl1 : anisoLin b (trianglePts lam tau 1) = (lam : ℂ) := by simp [anisoLin, trianglePts]
  have hl2 : anisoLin b (trianglePts lam tau 2) = Complex.I * (b : ℂ) * (tau : ℂ) := by
    simp [anisoLin, trianglePts]
  unfold triangleDet dilatedAnisoDet3
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, hl0, hl1, hl2]
  simp only [trianglePts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, Complex.exp_zero]
  have h1 : s * (lam : ℂ) = (lam : ℂ) * s := mul_comm _ _
  have h2 : s * (Complex.I * (b : ℂ) * (tau : ℂ)) = (Complex.I * (b : ℂ) * (tau : ℂ)) * s :=
    mul_comm _ _
  rw [h1, h2]
  ring

theorem triangleDet_order_two (b lam tau : ℝ) :
    iteratedDeriv 0 (triangleDet b lam tau) 0 = 0 ∧
    iteratedDeriv 1 (triangleDet b lam tau) 0 = 0 ∧
    iteratedDeriv 2 (triangleDet b lam tau) 0 =
      2 * Complex.I * (lam : ℂ) * (tau : ℂ) * ((b : ℂ) - 1) := by
  let G : ℂ → ℂ := fun s =>
    (lam : ℂ) * Complex.exp ((Complex.I * (b : ℂ) * (tau : ℂ)) * s) +
      (-(Complex.I * (tau : ℂ))) * Complex.exp ((lam : ℂ) * s) +
      (Complex.I * (tau : ℂ) - (lam : ℂ))
  have hfun : triangleDet b lam tau = fun s => s * G s := by
    funext s; exact triangleDet_closed_form b lam tau s
  have hG_an : AnalyticAt ℂ G 0 := by
    have hd : Differentiable ℂ G := by dsimp only [G]; fun_prop
    exact hd.analyticAt 0
  have hcd : ∀ (k : ℕ) (c α : ℂ), ContDiffAt ℂ k (fun s : ℂ => c * Complex.exp (α * s)) 0 :=
    fun k c α => by
      have hd : Differentiable ℂ (fun s : ℂ => c * Complex.exp (α * s)) := by fun_prop
      exact (hd.contDiff.contDiffAt).of_le le_top
  rw [hfun]
  refine ⟨by simp, ?_, ?_⟩
  · rw [iteratedDeriv_id_mul_zero hG_an 0]
    simp only [G, iteratedDeriv_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  · rw [iteratedDeriv_id_mul_zero hG_an 1]
    have hG1 : iteratedDeriv 1 G 0 =
        (lam : ℂ) * (Complex.I * (b : ℂ) * (tau : ℂ)) + (-(Complex.I * (tau : ℂ))) * (lam : ℂ) := by
      dsimp only [G]
      rw [iteratedDeriv_fun_add ((hcd 1 _ _).add (hcd 1 _ _)) contDiffAt_const,
        iteratedDeriv_fun_add (hcd 1 _ _) (hcd 1 _ _),
        iteratedDeriv_const_mul_cexp_zero, iteratedDeriv_const_mul_cexp_zero,
        iteratedDeriv_const]
      simp
    rw [hG1]
    ring

theorem triangleDet_iteratedDeriv_two_eq_zero_iff {b lam tau : ℝ}
    (hlam : lam ≠ 0) (htau : tau ≠ 0) :
    iteratedDeriv 2 (triangleDet b lam tau) 0 = 0 ↔ b = 1 := by
  rw [(triangleDet_order_two b lam tau).2.2]
  have hfac : 2 * Complex.I * (lam : ℂ) * (tau : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hlam)) (Complex.ofReal_ne_zero.mpr htau)
  constructor
  · intro h
    have hb1 : (b : ℂ) - 1 = 0 := (mul_eq_zero.mp h).resolve_left hfac
    have hb1C : (b : ℂ) = ((1 : ℝ) : ℂ) := by simpa using sub_eq_zero.mp hb1
    exact Complex.ofReal_injective hb1C
  · rintro rfl
    simp

/-! ## Section 3: `1 × 5` Free-Tower No-Grid Theorem (`Gemini #6` & Theorem 3.1 / Corollary 3.2) -/

/-- The 5 free-tower generators in `MvPolynomial (Fin 4) ℂ` (`X 0 = p`, `X 1 = l`, `X 2 = w₂`,
`X 3 = w₃`): `![I * p, l, p * l, w₂ * l, w₃ * l]`. -/
noncomputable def freeTowerGen : Fin 5 → MvPolynomial (Fin 4) ℂ :=
  ![MvPolynomial.C Complex.I * MvPolynomial.X 0,
    MvPolynomial.X 1,
    MvPolynomial.X 0 * MvPolynomial.X 1,
    MvPolynomial.X 2 * MvPolynomial.X 1,
    MvPolynomial.X 3 * MvPolynomial.X 1]

/-- The 5-dimensional `ℚ`-subspace `V = span_ℚ {I * p, l, p * l, w₂ * l, w₃ * l}` in
`MvPolynomial (Fin 4) ℂ`. -/
noncomputable def freeTowerSubspace : Submodule ℚ (MvPolynomial (Fin 4) ℂ) :=
  Submodule.span ℚ (Set.range freeTowerGen)

/-- Explicit rational-coordinate parametrization of elements of `freeTowerSubspace`:
`freeTowerVec q a = q • (I * X 0) + (a 0 + a 1 * X 0 + a 2 * X 2 + a 3 * X 3) * X 1`. -/
noncomputable def freeTowerVec (q : ℚ) (a : Fin 4 → ℚ) : MvPolynomial (Fin 4) ℂ :=
  (q : ℚ) • freeTowerGen 0 + (a 0 : ℚ) • freeTowerGen 1 + (a 1 : ℚ) • freeTowerGen 2 +
    (a 2 : ℚ) • freeTowerGen 3 + (a 3 : ℚ) • freeTowerGen 4

/-- Every element of `freeTowerSubspace` admits rational coordinates `(q, a)`. -/
private theorem exists_freeTowerVec_of_mem {v : MvPolynomial (Fin 4) ℂ}
    (hv : v ∈ freeTowerSubspace) :
    ∃ (q : ℚ) (a : Fin 4 → ℚ), v = freeTowerVec q a := by
  rw [freeTowerSubspace, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  refine ⟨c 0, ![c 1, c 2, c 3, c 4], ?_⟩
  simp only [freeTowerVec, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three]

/-- Elementary Symmetric-Tensor Rank-1 Lemma (char ≠ 2, zero UFD machinery):
if `a, b, c, d : Fin n → ℚ` satisfy `∀ i j, a i * d j + a j * d i = b i * c j + b j * c i`,
then either the two rows `(a, b)` and `(c, d)` are `ℚ`-linearly dependent OR the two columns
`(a, c)` and `(b, d)` are `ℚ`-linearly dependent. -/
theorem symmetric_tensor_rank_one_lemma {n : ℕ} (a b c d : Fin n → ℚ)
    (h : ∀ i j : Fin n, a i * d j + a j * d i = b i * c j + b j * c i) :
    (∃ r : Fin 2 → ℚ, r ≠ 0 ∧ (∀ k, r 0 * a k + r 1 * c k = 0) ∧
      (∀ k, r 0 * b k + r 1 * d k = 0)) ∨
    (∃ s : Fin 2 → ℚ, s ≠ 0 ∧ (∀ k, s 0 * a k + s 1 * b k = 0) ∧
      (∀ k, s 0 * c k + s 1 * d k = 0)) := by
  have hzero_pair : ∀ (u v : Fin n → ℚ),
      (∀ i j, u i * v j + u j * v i = 0) → (∀ k, u k = 0) ∨ (∀ k, v k = 0) := by
    intro u v huv
    by_cases hu : ∀ k, u k = 0
    · exact Or.inl hu
    · right
      push Not at hu
      obtain ⟨i, hui⟩ := hu
      have hvi : v i = 0 := by
        have hii := huv i i
        have hmul : u i * v i = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hui
      intro j
      by_contra hvj
      have huj : u j = 0 := by
        have hjj := huv j j
        have hmul : u j * v j = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_right hvj
      have hij := huv i j
      rw [huj, hvi, zero_mul, add_zero] at hij
      exact (mul_ne_zero hui hvj) hij
  by_cases ha : ∀ k, a k = 0
  · have hbc : ∀ i j, b i * c j + b j * c i = 0 := fun i j => by
      have hij := h i j
      rw [ha i, ha j, zero_mul, zero_mul, add_zero] at hij
      exact hij.symm
    rcases hzero_pair b c hbc with hb | hc
    · left
      refine ⟨![1, 0], fun h0 => by simpa using congrFun h0 0, fun k => ?_, fun k => ?_⟩
      · simp [ha k]
      · simp [hb k]
    · right
      refine ⟨![1, 0], fun h0 => by simpa using congrFun h0 0, fun k => ?_, fun k => ?_⟩
      · simp [ha k]
      · simp [hc k]
  · push Not at ha
    obtain ⟨i₀, hai₀⟩ := ha
    let β : ℚ := b i₀ / a i₀
    let γ : ℚ := c i₀ / a i₀
    let b' : Fin n → ℚ := fun k => b k - β * a k
    let c' : Fin n → ℚ := fun k => c k - γ * a k
    let d' : Fin n → ℚ := fun k => d k - β * c k - γ * b k + β * γ * a k
    have hb'0 : b' i₀ = 0 := by
      dsimp only [b', β]; field_simp [hai₀]; ring
    have hc'0 : c' i₀ = 0 := by
      dsimp only [c', γ]; field_simp [hai₀]; ring
    have hshift : ∀ i j, a i * d' j + a j * d' i = b' i * c' j + b' j * c' i := by
      intro i j
      have hij := h i j
      dsimp only [b', c', d']
      linear_combination hij
    have hd'0 : d' i₀ = 0 := by
      have h00 := hshift i₀ i₀
      rw [hb'0, hc'0] at h00
      have hmul : a i₀ * d' i₀ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hai₀
    have hd'_all : ∀ j, d' j = 0 := by
      intro j
      have h0j := hshift i₀ j
      rw [hb'0, hc'0, hd'0] at h0j
      have hmul : a i₀ * d' j = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hai₀
    have hb'c' : ∀ i j, b' i * c' j + b' j * c' i = 0 := fun i j => by
      have hij := hshift i j
      rw [hd'_all i, hd'_all j] at hij
      linarith
    rcases hzero_pair b' c' hb'c' with hb' | hc'
    · right
      refine ⟨![-β, 1], fun h0 => by simpa using congrFun h0 1, fun k => ?_, fun k => ?_⟩
      · have hk := hb' k; dsimp only [b'] at hk; simp; linarith
      · have hk := hb' k; have hdk := hd'_all k; dsimp only [b', d'] at hk hdk
        simp; linear_combination hdk + γ * hk
    · left
      refine ⟨![-γ, 1], fun h0 => by simpa using congrFun h0 1, fun k => ?_, fun k => ?_⟩
      · have hk := hc' k; dsimp only [c'] at hk; simp; linarith
      · have hk := hc' k; have hdk := hd'_all k; dsimp only [c', d'] at hk hdk
        simp; linear_combination hdk + β * hk

/-- Key coefficient-extraction lemma for the product of two `freeTowerVec` elements:
given `M i j = freeTowerVec (q i j) (A i j)` (`i, j : Fin 2`), `M.det = 0` forces:
1. `q.det = 0`,
2. `q 0 0 • A 1 1 + q 1 1 • A 0 0 - q 0 1 • A 1 0 - q 1 0 • A 0 1 = 0`, and
3. `∀ k l : Fin 4, A 0 0 k * A 1 1 l + A 0 0 l * A 1 1 k = A 0 1 k * A 1 0 l + A 0 1 l * A 1 0 k`. -/
private theorem freeTower_det_eq_zero_coords
    (q : Matrix (Fin 2) (Fin 2) ℚ) (A : Matrix (Fin 2) (Fin 2) (Fin 4 → ℚ))
    (hdet : (Matrix.of fun i j : Fin 2 => freeTowerVec (q i j) (A i j)).det = 0) :
    q.det = 0 ∧
    (∀ k : Fin 4, q 0 0 * A 1 1 k + q 1 1 * A 0 0 k - q 0 1 * A 1 0 k - q 1 0 * A 0 1 k = 0) ∧
    (∀ k l : Fin 4,
      A 0 0 k * A 1 1 l + A 0 0 l * A 1 1 k = A 0 1 k * A 1 0 l + A 0 1 l * A 1 0 k) := by
  -- Evaluate `M.det = 0` at arbitrary real tuples `(p, l, w₂, w₃)` by polynomial identity.
  let evalR : ℝ → ℝ → ℝ → ℝ → ℂ := fun p l w2 w3 =>
    MvPolynomial.aeval ![((p : ℝ) : ℂ), ((l : ℝ) : ℂ), ((w2 : ℝ) : ℂ), ((w3 : ℝ) : ℂ)]
      (Matrix.of fun i j : Fin 2 => freeTowerVec (q i j) (A i j)).det
  have heval0 : ∀ p l w2 w3 : ℝ, evalR p l w2 w3 = 0 := fun p l w2 w3 => by
    dsimp only [evalR]; rw [hdet, map_zero]
  let aff : Matrix (Fin 2) (Fin 2) (ℝ → ℝ → ℝ → ℝ) := fun i j p w2 w3 =>
    (A i j 0 : ℝ) + (A i j 1 : ℝ) * p + (A i j 2 : ℝ) * w2 + (A i j 3 : ℝ) * w3
  have heval_form : ∀ p l w2 w3 : ℝ,
      evalR p l w2 w3 =
        ((-(q.det : ℝ) * p ^ 2 +
            l ^ 2 * (aff 0 0 p w2 w3 * aff 1 1 p w2 w3 - aff 0 1 p w2 w3 * aff 1 0 p w2 w3) : ℝ) :
          ℂ) +
          Complex.I *
            ((p * l * ((q 0 0 : ℝ) * aff 1 1 p w2 w3 + (q 1 1 : ℝ) * aff 0 0 p w2 w3 -
              (q 0 1 : ℝ) * aff 1 0 p w2 w3 - (q 1 0 : ℝ) * aff 0 1 p w2 w3) : ℝ) : ℂ) := by
    intro p l w2 w3
    have hvec : ∀ i j : Fin 2,
        MvPolynomial.aeval ![((p : ℝ) : ℂ), ((l : ℝ) : ℂ), ((w2 : ℝ) : ℂ), ((w3 : ℝ) : ℂ)]
          (freeTowerVec (q i j) (A i j)) =
          Complex.I * (((q i j : ℝ) * p : ℝ) : ℂ) +
            ((l * aff i j p w2 w3 : ℝ) : ℂ) := by
      intro i j
      simp only [freeTowerVec, freeTowerGen, aff, map_add, map_mul, Algebra.smul_def,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three,
        Matrix.cons_val_four]
      have hrat : ∀ r : ℚ, (algebraMap ℚ (MvPolynomial (Fin 4) ℂ) r) = MvPolynomial.C (r : ℂ) :=
        fun _ => rfl
      have hid : ∀ z : ℂ, algebraMap ℂ ℂ z = z := fun _ => rfl
      simp only [hrat, MvPolynomial.aeval_C, hid]
      push_cast
      ring
    dsimp only [evalR]
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, map_sub, map_mul, hvec]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    ring_nf
    simp only [hI2]
    ring
  have hre0 : ∀ p l w2 w3 : ℝ,
      -(q.det : ℝ) * p ^ 2 +
        l ^ 2 * (aff 0 0 p w2 w3 * aff 1 1 p w2 w3 - aff 0 1 p w2 w3 * aff 1 0 p w2 w3) = 0 := by
    intro p l w2 w3
    have h := congrArg Complex.re (heval0 p l w2 w3)
    rw [heval_form p l w2 w3, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h
    linarith
  have him0 : ∀ p l w2 w3 : ℝ,
      p * l * ((q 0 0 : ℝ) * aff 1 1 p w2 w3 + (q 1 1 : ℝ) * aff 0 0 p w2 w3 -
        (q 0 1 : ℝ) * aff 1 0 p w2 w3 - (q 1 0 : ℝ) * aff 0 1 p w2 w3) = 0 := by
    intro p l w2 w3
    have h := congrArg Complex.im (heval0 p l w2 w3)
    rw [heval_form p l w2 w3, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at h
    linarith
  -- (1) Set `p = 1, l = 0` in `hre0` to get `q.det = 0`.
  have hqdet : q.det = 0 := by
    have h := hre0 1 0 0 0
    have hR : (q.det : ℝ) = 0 := by linarith
    exact Rat.cast_eq_zero.mp hR
  -- (2) Set `l = 1` in `him0`: linear function of `(p, w2, w3)` vanishes for all `p ≠ 0`, hence
  -- all 4 coefficients vanish.
  have hlin0 : ∀ p w2 w3 : ℝ, p ≠ 0 →
      (q 0 0 : ℝ) * aff 1 1 p w2 w3 + (q 1 1 : ℝ) * aff 0 0 p w2 w3 -
        (q 0 1 : ℝ) * aff 1 0 p w2 w3 - (q 1 0 : ℝ) * aff 0 1 p w2 w3 = 0 := by
    intro p w2 w3 hp
    have h := him0 p 1 w2 w3
    rw [mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left hp
  have heq1 : ∀ k : Fin 4,
      q 0 0 * A 1 1 k + q 1 1 * A 0 0 k - q 0 1 * A 1 0 k - q 1 0 * A 0 1 k = 0 := by
    let c : Fin 4 → ℝ := fun k =>
      (q 0 0 : ℝ) * (A 1 1 k : ℝ) + (q 1 1 : ℝ) * (A 0 0 k : ℝ) -
        (q 0 1 : ℝ) * (A 1 0 k : ℝ) - (q 1 0 : ℝ) * (A 0 1 k : ℝ)
    have hc_eval : ∀ p w2 w3 : ℝ, p ≠ 0 → c 0 + c 1 * p + c 2 * w2 + c 3 * w3 = 0 := by
      intro p w2 w3 hp
      have h := hlin0 p w2 w3 hp
      dsimp only [c, aff] at h ⊢
      linarith
    have h100 := hc_eval 1 0 0 one_ne_zero
    have h200 := hc_eval 2 0 0 (by norm_num)
    have h110 := hc_eval 1 1 0 one_ne_zero
    have h101 := hc_eval 1 0 1 one_ne_zero
    have hc1 : c 1 = 0 := by linarith
    have hc0 : c 0 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    have hc3 : c 3 = 0 := by linarith
    intro k
    have hck : c k = 0 := by
      fin_cases k
      · exact hc0
      · exact hc1
      · exact hc2
      · exact hc3
    have hcast : ((q 0 0 * A 1 1 k + q 1 1 * A 0 0 k - q 0 1 * A 1 0 k - q 1 0 * A 0 1 k : ℚ) : ℝ) = 0 := by
      push_cast; exact hck
    exact Rat.cast_eq_zero.mp hcast
  -- (3) Set `l = 1` in `hre0` with `q.det = 0`: quadratic form `aff 0 0 * aff 1 1 - aff 0 1 * aff 1 0 = 0`
  -- identically in `(p, w2, w3)`, and homogenizing via `t • (p, w2, w3)` gives the bilinear identity.
  have hquad0 : ∀ p w2 w3 : ℝ,
      aff 0 0 p w2 w3 * aff 1 1 p w2 w3 - aff 0 1 p w2 w3 * aff 1 0 p w2 w3 = 0 := by
    intro p w2 w3
    have h := hre0 p 1 w2 w3
    rw [hqdet, Rat.cast_zero] at h
    linarith
  have hhom : ∀ x : Fin 4 → ℝ,
      (∑ k : Fin 4, (A 0 0 k : ℝ) * x k) * (∑ k : Fin 4, (A 1 1 k : ℝ) * x k) -
        (∑ k : Fin 4, (A 0 1 k : ℝ) * x k) * (∑ k : Fin 4, (A 1 0 k : ℝ) * x k) = 0 := by
    intro x
    let Q_x : ℝ → ℝ := fun t =>
      ((A 0 0 0 : ℝ) * t + (A 0 0 1 : ℝ) * x 1 + (A 0 0 2 : ℝ) * x 2 + (A 0 0 3 : ℝ) * x 3) *
        ((A 1 1 0 : ℝ) * t + (A 1 1 1 : ℝ) * x 1 + (A 1 1 2 : ℝ) * x 2 + (A 1 1 3 : ℝ) * x 3) -
      ((A 0 1 0 : ℝ) * t + (A 0 1 1 : ℝ) * x 1 + (A 0 1 2 : ℝ) * x 2 + (A 0 1 3 : ℝ) * x 3) *
        ((A 1 0 0 : ℝ) * t + (A 1 0 1 : ℝ) * x 1 + (A 1 0 2 : ℝ) * x 2 + (A 1 0 3 : ℝ) * x 3)
    have hQ_ne : ∀ t : ℝ, t ≠ 0 → Q_x t = 0 := by
      intro t ht
      have h := hquad0 (x 1 / t) (x 2 / t) (x 3 / t)
      have hmul : t ^ 2 * (aff 0 0 (x 1 / t) (x 2 / t) (x 3 / t) * aff 1 1 (x 1 / t) (x 2 / t) (x 3 / t) -
          aff 0 1 (x 1 / t) (x 2 / t) (x 3 / t) * aff 1 0 (x 1 / t) (x 2 / t) (x 3 / t)) = 0 := by
        rw [h, mul_zero]
      have hsimp : t ^ 2 * (aff 0 0 (x 1 / t) (x 2 / t) (x 3 / t) * aff 1 1 (x 1 / t) (x 2 / t) (x 3 / t) -
          aff 0 1 (x 1 / t) (x 2 / t) (x 3 / t) * aff 1 0 (x 1 / t) (x 2 / t) (x 3 / t)) = Q_x t := by
        dsimp only [Q_x, aff]
        field_simp [ht]
      linarith
    have hQ0 : Q_x 0 = 0 := by
      have h1 := hQ_ne 1 one_ne_zero
      have h2 := hQ_ne 2 (by norm_num)
      have hm1 := hQ_ne (-1) (by norm_num)
      -- `Q_x` is a quadratic polynomial `c2 t^2 + c1 t + c0`, so `Q_x(1) = Q_x(-1) = Q_x(2) = 0 ⇒ Q_x(0) = 0`.
      dsimp only [Q_x] at h1 h2 hm1 ⊢
      linarith
    have hQx0 : Q_x (x 0) = 0 := by
      by_cases hx0 : x 0 = 0
      · rw [hx0]; exact hQ0
      · exact hQ_ne (x 0) hx0
    simpa only [Q_x, Fin.sum_univ_four] using hQx0
  have heq2 : ∀ k l : Fin 4,
      A 0 0 k * A 1 1 l + A 0 0 l * A 1 1 k = A 0 1 k * A 1 0 l + A 0 1 l * A 1 0 k := by
    intro k l
    let e : Fin 4 → Fin 4 → ℝ := fun i j => if i = j then 1 else 0
    have hsum_e : ∀ (M0 : Fin 4 → ℚ) (i : Fin 4), ∑ m : Fin 4, (M0 m : ℝ) * e i m = (M0 i : ℝ) := by
      intro M0 i
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro m _ hm; simp [e, hm.symm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hk := hhom (e k)
    have hl := hhom (e l)
    have hkl := hhom (fun m => e k m + e l m)
    have hsum_add : ∀ (M0 : Fin 4 → ℚ),
        ∑ m : Fin 4, (M0 m : ℝ) * (e k m + e l m) = (M0 k : ℝ) + (M0 l : ℝ) := by
      intro M0
      simp_rw [mul_add, Finset.sum_add_distrib, hsum_e]
    simp_rw [hsum_e] at hk hl
    simp_rw [hsum_add] at hkl
    have hR : (A 0 0 k : ℝ) * (A 1 1 l : ℝ) + (A 0 0 l : ℝ) * (A 1 1 k : ℝ) =
        (A 0 1 k : ℝ) * (A 1 0 l : ℝ) + (A 0 1 l : ℝ) * (A 1 0 k : ℝ) := by
      linarith
    have hQ : ((A 0 0 k * A 1 1 l + A 0 0 l * A 1 1 k : ℚ) : ℝ) =
        ((A 0 1 k * A 1 0 l + A 0 1 l * A 1 0 k : ℚ) : ℝ) := by
      push_cast; exact hR
    exact Rat.cast_injective hQ
  exact ⟨hqdet, heq1, heq2⟩

/-- Helper: if a `2 × 2` rational matrix `q` has `q.det = 0` and `q ≠ 0`, then `q i j = u i * v j`
for nonzero `u, v : Fin 2 → ℚ`. -/
private theorem rank_one_factor_fin2 {q : Matrix (Fin 2) (Fin 2) ℚ}
    (hq_det : q.det = 0) (hq_ne : ∃ i j : Fin 2, q i j ≠ 0) :
    ∃ u v : Fin 2 → ℚ, u ≠ 0 ∧ v ≠ 0 ∧ ∀ i j : Fin 2, q i j = u i * v j := by
  obtain ⟨i₀, j₀, hne⟩ := hq_ne
  let u : Fin 2 → ℚ := fun i => q i j₀
  let v : Fin 2 → ℚ := fun j => q i₀ j / q i₀ j₀
  have hu : u ≠ 0 := fun h => hne (congrFun h i₀)
  have hv : v ≠ 0 := fun h => by
    have h0 := congrFun h j₀
    dsimp only [v] at h0
    rw [div_self hne] at h0
    exact one_ne_zero h0
  refine ⟨u, v, hu, hv, fun i j => ?_⟩
  rw [Matrix.det_fin_two] at hq_det
  dsimp only [u, v]
  fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hq_det hne ⊢; field_simp [hne]; first | done | linarith)

/-- **Theorem 3.1 (`1 × 5` Free-Tower No-Grid Determinant Theorem):**
Let `M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ)` have all entries in `freeTowerSubspace`.
If the rows of `M` are `ℚ`-linearly independent and the columns of `M` are `ℚ`-linearly
independent, then `M.det ≠ 0`. -/
theorem free_tower_matrix_det_ne_zero (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ))
    (hmem : ∀ i j : Fin 2, M i j ∈ freeTowerSubspace)
    (hrows : LinearIndependent ℚ (fun i : Fin 2 => M i))
    (hcols : LinearIndependent ℚ (fun j : Fin 2 => Mᵀ j)) :
    M.det ≠ 0 := by
  intro hdet
  have hcoords : ∀ i j : Fin 2, ∃ (q : ℚ) (a : Fin 4 → ℚ), M i j = freeTowerVec q a :=
    fun i j => exists_freeTowerVec_of_mem (hmem i j)
  choose q A hM_eq using hcoords
  have hM_mat : M = Matrix.of fun i j : Fin 2 => freeTowerVec (q i j) (A i j) :=
    Matrix.ext fun i j => hM_eq i j
  rw [hM_mat] at hdet
  obtain ⟨hq_det, heq1, heq2⟩ := freeTower_det_eq_zero_coords q A hdet
  -- Helper: a nonzero rational row relation `(r 0, r 1)` annihilating both `q` and `A` contradicts `hrows`.
  have hrow_contra : ∀ r : Fin 2 → ℚ, r ≠ 0 →
      (∀ j : Fin 2, r 0 * q 0 j + r 1 * q 1 j = 0) →
      (∀ (j : Fin 2) (k : Fin 4), r 0 * A 0 j k + r 1 * A 1 j k = 0) → False := by
    intro r hr_ne hrq hrA
    rw [Fintype.linearIndependent_iff] at hrows
    apply hr_ne
    funext i
    refine hrows r ?_ i
    funext j
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hM_eq]
    have hlin : ∀ (q0 q1 : ℚ) (a0 a1 : Fin 4 → ℚ),
        r 0 * q0 + r 1 * q1 = 0 →
        (∀ k : Fin 4, r 0 * a0 k + r 1 * a1 k = 0) →
        r 0 • freeTowerVec q0 a0 + r 1 • freeTowerVec q1 a1 = 0 := by
      intro q0 q1 a0 a1 hq01 ha01
      unfold freeTowerVec
      simp only [smul_add, smul_smul]
      have hcomb :
          (r 0 * q0) • freeTowerGen 0 + (r 0 * a0 0) • freeTowerGen 1 +
              (r 0 * a0 1) • freeTowerGen 2 + (r 0 * a0 2) • freeTowerGen 3 +
              (r 0 * a0 3) • freeTowerGen 4 +
            ((r 1 * q1) • freeTowerGen 0 + (r 1 * a1 0) • freeTowerGen 1 +
              (r 1 * a1 1) • freeTowerGen 2 + (r 1 * a1 2) • freeTowerGen 3 +
              (r 1 * a1 3) • freeTowerGen 4) =
          (r 0 * q0 + r 1 * q1) • freeTowerGen 0 +
            (r 0 * a0 0 + r 1 * a1 0) • freeTowerGen 1 +
            (r 0 * a0 1 + r 1 * a1 1) • freeTowerGen 2 +
            (r 0 * a0 2 + r 1 * a1 2) • freeTowerGen 3 +
            (r 0 * a0 3 + r 1 * a1 3) • freeTowerGen 4 := by
        simp only [add_smul]; abel
      rw [hcomb, hq01, ha01 0, ha01 1, ha01 2, ha01 3]
      simp
    exact hlin (q 0 j) (q 1 j) (A 0 j) (A 1 j) (hrq j) (hrA j)
  -- Symmetric column contradiction helper.
  have hcol_contra : ∀ c : Fin 2 → ℚ, c ≠ 0 →
      (∀ i : Fin 2, c 0 * q i 0 + c 1 * q i 1 = 0) →
      (∀ (i : Fin 2) (k : Fin 4), c 0 * A i 0 k + c 1 * A i 1 k = 0) → False := by
    intro c hc_ne hcq hcA
    rw [Fintype.linearIndependent_iff] at hcols
    apply hc_ne
    funext j
    refine hcols c ?_ j
    funext i
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.transpose_apply,
      hM_eq]
    have hlin : ∀ (q0 q1 : ℚ) (a0 a1 : Fin 4 → ℚ),
        c 0 * q0 + c 1 * q1 = 0 →
        (∀ k : Fin 4, c 0 * a0 k + c 1 * a1 k = 0) →
        c 0 • freeTowerVec q0 a0 + c 1 • freeTowerVec q1 a1 = 0 := by
      intro q0 q1 a0 a1 hq01 ha01
      unfold freeTowerVec
      simp only [smul_add, smul_smul]
      have hcomb :
          (c 0 * q0) • freeTowerGen 0 + (c 0 * a0 0) • freeTowerGen 1 +
              (c 0 * a0 1) • freeTowerGen 2 + (c 0 * a0 2) • freeTowerGen 3 +
              (c 0 * a0 3) • freeTowerGen 4 +
            ((c 1 * q1) • freeTowerGen 0 + (c 1 * a1 0) • freeTowerGen 1 +
              (c 1 * a1 1) • freeTowerGen 2 + (c 1 * a1 2) • freeTowerGen 3 +
              (c 1 * a1 3) • freeTowerGen 4) =
          (c 0 * q0 + c 1 * q1) • freeTowerGen 0 +
            (c 0 * a0 0 + c 1 * a1 0) • freeTowerGen 1 +
            (c 0 * a0 1 + c 1 * a1 1) • freeTowerGen 2 +
            (c 0 * a0 2 + c 1 * a1 2) • freeTowerGen 3 +
            (c 0 * a0 3 + c 1 * a1 3) • freeTowerGen 4 := by
        simp only [add_smul]; abel
      rw [hcomb, hq01, ha01 0, ha01 1, ha01 2, ha01 3]
      simp
    exact hlin (q i 0) (q i 1) (A i 0) (A i 1) (hcq i) (hcA i)
  -- Apply Symmetric-Tensor Rank-1 Lemma to `A`.
  have hsym := symmetric_tensor_rank_one_lemma (A 0 0) (A 0 1) (A 1 0) (A 1 1) heq2
  by_cases hq_zero : ∀ i j : Fin 2, q i j = 0
  · rcases hsym with ⟨ρ, hρ_ne, hρ0, hρ1⟩ | ⟨γ, hγ_ne, hγ0, hγ1⟩
    · refine hrow_contra ρ hρ_ne (fun j => by simp [hq_zero]) (fun j k => ?_)
      fin_cases j
      · exact hρ0 k
      · exact hρ1 k
    · refine hcol_contra γ hγ_ne (fun i => by simp [hq_zero]) (fun i k => ?_)
      fin_cases i
      · exact hγ0 k
      · exact hγ1 k
  · -- Case `q ≠ 0`: factor `q i j = u i * v j` and define orthogonal `r = ![-u 1, u 0]`, `c = ![-v 1, v 0]`.
    push Not at hq_zero
    obtain ⟨u, v, hu_ne, hv_ne, hq_uv⟩ := rank_one_factor_fin2 hq_det hq_zero
    let r : Fin 2 → ℚ := ![-u 1, u 0]
    let c : Fin 2 → ℚ := ![-v 1, v 0]
    have hr_ne : r ≠ 0 := by
      intro h0
      apply hu_ne
      funext i
      fin_cases i
      · exact congrFun h0 1
      · have h1 := congrFun h0 0; simp [r] at h1; exact h1
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hv_ne
      funext j
      fin_cases j
      · exact congrFun h0 1
      · have h1 := congrFun h0 0; simp [c] at h1; exact h1
    have hrq : ∀ j : Fin 2, r 0 * q 0 j + r 1 * q 1 j = 0 := fun j => by
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, hq_uv]; ring
    have hcq : ∀ i : Fin 2, c 0 * q i 0 + c 1 * q i 1 = 0 := fun i => by
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, hq_uv]; ring
    have hrAc : ∀ k : Fin 4,
        r 0 * (c 0 * A 0 0 k + c 1 * A 0 1 k) + r 1 * (c 0 * A 1 0 k + c 1 * A 1 1 k) = 0 := by
      intro k
      have hk := heq1 k
      simp only [r, c, Matrix.cons_val_zero, Matrix.cons_val_one, hq_uv] at hk ⊢
      linarith
    rcases hsym with ⟨ρ, hρ_ne, hρ0, hρ1⟩ | ⟨γ, hγ_ne, hγ0, hγ1⟩
    · -- `ρᵀ A = 0`. Compare `ρ` and `r`.
      by_cases hdet_ρr : ρ 0 * r 1 - ρ 1 * r 0 = 0
      · -- `r` is proportional to `ρ`, so `rᵀ A = 0` as well; together with `rᵀ q = 0` ⇒ row dep.
        refine hrow_contra r hr_ne hrq (fun j k => ?_)
        have hρj : ρ 0 * A 0 j k + ρ 1 * A 1 j k = 0 := by
          fin_cases j; exact hρ0 k; exact hρ1 k
        by_cases hρ0_ne : ρ 0 ≠ 0
        · have h1 : ρ 0 * (r 0 * A 0 j k + r 1 * A 1 j k) = 0 := by
            linear_combination r 0 * hρj + A 1 j k * hdet_ρr
          exact (mul_eq_zero.mp h1).resolve_left hρ0_ne
        · push Not at hρ0_ne
          have hρ1_ne : ρ 1 ≠ 0 := fun h1 => hρ_ne (by funext i; fin_cases i <;> assumption)
          have h1 : ρ 1 * (r 0 * A 0 j k + r 1 * A 1 j k) = 0 := by
            linear_combination r 1 * hρj - A 0 j k * hdet_ρr
          exact (mul_eq_zero.mp h1).resolve_left hρ1_ne
      · -- `{ρ, r}` is a basis of `ℚ²`; since both annihilate `A c`, we get `A c = 0` ⇒ col dep.
        refine hcol_contra c hc_ne hcq (fun i k => ?_)
        have hρAc : ρ 0 * (c 0 * A 0 0 k + c 1 * A 0 1 k) +
            ρ 1 * (c 0 * A 1 0 k + c 1 * A 1 1 k) = 0 := by
          linear_combination c 0 * hρ0 k + c 1 * hρ1 k
        have hrAc' := hrAc k
        fin_cases i
        · have hmul : (ρ 0 * r 1 - ρ 1 * r 0) * (c 0 * A 0 0 k + c 1 * A 0 1 k) = 0 := by
            linear_combination r 1 * hρAc - ρ 1 * hrAc'
          exact (mul_eq_zero.mp hmul).resolve_left hdet_ρr
        · have hmul : (ρ 0 * r 1 - ρ 1 * r 0) * (c 0 * A 1 0 k + c 1 * A 1 1 k) = 0 := by
            linear_combination ρ 0 * hrAc' - r 0 * hρAc
          exact (mul_eq_zero.mp hmul).resolve_left hdet_ρr
    · -- `A γ = 0`. Symmetrically compare `γ` and `c`.
      by_cases hdet_γc : γ 0 * c 1 - γ 1 * c 0 = 0
      · refine hcol_contra c hc_ne hcq (fun i k => ?_)
        have hγi : γ 0 * A i 0 k + γ 1 * A i 1 k = 0 := by
          fin_cases i; exact hγ0 k; exact hγ1 k
        by_cases hγ0_ne : γ 0 ≠ 0
        · have h1 : γ 0 * (c 0 * A i 0 k + c 1 * A i 1 k) = 0 := by
            linear_combination c 0 * hγi + A i 1 k * hdet_γc
          exact (mul_eq_zero.mp h1).resolve_left hγ0_ne
        · push Not at hγ0_ne
          have hγ1_ne : γ 1 ≠ 0 := fun h1 => hγ_ne (by funext j; fin_cases j <;> assumption)
          have h1 : γ 1 * (c 0 * A i 0 k + c 1 * A i 1 k) = 0 := by
            linear_combination c 1 * hγi - A i 0 k * hdet_γc
          exact (mul_eq_zero.mp h1).resolve_left hγ1_ne
      · refine hrow_contra r hr_ne hrq (fun j k => ?_)
        have hrAγ : γ 0 * (r 0 * A 0 0 k + r 1 * A 1 0 k) +
            γ 1 * (r 0 * A 0 1 k + r 1 * A 1 1 k) = 0 := by
          linear_combination r 0 * hγ0 k + r 1 * hγ1 k
        have hrAc' : c 0 * (r 0 * A 0 0 k + r 1 * A 1 0 k) +
            c 1 * (r 0 * A 0 1 k + r 1 * A 1 1 k) = 0 := by
          linear_combination hrAc k
        fin_cases j
        · have hmul : (γ 0 * c 1 - γ 1 * c 0) * (r 0 * A 0 0 k + r 1 * A 1 0 k) = 0 := by
            linear_combination c 1 * hrAγ - γ 1 * hrAc'
          exact (mul_eq_zero.mp hmul).resolve_left hdet_γc
        · have hmul : (γ 0 * c 1 - γ 1 * c 0) * (r 0 * A 0 1 k + r 1 * A 1 1 k) = 0 := by
            linear_combination γ 0 * hrAc' - c 0 * hrAγ
          exact (mul_eq_zero.mp hmul).resolve_left hdet_γc

/-- Contrapositive of Theorem 3.1: if `M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ)` has
entries in `freeTowerSubspace` and `M.det = 0`, then either the rows of `M` or the columns of `M`
are `ℚ`-linearly dependent. -/
theorem free_tower_det_eq_zero_imp_dep (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ))
    (hmem : ∀ i j : Fin 2, M i j ∈ freeTowerSubspace) (hdet : M.det = 0) :
    ¬ LinearIndependent ℚ (fun i : Fin 2 => M i) ∨
      ¬ LinearIndependent ℚ (fun j : Fin 2 => Mᵀ j) := by
  by_contra h
  push Not at h
  exact free_tower_matrix_det_ne_zero M hmem h.1 h.2 hdet

/-- **`1 × 5` Free-Tower No-Grid Theorem (Product-Grid Form):**
In the free tower ring `MvPolynomial (Fin 4) ℂ`, if `x, y : Fin 2 → MvPolynomial (Fin 4) ℂ`
satisfy `∀ i j, x i * y j ∈ freeTowerSubspace`, then either `x` is `ℚ`-linearly dependent OR
`y` is `ℚ`-linearly dependent. -/
theorem no_product_grid_in_free_tower_subspace
    (x y : Fin 2 → MvPolynomial (Fin 4) ℂ)
    (hgrid : ∀ i j : Fin 2, x i * y j ∈ freeTowerSubspace) :
    ¬ LinearIndependent ℚ x ∨ ¬ LinearIndependent ℚ y := by
  by_contra h
  push Not at h
  obtain ⟨hx, hy⟩ := h
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ) := Matrix.of fun i j => x i * y j
  have hM_det : M.det = 0 := by
    rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply]; ring
  have hrows : LinearIndependent ℚ (fun i : Fin 2 => M i) := by
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro g hg
    have hy0 : y 0 ≠ 0 := hy.ne_zero 0
    have h0 : (∑ i : Fin 2, g i • x i) * y 0 = 0 := by
      have hcol0 := congrFun hg 0
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, M,
        Matrix.of_apply] at hcol0 ⊢
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      exact hcol0
    exact hx g ((mul_eq_zero.mp h0).resolve_right hy0)
  have hcols : LinearIndependent ℚ (fun j : Fin 2 => Mᵀ j) := by
    rw [Fintype.linearIndependent_iff] at hy ⊢
    intro g hg
    have hx0 : x 0 ≠ 0 := hx.ne_zero 0
    have h0 : x 0 * (∑ j : Fin 2, g j • y j) = 0 := by
      have hrow0 := congrFun hg 0
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        Matrix.transpose_apply, M, Matrix.of_apply] at hrow0 ⊢
      rw [mul_add, mul_smul_comm, mul_smul_comm]
      exact hrow0
    exact hy g ((mul_eq_zero.mp h0).resolve_left hx0)
  exact free_tower_matrix_det_ne_zero M hgrid hrows hcols hM_det

/-- **Corollary 3.2 (No `2 × 2` Product Grid Inside `coupledTowerLogs Real.pi` Unless
`trdeg ℚ(π, log π, ^2 π, ^3 π) ≤ 3`):**
If `x, y : Fin 2 → ℂ` are each `ℚ`-linearly independent and all four products `x i * y j` lie
in `Submodule.span ℚ (Set.range (CoupledComplexTowerRank4.coupledTowerLogs Real.pi))`, then
`![Real.pi, Real.log Real.pi, tetration Real.pi 2, tetration Real.pi 3]` is algebraically
dependent over `ℚ` and the transcendence degree of `ℚ(π, log π, ^2 π, ^3 π)` is at most `3`. -/
theorem product_grid_in_coupled_pi_tower_implies_algDep
    (x y : Fin 2 → ℂ) (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hgrid : ∀ i j : Fin 2,
      x i * y j ∈
        Submodule.span ℚ (Set.range (PiTower.CoupledComplexTowerRank4.coupledTowerLogs Real.pi))) :
    ¬ AlgebraicIndependent ℚ
      ![Real.pi, Real.log Real.pi, tetration Real.pi 2, tetration Real.pi 3] := by
  let valR : Fin 4 → ℝ :=
    ![Real.pi, Real.log Real.pi, tetration Real.pi 2, tetration Real.pi 3]
  let valC : Fin 4 → ℂ := fun k => ((valR k : ℝ) : ℂ)
  have hgen_eval : ∀ r : Fin 5,
      MvPolynomial.aeval valC (freeTowerGen r) =
        PiTower.CoupledComplexTowerRank4.coupledTowerLogs Real.pi r := by
    intro r
    fin_cases r
    · simp [freeTowerGen, valC, valR, PiTower.CoupledComplexTowerRank4.coupledTowerLogs]
    · simp [freeTowerGen, valC, valR, PiTower.CoupledComplexTowerRank4.coupledTowerLogs]
    · simp [freeTowerGen, valC, valR, PiTower.CoupledComplexTowerRank4.coupledTowerLogs]
    · simp [freeTowerGen, valC, valR, PiTower.CoupledComplexTowerRank4.coupledTowerLogs]
    · simp [freeTowerGen, valC, valR, PiTower.CoupledComplexTowerRank4.coupledTowerLogs]
  have haeval_rat_smul : ∀ (r : ℚ) (p : MvPolynomial (Fin 4) ℂ),
      MvPolynomial.aeval valC (r • p) = r • MvPolynomial.aeval valC p := by
    intro r p
    rw [Algebra.smul_def, map_mul, Rat.smul_def]
    congr 1
    change MvPolynomial.aeval valC (MvPolynomial.C (r : ℂ)) = (r : ℂ)
    simp
  -- Lift each `x i * y j` to `M i j ∈ freeTowerSubspace` with `aeval valC (M i j) = x i * y j`.
  have hlift : ∀ i j : Fin 2, ∃ (q : ℚ) (a : Fin 4 → ℚ),
      MvPolynomial.aeval valC (freeTowerVec q a) = x i * y j := by
    intro i j
    have hij := hgrid i j
    rw [Submodule.mem_span_range_iff_exists_fun] at hij
    obtain ⟨c, hc⟩ := hij
    refine ⟨c 0, ![c 1, c 2, c 3, c 4], ?_⟩
    simp only [freeTowerVec, map_add, haeval_rat_smul, hgen_eval, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_three]
    simpa [Fin.sum_univ_five, add_assoc] using hc
  choose q A hlift_eq using hlift
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ) :=
    Matrix.of fun i j => freeTowerVec (q i j) (A i j)
  have hM_mem : ∀ i j : Fin 2, M i j ∈ freeTowerSubspace := fun i j => by
    dsimp only [M, Matrix.of_apply, freeTowerVec]
    have hm : ∀ r : Fin 5, freeTowerGen r ∈ freeTowerSubspace := fun r =>
      Submodule.subset_span ⟨r, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1)))
      (Submodule.smul_mem _ _ (hm 2))) (Submodule.smul_mem _ _ (hm 3)))
      (Submodule.smul_mem _ _ (hm 4))
  have hM_rows : LinearIndependent ℚ (fun i : Fin 2 => M i) := by
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro g hg
    have hy0 : y 0 ≠ 0 := hy.ne_zero 0
    have hcol0 := congrFun hg 0
    have hev := congrArg (MvPolynomial.aeval valC) hcol0
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, map_add,
      haeval_rat_smul, map_zero, M, Matrix.of_apply, hlift_eq] at hev
    have hmul : (∑ i : Fin 2, g i • x i) * y 0 = 0 := by
      simp only [Fin.sum_univ_two, add_mul, smul_mul_assoc]
      exact hev
    exact hx g ((mul_eq_zero.mp hmul).resolve_right hy0)
  have hM_cols : LinearIndependent ℚ (fun j : Fin 2 => Mᵀ j) := by
    rw [Fintype.linearIndependent_iff] at hy ⊢
    intro g hg
    have hx0 : x 0 ≠ 0 := hx.ne_zero 0
    have hrow0 := congrFun hg 0
    have hev := congrArg (MvPolynomial.aeval valC) hrow0
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      Matrix.transpose_apply, map_add, haeval_rat_smul, map_zero, M, Matrix.of_apply,
      hlift_eq] at hev
    have hmul : x 0 * (∑ j : Fin 2, g j • y j) = 0 := by
      simp only [Fin.sum_univ_two, mul_add, mul_smul_comm]
      exact hev
    exact hy g ((mul_eq_zero.mp hmul).resolve_left hx0)
  have hdet_ne : M.det ≠ 0 := free_tower_matrix_det_ne_zero M hM_mem hM_rows hM_cols
  -- Split `M = (I * X 0) * q + X 1 * P_Q` over `MvPolynomial (Fin 4) ℚ` to extract real/imag
  -- rational polynomials whose common zero is `valR`.
  let P_Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℚ) := fun i j =>
    (MvPolynomial.C (A i j 0) + MvPolynomial.C (A i j 1) * MvPolynomial.X 0 +
      MvPolynomial.C (A i j 2) * MvPolynomial.X 2 +
      MvPolynomial.C (A i j 3) * MvPolynomial.X 3) * MvPolynomial.X 1
  let Q_Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℚ) := fun i j =>
    MvPolynomial.C (q i j) * MvPolynomial.X 0
  let RePoly : MvPolynomial (Fin 4) ℚ := P_Q.det - Q_Q.det
  let ImPoly : MvPolynomial (Fin 4) ℚ :=
    Q_Q 0 0 * P_Q 1 1 + P_Q 0 0 * Q_Q 1 1 - Q_Q 0 1 * P_Q 1 0 - P_Q 0 1 * Q_Q 1 0
  have hM_split : M.det =
      MvPolynomial.map (algebraMap ℚ ℂ) RePoly +
        MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℚ ℂ) ImPoly := by
    have hent : ∀ i j : Fin 2,
        M i j = MvPolynomial.map (algebraMap ℚ ℂ) (P_Q i j) +
          MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℚ ℂ) (Q_Q i j) := by
      intro i j
      simp only [M, Matrix.of_apply, freeTowerVec, freeTowerGen, P_Q, Q_Q, map_add, map_mul,
        MvPolynomial.map_C, MvPolynomial.map_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three,
        Matrix.cons_val_four, Algebra.smul_def]
      have hrat : ∀ r : ℚ, algebraMap ℚ (MvPolynomial (Fin 4) ℂ) r = MvPolynomial.C (r : ℂ) :=
        fun _ => rfl
      simp only [hrat, eq_ratCast]
      ring
    rw [Matrix.det_fin_two]
    simp only [RePoly, ImPoly, Matrix.det_fin_two, map_sub, map_add, map_mul, hent]
    have hCI2 : (MvPolynomial.C Complex.I : MvPolynomial (Fin 4) ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    ring_nf
    simp only [hCI2]
    ring
  have hdet_eval : MvPolynomial.aeval valC M.det = 0 := by
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul]
    simp only [M, Matrix.of_apply, hlift_eq]
    ring
  have haeval_map : ∀ p : MvPolynomial (Fin 4) ℚ,
      MvPolynomial.aeval valC (MvPolynomial.map (algebraMap ℚ ℂ) p) =
        ((MvPolynomial.aeval valR p : ℝ) : ℂ) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
      change (a : ℂ) = ((a : ℝ) : ℂ)
      push_cast; rfl
    | add f g ihf ihg =>
      rw [map_add, map_add, map_add, ihf, ihg, Complex.ofReal_add]
    | mul_X f i ih =>
      rw [map_mul, map_mul, map_mul, ih, MvPolynomial.map_X, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, Complex.ofReal_mul]
  rw [hM_split, map_add, map_mul, MvPolynomial.aeval_C, haeval_map, haeval_map] at hdet_eval
  have hRe0 : MvPolynomial.aeval valR RePoly = 0 := by
    have h := congrArg Complex.re hdet_eval
    simpa using h
  have hIm0 : MvPolynomial.aeval valR ImPoly = 0 := by
    have h := congrArg Complex.im hdet_eval
    simpa using h
  intro hind
  have hRe_zero : RePoly = 0 := (algebraicIndependent_iff.mp hind) RePoly hRe0
  have hIm_zero : ImPoly = 0 := (algebraicIndependent_iff.mp hind) ImPoly hIm0
  apply hdet_ne
  rw [hM_split, hRe_zero, hIm_zero, map_zero, mul_zero, add_zero]

/-- Transcendence-degree form of Corollary 3.2: any `2 × 2` product grid inside
`span_ℚ(coupledTowerLogs Real.pi)` forces `trdeg_ℚ ℚ(π, log π, ^2 π, ^3 π) ≤ 3`. -/
theorem product_grid_in_coupled_pi_tower_implies_trdeg_le_three
    (x y : Fin 2 → ℂ) (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hgrid : ∀ i j : Fin 2,
      x i * y j ∈
        Submodule.span ℚ (Set.range (PiTower.CoupledComplexTowerRank4.coupledTowerLogs Real.pi))) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range
            ![(Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ),
              ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)])) ≤
      (3 : Cardinal) := by
  let v4 : Fin 4 → ℂ :=
    ![(Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ),
      ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)]
  have hnot_ind_R := product_grid_in_coupled_pi_tower_implies_algDep x y hx hy hgrid
  have hnot_ind_C : ¬ AlgebraicIndependent ℚ v4 := by
    intro hindC
    have hv4_eq :
        v4 = fun i : Fin 4 =>
          ((![Real.pi, Real.log Real.pi, tetration Real.pi 2, tetration Real.pi 3] i : ℝ) : ℂ) := by
      ext i; fin_cases i <;> rfl
    rw [hv4_eq] at hindC
    exact hnot_ind_R (PiTower.algIndep_real_of_ofReal hindC)
  have hlt4 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range v4)) < (4 : Cardinal) :=
    lt_of_not_ge fun hge =>
      hnot_ind_C (PiTower.algIndep_of_card_le_trdeg_adjoin v4 (by simpa using hge))
  have hfin : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range v4)) < Cardinal.aleph0 :=
    lt_trans hlt4 (Cardinal.natCast_lt_aleph0)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  rw [hn] at hlt4 ⊢
  have hlt4_nat : n < 4 := by exact_mod_cast hlt4
  exact_mod_cast (by omega : n ≤ 3)

/-! ## Section 4: Unconditional Rank-2 Non-Trivial Tower & `π`-Free Coupled Six-Exponentials (`Gemini #9`) -/

/-- **Unconditional Rank-2 Non-Trivial Tower Theorem (General Non-Integer Base `t > 1`):**
For every non-integer real `t > 1`, the 3-element set `{t, t ^ t, t ^ (t ^ t)}` spans a
`ℚ`-subspace of `ℝ` of dimension at least `2`. -/
theorem finrank_nontrivial_tower_ge_two {t : ℝ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) :
    2 ≤ Module.finrank ℚ (Submodule.span ℚ ({t, t ^ t, t ^ (t ^ t)} : Set ℝ)) := by
  let S1 : Submodule ℚ ℝ := Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)
  let S3 : Submodule ℚ ℝ := Submodule.span ℚ ({t, t ^ t, t ^ (t ^ t)} : Set ℝ)
  let S4 : Submodule ℚ ℝ :=
    Submodule.span ℚ
      ({1, t, PiTower.FrozenRound4.tetration t 2,
        PiTower.FrozenRound4.tetration t 3} : Set ℝ)
  have hdim4 : 3 ≤ Module.finrank ℚ S4 :=
    PiTower.CauchyRiemannAndDim3.dim_span_superroot_ge_three ht1 ht_nonint
  have hspan_le : S4 ≤ S1 ⊔ S3 := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inl rfl))
    · refine Submodule.mem_sup_right (Submodule.subset_span (Or.inr (Or.inl ?_)))
      rw [← PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4, tetration_two]
    · refine Submodule.mem_sup_right (Submodule.subset_span (Or.inr (Or.inr ?_)))
      rw [← PiTower.CoupledComplexTowerRank4.tetration_eq_frozenRound4, tetration_three]
      exact Set.mem_singleton _
  have _ : FiniteDimensional ℚ S1 :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_singleton _)
  have _ : FiniteDimensional ℚ S3 :=
    FiniteDimensional.span_of_finite ℚ (((Set.finite_singleton _).insert _).insert _)
  have hmono : Module.finrank ℚ S4 ≤ Module.finrank ℚ ↥(S1 ⊔ S3) :=
    Submodule.finrank_mono hspan_le
  have hsup : Module.finrank ℚ ↥(S1 ⊔ S3) ≤ Module.finrank ℚ S1 + Module.finrank ℚ S3 :=
    Submodule.finrank_add_le_finrank_add_finrank S1 S3
  have h1 : Module.finrank ℚ S1 ≤ 1 := by
    simpa [S1] using finrank_span_le_card ({(1 : ℝ)} : Set ℝ)
  change 2 ≤ Module.finrank ℚ S3
  omega

/-- Specialization of `finrank_nontrivial_tower_ge_two` to every transcendental real `t > 1`
(`Gemini #9(1)`). -/
theorem finrank_nontrivial_tower_ge_two_of_transcendental {t : ℝ} (ht1 : 1 < t)
    (ht_trans : Transcendental ℚ t) :
    2 ≤ Module.finrank ℚ (Submodule.span ℚ ({t, t ^ t, t ^ (t ^ t)} : Set ℝ)) := by
  refine finrank_nontrivial_tower_ge_two ht1 ?_
  rintro ⟨m, rfl⟩
  exact ht_trans (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (m : ℚ))

/-- Specialization to `t = Real.pi`. -/
theorem finrank_nontrivial_pi_tower_ge_two :
    2 ≤ Module.finrank ℚ
      (Submodule.span ℚ ({Real.pi, Real.pi ^ Real.pi, Real.pi ^ (Real.pi ^ Real.pi)} : Set ℝ)) :=
  finrank_nontrivial_tower_ge_two_of_transcendental PiTower.one_lt_pi PiTower.transcendental_pi

/-- The 3-element non-trivial tower logarithm tuple `![t * log t, (t^t) * log t, (t^(t^t)) * log t]`
(excluding BOTH `I * π` and `log t`). -/
noncomputable def nontrivialTowerLogs (t : ℝ) : Fin 3 → ℂ :=
  ![((t * Real.log t : ℝ) : ℂ),
    (((t ^ t) * Real.log t : ℝ) : ℂ),
    (((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ)]

/-- For every non-integer real `t > 1`, there exists an injective `idx : Fin 2 → Fin 3` selecting
two `ℚ`-linearly independent elements of `nontrivialTowerLogs t`. -/
theorem exists_fin2_linIndep_nontrivial_tower_logs {t : ℝ} (ht1 : 1 < t)
    (ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ)) :
    ∃ idx : Fin 2 → Fin 3,
      Function.Injective idx ∧
        LinearIndependent ℚ (fun k : Fin 2 => nontrivialTowerLogs t (idx k)) := by
  let v3 : Fin 3 → ℝ := ![t, t ^ t, t ^ (t ^ t)]
  have hrange : Set.range v3 = ({t, t ^ t, t ^ (t ^ t)} : Set ℝ) := by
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
  have hdim : 2 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range v3)) := by
    rw [hrange]; exact finrank_nontrivial_tower_ge_two ht1 ht_nonint
  obtain ⟨idx, hidx_inj, hidx_li⟩ :=
    PiTower.CoupledComplexTowerRank4.exists_inj_linearIndependent_of_le_finrank_span v3 hdim
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hscaled :=
    PiTower.CoupledComplexTowerRank4.linearIndependent_mul_right_real hidx_li hlog_ne
  have hC := PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal hscaled
  have hfun : (fun k : Fin 2 => ((v3 (idx k) * Real.log t : ℝ) : ℂ)) =
      fun k : Fin 2 => nontrivialTowerLogs t (idx k) := by
    funext k
    generalize idx k = r
    fin_cases r <;> rfl
  rw [hfun] at hC
  exact ⟨idx, hidx_inj, hC⟩

/-- For every irrational real `t`, the 3 complex numbers `![1, Complex.I, (t : ℂ)]` are
`ℚ`-linearly independent in `ℂ`. -/
theorem linIndep_one_I_ofReal_of_irrational {t : ℝ} (ht_irr : Irrational t) :
    LinearIndependent ℚ ![(1 : ℂ), Complex.I, (t : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I + (g 2 : ℂ) * (t : ℂ) = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  have him := congrArg Complex.im hsum
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im, Complex.zero_im,
    mul_zero, zero_mul, mul_one, add_zero, zero_add] at him
  have hg1 : g 1 = 0 := Rat.cast_eq_zero.mp him
  have hre := congrArg Complex.re hsum
  simp only [hg1, Rat.cast_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.zero_re, mul_zero, sub_zero] at hre
  have hg2 : g 2 = 0 := by
    by_contra h2
    have h2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2
    apply ht_irr
    refine ⟨-g 0 / g 2, ?_⟩
    push_cast
    field_simp [h2R]
    linarith
  have hg0 : g 0 = 0 := by
    rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hre
    exact Rat.cast_eq_zero.mp hre
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- Complex power identification for positive reals:
`((t ^ u : ℝ) : ℂ) ^ Complex.I = Complex.exp (Complex.I * ((u * Real.log t : ℝ) : ℂ))`. -/
theorem ofReal_rpow_cpow_I {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ((t ^ u : ℝ) : ℂ) ^ Complex.I =
      Complex.exp (Complex.I * ((u * Real.log t : ℝ) : ℂ)) := by
  have hpos : 0 < t ^ u := Real.rpow_pos_of_pos ht u
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, Real.log_rpow ht, mul_comm]

/-- **`π`-Free & `-1`-Free Coupled Six-Exponentials Theorem (Exact 6-Value Existential Form):**
For every irrational real `t > 1` (in particular `t = Real.pi`), there exists an injective
2-element choice `idx : Fin 2 → Fin 3` from `{t * log t, (t^t) * log t, (t^(t^t)) * log t}` such
that among the 6 coupled values `exp (nontrivialTowerLogs t (idx i) * ![1, I, t] j)` —
containing **neither `t` nor `-1`** — at least one is transcendental over `ℚ`. -/
theorem pi_free_coupled_six_exponentials_exists {t : ℝ} (ht1 : 1 < t) (ht_irr : Irrational t) :
    ∃ idx : Fin 2 → Fin 3,
      Function.Injective idx ∧
        ∃ (i : Fin 2) (j : Fin 3),
          Transcendental ℚ
            (Complex.exp (nontrivialTowerLogs t (idx i) * ![(1 : ℂ), Complex.I, (t : ℂ)] j)) := by
  have ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ) := by
    rintro ⟨m, hm⟩
    exact ht_irr ⟨(m : ℚ), by simpa using hm.symm⟩
  obtain ⟨idx, hidx_inj, hidx_li⟩ := exists_fin2_linIndep_nontrivial_tower_logs ht1 ht_nonint
  have hy := linIndep_one_I_ofReal_of_irrational ht_irr
  obtain ⟨i, j, htrans⟩ := PiTower.SixExponentials.t1_4a _ _ hidx_li hy
  exact ⟨idx, hidx_inj, i, j, htrans⟩

/-- **`π`-Free & `-1`-Free Coupled Six-Exponentials Disjunction (General Irrational `t > 1`):**
For every irrational real `t > 1`, at least one of the 9 coupled tower values
`^2 t`, `^3 t`, `^4 t`, `(^2 t)^i`, `(^3 t)^i`, `(^4 t)^i`, `(^2 t)^t`, `(^3 t)^t`, `(^4 t)^t`
(containing neither `t` nor `-1`) is transcendental over `ℚ`. -/
theorem pi_free_coupled_six_exponentials_tower {t : ℝ} (ht1 : 1 < t) (ht_irr : Irrational t) :
    Transcendental ℚ (tetration t 2) ∨
    Transcendental ℚ (tetration t 3) ∨
    Transcendental ℚ (tetration t 4) ∨
    Transcendental ℚ (((tetration t 2 : ℝ) : ℂ) ^ Complex.I) ∨
    Transcendental ℚ (((tetration t 3 : ℝ) : ℂ) ^ Complex.I) ∨
    Transcendental ℚ (((tetration t 4 : ℝ) : ℂ) ^ Complex.I) ∨
    Transcendental ℚ ((tetration t 2) ^ t) ∨
    Transcendental ℚ ((tetration t 3) ^ t) ∨
    Transcendental ℚ ((tetration t 4) ^ t) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  obtain ⟨idx, _, i, j, htrans⟩ := pi_free_coupled_six_exponentials_exists ht1 ht_irr
  generalize idx i = r at htrans
  fin_cases r <;> fin_cases j
  · -- `r = 0, j = 0`: `^2 t`
    left
    change Transcendental ℚ (Complex.exp (((t * Real.log t : ℝ) : ℂ) * 1)) at htrans
    rw [mul_one, PiTower.CoupledComplexTowerRank4.exp_real_mul_log_eq_rpow ht0, ← tetration_two] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `r = 0, j = 1`: `(^2 t)^I`
    right; right; right; left
    change Transcendental ℚ (Complex.exp (((t * Real.log t : ℝ) : ℂ) * Complex.I)) at htrans
    rw [mul_comm, ← ofReal_rpow_cpow_I ht0 t, ← tetration_two] at htrans
    exact htrans
  · -- `r = 0, j = 2`: `(^2 t)^t`
    right; right; right; right; right; right; left
    change Transcendental ℚ (Complex.exp (((t * Real.log t : ℝ) : ℂ) * (t : ℂ))) at htrans
    have harg : ((t * Real.log t : ℝ) : ℂ) * (t : ℂ) = (((t * t) * Real.log t : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, PiTower.CoupledComplexTowerRank4.exp_real_mul_log_eq_rpow ht0,
      Real.rpow_mul ht0.le, ← tetration_two] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `r = 1, j = 0`: `^3 t`
    right; left
    change Transcendental ℚ (Complex.exp ((((t ^ t) * Real.log t : ℝ) : ℂ) * 1)) at htrans
    rw [mul_one, PiTower.CoupledComplexTowerRank4.exp_real_mul_log_eq_rpow ht0, ← tetration_three] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `r = 1, j = 1`: `(^3 t)^I`
    right; right; right; right; left
    change Transcendental ℚ (Complex.exp ((((t ^ t) * Real.log t : ℝ) : ℂ) * Complex.I)) at htrans
    rw [mul_comm, ← ofReal_rpow_cpow_I ht0 (t ^ t), ← tetration_three] at htrans
    exact htrans
  · -- `r = 1, j = 2`: `(^3 t)^t`
    right; right; right; right; right; right; right; left
    change Transcendental ℚ (Complex.exp ((((t ^ t) * Real.log t : ℝ) : ℂ) * (t : ℂ))) at htrans
    have harg : (((t ^ t) * Real.log t : ℝ) : ℂ) * (t : ℂ) =
        ((((t ^ t) * t) * Real.log t : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, PiTower.CoupledComplexTowerRank4.exp_real_mul_log_eq_rpow ht0,
      Real.rpow_mul ht0.le, ← tetration_three] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `r = 2, j = 0`: `^4 t`
    right; right; left
    change Transcendental ℚ (Complex.exp ((((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ) * 1)) at htrans
    rw [mul_one, PiTower.CoupledComplexTowerRank4.exp_real_mul_log_eq_rpow ht0, ← tetration_four] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `r = 2, j = 1`: `(^4 t)^I`
    right; right; right; right; right; left
    change Transcendental ℚ
      (Complex.exp ((((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ) * Complex.I)) at htrans
    rw [mul_comm, ← ofReal_rpow_cpow_I ht0 (t ^ (t ^ t)), ← tetration_four] at htrans
    exact htrans
  · -- `r = 2, j = 2`: `(^4 t)^t`
    right; right; right; right; right; right; right; right
    change Transcendental ℚ
      (Complex.exp ((((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ) * (t : ℂ))) at htrans
    have harg : (((t ^ (t ^ t)) * Real.log t : ℝ) : ℂ) * (t : ℂ) =
        ((((t ^ (t ^ t)) * t) * Real.log t : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, PiTower.CoupledComplexTowerRank4.exp_real_mul_log_eq_rpow ht0,
      Real.rpow_mul ht0.le, ← tetration_four] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- **`π`-Free & `-1`-Free Coupled Six-Exponentials Theorem Specialized to `t = Real.pi`:**
Unconditionally, at least one of the 9 open numbers
`^2 π`, `^3 π`, `^4 π`, `(^2 π)^i`, `(^3 π)^i`, `(^4 π)^i`, `π^(π^2)`, `(^3 π)^π`, `(^4 π)^π`
(containing neither `π` nor `-1`) is transcendental over `ℚ`. -/
theorem pi_free_coupled_six_exponentials_pi :
    Transcendental ℚ (tetration Real.pi 2) ∨
    Transcendental ℚ (tetration Real.pi 3) ∨
    Transcendental ℚ (tetration Real.pi 4) ∨
    Transcendental ℚ (((tetration Real.pi 2 : ℝ) : ℂ) ^ Complex.I) ∨
    Transcendental ℚ (((tetration Real.pi 3 : ℝ) : ℂ) ^ Complex.I) ∨
    Transcendental ℚ (((tetration Real.pi 4 : ℝ) : ℂ) ^ Complex.I) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ ((tetration Real.pi 3) ^ Real.pi) ∨
    Transcendental ℚ ((tetration Real.pi 4) ^ Real.pi) := by
  have hpi_irr : Irrational Real.pi := by
    rintro ⟨q, hq⟩
    exact PiTower.transcendental_pi (hq ▸ by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)
  have h := pi_free_coupled_six_exponentials_tower PiTower.one_lt_pi hpi_irr
  have hpow : (tetration Real.pi 2) ^ Real.pi = Real.pi ^ (Real.pi ^ 2) := by
    rw [tetration_two, ← Real.rpow_mul Real.pi_pos.le, pow_two]
  simpa only [hpow] using h

/-- **Purely Real `t`-Free Six-Exponentials Tower Theorem (Transcendental `t > 1`):**
For every transcendental real `t > 1` (in particular `t = Real.pi`), pairing an extracted
2-element `ℚ`-independent subtuple of `{t * log t, (t^t) * log t, (t^(t^t)) * log t}` with
`![(1 : ℂ), (t : ℂ), ((t ^ 2 : ℝ) : ℂ)]` shows that at least one of the 6 purely real tower
values `exp (nontrivialTowerLogs t (idx i) * ![1, t, t²] j)` is transcendental over `ℚ`. -/
theorem real_six_exponentials_nontrivial_tower_of_transcendental {t : ℝ} (ht1 : 1 < t)
    (ht_trans : Transcendental ℚ t) :
    ∃ idx : Fin 2 → Fin 3,
      Function.Injective idx ∧
        ∃ (i : Fin 2) (j : Fin 3),
          Transcendental ℚ
            (Complex.exp
              (nontrivialTowerLogs t (idx i) * ![(1 : ℂ), (t : ℂ), ((t ^ 2 : ℝ) : ℂ)] j)) := by
  have ht_nonint : ¬ ∃ m : ℤ, t = (m : ℝ) := by
    rintro ⟨m, rfl⟩
    exact ht_trans (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (m : ℚ))
  obtain ⟨idx, hidx_inj, hidx_li⟩ := exists_fin2_linIndep_nontrivial_tower_logs ht1 ht_nonint
  have hyR : LinearIndependent ℚ ![(1 : ℝ), t, t ^ 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * t + (g 2 : ℝ) * t ^ 2 = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    let P : ℚ[X] :=
      Polynomial.C (g 0) + Polynomial.C (g 1) * Polynomial.X + Polynomial.C (g 2) * Polynomial.X ^ 2
    have hP0 : P = 0 := by
      by_contra hne
      exact ht_trans ⟨P, hne, by simpa [P, eq_ratCast] using hsum⟩
    have hc0 : g 0 = 0 := by
      have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hP0
      simp [P, Polynomial.coeff_X_pow] at hc; exact hc
    have hc1 : g 1 = 0 := by
      have hc := congrArg (fun p : ℚ[X] => p.coeff 1) hP0
      simp [P, Polynomial.coeff_X_pow] at hc; exact hc
    have hc2 : g 2 = 0 := by
      have hc := congrArg (fun p : ℚ[X] => p.coeff 2) hP0
      simp [P, Polynomial.coeff_X_pow] at hc; exact hc
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hyC : LinearIndependent ℚ ![(1 : ℂ), (t : ℂ), ((t ^ 2 : ℝ) : ℂ)] := by
    have h := PiTower.CoupledComplexTowerRank4.linearIndependent_ofReal hyR
    have heq : (fun j : Fin 3 => ((![(1 : ℝ), t, t ^ 2] j : ℝ) : ℂ)) =
        ![(1 : ℂ), (t : ℂ), ((t ^ 2 : ℝ) : ℂ)] := by
      ext j; fin_cases j <;> simp
    rwa [heq] at h
  obtain ⟨i, j, htrans⟩ := PiTower.SixExponentials.t1_4a _ _ hidx_li hyC
  exact ⟨idx, hidx_inj, i, j, htrans⟩

/-! ## Section 5: O3 Hypothesis-Necessity & Non-Vacuity Witnesses -/

/-- **O3 Witness 1 (Holomorphy `b = 1` kills the order-4 defect):**
At `b = 1`, `iteratedDeriv 4 (unitCellDet 1 lam tau) 0 = 0` for all `lam, tau : ℝ`. -/
theorem o3_unit_cell_holomorphic_kills_order4 (lam tau : ℝ) :
    iteratedDeriv 4 (unitCellDet 1 lam tau) 0 = 0 :=
  unitCellDet_holomorphic_vanish_lt_six lam tau 4 (by decide)

/-- **O3 Witness 2 (Real-only points miss anisotropy `b = 2`):**
At `b = 2` (where `b ^ 2 = 4 ≠ 1` gives nonzero order-4 defect on the mixed unit cell),
the real-only determinant `realFourDet 2 1` still vanishes at orders `4` and `5`. -/
theorem o3_unit_cell_real_points_miss_anisotropy :
    iteratedDeriv 4 (unitCellDet 2 1 1) 0 ≠ 0 ∧
    iteratedDeriv 4 (realFourDet 2 1) 0 = 0 ∧
    iteratedDeriv 5 (realFourDet 2 1) 0 = 0 := by
  refine ⟨(unitCellDet_iteratedDeriv_four_ne_zero_iff one_ne_zero one_ne_zero).mpr (by norm_num),
    (realFourDet_vanish_order_six 2 1).1 4 (by decide),
    (realFourDet_vanish_order_six 2 1).1 5 (by decide)⟩

/-- **O3 Witness 3 (Row/column independence is necessary in Theorem 3.1):**
The `2 × 2` matrix `!![l, p * l; 2 * l, 2 * p * l]` has entries in `freeTowerSubspace` and
`ℚ`-independent columns, yet `M.det = 0` because row 1 equals `2 • row 0`. -/
theorem o3_free_tower_dep_rows_allow_zero_det :
    ∃ M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ),
      (∀ i j : Fin 2, M i j ∈ freeTowerSubspace) ∧
      M.det = 0 ∧
      ¬ LinearIndependent ℚ (fun i : Fin 2 => M i) := by
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ) :=
    !![freeTowerGen 1, freeTowerGen 2; (2 : ℚ) • freeTowerGen 1, (2 : ℚ) • freeTowerGen 2]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i j
    have hm1 : freeTowerGen 1 ∈ freeTowerSubspace := Submodule.subset_span ⟨1, rfl⟩
    have hm2 : freeTowerGen 2 ∈ freeTowerSubspace := Submodule.subset_span ⟨2, rfl⟩
    fin_cases i <;> fin_cases j
    · exact hm1
    · exact hm2
    · exact Submodule.smul_mem _ (2 : ℚ) hm1
    · exact Submodule.smul_mem _ (2 : ℚ) hm2
  · rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_smul_comm]
    rw [mul_comm (freeTowerGen 1) (freeTowerGen 2), sub_self]
  · intro hli
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![-2, 1] (by
      funext j
      fin_cases j <;> simp [M, Fin.sum_univ_two, smul_smul]) 1
    norm_num at h0

/-- **O3 Witness 4 (The `I`-coupling restriction to `ℚ` rather than `ℚ(i)` is necessary in Theorem 3.1,
matching Remark 3.4):**
Allowing `I * p * l` and `1` outside `freeTowerSubspace` produces `!![I * p, I * p * l; 1, l]`
with `det = 0` despite `ℚ`-independent rows and columns. -/
theorem o3_free_tower_I_coupling_necessary :
    ∃ M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ),
      M.det = 0 ∧
      LinearIndependent ℚ (fun i : Fin 2 => M i) ∧
      LinearIndependent ℚ (fun j : Fin 2 => Mᵀ j) := by
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℂ) :=
    !![MvPolynomial.C Complex.I * MvPolynomial.X 0,
       MvPolynomial.C Complex.I * MvPolynomial.X 0 * MvPolynomial.X 1;
       1, MvPolynomial.X 1]
  have haeval_rat_smul : ∀ (val : Fin 4 → ℂ) (r : ℚ) (p : MvPolynomial (Fin 4) ℂ),
      MvPolynomial.aeval val (r • p) = r • MvPolynomial.aeval val p := by
    intro val r p
    rw [Algebra.smul_def, map_mul, Rat.smul_def]
    congr 1
    change MvPolynomial.aeval val (MvPolynomial.C (r : ℂ)) = (r : ℂ)
    simp
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have hev0 := congrArg (MvPolynomial.aeval ![((0 : ℝ) : ℂ), 0, 0, 0]) h0
    have hev1 := congrArg (MvPolynomial.aeval ![((1 : ℝ) : ℂ), 0, 0, 0]) h0
    have hid : ∀ z : ℂ, algebraMap ℂ ℂ z = z := fun _ => rfl
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, M, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, haeval_rat_smul, map_mul, map_one, map_zero, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, smul_zero,
      zero_add, Rat.smul_def, mul_one, hid] at hev0 hev1
    have hg1 : g 1 = 0 := Rat.cast_eq_zero.mp hev0
    rw [hg1, Rat.cast_zero, add_zero] at hev1
    have hg0 : g 0 = 0 :=
      Rat.cast_eq_zero.mp ((mul_eq_zero.mp hev1).resolve_right Complex.I_ne_zero)
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrFun hg 1
    have hev0 := congrArg (MvPolynomial.aeval ![0, ((0 : ℝ) : ℂ), 0, 0]) h1
    have hev1 := congrArg (MvPolynomial.aeval ![0, ((1 : ℝ) : ℂ), 0, 0]) h1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      Matrix.transpose_apply, M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, haeval_rat_smul, map_one, map_zero,
      MvPolynomial.aeval_X, Complex.ofReal_zero, Complex.ofReal_one, smul_zero, add_zero,
      Rat.smul_def, mul_one] at hev0 hev1
    have hg0 : g 0 = 0 := Rat.cast_eq_zero.mp hev0
    rw [hg0, Rat.cast_zero, zero_add] at hev1
    have hg1 : g 1 = 0 := Rat.cast_eq_zero.mp hev1
    intro j; fin_cases j
    · exact hg0
    · exact hg1

/-- **O3 Witness 5 (Non-integrality / transcendence is necessary for `finrank ≥ 2`):**
At the integer base `t = 2 > 1`, `{2, 2 ^ 2, 2 ^ (2 ^ 2)} = {2, 4, 16}` lies in `ℚ · 1`,
so `Module.finrank ℚ (Submodule.span ℚ ({2, 2 ^ 2, 2 ^ (2 ^ 2)} : Set ℝ)) = 1 < 2`. -/
theorem o3_transcendental_needed_for_nontrivial_finrank :
    Module.finrank ℚ
      (Submodule.span ℚ ({(2 : ℝ), (2 : ℝ) ^ (2 : ℝ), (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ))} : Set ℝ)) = 1 ∧
    Module.finrank ℚ
      (Submodule.span ℚ ({(2 : ℝ), (2 : ℝ) ^ (2 : ℝ), (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ))} : Set ℝ)) < 2 := by
  let S : Submodule ℚ ℝ :=
    Submodule.span ℚ ({(2 : ℝ), (2 : ℝ) ^ (2 : ℝ), (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ))} : Set ℝ)
  let S1 : Submodule ℚ ℝ := Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)
  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h24 : (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ)) = 16 := by
    rw [h22, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hle : S ≤ S1 := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    · have h1 : (1 : ℝ) ∈ S1 := Submodule.subset_span (Set.mem_singleton _)
      simpa [Rat.smul_def] using Submodule.smul_mem S1 (2 : ℚ) h1
    · rw [h22]
      have h1 : (1 : ℝ) ∈ S1 := Submodule.subset_span (Set.mem_singleton _)
      simpa [Rat.smul_def] using Submodule.smul_mem S1 (4 : ℚ) h1
    · rw [h24]
      have h1 : (1 : ℝ) ∈ S1 := Submodule.subset_span (Set.mem_singleton _)
      simpa [Rat.smul_def] using Submodule.smul_mem S1 (16 : ℚ) h1
  have hge : S1 ≤ S := by
    rw [Submodule.span_le]
    rintro x rfl
    have h2 : (2 : ℝ) ∈ S := Submodule.subset_span (Or.inl rfl)
    have hhalf := Submodule.smul_mem S ((1 : ℚ) / 2) h2
    have hsimp : ((1 : ℚ) / 2) • (2 : ℝ) = (1 : ℝ) := by simp [Rat.smul_def]
    rwa [hsimp] at hhalf
  have hEq : S = S1 := le_antisymm hle hge
  have hfin1 : Module.finrank ℚ S1 = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : ℝ) ≠ 0)
  have hfinS : Module.finrank ℚ S = 1 := by rw [hEq, hfin1]
  change Module.finrank ℚ S = 1 ∧ Module.finrank ℚ S < 2
  exact ⟨hfinS, by omega⟩

/-- **O3 Witness 6 (`Irrational t` is necessary for `LinearIndependent ℚ ![1, I, t]`):**
At `t = 2`, `![(1 : ℂ), Complex.I, (2 : ℂ)]` fails `LinearIndependent ℚ`. -/
theorem o3_irrational_needed_for_one_I_t :
    ¬ LinearIndependent ℚ ![(1 : ℂ), Complex.I, (2 : ℂ)] := by
  intro hli
  have h0 := (Fintype.linearIndependent_iff.mp hli) ![-2, 0, 1] (by
    simp [Fin.sum_univ_three, Rat.smul_def]) 2
  norm_num at h0

end PiTower.LaurentCellAndNoGrid
