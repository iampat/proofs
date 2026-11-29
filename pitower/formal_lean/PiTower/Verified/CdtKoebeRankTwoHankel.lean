import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import PiTower.Verified.CdtKoebeRankTwoPi
import PiTower.Verified.PiHankelHolonomyIrrationality

/-!
# Split-Taylor Hankel Determinant Identity & Unconditional Infinite Non-Vanishing of Koebe `a = i` Hankel Determinants
(`PiTower.Verified.CdtKoebeRankTwoHankel`)

Clean-room, 100% Prime-Number-Theorem-free (`C1`+`C2`+`C3`+`C3b`+`C4`-clean) Lean 4 formalization of
the rank-2 (`m = 2`) split-Taylor pullback determinant identity and unconditional infinite
non-vanishing of the Calegari–Dimitrov–Tang (`arXiv:2510.04156` §3.2, §3.3, §4) Koebe `a = i`
quadratic-pullback Hankel and split-Taylor determinants:

1. **Part 1 — Exact Rank-2 (`m = 2`) Split-Taylor Pullback Determinant Identity (Over Any `CommRing R`):**
   - For formal power series `φ, H ∈ PowerSeries R` with `PowerSeries.constantCoeff φ = 0`,
     the `2L × 2L` Taylor-jet matrix `splitTaylorMat φ H L` (whose first `L` columns are
     `[X^k](φ^j)` and whose last `L` columns are `[X^k](φ^j * H.subst φ)` for `0 ≤ j < L` and
     `0 ≤ k < 2L`) factors as `pullbackBasisMat φ (2 * L) * splitCoeffMat H L`.
   - Under the lower-triangular pullback change-of-basis matrix `pullbackBasisMat φ (2 * L)`
     (with diagonal `(coeff 1 φ)^0, …, (coeff 1 φ)^(2L-1)` and determinant
     `(coeff 1 φ)^(L * (2 * L - 1))`) and column reversal `Fin.revPerm` of the bottom-right
     `L × L` Toeplitz block (`L * (L - 1) / 2` swaps, sign `(-1)^(L * (L - 1) / 2)`),
     we prove over any `CommRing R`:
     `(splitTaylorMat φ H L).det = (-1 : R) ^ (L * (L - 1) / 2) * (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1)) * (hankelMat (fun n => PowerSeries.coeff n H) 1 L).det`.
2. **Part 2 — Unconditional Non-Rationality & Infinite Non-Vanishing Hankel Determinants of the
   Koebe `a = i` Series (`koebeQuadCoeff`, `koebeQuadLogCoeff`, `koebeQuadShiftedLogCoeff`):**
   - Algebraic quadratic identity `(1 + 2X - X^2) * koebeQuadSeries ^ 2 = 1` in `PowerSeries ℚ`
     and non-rationality of `koebeQuadSeries`, `koebeQuadLogSeries`, and
     `koebeQuadShiftedLogSeries` over `ℚ[X]` via leading-coefficient sign obstruction
     (`(1 + 2X - X^2) * P^2 = Q^2 ⇒ -(lc P)^2 = (lc Q)^2 ⇒ P = Q = 0` in `ℚ[X]`) and formal
     differentiation (`Derivation.leibniz`).
   - Principal-minor Kronecker theorem (`kronecker_principal_hankel_recurrence` &
     `rational_powerSeries_of_eventually_hankel_det_eq_zero`): if the `L × L` principal shifted
     Hankel determinants `(hankelMat a t L).det` vanish for all `L ≥ N`, then `a` satisfies a
     constant-coefficient rational linear recurrence from `t` onward and `PowerSeries.mk a` is
     rational (`(Q : PowerSeries ℚ) * PowerSeries.mk a = (P : PowerSeries ℚ)` with `Q.coeff 0 = 1`).
   - Unconditional infinite non-vanishing theorems (`0` `haux`!):
     * `frequently_hankel_koebeQuadCoeff_det_ne_zero`
     * `frequently_hankel_koebeQuadLogCoeff_det_ne_zero`
     * `frequently_hankel_koebeQuadShiftedLogCoeff_det_ne_zero`
     * `frequently_splitTaylorMat_koebe_det_ne_zero`
     * `frequently_splitTaylorMat_koebeShifted_det_ne_zero`
     * `frequently_splitTaylorMat_koebeQuadSeries_det_ne_zero`
   - Explicit concrete Hankel determinant evaluations at `L = 1, 2, 3` (`-1, 1/3, -121/8640` for
     `koebeQuadShiftedLogCoeff`; `1, 5/12, 17/216` for `koebeQuadLogCoeff`; `-1, 0, 1/4` for
     `koebeQuadCoeff`) and `O3` true-negative witness proving that for the rational series
     `H = X / (1 - X)`, `(hankelMat ... 1 L).det = 0` and `(splitTaylorMat φ H L).det = 0` for
     all `L ≥ 2`.
3. **Part 3 — Pure `ℚ(i)` Evaluation Identity at `w = 1 - i` (`log(1 - (1 - i)) = i π / 2`, Zero `log 2`!):**
   - `Complex.log (1 - (1 - Complex.I)) = Complex.I * (Real.pi : ℂ) / 2` with vanishing real part,
     contrasted with the `O3` witness `(Complex.log (1 - Complex.I)).re = Real.log 2 / 2 ≠ 0` at
     `w = Complex.I`.
-/

namespace PiTower.CdtKoebeRankTwoHankel

open Finset Matrix PowerSeries
open scoped Polynomial
open PiTower.CdtKoebeRankTwoPi

/-! ## Part 1: Exact Rank-2 (`m = 2`) Split-Taylor Pullback Determinant Identity Over Any `CommRing R` -/

/-- The `L × L` shifted Hankel matrix `(a (n + i + j))_{i, j : Fin L}` over any type `R`. -/
def hankelMat {R : Type*} (a : ℕ → R) (n L : ℕ) : Matrix (Fin L) (Fin L) R :=
  Matrix.of fun i j => a (n + i.val + j.val)

@[simp]
theorem hankelMat_apply {R : Type*} (a : ℕ → R) (n L : ℕ) (i j : Fin L) :
    hankelMat a n L i j = a (n + i.val + j.val) :=
  rfl

/-- The `2L × 2L` rank-2 (`m = 2`) split-Taylor pullback matrix associated to formal power series
`φ, H : PowerSeries R` at truncation level `L : ℕ`:
- for `j < L`, column `j` records `[X^k](φ^j)` (`0 ≤ k < 2L`),
- for `L ≤ j < 2L`, column `j` records `[X^k](φ^(j - L) * H(φ))` (`0 ≤ k < 2L`). -/
noncomputable def splitTaylorMat {R : Type*} [CommRing R]
    (φ H : PowerSeries R) (L : ℕ) : Matrix (Fin (2 * L)) (Fin (2 * L)) R :=
  Matrix.of fun k j =>
    if j.val < L then
      PowerSeries.coeff k.val (φ ^ j.val)
    else
      PowerSeries.coeff k.val (φ ^ (j.val - L) * H.subst φ)

/-- The `N × N` lower-triangular pullback change-of-basis matrix
`U_{k, m} = [X^k](φ^m)` (`0 ≤ k, m < N`). -/
noncomputable def pullbackBasisMat {R : Type*} [CommRing R]
    (φ : PowerSeries R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun k m => PowerSeries.coeff k.val (φ ^ m.val)

/-- The `2L × 2L` un-pulled-back split-Taylor coefficient matrix `B` in the `w = φ` basis:
- for `j < L`, column `j` is the standard basis vector `[w^m](w^j) = δ_{m, j}`,
- for `L ≤ j < 2L`, column `j` records `[w^m](w^(j - L) * H(w))`. -/
noncomputable def splitCoeffMat {R : Type*} [CommRing R]
    (H : PowerSeries R) (L : ℕ) : Matrix (Fin (2 * L)) (Fin (2 * L)) R :=
  Matrix.of fun m j =>
    if j.val < L then
      if m.val = j.val then 1 else 0
    else
      PowerSeries.coeff m.val (PowerSeries.X ^ (j.val - L) * H)

/-- If `PowerSeries.constantCoeff φ = 0`, then `φ ^ m` vanishes to order `m` (`coeff k (φ ^ m) = 0`
for all `k < m`) and has leading coefficient `coeff m (φ ^ m) = (coeff 1 φ) ^ m`. -/
theorem coeff_pow_eq_zero_and_diag {R : Type*} [CommRing R]
    (φ : PowerSeries R) (hφ0 : PowerSeries.constantCoeff φ = 0) :
    ∀ m : ℕ, (∀ k < m, PowerSeries.coeff k (φ ^ m) = 0) ∧
      PowerSeries.coeff m (φ ^ m) = (PowerSeries.coeff 1 φ) ^ m
  | 0 => by
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
    simp
  | m + 1 => by
    obtain ⟨hzero, hdiag⟩ := coeff_pow_eq_zero_and_diag φ hφ0 m
    have hc0 : PowerSeries.coeff 0 φ = 0 := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hφ0
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_sum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, hc0, mul_zero]
      · have hp1 : p.1 < m := by omega
        rw [hzero p.1 hp1, zero_mul]
    · rw [pow_succ, PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (m, 1)]
      · rw [hdiag, pow_succ]
      · intro p hp hne
        have hp_sum : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp
        by_cases hp2 : p.2 = 0
        · rw [hp2, hc0, mul_zero]
        · have hp1 : p.1 < m := by
            by_contra hge
            have heq1 : p.1 = m := by omega
            have heq2 : p.2 = 1 := by omega
            exact hne (Prod.ext heq1 heq2)
          rw [hzero p.1 hp1, zero_mul]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr rfl)

theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R]
    (φ : PowerSeries R) (hφ0 : PowerSeries.constantCoeff φ = 0) {k m : ℕ} (hkm : k < m) :
    PowerSeries.coeff k (φ ^ m) = 0 :=
  (coeff_pow_eq_zero_and_diag φ hφ0 m).1 k hkm

theorem coeff_pow_self {R : Type*} [CommRing R]
    (φ : PowerSeries R) (hφ0 : PowerSeries.constantCoeff φ = 0) (m : ℕ) :
    PowerSeries.coeff m (φ ^ m) = (PowerSeries.coeff 1 φ) ^ m :=
  (coeff_pow_eq_zero_and_diag φ hφ0 m).2

/-- When `PowerSeries.constantCoeff φ = 0`, `pullbackBasisMat φ N` is lower-triangular. -/
theorem pullbackBasisMat_isLowerTriangular {R : Type*} [CommRing R]
    (φ : PowerSeries R) (hφ0 : PowerSeries.constantCoeff φ = 0) (N : ℕ) :
    (pullbackBasisMat φ N).IsLowerTriangular := by
  intro k m hkm
  exact coeff_pow_eq_zero_of_lt φ hφ0 hkm

/-- Arithmetic identity `∑ m : Fin (2 * L), m.val = L * (2 * L - 1)`. -/
theorem sum_fin_two_mul (L : ℕ) :
    (∑ m : Fin (2 * L), m.val) = L * (2 * L - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => m) (2 * L), Finset.sum_range_id,
    Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- Determinant of the `2L × 2L` pullback basis matrix:
`(pullbackBasisMat φ (2 * L)).det = (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1))`. -/
theorem pullbackBasisMat_det {R : Type*} [CommRing R]
    (φ : PowerSeries R) (hφ0 : PowerSeries.constantCoeff φ = 0) (L : ℕ) :
    (pullbackBasisMat φ (2 * L)).det = (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1)) := by
  rw [Matrix.det_of_isLowerTriangular _ (pullbackBasisMat_isLowerTriangular φ hφ0 (2 * L))]
  have hdiag : (∏ m : Fin (2 * L), pullbackBasisMat φ (2 * L) m m) =
      ∏ m : Fin (2 * L), (PowerSeries.coeff 1 φ) ^ m.val := by
    refine Finset.prod_congr rfl fun m _ => ?_
    exact coeff_pow_self φ hφ0 m.val
  rw [hdiag, Finset.prod_pow_eq_pow_sum, sum_fin_two_mul]

/-- Finite truncation of `PowerSeries.coeff_subst'` for `k < N`:
when `PowerSeries.constantCoeff φ = 0`,
`coeff k (G.subst φ) = ∑ m : Fin N, coeff k (φ ^ m) * coeff m G`. -/
theorem coeff_subst_eq_sum_fin {R : Type*} [CommRing R]
    (φ G : PowerSeries R) (hφ0 : PowerSeries.constantCoeff φ = 0) {N : ℕ} (k : Fin N) :
    PowerSeries.coeff k.val (G.subst φ) =
      ∑ m : Fin N, PowerSeries.coeff k.val (φ ^ m.val) * PowerSeries.coeff m.val G := by
  have hφ : PowerSeries.HasSubst φ := PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  rw [PowerSeries.coeff_subst' hφ]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range N)]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_eq_mul, mul_comm]
  · intro m hm
    rw [Function.mem_support] at hm
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    have hlt : k.val < m := lt_of_lt_of_le k.2 (not_lt.mp hge)
    apply hm
    rw [smul_eq_mul, coeff_pow_eq_zero_of_lt φ hφ0 hlt, mul_zero]

/-- **Matrix Factorization of `splitTaylorMat`:**
For any `φ, H : PowerSeries R` with `PowerSeries.constantCoeff φ = 0`,
`splitTaylorMat φ H L = pullbackBasisMat φ (2 * L) * splitCoeffMat H L`. -/
theorem splitTaylorMat_eq_pullbackBasisMat_mul_splitCoeffMat {R : Type*} [CommRing R]
    (φ H : PowerSeries R) (hφ0 : PowerSeries.constantCoeff φ = 0) (L : ℕ) :
    splitTaylorMat φ H L = pullbackBasisMat φ (2 * L) * splitCoeffMat H L := by
  have hφ : PowerSeries.HasSubst φ := PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  ext k j
  simp only [splitTaylorMat, pullbackBasisMat, splitCoeffMat, Matrix.mul_apply, Matrix.of_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj
      have hne : m.val ≠ j.val := fun h => hmj (Fin.ext h)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  · have hsubst : φ ^ (j.val - L) * H.subst φ = (PowerSeries.X ^ (j.val - L) * H).subst φ := by
      have halg := map_mul (PowerSeries.substAlgHom hφ) (PowerSeries.X ^ (j.val - L)) H
      rw [map_pow, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hφ] at halg
      exact halg.symm
    rw [hsubst, coeff_subst_eq_sum_fin φ (PowerSeries.X ^ (j.val - L) * H) hφ0 k]

/-- The `L × L` anti-diagonal identity permutation matrix `(1 : Matrix (Fin L) (Fin L) ℤ).submatrix id Fin.revPerm`. -/
def antiIdMat (L : ℕ) : Matrix (Fin L) (Fin L) ℤ :=
  (1 : Matrix (Fin L) (Fin L) ℤ).submatrix id Fin.revPerm

/-- Recursive Laplace expansion of `(antiIdMat (L + 1)).det` along row `0`:
`(antiIdMat (L + 1)).det = (-1 : ℤ) ^ L * (antiIdMat L).det`. -/
theorem antiIdMat_det_succ (L : ℕ) :
    (antiIdMat (L + 1)).det = (-1 : ℤ) ^ L * (antiIdMat L).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (Fin.last L)]
  · have hentry : antiIdMat (L + 1) 0 (Fin.last L) = 1 := by
      change (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℤ) 0 (Fin.rev (Fin.last L)) = 1
      rw [Fin.rev_last]
      rfl
    have hsub : (antiIdMat (L + 1)).submatrix Fin.succ (Fin.last L).succAbove = antiIdMat L := by
      ext i j
      simp only [antiIdMat, Matrix.submatrix_apply, id_eq, Fin.succAbove_last,
        Fin.revPerm_apply, Fin.rev_castSucc, Matrix.one_apply, Fin.succ_inj]
    rw [hentry, hsub, Fin.val_last, mul_one]
  · intro j _ hj
    have h0 : antiIdMat (L + 1) 0 j = 0 := by
      change (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℤ) 0 j.rev = 0
      rw [Matrix.one_apply]
      have hne : (0 : Fin (L + 1)) ≠ j.rev := by
        intro h
        apply hj
        have := congrArg Fin.rev h
        simpa [Fin.rev_zero] using this.symm
      simp [hne]
    rw [h0, mul_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ (Fin.last L)) hnot

/-- Triangle-number step identity `L + L * (L - 1) / 2 = (L + 1) * L / 2`. -/
theorem add_triangle_div_two (L : ℕ) :
    L + L * (L - 1) / 2 = (L + 1) * L / 2 := by
  cases L with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h1 : (m + 1) * m = m * (m + 1) := Nat.mul_comm (m + 1) m
    have h2 : (m + 1 + 1) * (m + 1) = (m + 2) * (m + 1) := rfl
    have hsum : 2 * (m + 1) + (m + 1) * m = (m + 1 + 1) * (m + 1) := by ring
    have heven : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨(k + k + 1) * k, ?_⟩; ring
      · refine ⟨(k + 1) * (2 * k + 1), ?_⟩; ring
    obtain ⟨q, hq⟩ := heven
    rw [hq] at hsum ⊢
    have hsum' : (m + 1 + 1) * (m + 1) = 2 * (m + 1 + q) := by linarith
    rw [hsum', Nat.mul_div_right _ (by norm_num : 0 < 2),
      Nat.mul_div_right _ (by norm_num : 0 < 2)]

/-- Explicit determinant of `antiIdMat L`:
`(antiIdMat L).det = (-1 : ℤ) ^ (L * (L - 1) / 2)`. -/
theorem antiIdMat_det (L : ℕ) :
    (antiIdMat L).det = (-1 : ℤ) ^ (L * (L - 1) / 2) := by
  induction L with
  | zero =>
    simp [antiIdMat]
  | succ L ih =>
    rw [antiIdMat_det_succ L, ih, ← pow_add, add_triangle_div_two L, Nat.add_sub_cancel]

/-- **Sign of the Column-Reversal Permutation `Fin.revPerm` on `Fin L`:**
`((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin L)) : ℤ) : R) = (-1 : R) ^ (L * (L - 1) / 2)`. -/
theorem sign_revPerm_eq_neg_one_pow {R : Type*} [CommRing R] (L : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin L)) : ℤ) : R) =
      (-1 : R) ^ (L * (L - 1) / 2) := by
  have hperm := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin L)) (1 : Matrix (Fin L) (Fin L) ℤ)
  change (antiIdMat L).det =
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin L)) : ℤˣ) : ℤ) *
      (1 : Matrix (Fin L) (Fin L) ℤ).det at hperm
  rw [Matrix.det_one, mul_one, antiIdMat_det L] at hperm
  have hcast := congrArg (Int.cast : ℤ → R) hperm.symm
  simpa using hcast

/-- Reversing the columns of any `L × L` matrix `M` over a `CommRing R` via `Fin.revPerm`
multiplies its determinant by `(-1 : R) ^ (L * (L - 1) / 2)`. -/
theorem det_submatrix_revPerm {R : Type*} [CommRing R]
    (L : ℕ) (M : Matrix (Fin L) (Fin L) R) :
    (M.submatrix id Fin.revPerm).det = (-1 : R) ^ (L * (L - 1) / 2) * M.det := by
  have hperm := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin L)) M
  rw [sign_revPerm_eq_neg_one_pow L] at hperm
  exact hperm

/-- Determinant of the un-pulled-back `2L × 2L` split-Taylor matrix `splitCoeffMat H L`:
`(splitCoeffMat H L).det = (-1 : R) ^ (L * (L - 1) / 2) * (hankelMat (fun n => PowerSeries.coeff n H) 1 L).det`. -/
theorem splitCoeffMat_det {R : Type*} [CommRing R]
    (H : PowerSeries R) (L : ℕ) :
    (splitCoeffMat H L).det =
      (-1 : R) ^ (L * (L - 1) / 2) *
        (hankelMat (fun n => PowerSeries.coeff n H) 1 L).det := by
  let e : Fin L ⊕ Fin L ≃ Fin (2 * L) :=
    finSumFinEquiv.trans (finCongr (two_mul L).symm)
  let topRight : Matrix (Fin L) (Fin L) R :=
    Matrix.of fun i j => PowerSeries.coeff i.val (PowerSeries.X ^ j.val * H)
  let botRight : Matrix (Fin L) (Fin L) R :=
    Matrix.of fun i j => PowerSeries.coeff (L + i.val - j.val) H
  have hblocks : (splitCoeffMat H L).submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin L) (Fin L) R) topRight 0 botRight := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [splitCoeffMat, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply, Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
          finCongr_apply, Fin.val_cast, Fin.val_castAdd, j.2, ↓reduceIte, Fin.ext_iff]
      | inr j =>
        simp only [splitCoeffMat, topRight, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
          Fin.val_natAdd]
        have hnot : ¬ (L + j.val < L) := by omega
        have hsub : L + j.val - L = j.val := by omega
        simp [hnot, hsub]
    | inr i =>
      cases y with
      | inl j =>
        simp only [splitCoeffMat, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
          Fin.val_natAdd, j.2, ↓reduceIte]
        have hne : L + i.val ≠ j.val := by have := j.2; omega
        simp [hne]
      | inr j =>
        simp only [splitCoeffMat, botRight, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd]
        have hnot : ¬ (L + j.val < L) := by omega
        have hsub : L + j.val - L = j.val := by omega
        have hle : j.val ≤ L + i.val := by have := j.2; omega
        simp [hnot, hsub, PowerSeries.coeff_X_pow_mul', hle]
  have hrev : botRight.submatrix id Fin.revPerm =
      hankelMat (fun n => PowerSeries.coeff n H) 1 L := by
    ext i j
    simp only [botRight, hankelMat, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      Fin.revPerm_apply, Fin.val_rev]
    have hj : j.val < L := j.2
    have hidx : L + i.val - (L - (j.val + 1)) = 1 + i.val + j.val := by omega
    rw [hidx]
  have hbot_det : botRight.det =
      (-1 : R) ^ (L * (L - 1) / 2) *
        (hankelMat (fun n => PowerSeries.coeff n H) 1 L).det := by
    have h1 := det_submatrix_revPerm L (hankelMat (fun n => PowerSeries.coeff n H) 1 L)
    have h2 : (hankelMat (fun n => PowerSeries.coeff n H) 1 L).submatrix id Fin.revPerm =
        botRight := by
      rw [← hrev]
      ext i j
      simp [Fin.revPerm_apply]
    rw [h2] at h1
    exact h1
  rw [← Matrix.det_submatrix_equiv_self e (splitCoeffMat H L), hblocks,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hbot_det]

/-- **Exact Rank-2 (`m = 2`) Split-Taylor Pullback Determinant Identity (Over Any `CommRing R`):**
For any formal power series `φ, H : PowerSeries R` over any commutative ring `R` with
`PowerSeries.constantCoeff φ = 0` and any truncation parameter `L : ℕ`,
`(splitTaylorMat φ H L).det =
 (-1 : R) ^ (L * (L - 1) / 2) * (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1)) *
   (hankelMat (fun n => PowerSeries.coeff n H) 1 L).det`. -/
theorem splitTaylorMat_det {R : Type*} [CommRing R]
    (φ H : PowerSeries R) (hφ0 : PowerSeries.constantCoeff φ = 0) (L : ℕ) :
    (splitTaylorMat φ H L).det =
      (-1 : R) ^ (L * (L - 1) / 2) *
        (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1)) *
        (hankelMat (fun n => PowerSeries.coeff n H) 1 L).det := by
  rw [splitTaylorMat_eq_pullbackBasisMat_mul_splitCoeffMat φ H hφ0 L, Matrix.det_mul,
    pullbackBasisMat_det φ hφ0 L, splitCoeffMat_det H L]
  ring

/-! ## Part 2: Non-Rationality & Unconditional Infinite Non-Vanishing Hankel Determinants
    of the Koebe `a = i` Series (`koebeQuadCoeff`, `koebeQuadLogCoeff`, `koebeQuadShiftedLogCoeff`) -/

/-- Formal power series `koebeQuadSeries = ∑_{n≥0} koebeQuadCoeff n X^n = (1 + 2X - X^2)^(-1/2)`
in `PowerSeries ℚ`. -/
noncomputable def koebeQuadSeries : PowerSeries ℚ :=
  PowerSeries.mk koebeQuadCoeff

/-- Formal power series `koebeQuadLogSeries = ∑_{n≥1} (koebeQuadCoeff (n - 1) / n) X^n`
(`∫ (1 + 2X - X^2)^(-1/2) dX`) in `PowerSeries ℚ`. -/
noncomputable def koebeQuadLogSeries : PowerSeries ℚ :=
  PowerSeries.mk koebeQuadLogCoeff

/-- Shifted integrated log-type quadratic-pullback coefficient sequence:
`koebeQuadShiftedLogCoeff 0 = 0` and `koebeQuadShiftedLogCoeff n = koebeQuadCoeff n / n` for `n ≥ 1`
(corresponding to `∫ ((1 + 2w - w^2)^(-1/2) - 1) / w dw`). -/
def koebeQuadShiftedLogCoeff (n : ℕ) : ℚ :=
  if n = 0 then 0 else koebeQuadCoeff n / (n : ℚ)

/-- Formal power series `koebeQuadShiftedLogSeries = ∑_{n≥1} (koebeQuadCoeff n / n) X^n`
in `PowerSeries ℚ`. -/
noncomputable def koebeQuadShiftedLogSeries : PowerSeries ℚ :=
  PowerSeries.mk koebeQuadShiftedLogCoeff

@[simp]
theorem coeff_koebeQuadSeries (n : ℕ) :
    PowerSeries.coeff n koebeQuadSeries = koebeQuadCoeff n :=
  PowerSeries.coeff_mk n koebeQuadCoeff

@[simp]
theorem coeff_koebeQuadLogSeries (n : ℕ) :
    PowerSeries.coeff n koebeQuadLogSeries = koebeQuadLogCoeff n :=
  PowerSeries.coeff_mk n koebeQuadLogCoeff

@[simp]
theorem coeff_koebeQuadShiftedLogSeries (n : ℕ) :
    PowerSeries.coeff n koebeQuadShiftedLogSeries = koebeQuadShiftedLogCoeff n :=
  PowerSeries.coeff_mk n koebeQuadShiftedLogCoeff

/-- **Bridge Equality `koebeQuadCoeff = PiHankelHolonomyIrrationality.s`:**
Both sequences satisfy `c_0 = 1`, `c_1 = -1`, and
`(n + 2) c_{n+2} + (2n + 3) c_{n+1} - (n + 1) c_n = 0`. -/
theorem koebeQuadCoeff_eq_s (n : ℕ) :
    koebeQuadCoeff n = PiTower.PiHankelHolonomyIrrationality.s n := by
  suffices h : ∀ m : ℕ,
      koebeQuadCoeff m = PiTower.PiHankelHolonomyIrrationality.s m ∧
      koebeQuadCoeff (m + 1) = PiTower.PiHankelHolonomyIrrationality.s (m + 1) from (h n).1
  intro m
  induction m with
  | zero =>
    rw [koebeQuadCoeff_zero, koebeQuadCoeff_one,
      PiTower.PiHankelHolonomyIrrationality.s_zero,
      PiTower.PiHankelHolonomyIrrationality.s_one]
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := koebeQuadCoeff_recurrence_succ m
    have h2 := PiTower.PiHankelHolonomyIrrationality.s_rec m
    push_cast at h1 h2
    rw [ih.1, ih.2] at h1
    have hne : (m : ℚ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linarith

/-- `koebeQuadSeries` coincides with `PiHankelHolonomyIrrationality.S`. -/
theorem koebeQuadSeries_eq_S :
    koebeQuadSeries = PiTower.PiHankelHolonomyIrrationality.S := by
  ext n
  rw [coeff_koebeQuadSeries, koebeQuadCoeff_eq_s n, PiTower.PiHankelHolonomyIrrationality.s]

/-- `koebeQuadLogCoeff` coincides with `PiHankelHolonomyIrrationality.tcoef`. -/
theorem koebeQuadLogCoeff_eq_tcoef (n : ℕ) :
    koebeQuadLogCoeff n = PiTower.PiHankelHolonomyIrrationality.tcoef n := by
  cases n with
  | zero => rfl
  | succ m =>
    simp [koebeQuadLogCoeff, PiTower.PiHankelHolonomyIrrationality.tcoef, koebeQuadCoeff_eq_s m]

/-- `koebeQuadLogSeries` coincides with `PiHankelHolonomyIrrationality.T`. -/
theorem koebeQuadLogSeries_eq_T :
    koebeQuadLogSeries = PiTower.PiHankelHolonomyIrrationality.T := by
  ext n
  rw [coeff_koebeQuadLogSeries, koebeQuadLogCoeff_eq_tcoef n]
  simp [PiTower.PiHankelHolonomyIrrationality.T]

/-- **Exact Quadratic Algebraic Equation in `PowerSeries ℚ`:**
`(1 + 2 * X - X ^ 2) * koebeQuadSeries ^ 2 = 1`. -/
theorem koebeQuadSeries_sq_alg :
    (1 + 2 * PowerSeries.X - PowerSeries.X ^ 2) * koebeQuadSeries ^ 2 = 1 := by
  rw [koebeQuadSeries_eq_S]
  exact PiTower.PiHankelHolonomyIrrationality.P_S_sq

/-- Formal derivative identity `d⁄dX koebeQuadLogSeries = koebeQuadSeries`. -/
theorem derivative_koebeQuadLogSeries :
    PowerSeries.derivative koebeQuadLogSeries = koebeQuadSeries := by
  rw [koebeQuadLogSeries_eq_T, koebeQuadSeries_eq_S]
  exact PiTower.PiHankelHolonomyIrrationality.derivative_T

/-- Formal derivative identity `1 + X * d⁄dX koebeQuadShiftedLogSeries = koebeQuadSeries`. -/
theorem one_add_X_mul_derivative_koebeQuadShiftedLogSeries :
    1 + PowerSeries.X * PowerSeries.derivative koebeQuadShiftedLogSeries = koebeQuadSeries := by
  ext n
  cases n with
  | zero =>
    simp [koebeQuadCoeff_zero]
  | succ m =>
    have h1 : PowerSeries.coeff (m + 1) (1 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_one]
      simp
    rw [map_add, h1, zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      coeff_koebeQuadShiftedLogSeries, coeff_koebeQuadSeries]
    simp only [koebeQuadShiftedLogCoeff, Nat.succ_ne_zero, ↓reduceIte]
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at hne ⊢
    exact div_mul_cancel₀ (koebeQuadCoeff (m + 1)) hne

/-- The quadratic polynomial `koebeQuadPoly = 1 + 2 * X - X ^ 2` in `Polynomial ℚ`. -/
noncomputable def koebeQuadPoly : Polynomial ℚ :=
  1 + 2 * Polynomial.X - Polynomial.X ^ 2

/-- Coercion of `koebeQuadPoly` to `PowerSeries ℚ` is `1 + 2 * X - X ^ 2`. -/
theorem coe_koebeQuadPoly :
    (koebeQuadPoly : PowerSeries ℚ) = 1 + 2 * PowerSeries.X - PowerSeries.X ^ 2 := by
  unfold koebeQuadPoly
  rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl,
    show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]

/-- The degree of `koebeQuadPoly = 1 + 2 * X - X ^ 2` is `2`, and its leading coefficient is `-1`. -/
theorem leadingCoeff_koebeQuadPoly :
    koebeQuadPoly.leadingCoeff = -1 := by
  have hcoeff2 : koebeQuadPoly.coeff 2 = -1 := by
    unfold koebeQuadPoly
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hgt : ∀ k > 2, koebeQuadPoly.coeff k = 0 := by
    intro k hk
    unfold koebeQuadPoly
    have h0 : k ≠ 0 := by omega
    have h1 : 1 ≠ k := by omega
    have h2 : k ≠ 2 := by omega
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow, h0, h1, h2]
  have hdeg : koebeQuadPoly.natDegree = 2 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
      (by rw [hcoeff2]; norm_num)
  rw [Polynomial.leadingCoeff, hdeg, hcoeff2]

/-- **Short `ℚ[X]` Leading-Coefficient Sign Obstruction:**
In `Polynomial ℚ`, `(1 + 2 * X - X ^ 2) * P ^ 2 = Q ^ 2` forces `P = 0 ∧ Q = 0`, because
`leadingCoeff (1 + 2 * X - X ^ 2) = -1 < 0`, so taking `leadingCoeff` yields
`-(P.leadingCoeff ^ 2) = Q.leadingCoeff ^ 2` in `ℚ`. -/
theorem koebe_quad_poly_sq_eq_zero (P Q : Polynomial ℚ)
    (h : koebeQuadPoly * P ^ 2 = Q ^ 2) :
    P = 0 ∧ Q = 0 := by
  have hlc := congrArg Polynomial.leadingCoeff h
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow,
    leadingCoeff_koebeQuadPoly] at hlc
  have hp0 : P.leadingCoeff = 0 := by
    have h1 : 0 ≤ P.leadingCoeff ^ 2 := sq_nonneg P.leadingCoeff
    have h2 : 0 ≤ Q.leadingCoeff ^ 2 := sq_nonneg Q.leadingCoeff
    have hsq0 : P.leadingCoeff ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  have hP : P = 0 := Polynomial.leadingCoeff_eq_zero.mp hp0
  have hQ : Q = 0 := by
    rw [hP] at h
    simpa using h.symm
  exact ⟨hP, hQ⟩

/-- **Unconditional Non-Rationality of `koebeQuadSeries = (1 + 2X - X^2)^(-1/2)` Over `ℚ[X]`:**
No nonzero polynomial `Q : Polynomial ℚ` satisfies `(Q : PowerSeries ℚ) * koebeQuadSeries = P`. -/
theorem not_rational_koebeQuadSeries (P Q : Polynomial ℚ)
    (h : (Q : PowerSeries ℚ) * koebeQuadSeries = (P : PowerSeries ℚ)) :
    Q = 0 := by
  have hsq : ((koebeQuadPoly * P ^ 2 : Polynomial ℚ) : PowerSeries ℚ) =
      ((Q ^ 2 : Polynomial ℚ) : PowerSeries ℚ) := by
    push_cast
    rw [coe_koebeQuadPoly]
    calc (1 + 2 * PowerSeries.X - PowerSeries.X ^ 2) * (P : PowerSeries ℚ) ^ 2
        = (1 + 2 * PowerSeries.X - PowerSeries.X ^ 2) *
            ((Q : PowerSeries ℚ) * koebeQuadSeries) ^ 2 := by rw [← h]
      _ = (Q : PowerSeries ℚ) ^ 2 *
            ((1 + 2 * PowerSeries.X - PowerSeries.X ^ 2) * koebeQuadSeries ^ 2) := by ring
      _ = (Q : PowerSeries ℚ) ^ 2 := by rw [koebeQuadSeries_sq_alg, mul_one]
  exact (koebe_quad_poly_sq_eq_zero P Q (Polynomial.coe_inj.mp hsq)).2

/-- `PowerSeries.derivative` commutes with polynomial coercion `Polynomial ℚ → PowerSeries ℚ`. -/
theorem derivative_coe_polynomial (P : Polynomial ℚ) :
    PowerSeries.derivative (P : PowerSeries ℚ) =
      ((Polynomial.derivative P : Polynomial ℚ) : PowerSeries ℚ) := by
  ext n
  simp [PowerSeries.coeff_derivative, Polynomial.coeff_coe, Polynomial.coeff_derivative]

/-- **Unconditional Non-Rationality of `koebeQuadLogSeries = ∫ (1 + 2X - X^2)^(-1/2) dX` Over `ℚ[X]`:**
If `(Q : PowerSeries ℚ) * koebeQuadLogSeries = (P : PowerSeries ℚ)`, then `Q = 0`. -/
theorem not_rational_koebeQuadLogSeries (P Q : Polynomial ℚ)
    (h : (Q : PowerSeries ℚ) * koebeQuadLogSeries = (P : PowerSeries ℚ)) :
    Q = 0 := by
  have hd := congrArg PowerSeries.derivative h
  rw [Derivation.leibniz, derivative_koebeQuadLogSeries, derivative_coe_polynomial,
    derivative_coe_polynomial] at hd
  simp only [smul_eq_mul] at hd
  have hmul : ((Q ^ 2 : Polynomial ℚ) : PowerSeries ℚ) * koebeQuadSeries =
      ((Q * Polynomial.derivative P - Polynomial.derivative Q * P : Polynomial ℚ) :
        PowerSeries ℚ) := by
    push_cast
    linear_combination (Q : PowerSeries ℚ) * hd -
      ((Polynomial.derivative Q : Polynomial ℚ) : PowerSeries ℚ) * h
  exact sq_eq_zero_iff.mp (not_rational_koebeQuadSeries _ (Q ^ 2) hmul)

/-- **Unconditional Non-Rationality of `koebeQuadShiftedLogSeries = ∑_{n≥1} (c_n / n) X^n` Over `ℚ[X]`:**
If `(Q : PowerSeries ℚ) * koebeQuadShiftedLogSeries = (P : PowerSeries ℚ)`, then `Q = 0`. -/
theorem not_rational_koebeQuadShiftedLogSeries (P Q : Polynomial ℚ)
    (h : (Q : PowerSeries ℚ) * koebeQuadShiftedLogSeries = (P : PowerSeries ℚ)) :
    Q = 0 := by
  have hd := congrArg PowerSeries.derivative h
  rw [Derivation.leibniz, derivative_coe_polynomial, derivative_coe_polynomial] at hd
  simp only [smul_eq_mul] at hd
  have hshift := one_add_X_mul_derivative_koebeQuadShiftedLogSeries
  have hmul : ((Q ^ 2 : Polynomial ℚ) : PowerSeries ℚ) * koebeQuadSeries =
      ((Q ^ 2 + Polynomial.X * (Q * Polynomial.derivative P - Polynomial.derivative Q * P) :
          Polynomial ℚ) : PowerSeries ℚ) := by
    push_cast
    linear_combination -((Q : PowerSeries ℚ) ^ 2) * hshift +
      (Q : PowerSeries ℚ) * PowerSeries.X * hd -
      PowerSeries.X * ((Polynomial.derivative Q : Polynomial ℚ) : PowerSeries ℚ) * h
  exact sq_eq_zero_iff.mp (not_rational_koebeQuadSeries _ (Q ^ 2) hmul)

/-! ### Principal-Minor Kronecker Theorem for Fixed Shift `t` and Growing Order `L` -/

/-- Anti-lower-triangular square matrix over a field with nonzero anti-diagonal constant `δ ≠ 0`
has nonzero determinant. -/
theorem det_antiLowerTriangular_ne_zero {K : Type*} [Field K] {r : ℕ}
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
  have hperm : N.det = (-1 : K) ^ (r * (r - 1) / 2) * M.det :=
    det_submatrix_revPerm r M
  intro hM0
  rw [hM0, mul_zero] at hperm
  exact pow_ne_zero r hδ (hN_det.symm.trans hperm)

/-- **Block-Lower-Triangular Contradiction for Principal Shifted Hankel Matrices:**
If `A = hankelMat a t r₀` has `A.det ≠ 0`, and `w : Fin r₀ → ℚ` satisfies
`a (t + s + r₀) = ∑ l : Fin r₀, w l * a (t + s + l.val)` for all `0 ≤ s < s₁` (`r₀ ≤ s₁`)
while failing at `s = s₁`, then the `(s₁ + 1) × (s₁ + 1)` principal shifted Hankel matrix
`hankelMat a t (s₁ + 1)` has nonzero determinant. -/
theorem hankelMat_det_ne_zero_at_first_recurrence_failure
    (a : ℕ → ℚ) (t r₀ s₁ : ℕ) (hr₀ : r₀ ≤ s₁)
    (hA_det : (hankelMat a t r₀).det ≠ 0)
    (w : Fin r₀ → ℚ)
    (hw_lt : ∀ s < s₁, a (t + s + r₀) = ∑ l : Fin r₀, w l * a (t + s + l.val))
    (hw_ne : a (t + s₁ + r₀) ≠ ∑ l : Fin r₀, w l * a (t + s₁ + l.val)) :
    (hankelMat a t (s₁ + 1)).det ≠ 0 := by
  let δ₁ : ℚ := a (t + s₁ + r₀) - ∑ l : Fin r₀, w l * a (t + s₁ + l.val)
  have hδ₁ : δ₁ ≠ 0 := sub_ne_zero.mpr hw_ne
  let U : Matrix (Fin (s₁ + 1)) (Fin (s₁ + 1)) ℚ := fun i j =>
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
  let M : Matrix (Fin (s₁ + 1)) (Fin (s₁ + 1)) ℚ := hankelMat a t (s₁ + 1) * U
  have hM_left : ∀ (i j : Fin (s₁ + 1)), j.val < r₀ → M i j = a (t + i.val + j.val) := by
    intro i j hj
    change ∑ k : Fin (s₁ + 1), hankelMat a t (s₁ + 1) i k * U k j = a (t + i.val + j.val)
    rw [Finset.sum_eq_single j]
    · simp [U, hankelMat]
    · intro k _ hk
      have hnot : ¬ (r₀ ≤ j.val ∧ j.val - r₀ ≤ k.val ∧ k.val < j.val) := by omega
      dsimp only [U]
      simp only [hk, hnot, ↓reduceIte, ↓reduceDIte, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have hM_right : ∀ (i j : Fin (s₁ + 1)), r₀ ≤ j.val →
      M i j = a (t + (i.val + (j.val - r₀)) + r₀) -
        ∑ l : Fin r₀, w l * a (t + (i.val + (j.val - r₀)) + l.val) := by
    intro i j hj
    change ∑ k : Fin (s₁ + 1), hankelMat a t (s₁ + 1) i k * U k j = _
    have hsplit : ∑ k : Fin (s₁ + 1), hankelMat a t (s₁ + 1) i k * U k j =
        hankelMat a t (s₁ + 1) i j * U j j +
          ∑ k ∈ Finset.univ.erase j, hankelMat a t (s₁ + 1) i k * U k j :=
      (Finset.add_sum_erase Finset.univ
        (fun k => hankelMat a t (s₁ + 1) i k * U k j) (Finset.mem_univ j)).symm
    rw [hsplit]
    have hUjj : U j j = 1 := by simp [U]
    have hhead : hankelMat a t (s₁ + 1) i j = a (t + (i.val + (j.val - r₀)) + r₀) := by
      simp only [hankelMat_apply]
      congr 1
      omega
    rw [hUjj, mul_one, hhead, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin (s₁ + 1) => j.val - r₀ ≤ k.val ∧ k.val < j.val)]
    · symm
      refine Finset.sum_bij
        (fun (l : Fin r₀) _ => (⟨j.val - r₀ + l.val, by have := j.2; have := l.2; omega⟩ : Fin (s₁ + 1)))
        (fun l _ => Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp; have := l.2; omega), Finset.mem_univ _⟩,
           by simp; have := l.2; omega⟩)
        (fun l₁ _ l₂ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        (fun k hk => by
          have hk' := (Finset.mem_filter.mp hk).2
          refine ⟨⟨k.val - (j.val - r₀), by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
        (fun l _ => by
          have hl2 := l.2
          have hne : (⟨j.val - r₀ + l.val, by have := j.2; omega⟩ : Fin (s₁ + 1)) ≠ j :=
            Fin.ne_of_val_ne (by simp; omega)
          have hcond : r₀ ≤ j.val ∧
              j.val - r₀ ≤ (⟨j.val - r₀ + l.val, by have := j.2; omega⟩ : Fin (s₁ + 1)).val ∧
              (⟨j.val - r₀ + l.val, by have := j.2; omega⟩ : Fin (s₁ + 1)).val < j.val := by
            simp; omega
          dsimp only [U]
          simp only [hne, hcond, and_self, ↓reduceIte, ↓reduceDIte]
          have hl_fin : (⟨j.val - r₀ + l.val - (j.val - r₀), by omega⟩ : Fin r₀) = l :=
            Fin.ext (by simp)
          rw [hl_fin]
          simp only [hankelMat_apply]
          have hidx : t + i.val + (j.val - r₀ + l.val) = t + (i.val + (j.val - r₀)) + l.val := by
            omega
          rw [hidx]
          ring)
    · intro k hk hnz
      have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      by_contra hnot
      have hcond : ¬ (r₀ ≤ j.val ∧ j.val - r₀ ≤ k.val ∧ k.val < j.val) := by omega
      apply hnz
      dsimp only [U]
      simp only [hne, hcond, ↓reduceIte, ↓reduceDIte, mul_zero]
  let d₂ : ℕ := s₁ + 1 - r₀
  let e : Fin r₀ ⊕ Fin d₂ ≃ Fin (s₁ + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let B : Matrix (Fin d₂) (Fin d₂) ℚ := fun i' j' => M (e (Sum.inr i')) (e (Sum.inr j'))
  let C : Matrix (Fin d₂) (Fin r₀) ℚ := fun i' j' => M (e (Sum.inr i')) (e (Sum.inl j'))
  have hM_blocks : M.submatrix e e = Matrix.fromBlocks (hankelMat a t r₀) 0 C B := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, e, Equiv.trans_apply,
          finSumFinEquiv_apply_left, finCongr_apply]
        exact hM_left _ _ j.2
      | inr j' =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e,
          Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply]
        have hge : r₀ ≤ (Fin.cast (show r₀ + d₂ = s₁ + 1 by omega) (Fin.natAdd r₀ j')).val := by simp
        rw [hM_right _ _ hge]
        simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
        have hi2 := i.2
        have hj2 := j'.2
        have hs_lt : i.val + (r₀ + j'.val - r₀) < s₁ := by omega
        rw [hw_lt _ hs_lt, sub_self]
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
      have hs_lt : r₀ + i'.val + (r₀ + j'.val - r₀) < s₁ := by omega
      rw [hw_lt _ hs_lt, sub_self]
    · intro i' j' heq
      change M (e (Sum.inr i')) (e (Sum.inr j')) = δ₁
      have hge : r₀ ≤ (e (Sum.inr j')).val := by simp [e]
      rw [hM_right _ _ hge]
      have hi_val : (e (Sum.inr i')).val = r₀ + i'.val := by simp [e]
      have hj_val : (e (Sum.inr j')).val = r₀ + j'.val := by simp [e]
      rw [hi_val, hj_val]
      have hs_eq : r₀ + i'.val + (r₀ + j'.val - r₀) = s₁ := by omega
      rw [hs_eq]
  have hM_det : M.det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self e M, hM_blocks, Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hA_det hB_det
  intro hH0
  apply hM_det
  simp [M, Matrix.det_mul, hH0, hU_det]

/-- **Principal-Minor Kronecker Theorem (`kronecker_principal_hankel_recurrence`):**
For any rational sequence `a : ℕ → ℚ`, shift `t : ℕ`, and cutoff `N : ℕ`, if all `L × L`
principal shifted Hankel determinants `(hankelMat a t L).det` vanish for `L ≥ N`, then there exist
an order `r ≤ N` and coefficients `w : Fin r → ℚ` such that
`a (t + s + r) = ∑ l : Fin r, w l * a (t + s + l.val)` for every `s : ℕ`. -/
theorem kronecker_principal_hankel_recurrence (a : ℕ → ℚ) (t N : ℕ)
    (hvanish : ∀ L ≥ N, (hankelMat a t L).det = 0) :
    ∃ (r : ℕ) (w : Fin r → ℚ), r ≤ N ∧
      ∀ s : ℕ, a (t + s + r) = ∑ l : Fin r, w l * a (t + s + l.val) := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun r => (hankelMat a t r).det ≠ 0
  have h0_mem : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ N, by simp [hankelMat]⟩
  let r₀ : ℕ := S.max' ⟨0, h0_mem⟩
  have hr₀_mem : r₀ ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hr₀_le : r₀ ≤ N :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1)
  have hA_det : (hankelMat a t r₀).det ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hgt_zero : ∀ L > r₀, (hankelMat a t L).det = 0 := by
    intro L hL
    by_cases hLN : L ≤ N
    · by_contra hne
      have hmem : L ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hLN), hne⟩
      have hle : L ≤ r₀ := Finset.le_max' S L hmem
      omega
    · exact hvanish L (by omega)
  let A : Matrix (Fin r₀) (Fin r₀) ℚ := hankelMat a t r₀
  let b : Fin r₀ → ℚ := fun i => a (t + i.val + r₀)
  let w : Fin r₀ → ℚ := A⁻¹ *ᵥ b
  have hAw : A *ᵥ w = b := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det),
      Matrix.one_mulVec]
  have hw_init : ∀ s < r₀, a (t + s + r₀) = ∑ l : Fin r₀, w l * a (t + s + l.val) := by
    intro s hs
    have hrow := congrFun hAw ⟨s, hs⟩
    simp only [Matrix.mulVec, dotProduct, A, b, hankelMat_apply] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun l _ => by ring
  refine ⟨r₀, w, hr₀_le, ?_⟩
  by_contra hnot
  push Not at hnot
  let s₁ : ℕ := Nat.find hnot
  have hs₁_ne : a (t + s₁ + r₀) ≠ ∑ l : Fin r₀, w l * a (t + s₁ + l.val) := Nat.find_spec hnot
  have hs₁_min : ∀ s < s₁, a (t + s + r₀) = ∑ l : Fin r₀, w l * a (t + s + l.val) := by
    intro s hs
    by_contra hne
    exact Nat.find_min hnot hs hne
  have hr₀_le_s₁ : r₀ ≤ s₁ := by
    by_contra hlt
    exact hs₁_ne (hw_init s₁ (not_le.mp hlt))
  have hdet_ne := hankelMat_det_ne_zero_at_first_recurrence_failure
    a t r₀ s₁ hr₀_le_s₁ hA_det w hs₁_min hs₁_ne
  exact hdet_ne (hgt_zero (s₁ + 1) (by omega))

/-- Any formal power series `G : PowerSeries R` whose coefficients vanish from index `B` onward
is the coercion of a polynomial `P : Polynomial R`. -/
theorem exists_polynomial_of_coeff_eq_zero {R : Type*} [CommRing R]
    (G : PowerSeries R) (B : ℕ) (hG : ∀ m ≥ B, PowerSeries.coeff m G = 0) :
    ∃ P : Polynomial R, (P : PowerSeries R) = G := by
  refine ⟨∑ m ∈ Finset.range B, Polynomial.C (PowerSeries.coeff m G) * Polynomial.X ^ m, ?_⟩
  ext n
  rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  by_cases hn : n < B
  · rw [Finset.sum_eq_single n]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro m _ hmn
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hmn]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [hG n (not_lt.mp hn)]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmn : n ≠ m := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hm) (not_lt.mp hn))
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hmn]

/-- **Rationality of `PowerSeries.mk a` from Eventually Vanishing Principal Shifted Hankel Determinants:**
If `(hankelMat a t L).det = 0` for all `L ≥ N`, then there exist polynomials `P, Q : Polynomial ℚ`
with `Q ≠ 0` (`Q.coeff 0 = 1`) such that `(Q : PowerSeries ℚ) * PowerSeries.mk a = (P : PowerSeries ℚ)`. -/
theorem rational_powerSeries_of_eventually_hankel_det_eq_zero (a : ℕ → ℚ) (t N : ℕ)
    (hvanish : ∀ L ≥ N, (hankelMat a t L).det = 0) :
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      (Q : PowerSeries ℚ) * PowerSeries.mk a = (P : PowerSeries ℚ) := by
  obtain ⟨r, w, _, hrec⟩ := kronecker_principal_hankel_recurrence a t N hvanish
  let Q : Polynomial ℚ :=
    1 - ∑ l : Fin r, Polynomial.C (w l) * Polynomial.X ^ (r - l.val)
  have hQ0 : Q.coeff 0 = 1 := by
    dsimp only [Q]
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    have hsum0 : (∑ l : Fin r, (Polynomial.C (w l) * Polynomial.X ^ (r - l.val)).coeff 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (0 : ℕ) ≠ r - l.val := by have := l.2; omega
      simp [Polynomial.coeff_X_pow, hne]
    rw [hsum0, sub_zero]
    simp
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hQ0
    exact zero_ne_one hQ0
  have hQ_coe : (Q : PowerSeries ℚ) =
      1 - ∑ l : Fin r, PowerSeries.C (w l) * PowerSeries.X ^ (r - l.val) := by
    ext k
    simp [Q, Polynomial.coeff_coe, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have htail : ∀ m ≥ t + r, PowerSeries.coeff m ((Q : PowerSeries ℚ) * PowerSeries.mk a) = 0 := by
    intro m hm
    let s : ℕ := m - (t + r)
    have hm_eq : m = t + s + r := by omega
    have hcoe : (Q : PowerSeries ℚ) * PowerSeries.mk a =
        PowerSeries.mk a -
          ∑ l : Fin r, PowerSeries.C (w l) * (PowerSeries.X ^ (r - l.val) * PowerSeries.mk a) := by
      rw [hQ_coe, sub_mul, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
    rw [hcoe, hm_eq, map_sub, map_sum, PowerSeries.coeff_mk]
    have hsum : (∑ l : Fin r, PowerSeries.coeff (t + s + r)
          (PowerSeries.C (w l) * (PowerSeries.X ^ (r - l.val) * PowerSeries.mk a))) =
        ∑ l : Fin r, w l * a (t + s + l.val) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hle : r - l.val ≤ t + s + r := by omega
      have hsub : t + s + r - (r - l.val) = t + s + l.val := by have := l.2; omega
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      simp [hle, hsub]
    rw [hsum, hrec s, sub_self]
  obtain ⟨P, hP⟩ := exists_polynomial_of_coeff_eq_zero ((Q : PowerSeries ℚ) * PowerSeries.mk a)
    (t + r) htail
  exact ⟨P, Q, hQ_ne, hP.symm⟩

/-- **General Non-Rationality ⇒ Infinitely Many Non-Vanishing Principal Shifted Hankel Determinants:**
If `PowerSeries.mk a` is not rational over `ℚ[X]`, then for every shift `t : ℕ` and every `N : ℕ`,
there exists `L ≥ N` such that `(hankelMat a t L).det ≠ 0`. -/
theorem frequently_hankel_det_ne_zero_of_not_rational (a : ℕ → ℚ)
    (hirr : ∀ P Q : Polynomial ℚ,
      (Q : PowerSeries ℚ) * PowerSeries.mk a = (P : PowerSeries ℚ) → Q = 0)
    (t N : ℕ) :
    ∃ L ≥ N, (hankelMat a t L).det ≠ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨P, Q, hQ_ne, hQP⟩ := rational_powerSeries_of_eventually_hankel_det_eq_zero a t N hnot
  exact hQ_ne (hirr P Q hQP)

/-- **Unconditional Infinite Non-Vanishing of `koebeQuadCoeff` Hankel Determinants (`shift = 1`):**
For every `N : ℕ`, there exists `L ≥ N` such that `(hankelMat koebeQuadCoeff 1 L).det ≠ 0`. -/
theorem frequently_hankel_koebeQuadCoeff_det_ne_zero (N : ℕ) :
    ∃ L ≥ N, (hankelMat koebeQuadCoeff 1 L).det ≠ 0 :=
  frequently_hankel_det_ne_zero_of_not_rational koebeQuadCoeff not_rational_koebeQuadSeries 1 N

/-- **Unconditional Infinite Non-Vanishing of `koebeQuadCoeff` Hankel Determinants (`shift = 0`):**
For every `N : ℕ`, there exists `L ≥ N` such that `(hankelMat koebeQuadCoeff 0 L).det ≠ 0`. -/
theorem frequently_hankel_koebeQuadCoeff_zero_det_ne_zero (N : ℕ) :
    ∃ L ≥ N, (hankelMat koebeQuadCoeff 0 L).det ≠ 0 :=
  frequently_hankel_det_ne_zero_of_not_rational koebeQuadCoeff not_rational_koebeQuadSeries 0 N

/-- **Unconditional Infinite Non-Vanishing of `koebeQuadLogCoeff` Hankel Determinants (`shift = 1`):**
For every `N : ℕ`, there exists `L ≥ N` such that `(hankelMat koebeQuadLogCoeff 1 L).det ≠ 0`. -/
theorem frequently_hankel_koebeQuadLogCoeff_det_ne_zero (N : ℕ) :
    ∃ L ≥ N, (hankelMat koebeQuadLogCoeff 1 L).det ≠ 0 :=
  frequently_hankel_det_ne_zero_of_not_rational koebeQuadLogCoeff not_rational_koebeQuadLogSeries 1 N

/-- **Unconditional Infinite Non-Vanishing of `koebeQuadShiftedLogCoeff` Hankel Determinants (`shift = 1`):**
For every `N : ℕ`, there exists `L ≥ N` such that `(hankelMat koebeQuadShiftedLogCoeff 1 L).det ≠ 0`. -/
theorem frequently_hankel_koebeQuadShiftedLogCoeff_det_ne_zero (N : ℕ) :
    ∃ L ≥ N, (hankelMat koebeQuadShiftedLogCoeff 1 L).det ≠ 0 :=
  frequently_hankel_det_ne_zero_of_not_rational koebeQuadShiftedLogCoeff
    not_rational_koebeQuadShiftedLogSeries 1 N

/-- **Unconditional Infinite Non-Vanishing of the Rank-2 Split-Taylor Pullback Determinant for
`koebeQuadLogSeries` (`0` `haux`!):**
For every formal pullback map `φ : PowerSeries ℚ` with `PowerSeries.constantCoeff φ = 0` and
`PowerSeries.coeff 1 φ ≠ 0`, and every `N : ℕ`, there exists `L ≥ N` such that
`(splitTaylorMat φ koebeQuadLogSeries L).det ≠ 0`. -/
theorem frequently_splitTaylorMat_koebe_det_ne_zero
    (φ : PowerSeries ℚ) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hφ1 : PowerSeries.coeff 1 φ ≠ 0) (N : ℕ) :
    ∃ L ≥ N, (splitTaylorMat φ koebeQuadLogSeries L).det ≠ 0 := by
  obtain ⟨L, hLN, hdet⟩ := frequently_hankel_koebeQuadLogCoeff_det_ne_zero N
  refine ⟨L, hLN, ?_⟩
  rw [splitTaylorMat_det φ koebeQuadLogSeries hφ0 L]
  simp only [coeff_koebeQuadLogSeries]
  have hsign : (-1 : ℚ) ^ (L * (L - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1)) ≠ 0 := pow_ne_zero _ hφ1
  exact mul_ne_zero (mul_ne_zero hsign hpow) hdet

/-- **Unconditional Infinite Non-Vanishing of the Rank-2 Split-Taylor Pullback Determinant for
`koebeQuadShiftedLogSeries` (`0` `haux`!):**
For every formal pullback map `φ : PowerSeries ℚ` with `PowerSeries.constantCoeff φ = 0` and
`PowerSeries.coeff 1 φ ≠ 0`, and every `N : ℕ`, there exists `L ≥ N` such that
`(splitTaylorMat φ koebeQuadShiftedLogSeries L).det ≠ 0`. -/
theorem frequently_splitTaylorMat_koebeShifted_det_ne_zero
    (φ : PowerSeries ℚ) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hφ1 : PowerSeries.coeff 1 φ ≠ 0) (N : ℕ) :
    ∃ L ≥ N, (splitTaylorMat φ koebeQuadShiftedLogSeries L).det ≠ 0 := by
  obtain ⟨L, hLN, hdet⟩ := frequently_hankel_koebeQuadShiftedLogCoeff_det_ne_zero N
  refine ⟨L, hLN, ?_⟩
  rw [splitTaylorMat_det φ koebeQuadShiftedLogSeries hφ0 L]
  simp only [coeff_koebeQuadShiftedLogSeries]
  have hsign : (-1 : ℚ) ^ (L * (L - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1)) ≠ 0 := pow_ne_zero _ hφ1
  exact mul_ne_zero (mul_ne_zero hsign hpow) hdet

/-- **Unconditional Infinite Non-Vanishing of the Rank-2 Split-Taylor Pullback Determinant for
`koebeQuadSeries` (`0` `haux`!):**
For every formal pullback map `φ : PowerSeries ℚ` with `PowerSeries.constantCoeff φ = 0` and
`PowerSeries.coeff 1 φ ≠ 0`, and every `N : ℕ`, there exists `L ≥ N` such that
`(splitTaylorMat φ koebeQuadSeries L).det ≠ 0`. -/
theorem frequently_splitTaylorMat_koebeQuadSeries_det_ne_zero
    (φ : PowerSeries ℚ) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hφ1 : PowerSeries.coeff 1 φ ≠ 0) (N : ℕ) :
    ∃ L ≥ N, (splitTaylorMat φ koebeQuadSeries L).det ≠ 0 := by
  obtain ⟨L, hLN, hdet⟩ := frequently_hankel_koebeQuadCoeff_det_ne_zero N
  refine ⟨L, hLN, ?_⟩
  rw [splitTaylorMat_det φ koebeQuadSeries hφ0 L]
  simp only [coeff_koebeQuadSeries]
  have hsign : (-1 : ℚ) ^ (L * (L - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1)) ≠ 0 := pow_ne_zero _ hφ1
  exact mul_ne_zero (mul_ne_zero hsign hpow) hdet

/-! ### Concrete Hankel Determinant Evaluations at `L = 1, 2, 3` & `O3` True-Negative Witnesses -/

/-- Explicit evaluations of `koebeQuadShiftedLogCoeff` for `n = 1..5`:
`-1, 1, -4/3, 17/8, -37/10`. -/
theorem koebeQuadShiftedLogCoeff_first_five :
    koebeQuadShiftedLogCoeff 1 = -1 ∧
    koebeQuadShiftedLogCoeff 2 = 1 ∧
    koebeQuadShiftedLogCoeff 3 = -4 / 3 ∧
    koebeQuadShiftedLogCoeff 4 = 17 / 8 ∧
    koebeQuadShiftedLogCoeff 5 = -37 / 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [koebeQuadShiftedLogCoeff, koebeQuadCoeff_one, koebeQuadCoeff_two,
      koebeQuadCoeff_three, koebeQuadCoeff_four, koebeQuadCoeff_five]

/-- Explicit evaluations of `koebeQuadLogCoeff` for `n = 1..5`:
`1, -1/2, 2/3, -1, 17/10`. -/
theorem koebeQuadLogCoeff_first_five :
    koebeQuadLogCoeff 1 = 1 ∧
    koebeQuadLogCoeff 2 = -1 / 2 ∧
    koebeQuadLogCoeff 3 = 2 / 3 ∧
    koebeQuadLogCoeff 4 = -1 ∧
    koebeQuadLogCoeff 5 = 17 / 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [koebeQuadLogCoeff, koebeQuadCoeff_zero, koebeQuadCoeff_one,
      koebeQuadCoeff_two, koebeQuadCoeff_three, koebeQuadCoeff_four]

/-- **Concrete `L = 1, 2, 3` Hankel Determinants for `koebeQuadShiftedLogCoeff` (`-1`, `1/3`, `-121/8640`):**
- `(hankelMat koebeQuadShiftedLogCoeff 1 1).det = -1`,
- `(hankelMat koebeQuadShiftedLogCoeff 1 2).det = 1 / 3`,
- `(hankelMat koebeQuadShiftedLogCoeff 1 3).det = -121 / 8640`. -/
theorem hankel_koebeQuadShiftedLogCoeff_det_one_two_three :
    (hankelMat koebeQuadShiftedLogCoeff 1 1).det = -1 ∧
    (hankelMat koebeQuadShiftedLogCoeff 1 2).det = 1 / 3 ∧
    (hankelMat koebeQuadShiftedLogCoeff 1 3).det = -121 / 8640 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := koebeQuadShiftedLogCoeff_first_five
  refine ⟨?_, ?_, ?_⟩
  · simp [hankelMat, h1]
  · simp [Matrix.det_fin_two, hankelMat, h1, h2, h3]
    norm_num
  · simp [Matrix.det_fin_three, hankelMat, h1, h2, h3, h4, h5]
    norm_num

/-- **Concrete `L = 1, 2, 3` Hankel Determinants for `koebeQuadLogCoeff` (`1`, `5/12`, `17/216`):**
- `(hankelMat koebeQuadLogCoeff 1 1).det = 1`,
- `(hankelMat koebeQuadLogCoeff 1 2).det = 5 / 12`,
- `(hankelMat koebeQuadLogCoeff 1 3).det = 17 / 216`. -/
theorem hankel_koebeQuadLogCoeff_det_one_two_three :
    (hankelMat koebeQuadLogCoeff 1 1).det = 1 ∧
    (hankelMat koebeQuadLogCoeff 1 2).det = 5 / 12 ∧
    (hankelMat koebeQuadLogCoeff 1 3).det = 17 / 216 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := koebeQuadLogCoeff_first_five
  refine ⟨?_, ?_, ?_⟩
  · simp [hankelMat, h1]
  · simp [Matrix.det_fin_two, hankelMat, h1, h2, h3]
    norm_num
  · simp [Matrix.det_fin_three, hankelMat, h1, h2, h3, h4, h5]
    norm_num

/-- **Concrete `L = 1, 2, 3` Hankel Determinants for `koebeQuadCoeff` (`-1`, `0`, `1/4`):**
Notice that at `L = 2`, `(hankelMat koebeQuadCoeff 1 2).det = (-1)(-4) - 2^2 = 0` vanishes
even though `koebeQuadSeries` is algebraic non-rational, whereas at `L = 1, 3` (and infinitely
many `L`) the determinant is nonzero (`-1` and `1/4`). -/
theorem hankel_koebeQuadCoeff_det_one_two_three :
    (hankelMat koebeQuadCoeff 1 1).det = -1 ∧
    (hankelMat koebeQuadCoeff 1 2).det = 0 ∧
    (hankelMat koebeQuadCoeff 1 3).det = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hankelMat, koebeQuadCoeff_one]
  · simp [Matrix.det_fin_two, hankelMat, koebeQuadCoeff_one, koebeQuadCoeff_two,
      koebeQuadCoeff_three]
    norm_num
  · simp [Matrix.det_fin_three, hankelMat, koebeQuadCoeff_one, koebeQuadCoeff_two,
      koebeQuadCoeff_three, koebeQuadCoeff_four, koebeQuadCoeff_five]
    norm_num

/-- Rational geometric power series `geomRationalSeries = X / (1 - X) = ∑_{n≥1} X^n`. -/
noncomputable def geomRationalSeries {R : Type*} [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 0 else 1

/-- `(1 - X) * geomRationalSeries = X` in `PowerSeries R` (confirming rationality of
`geomRationalSeries = X / (1 - X)`). -/
theorem one_sub_X_mul_geomRationalSeries {R : Type*} [CommRing R] :
    (1 - PowerSeries.X) * (geomRationalSeries : PowerSeries R) = PowerSeries.X := by
  ext n
  rw [sub_mul, one_mul, map_sub, geomRationalSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    cases m <;> simp

/-- **O3 True-Negative Witness 1 (Rational Series `H = X / (1 - X)` Has Identically Zero Hankel
Determinants for All `L ≥ 2`):**
For the rational power series `geomRationalSeries = X / (1 - X)`, every `L × L` Hankel determinant
with `L ≥ 2` vanishes identically because rows `0` and `1` are equal. -/
theorem o3_rational_geomSeries_hankel_det_eq_zero {R : Type*} [CommRing R]
    {L : ℕ} (hL : 2 ≤ L) :
    (hankelMat (fun n => PowerSeries.coeff n (geomRationalSeries : PowerSeries R)) 1 L).det = 0 := by
  let i₀ : Fin L := ⟨0, by omega⟩
  let i₁ : Fin L := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h => by
    have := congrArg Fin.val h
    norm_num [i₀, i₁] at this
  refine Matrix.det_zero_of_row_eq hne ?_
  ext j
  simp [hankelMat, geomRationalSeries, i₀, i₁]

/-- **O3 True-Negative Witness 2 (Rational Series `H = X / (1 - X)` Has Identically Zero
Split-Taylor Determinants for All `L ≥ 2`):**
When `H = geomRationalSeries = X / (1 - X)` is rational, `(splitTaylorMat φ H L).det = 0` for
every `φ` (`φ(0) = 0`) and every `L ≥ 2`, proving that non-rationality of `H` is strictly
necessary for infinite non-vanishing of `(splitTaylorMat φ H L).det`! -/
theorem o3_rational_geomSeries_splitTaylorMat_det_eq_zero {R : Type*} [CommRing R]
    (φ : PowerSeries R) (hφ0 : PowerSeries.constantCoeff φ = 0) {L : ℕ} (hL : 2 ≤ L) :
    (splitTaylorMat φ geomRationalSeries L).det = 0 := by
  rw [splitTaylorMat_det φ geomRationalSeries hφ0 L,
    o3_rational_geomSeries_hankel_det_eq_zero hL, mul_zero]

/-! ## Part 3: Pure `ℚ(i)` Evaluation Identity at `w = 1 - i` (`log(1 - (1 - i)) = i π / 2`, Zero `log 2`!) -/

/-- **Pure `ℚ(i)` Koebe `a = i` Evaluation Identity (`w = 1 - i`, `1 - w = i`):**
Evaluating `Complex.log (1 - w)` at the Koebe slit endpoint `1 - w = i` (`w = 1 - Complex.I`)
yields purely `Complex.I * (Real.pi : ℂ) / 2` with zero `Real.log 2` contamination! -/
theorem complex_log_one_sub_one_sub_I :
    Complex.log (1 - (1 - Complex.I)) = Complex.I * (Real.pi : ℂ) / 2 := by
  have hsub : (1 : ℂ) - (1 - Complex.I) = Complex.I := by ring
  rw [hsub, Complex.log_I]
  ring

/-- The real part of `Complex.log (1 - (1 - Complex.I))` is identically `0` (zero `log 2` component),
and its imaginary part is `Real.pi / 2`. -/
theorem complex_log_one_sub_one_sub_I_re_im :
    (Complex.log (1 - (1 - Complex.I))).re = 0 ∧
    (Complex.log (1 - (1 - Complex.I))).im = Real.pi / 2 := by
  rw [complex_log_one_sub_one_sub_I]
  constructor <;> simp [mul_div_assoc]

/-- Norm of `1 - Complex.I` equals `Real.sqrt 2`. -/
theorem norm_one_sub_I : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]
  norm_num

/-- **O3 True-Negative Witness 3 (Evaluation at `w = i` Contaminates `π` with `log 2 / 2 ≠ 0`):**
By contrast with `w = 1 - i` (`1 - w = i`), evaluating `Complex.log (1 - w)` at `w = Complex.I`
(`1 - w = 1 - i`) produces a nonzero real part `(Complex.log (1 - Complex.I)).re = Real.log 2 / 2 ≠ 0`. -/
theorem o3_complex_log_one_sub_I_re :
    (Complex.log (1 - Complex.I)).re = Real.log 2 / 2 ∧
    (Complex.log (1 - Complex.I)).re ≠ 0 := by
  have hre : (Complex.log (1 - Complex.I)).re = Real.log 2 / 2 := by
    rw [Complex.log_re, norm_one_sub_I, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hre, ?_⟩
  rw [hre]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- **Master Wave-12 `R5.15c` CDT Koebe Rank-2 Split-Taylor & Hankel Non-Vanishing Package:**
Bundles in one kernel-verified theorem:
1. Universal rank-2 split-Taylor determinant identity over any `CommRing R`,
2. Unconditional infinite non-vanishing of `(hankelMat koebeQuadCoeff 1 L).det`,
   `(hankelMat koebeQuadLogCoeff 1 L).det`, and `(hankelMat koebeQuadShiftedLogCoeff 1 L).det`,
3. Unconditional infinite non-vanishing of `(splitTaylorMat φ koebeQuadLogSeries L).det` and
   `(splitTaylorMat φ koebeQuadShiftedLogSeries L).det` for every formal pullback `φ` with
   `φ(0) = 0` and `φ'(0) ≠ 0`,
4. Concrete `L = 1, 2, 3` Hankel determinant evaluations (`-1, 1/3, -121/8640` and `1, 5/12, 17/216`),
5. `O3` rational geometric series witness `(splitTaylorMat φ geomRationalSeries L).det = 0` (`L ≥ 2`), and
6. Pure `ℚ(i)` evaluation identity `Complex.log (1 - (1 - Complex.I)) = Complex.I * Real.pi / 2`
   contrasted with `O3` `(Complex.log (1 - Complex.I)).re = Real.log 2 / 2 ≠ 0`. -/
theorem cdt_koebe_rank_two_hankel_master_package :
    (∀ (φ H : PowerSeries ℚ), PowerSeries.constantCoeff φ = 0 → ∀ L : ℕ,
      (splitTaylorMat φ H L).det =
        (-1 : ℚ) ^ (L * (L - 1) / 2) *
          (PowerSeries.coeff 1 φ) ^ (L * (2 * L - 1)) *
          (hankelMat (fun n => PowerSeries.coeff n H) 1 L).det) ∧
    (∀ N : ℕ, ∃ L ≥ N, (hankelMat koebeQuadCoeff 1 L).det ≠ 0) ∧
    (∀ N : ℕ, ∃ L ≥ N, (hankelMat koebeQuadLogCoeff 1 L).det ≠ 0) ∧
    (∀ N : ℕ, ∃ L ≥ N, (hankelMat koebeQuadShiftedLogCoeff 1 L).det ≠ 0) ∧
    (∀ (φ : PowerSeries ℚ), PowerSeries.constantCoeff φ = 0 → PowerSeries.coeff 1 φ ≠ 0 →
      ∀ N : ℕ, ∃ L ≥ N, (splitTaylorMat φ koebeQuadLogSeries L).det ≠ 0) ∧
    (∀ (φ : PowerSeries ℚ), PowerSeries.constantCoeff φ = 0 → PowerSeries.coeff 1 φ ≠ 0 →
      ∀ N : ℕ, ∃ L ≥ N, (splitTaylorMat φ koebeQuadShiftedLogSeries L).det ≠ 0) ∧
    ((hankelMat koebeQuadShiftedLogCoeff 1 1).det = -1 ∧
      (hankelMat koebeQuadShiftedLogCoeff 1 2).det = 1 / 3 ∧
      (hankelMat koebeQuadShiftedLogCoeff 1 3).det = -121 / 8640) ∧
    ((hankelMat koebeQuadLogCoeff 1 1).det = 1 ∧
      (hankelMat koebeQuadLogCoeff 1 2).det = 5 / 12 ∧
      (hankelMat koebeQuadLogCoeff 1 3).det = 17 / 216) ∧
    (∀ (φ : PowerSeries ℚ), PowerSeries.constantCoeff φ = 0 → ∀ L ≥ 2,
      (splitTaylorMat φ geomRationalSeries L).det = 0) ∧
    (Complex.log (1 - (1 - Complex.I)) = Complex.I * (Real.pi : ℂ) / 2 ∧
      (Complex.log (1 - Complex.I)).re = Real.log 2 / 2 ∧
      (Complex.log (1 - Complex.I)).re ≠ 0) :=
  ⟨fun φ H hφ0 L => splitTaylorMat_det φ H hφ0 L,
   frequently_hankel_koebeQuadCoeff_det_ne_zero,
   frequently_hankel_koebeQuadLogCoeff_det_ne_zero,
   frequently_hankel_koebeQuadShiftedLogCoeff_det_ne_zero,
   frequently_splitTaylorMat_koebe_det_ne_zero,
   frequently_splitTaylorMat_koebeShifted_det_ne_zero,
   hankel_koebeQuadShiftedLogCoeff_det_one_two_three,
   hankel_koebeQuadLogCoeff_det_one_two_three,
   fun φ hφ0 _ hL => o3_rational_geomSeries_splitTaylorMat_det_eq_zero φ hφ0 hL,
   ⟨complex_log_one_sub_one_sub_I, o3_complex_log_one_sub_I_re.1, o3_complex_log_one_sub_I_re.2⟩⟩

end PiTower.CdtKoebeRankTwoHankel
