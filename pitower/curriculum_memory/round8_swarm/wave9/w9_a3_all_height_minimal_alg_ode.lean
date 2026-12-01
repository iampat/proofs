/-
Copyright (c) 2026 PiTower Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import PiTower.Verified.Round8MinimalAlgOdeOrder
import PiTower.Verified.Round8TowerNonHolonomic

/-!
# Round 8 Wave 9 (`w9_a3_all_height_minimal_alg_ode`): Unconditional All-Height Exact Minimal Nonlinear Algebraic ODE Order `h` of `towerGen h`

Track A (`tet4_pi`), upgrading `PiTower.Round8MinimalAlgOdeOrder` from `h ∈ {0, 1, 2, 3, 4}` to
**every** tower height `h : ℕ` unconditionally in Lean 4 (zero `sorry`, standard axioms
`{propext, Classical.choice, Quot.sound}` only):

1. **Formal Iterated Derivation & Multiplier Polynomial Recurrence (`Section 1`):**
   - `iterD h k P := (towerDerivation h)^[k] P` with Leibniz rule `iterD_mul` and
     `jetPoly_eq_iterD : jetPoly h k = iterD h k (varTower h h)`.
   - Multiplier polynomial `UPoly h r = LPoly h r * varTower h r`, satisfying
     `towerDerivation h (varTower h (r + 1)) = UPoly h r * varTower h (r + 1)` and, for
     `1 ≤ r ≤ h`, `UPoly h r = varTower h r + X 0 * towerDerivation h (varTower h r)`.
   - Exact iterated derivation identity `iterD_UPoly`:
     `iterD h i (UPoly h r) = C (i + 1) * iterD h i (varTower h r) + X 0 * iterD h (i + 1) (varTower h r)`.

2. **All-Height Anti-Triangular Jacobian Structure at `xZeroOne h` (`Section 2`):**
   - Because `evalAt h` and `evalPDeriv h j` (`j ≥ 1`) both annihilate the ideal `(X 0)`,
     evaluating `pderiv j` of `iterD h (k + 1) (varTower h (r + 1))` at `xZeroOne h` satisfies a
     clean binomial recurrence (`evalPDeriv_iterD_succ_varTower_succ`).
   - `evalPDeriv_iterD_varTower_eq_zero`: for all `1 ≤ j.1` with `j.1 + k < m ≤ h`,
     `evalPDeriv h j (iterD h k (varTower h m)) = 0`.
   - `evalPDeriv_iterD_varTower_diag`: on the anti-diagonal `j.1 + k = m` (`1 ≤ j.1`, `m ≤ h`),
     `evalPDeriv h j (iterD h k (varTower h m)) = (k.factorial : ℝ)`.

3. **All-Height Superfactorial Jacobian Determinant (`Section 3`):**
   - Permuting rows `1, ..., h` of `jacOdeJetPolyPredEval h` by `Fin.revPerm` produces an upper
     triangular `h × h` matrix `jacOdeJetRev h` with main diagonal `0!, 1!, ..., (h - 1)!`.
   - `abs_det_jac_odeJetPolyPred_all_heights`:
     `|(jacOdeJetPolyPredEval h).det| = ∏ k ∈ Finset.range h, (k.factorial : ℝ)`.
   - `det_jac_odeJetPolyPred_ne_zero`: `(jacOdeJetPolyPredEval h).det ≠ 0` for all `h : ℕ`.

4. **All-Height Minimal Nonlinear Algebraic ODE Order & Linear vs. Nonlinear Dichotomy (`Section 4`):**
   - `not_satisfiesAlgOde_pred_all_heights : ∀ h ≥ 1, ¬ SatisfiesAlgOde (h - 1) (towerGen h)`.
   - `satisfiesAlgOde_towerGen_iff_all_heights : ∀ h r : ℕ, SatisfiesAlgOde r (towerGen h) ↔ h ≤ r`.
   - `all_height_linear_vs_nonlinear_ode_dichotomy`: combining with
     `PiTower.Round8TowerNonHolonomic.holonomic_towerGen_iff`, for every height `h ≥ 2`,
     `towerGen h` has infinite linear ODE order (`¬ IsHolonomic (towerGen h)`) and exact minimal
     nonlinear algebraic ODE order `h` (`∀ r : ℕ, SatisfiesAlgOde r (towerGen h) ↔ h ≤ r`).
-/

namespace PiTower.Staging.W9A3AllHeightMinimalAlgOde

open MvPolynomial Matrix
open PiTower.Round8MinimalAlgOdeOrder
open PiTower.Round8TowerNonHolonomic (IsHolonomic)

/-! ## Section 1: Iterated Formal Derivation `iterD`, Leibniz Rule & `UPoly` Recurrence -/

/-- Iterated formal derivation `(towerDerivation h)^[k]` on `MvPolynomial (Fin (h + 1)) ℝ`. -/
noncomputable def iterD (h : ℕ) : ℕ → MvPolynomial (Fin (h + 1)) ℝ → MvPolynomial (Fin (h + 1)) ℝ
  | 0, P => P
  | k + 1, P => towerDerivation h (iterD h k P)

@[simp]
theorem iterD_zero (h : ℕ) (P : MvPolynomial (Fin (h + 1)) ℝ) : iterD h 0 P = P := rfl

@[simp]
theorem iterD_succ (h k : ℕ) (P : MvPolynomial (Fin (h + 1)) ℝ) :
    iterD h (k + 1) P = towerDerivation h (iterD h k P) := rfl

theorem iterD_succ_right (h : ℕ) : ∀ (k : ℕ) (P : MvPolynomial (Fin (h + 1)) ℝ),
    iterD h (k + 1) P = iterD h k (towerDerivation h P)
  | 0, _ => rfl
  | k + 1, P => by
    rw [iterD_succ, iterD_succ_right h k P, ← iterD_succ]

theorem jetPoly_eq_iterD (h : ℕ) : ∀ k : ℕ, jetPoly h k = iterD h k (varTower h h)
  | 0 => rfl
  | k + 1 => by
    dsimp [jetPoly, iterD]
    rw [jetPoly_eq_iterD h k]

@[simp]
theorem towerDerivation_C (h : ℕ) (a : ℝ) :
    towerDerivation h (C a) = 0 :=
  (towerDerivation h).map_algebraMap a

@[simp]
theorem evalAt_C (h : ℕ) (a : ℝ) : evalAt h (C a) = a := eval_C a

@[simp]
theorem evalPDeriv_C (h : ℕ) (j : Fin (h + 1)) (a : ℝ) :
    evalPDeriv h j (C a) = 0 := by
  simp [evalPDeriv]

@[simp]
theorem evalAt_sum {ι : Type*} (h : ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin (h + 1)) ℝ) :
    evalAt h (∑ i ∈ s, f i) = ∑ i ∈ s, evalAt h (f i) :=
  map_sum (eval (xZeroOne h)) f s

@[simp]
theorem evalPDeriv_sum {ι : Type*} (h : ℕ) (j : Fin (h + 1)) (s : Finset ι)
    (f : ι → MvPolynomial (Fin (h + 1)) ℝ) :
    evalPDeriv h j (∑ i ∈ s, f i) = ∑ i ∈ s, evalPDeriv h j (f i) := by
  simp [evalPDeriv]

/-- Ring-valued step reindexing identity for binomial derivative recurrences. -/
theorem sum_range_step_reindex_ring {R : Type*} [CommRing R] (n : ℕ) (a b c : ℕ → R)
    (ha_zero : a (n + 1) = 0) (hc0 : a 0 = c 0)
    (hck : ∀ k, a (k + 1) + b k = c (k + 1)) :
    ∑ k ∈ Finset.range (n + 1), (a k + b k) = ∑ k ∈ Finset.range (n + 2), c k := by
  have ha_ext : ∑ k ∈ Finset.range (n + 1), a k = a 0 + ∑ k ∈ Finset.range (n + 1), a (k + 1) := by
    calc ∑ k ∈ Finset.range (n + 1), a k
        = ∑ k ∈ Finset.range (n + 1), a k + a (n + 1) := by rw [ha_zero, add_zero]
      _ = ∑ k ∈ Finset.range (n + 2), a k := (Finset.sum_range_succ a (n + 1)).symm
      _ = (∑ k ∈ Finset.range (n + 1), a (k + 1)) + a 0 := Finset.sum_range_succ' a (n + 1)
      _ = a 0 + ∑ k ∈ Finset.range (n + 1), a (k + 1) := add_comm _ _
  rw [Finset.sum_add_distrib, ha_ext, add_assoc, ← Finset.sum_add_distrib,
    Finset.sum_range_succ' c (n + 1), add_comm (∑ k ∈ Finset.range (n + 1), c (k + 1)) (c 0), hc0]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hck k

/-- Leibniz rule for the iterated formal derivation `iterD h k (p * q)`. -/
theorem iterD_mul (h : ℕ) : ∀ (k : ℕ) (p q : MvPolynomial (Fin (h + 1)) ℝ),
    iterD h k (p * q) =
      ∑ i ∈ Finset.range (k + 1),
        C (k.choose i : ℝ) * iterD h i p * iterD h (k - i) q
  | 0, p, q => by simp
  | k + 1, p, q => by
    rw [iterD_succ, iterD_mul h k p q, map_sum]
    let a : ℕ → MvPolynomial (Fin (h + 1)) ℝ := fun i =>
      C (k.choose i : ℝ) * iterD h i p * iterD h (k + 1 - i) q
    let b : ℕ → MvPolynomial (Fin (h + 1)) ℝ := fun i =>
      C (k.choose i : ℝ) * iterD h (i + 1) p * iterD h (k - i) q
    let c : ℕ → MvPolynomial (Fin (h + 1)) ℝ := fun i =>
      C ((k + 1).choose i : ℝ) * iterD h i p * iterD h (k + 1 - i) q
    have hterm : (∑ x ∈ Finset.range (k + 1),
        (towerDerivation h) (C (k.choose x : ℝ) * iterD h x p * iterD h (k - x) q)) =
        ∑ i ∈ Finset.range (k + 1), (a i + b i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : k + 1 - i = (k - i) + 1 := Nat.succ_sub hik
      dsimp [a, b]
      rw [hsub]
      simp only [towerDerivation_mul, towerDerivation_C, zero_mul, zero_add, iterD_succ]
      ring
    rw [hterm]
    refine sum_range_step_reindex_ring k a b c ?_ ?_ (fun i => ?_)
    · dsimp [a]
      simp
    · dsimp [a, c]
      simp
    · dsimp [a, b, c]
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add, map_add]
      ring

/-- Multiplier polynomial `UPoly h r = LPoly h r * varTower h r`. -/
noncomputable def UPoly (h r : ℕ) : MvPolynomial (Fin (h + 1)) ℝ :=
  LPoly h r * varTower h r

theorem varTower_succ_eq_X {h r : ℕ} (hr : r < h) :
    varTower h (r + 1) = X ⟨r + 1, Nat.succ_lt_succ hr⟩ := by
  have hlt : r + 1 < h + 1 := Nat.succ_lt_succ hr
  simp [varTower, hlt]

theorem towerDerivation_varTower_succ {h r : ℕ} (hr : r < h) :
    towerDerivation h (varTower h (r + 1)) = UPoly h r * varTower h (r + 1) := by
  rw [varTower_succ_eq_X hr, towerDerivation_X]
  rfl

theorem UPoly_succ_eq {h m : ℕ} (hm : m < h) :
    UPoly h (m + 1) =
      varTower h (m + 1) + X 0 * towerDerivation h (varTower h (m + 1)) := by
  dsimp [UPoly, LPoly]
  rw [towerDerivation_varTower_succ hm]
  dsimp [UPoly]
  ring

theorem UPoly_eq_varTower_add_X_zero_mul {h r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ h) :
    UPoly h r = varTower h r + X 0 * towerDerivation h (varTower h r) := by
  rcases Nat.exists_eq_add_of_le' hr1 with ⟨m, rfl⟩
  exact UPoly_succ_eq (by omega)

theorem towerDerivation_X_zero (h : ℕ) :
    towerDerivation h (X (0 : Fin (h + 1))) = 1 := by
  rw [towerDerivation_X]
  rfl

/-- Exact iterated derivation formula for `UPoly h r` (`1 ≤ r ≤ h`):
`D^{[i]}(UPoly h r) = (i + 1) * D^{[i]}(varTower h r) + X 0 * D^{[i + 1]}(varTower h r)`. -/
theorem iterD_UPoly {h r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ h) : ∀ i : ℕ,
    iterD h i (UPoly h r) =
      C ((i + 1 : ℕ) : ℝ) * iterD h i (varTower h r) +
        X 0 * iterD h (i + 1) (varTower h r)
  | 0 => by
    simp only [iterD_zero, iterD_succ, Nat.zero_add, Nat.cast_one, map_one, one_mul]
    exact UPoly_eq_varTower_add_X_zero_mul hr1 hr
  | i + 1 => by
    rw [iterD_succ, iterD_UPoly hr1 hr i, map_add, towerDerivation_mul, towerDerivation_mul,
      towerDerivation_C, towerDerivation_X_zero, zero_mul, zero_add, one_mul,
      ← iterD_succ, ← iterD_succ]
    have hcast : ((i + 1 + 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, map_add, map_one]
    ring

/-! ## Section 2: Anti-Triangular Jacobian Structure at `xZeroOne h` -/

@[simp]
theorem evalAt_varTower {h r : ℕ} (hr : r ≤ h) :
    evalAt h (varTower h r) = 1 := by
  cases r with
  | zero => simp [varTower]
  | succ m =>
    rw [varTower_succ_eq_X (by omega), evalAt_X]
    simp

theorem evalAt_X_zero_mul (h : ℕ) (P : MvPolynomial (Fin (h + 1)) ℝ) :
    evalAt h (X 0 * P) = 0 := by
  simp

theorem evalPDeriv_X_zero_mul {h : ℕ} {j : Fin (h + 1)} (hj : 1 ≤ j.1)
    (P : MvPolynomial (Fin (h + 1)) ℝ) :
    evalPDeriv h j (X 0 * P) = 0 := by
  have hj0 : (0 : Fin (h + 1)) ≠ j := by
    intro h0
    have : (0 : ℕ) = j.1 := congrArg Fin.val h0
    omega
  simp [hj0]

theorem evalAt_iterD_UPoly {h r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ h) (i : ℕ) :
    evalAt h (iterD h i (UPoly h r)) =
      ((i + 1 : ℕ) : ℝ) * evalAt h (iterD h i (varTower h r)) := by
  rw [iterD_UPoly hr1 hr i, evalAt_add, evalAt_mul, evalAt_C, evalAt_X_zero_mul, add_zero]

theorem evalPDeriv_iterD_UPoly {h r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ h)
    {j : Fin (h + 1)} (hj : 1 ≤ j.1) (i : ℕ) :
    evalPDeriv h j (iterD h i (UPoly h r)) =
      ((i + 1 : ℕ) : ℝ) * evalPDeriv h j (iterD h i (varTower h r)) := by
  rw [iterD_UPoly hr1 hr i, evalPDeriv_add, evalPDeriv_mul, evalPDeriv_C, zero_mul, zero_add,
    evalAt_C, evalPDeriv_X_zero_mul hj, add_zero]

/-- Recurrence at `xZeroOne h` for `∂/∂X_j (D^{[k + 1]}(varTower h (r + 1)))` (`j ≥ 1, 1 ≤ r < h`). -/
theorem evalPDeriv_iterD_succ_varTower_succ {h r : ℕ} (hr1 : 1 ≤ r) (hr : r < h)
    {j : Fin (h + 1)} (hj : 1 ≤ j.1) (k : ℕ) :
    evalPDeriv h j (iterD h (k + 1) (varTower h (r + 1))) =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ((i + 1 : ℕ) : ℝ) *
          (evalPDeriv h j (iterD h i (varTower h r)) *
              evalAt h (iterD h (k - i) (varTower h (r + 1))) +
            evalAt h (iterD h i (varTower h r)) *
              evalPDeriv h j (iterD h (k - i) (varTower h (r + 1)))) := by
  rw [iterD_succ_right, towerDerivation_varTower_succ hr, iterD_mul, evalPDeriv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr_le : r ≤ h := Nat.le_of_lt hr
  simp only [evalPDeriv_mul, evalPDeriv_C, zero_mul, zero_add, evalAt_mul, evalAt_C,
    evalAt_iterD_UPoly hr1 hr_le, evalPDeriv_iterD_UPoly hr1 hr_le hj]
  ring

/-- **Strict Lower-Anti-Diagonal Vanishing (`j + k < m`):**
For every `k : ℕ`, `m ≤ h`, and `j : Fin (h + 1)` with `1 ≤ j.1` and `j.1 + k < m`,
`(pderiv j (iterD h k (varTower h m))).eval (xZeroOne h) = 0`. -/
theorem evalPDeriv_iterD_varTower_eq_zero {h : ℕ} :
    ∀ (k : ℕ) {m : ℕ} (_hm : m ≤ h) (j : Fin (h + 1)) (_hj : 1 ≤ j.1) (_hlt : j.1 + k < m),
      evalPDeriv h j (iterD h k (varTower h m)) = 0
  | k, m, hm, j, hj, hlt => by
    cases k with
    | zero =>
      rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ m) with ⟨r, rfl⟩
      rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDeriv_X]
      have hne : (⟨r + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (h + 1)) ≠ j := by
        intro heq
        have : r + 1 = j.1 := congrArg Fin.val heq
        omega
      simp [hne]
    | succ k' =>
      rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ m) with ⟨r, rfl⟩
      have hr1 : 1 ≤ r := by omega
      have hr : r < h := by omega
      rw [evalPDeriv_iterD_succ_varTower_succ hr1 hr hj k']
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : evalPDeriv h j (iterD h i (varTower h r)) = 0 :=
        evalPDeriv_iterD_varTower_eq_zero i (Nat.le_of_lt hr) j hj (by omega)
      have h2 : evalPDeriv h j (iterD h (k' - i) (varTower h (r + 1))) = 0 :=
        evalPDeriv_iterD_varTower_eq_zero (k' - i) hm j hj (by omega)
      rw [h1, h2]
      ring
termination_by k => k

/-- **Exact Anti-Diagonal Factorial Formula (`j + k = m`):**
For every `k : ℕ`, `m ≤ h`, and `j : Fin (h + 1)` with `1 ≤ j.1` and `j.1 + k = m`,
`(pderiv j (iterD h k (varTower h m))).eval (xZeroOne h) = k!`. -/
theorem evalPDeriv_iterD_varTower_diag {h : ℕ} :
    ∀ (k : ℕ) {m : ℕ} (_hm : m ≤ h) (j : Fin (h + 1)) (_hj : 1 ≤ j.1) (_hdiag : j.1 + k = m),
      evalPDeriv h j (iterD h k (varTower h m)) = (k.factorial : ℝ)
  | 0, m, hm, j, hj, hdiag => by
    rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ m) with ⟨r, rfl⟩
    rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDeriv_X]
    have heq : (⟨r + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (h + 1)) = j := by
      ext
      dsimp
      omega
    simp [heq]
  | k + 1, m, hm, j, hj, hdiag => by
    rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ m) with ⟨r, rfl⟩
    have hr1 : 1 ≤ r := by omega
    have hr : r < h := by omega
    rw [evalPDeriv_iterD_succ_varTower_succ hr1 hr hj k, Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range k,
        (k.choose i : ℝ) * ((i + 1 : ℕ) : ℝ) *
          (evalPDeriv h j (iterD h i (varTower h r)) *
              evalAt h (iterD h (k - i) (varTower h (r + 1))) +
            evalAt h (iterD h i (varTower h r)) *
              evalPDeriv h j (iterD h (k - i) (varTower h (r + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have h1 : evalPDeriv h j (iterD h i (varTower h r)) = 0 :=
        evalPDeriv_iterD_varTower_eq_zero i (Nat.le_of_lt hr) j hj (by omega)
      have h2 : evalPDeriv h j (iterD h (k - i) (varTower h (r + 1))) = 0 :=
        evalPDeriv_iterD_varTower_eq_zero (k - i) hm j hj (by omega)
      rw [h1, h2]
      ring
    have hlast2 : evalPDeriv h j (iterD h 0 (varTower h (r + 1))) = 0 :=
      evalPDeriv_iterD_varTower_eq_zero 0 hm j hj (by omega)
    have hih : evalPDeriv h j (iterD h k (varTower h r)) = (k.factorial : ℝ) :=
      evalPDeriv_iterD_varTower_diag k (Nat.le_of_lt hr) j hj (by omega)
    rw [hlow, zero_add, Nat.sub_self, hlast2, hih, iterD_zero, evalAt_varTower hm,
      Nat.choose_self, Nat.factorial_succ]
    push_cast
    ring

/-! ## Section 3: All-Height Superfactorial Jacobian Determinant -/

/-- The `(h + 1) × (h + 1)` evaluated Jacobian matrix of `odeJetPolyPred h` at `xZeroOne h`. -/
noncomputable def jacOdeJetPolyPredEval (h : ℕ) :
    Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ :=
  Matrix.of fun j i => eval (xZeroOne h) (pderiv j (odeJetPolyPred h i))

/-- The lower-right `h × h` submatrix of `jacOdeJetPolyPredEval h`. -/
noncomputable def jacOdeJetSub (h : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
  (jacOdeJetPolyPredEval h).submatrix Fin.succ Fin.succ

/-- Row-reversed `h × h` submatrix, which is upper triangular with diagonal `k!`. -/
noncomputable def jacOdeJetRev (h : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
  (jacOdeJetSub h).submatrix Fin.revPerm id

theorem det_jacOdeJetPolyPredEval_eq_sub (h : ℕ) :
    (jacOdeJetPolyPredEval h).det = (jacOdeJetSub h).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h00 : jacOdeJetPolyPredEval h 0 0 = 1 := by
    simp [jacOdeJetPolyPredEval, odeJetPolyPred]
  have hcol0 : ∀ j : Fin h, jacOdeJetPolyPredEval h j.succ 0 = 0 := by
    intro j
    have hne : (0 : Fin (h + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [jacOdeJetPolyPredEval, odeJetPolyPred, hne]
  have hsum0 : ∑ i : Fin h,
      (-1 : ℝ) ^ (i.succ : ℕ) * jacOdeJetPolyPredEval h i.succ 0 *
        ((jacOdeJetPolyPredEval h).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hcol0 i, mul_zero, zero_mul]
  rw [h00, hsum0, add_zero]
  simp [jacOdeJetSub, Fin.succAbove_zero]

theorem jacOdeJetRev_apply (h : ℕ) (r k : Fin h) :
    jacOdeJetRev h r k = evalPDeriv h r.rev.succ (iterD h k.1 (varTower h h)) := by
  dsimp [jacOdeJetRev, jacOdeJetSub, jacOdeJetPolyPredEval, evalPDeriv, odeJetPolyPred]
  rw [Fin.revPerm_apply, jetPoly_eq_iterD]

theorem isUpperTriangular_jacOdeJetRev (h : ℕ) :
    (jacOdeJetRev h).IsUpperTriangular := by
  intro r k hkr
  rw [jacOdeJetRev_apply]
  have hrev : (r.rev.succ : ℕ) = h - r.1 := by
    rw [Fin.val_succ, Fin.val_rev]
    omega
  have hj1 : 1 ≤ (r.rev.succ : ℕ) := by omega
  have hlt : (r.rev.succ : ℕ) + k.1 < h := by
    have : k.1 < r.1 := hkr
    omega
  exact evalPDeriv_iterD_varTower_eq_zero k.1 le_rfl r.rev.succ hj1 hlt

theorem jacOdeJetRev_diag (h : ℕ) (r : Fin h) :
    jacOdeJetRev h r r = (r.1.factorial : ℝ) := by
  rw [jacOdeJetRev_apply]
  have hrev : (r.rev.succ : ℕ) = h - r.1 := by
    rw [Fin.val_succ, Fin.val_rev]
    omega
  have hj1 : 1 ≤ (r.rev.succ : ℕ) := by omega
  have hdiag : (r.rev.succ : ℕ) + r.1 = h := by omega
  exact evalPDeriv_iterD_varTower_diag r.1 le_rfl r.rev.succ hj1 hdiag

theorem det_jacOdeJetRev (h : ℕ) :
    (jacOdeJetRev h).det = ∏ k ∈ Finset.range h, (k.factorial : ℝ) := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_jacOdeJetRev h)]
  rw [← Fin.prod_univ_eq_prod_range (fun k : ℕ => (k.factorial : ℝ)) h]
  refine Finset.prod_congr rfl fun r _ => jacOdeJetRev_diag h r

/-- **All-Height Superfactorial Jacobian Determinant (`abs_det_jac_odeJetPolyPred_all_heights`):**
At `xZeroOne h = (0, 1, ..., 1)`, the absolute value of the Jacobian determinant of
`odeJetPolyPred h` equals the superfactorial `∏_{k=0}^{h-1} k!`. -/
theorem abs_det_jac_odeJetPolyPred_all_heights (h : ℕ) :
    |(jacOdeJetPolyPredEval h).det| = ∏ k ∈ Finset.range h, (k.factorial : ℝ) := by
  rw [det_jacOdeJetPolyPredEval_eq_sub]
  have hperm : (jacOdeJetRev h).det = (Equiv.Perm.sign (@Fin.revPerm h) : ℝ) * (jacOdeJetSub h).det :=
    Matrix.det_permute Fin.revPerm (jacOdeJetSub h)
  have habs_perm : |(jacOdeJetRev h).det| = |(jacOdeJetSub h).det| := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (@Fin.revPerm h)) with hu | hu <;>
      simp [hperm, hu]
  rw [← habs_perm, det_jacOdeJetRev, abs_of_pos]
  refine Finset.prod_pos fun k _ => ?_
  exact_mod_cast Nat.factorial_pos k

/-- The evaluated Jacobian determinant of `odeJetPolyPred h` at `xZeroOne h` is nonzero for every `h : ℕ`. -/
theorem det_jac_odeJetPolyPred_ne_zero (h : ℕ) :
    (jacOdeJetPolyPredEval h).det ≠ 0 := by
  rw [← abs_ne_zero, abs_det_jac_odeJetPolyPred_all_heights]
  refine ne_of_gt (Finset.prod_pos fun k _ => ?_)
  exact_mod_cast Nat.factorial_pos k

/-! ## Section 4: All-Height Exact Minimal Algebraic ODE Order & Linear vs. Nonlinear Dichotomy -/

/-- For every `h : ℕ`, the `h + 1` polynomials `odeJetPolyPred h` are algebraically independent over `ℝ`. -/
theorem algIndep_odeJetPolyPred_all_heights (h : ℕ) :
    AlgebraicIndependent ℝ (odeJetPolyPred h) :=
  algIndep_mvPoly_of_jacobian_det_eval_ne_zero (odeJetPolyPred h) (xZeroOne h)
    (det_jac_odeJetPolyPred_ne_zero h)

/-- For every `m : ℕ`, the order-`m` analytic jet `(s, towerGen (m + 1), ..., (towerGen (m + 1))^{(m)})`
is algebraically independent over `ℝ`. -/
theorem algIndep_odeJet_pred_towerGen_succ (m : ℕ) :
    AlgebraicIndependent ℝ (odeJet m (towerGen (m + 1))) :=
  algIndep_odeJet_of_algIndep_odeJetPolyPred m (algIndep_odeJetPolyPred_all_heights (m + 1))

theorem not_satisfiesAlgOde_pred_towerGen_succ (m : ℕ) :
    ¬ SatisfiesAlgOde m (towerGen (m + 1)) := by
  rw [satisfiesAlgOde_iff_not_algIndep]
  exact not_not.mpr (algIndep_odeJet_pred_towerGen_succ m)

/-- **All-Height Lower Bound (`not_satisfiesAlgOde_pred_all_heights`):**
For every height `h ≥ 1`, `towerGen h` satisfies NO algebraic ODE of order `h - 1`. -/
theorem not_satisfiesAlgOde_pred_all_heights :
    ∀ h ≥ 1, ¬ SatisfiesAlgOde (h - 1) (towerGen h) := by
  intro h hh
  rcases Nat.exists_eq_add_of_le' hh with ⟨m, rfl⟩
  simpa using not_satisfiesAlgOde_pred_towerGen_succ m

theorem not_satisfiesAlgOde_of_lt_all_heights {h r : ℕ} (hr : r < h) :
    ¬ SatisfiesAlgOde r (towerGen h) := by
  have hh : 1 ≤ h := by omega
  have hr_le : r ≤ h - 1 := by omega
  intro hode
  exact not_satisfiesAlgOde_pred_all_heights h hh (satisfiesAlgOde_mono hr_le hode)

/-- **Main All-Height Exact Minimal Algebraic ODE Order Characterization (`satisfiesAlgOde_towerGen_iff_all_heights`):**
For EVERY height `h : ℕ` and EVERY differential order `r : ℕ`, `towerGen h` satisfies a nontrivial
nonlinear algebraic ODE of order `r` over `ℝ` if and only if `h ≤ r`. -/
theorem satisfiesAlgOde_towerGen_iff_all_heights (h r : ℕ) :
    SatisfiesAlgOde r (towerGen h) ↔ h ≤ r := by
  constructor
  · intro hode
    by_contra hlt
    exact not_satisfiesAlgOde_of_lt_all_heights (by omega) hode
  · intro hr
    exact satisfiesAlgOde_mono hr (satisfiesAlgOde_towerGen_all_heights h)

/-- **Unconditional All-Height Exact Minimal Order Theorem (`minimal_alg_ode_order_all_heights`):**
For every height `h : ℕ`, `towerGen h` satisfies a nontrivial algebraic ODE of order `h` and
satisfies no algebraic ODE of any order `r < h`. -/
theorem minimal_alg_ode_order_all_heights (h : ℕ) :
    SatisfiesAlgOde h (towerGen h) ∧ ∀ r < h, ¬ SatisfiesAlgOde r (towerGen h) :=
  ⟨satisfiesAlgOde_towerGen_all_heights h, fun _ hr => not_satisfiesAlgOde_of_lt_all_heights hr⟩

/-- **All-Height O3 True-Negative Control:**
Order-0 algebraic ODE holds at `h = 0` (`y - 1 = 0`) and fails at every positive height `h ≥ 1`. -/
theorem o3_not_satisfiesAlgOde_zero_for_all_pos_heights :
    SatisfiesAlgOde 0 (towerGen 0) ∧ ∀ h ≥ 1, ¬ SatisfiesAlgOde 0 (towerGen h) :=
  ⟨satisfiesAlgOde_towerGen_zero, fun _ hh => not_satisfiesAlgOde_of_lt_all_heights hh⟩

/-- For every `h, r : ℕ` with `r < h`, `towerGen h` satisfies no homogeneous linear ODE of order `r`. -/
theorem not_isLinearOdeOfOrder_of_lt_all_heights {h r : ℕ} (hr : r < h) :
    ¬ IsLinearOdeOfOrder r (towerGen h) :=
  fun hlin => not_satisfiesAlgOde_of_lt_all_heights hr (satisfiesAlgOde_of_isLinearOdeOfOrder hlin)

theorem nonHolonomic_towerGen_eq :
    PiTower.Round8TowerNonHolonomic.towerGen = towerGen := by
  funext h s
  induction h with
  | zero => rfl
  | succ h ih =>
    simp [PiTower.Round8TowerNonHolonomic.towerGen_succ, towerGen_succ, ih]

theorem isHolonomic_towerGen_iff_all_heights (h : ℕ) :
    IsHolonomic (towerGen h) ↔ h ≤ 1 := by
  rw [← nonHolonomic_towerGen_eq]
  exact PiTower.Round8TowerNonHolonomic.holonomic_towerGen_iff h

/-- **All-Height Linear vs. Nonlinear Differential Dichotomy (`all_height_linear_vs_nonlinear_ode_dichotomy`):**
For every tower height `h ≥ 2`:
1. `towerGen h` has **infinite linear ODE order** (`¬ IsHolonomic (towerGen h)`), and
2. `towerGen h` has **exact finite minimal nonlinear algebraic ODE order `h`**
   (`∀ r : ℕ, SatisfiesAlgOde r (towerGen h) ↔ h ≤ r`). -/
theorem all_height_linear_vs_nonlinear_ode_dichotomy :
    ∀ h ≥ 2,
      ¬ IsHolonomic (towerGen h) ∧
        (∀ r : ℕ, SatisfiesAlgOde r (towerGen h) ↔ h ≤ r) := by
  intro h hh
  refine ⟨?_, fun r => satisfiesAlgOde_towerGen_iff_all_heights h r⟩
  rw [isHolonomic_towerGen_iff_all_heights]
  omega

/-- Specialization to base `π` (`towerGen h (Real.log Real.pi) = ^h π`) for all heights `h ≥ 2`. -/
theorem tetration_pi_all_height_ode_dichotomy :
    ∀ h ≥ 2,
      towerGen h (Real.log Real.pi) = PiTower.tetration Real.pi h ∧
        ¬ IsHolonomic (towerGen h) ∧
        (∀ r : ℕ, SatisfiesAlgOde r (towerGen h) ↔ h ≤ r) :=
  fun h hh => ⟨towerGen_log_pi_eq_tetration h, all_height_linear_vs_nonlinear_ode_dichotomy h hh⟩

end PiTower.Staging.W9A3AllHeightMinimalAlgOde
