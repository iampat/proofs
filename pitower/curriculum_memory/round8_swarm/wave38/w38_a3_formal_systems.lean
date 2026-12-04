import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-
# Wave 38 leaf A3: formal linear systems `G' = G N` over `K⟦X⟧`

In characteristic zero, the matrix system `G' = G N` over formal power series has a solution with
`G(0) = 1` (the coefficients are defined by recursion on the degree,
`(n + 1) G_{n + 1} = ∑_{i + j = n} G_i N_j`), and the row system `v' = v N` has only the zero
solution with `v(0) = 0` (strong induction on the coefficients).
-/

namespace PiTower.Staging.W38A3FormalSystems

noncomputable section

open scoped PowerSeries
open Finset

variable {K : Type*} [Field K] {m : ℕ}

/-- The coefficient matrices of the fundamental matrix of `G' = G N`: `fundCoeff N 0 = 1` and
`(n + 1) • fundCoeff N (n + 1) = ∑_{k ≤ n} fundCoeff N k * N_{n - k}`, where `N_b` is the matrix of
`b`-th coefficients of `N`. -/
private def fundCoeff (N : Matrix (Fin m) (Fin m) K⟦X⟧) : ℕ → Matrix (Fin m) (Fin m) K
  | 0 => 1
  | n + 1 => ((n : K) + 1)⁻¹ •
      ∑ k ∈ (range (n + 1)).attach,
        fundCoeff N k * N.map (PowerSeries.coeff (n - (k : ℕ)))
  decreasing_by have := Finset.mem_range.mp k.2; omega

/-- The recursion for the coefficient matrices, with the factor `n + 1` cleared. -/
private theorem fundCoeff_succ_smul [CharZero K] (N : Matrix (Fin m) (Fin m) K⟦X⟧) (n : ℕ) :
    ((n : K) + 1) • fundCoeff N (n + 1) =
      ∑ k ∈ range (n + 1), fundCoeff N k * N.map (PowerSeries.coeff (n - k)) := by
  have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [fundCoeff, smul_smul, mul_inv_cancel₀ hn, one_smul,
    Finset.sum_attach (range (n + 1)) (fun k => fundCoeff N k * N.map (PowerSeries.coeff (n - k)))]

/-- The fundamental matrix of `G' = G N`, assembled from `fundCoeff`. -/
private def fundMatrix (N : Matrix (Fin m) (Fin m) K⟦X⟧) : Matrix (Fin m) (Fin m) K⟦X⟧ :=
  Matrix.of fun i j => PowerSeries.mk fun n => fundCoeff N n i j

private lemma coeff_rowMul (v : Fin m → K⟦X⟧) (N : Matrix (Fin m) (Fin m) K⟦X⟧) (j : Fin m)
    (n : ℕ) :
    PowerSeries.coeff n (∑ k, v k * N k j) =
      ∑ l ∈ range (n + 1), ∑ k, PowerSeries.coeff l (v k) * PowerSeries.coeff (n - l) (N k j) := by
  simp only [map_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_comm

/-- **Fundamental matrix.** In characteristic zero, `G' = G N` over `K⟦X⟧` has a solution with
`G(0) = 1`. -/
theorem exists_fundamental_matrix {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (N : Matrix (Fin m) (Fin m) K⟦X⟧) :
    ∃ G : Matrix (Fin m) (Fin m) K⟦X⟧,
      (∀ i j, PowerSeries.constantCoeff (G i j) = (1 : Matrix (Fin m) (Fin m) K) i j) ∧
      ∀ i j, PowerSeries.derivative (G i j) = ∑ k, G i k * N k j := by
  refine ⟨fundMatrix N, fun i j => ?_, fun i j => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, fundMatrix, Matrix.of_apply,
      PowerSeries.coeff_mk, fundCoeff]
  · ext n
    rw [PowerSeries.coeff_derivative, coeff_rowMul (fun k => fundMatrix N i k)]
    simp only [fundMatrix, Matrix.of_apply, PowerSeries.coeff_mk]
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) K => M i j) (fundCoeff_succ_smul N n)
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.map_apply] at h
    rw [← h]
    ring

/-- **Uniqueness for `v' = v N`.** A solution of the row system `v' = v N` over `K⟦X⟧` with
`v(0) = 0` vanishes, in characteristic zero. -/
theorem ode_solution_unique_zero {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (N : Matrix (Fin m) (Fin m) K⟦X⟧) (v : Fin m → K⟦X⟧)
    (hv : ∀ j, PowerSeries.derivative (v j) = ∑ k, v k * N k j)
    (h0 : ∀ j, PowerSeries.constantCoeff (v j) = 0) : v = 0 := by
  have key : ∀ n j, PowerSeries.coeff n (v j) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j
      rcases n with _ | n
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0 j]
      · have h := congrArg (PowerSeries.coeff n) (hv j)
        rw [PowerSeries.coeff_derivative, coeff_rowMul v N j n] at h
        have hs : ∑ l ∈ range (n + 1), ∑ k,
            PowerSeries.coeff l (v k) * PowerSeries.coeff (n - l) (N k j) = 0 := by
          refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun k _ => ?_
          rw [ih l (by have := Finset.mem_range.mp hl; omega) k, zero_mul]
        rw [hs] at h
        have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        exact (mul_eq_zero.mp h).resolve_right hn
  funext j
  ext n
  rw [key n j]
  simp

end

end PiTower.Staging.W38A3FormalSystems
