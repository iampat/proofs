import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Ideal.Span
import PiTower.Verified.FrozenRound4

/-!
# Ramanujan `(P, Q, R)` Differential Ring Closure (`PiTower.Verified.RamanujanDifferentialRing`)

Clean-room Lean 4 formalization of Round 4 Target `R4.3a` (Silver):
- Defines the unique `ℚ`-derivation `ramanujanDeriv` on `ℚ[P, Q, R]` (`MvPolynomial (Fin 3) ℚ`)
  realizing Ramanujan's weight-`(2, 4, 6)` differential system
  `D(P) = (P^2 - Q)/12`, `D(Q) = (P*Q - R)/3`, `D(R) = (P*R - Q^2)/2`.
- Proves Jacobi's exact eigenvalue identity `D(Δ) = P * Δ` for the modular discriminant
  polynomial `Δ = Q^3 - R^2`.
- Proves that `Δ ≠ 0` and that `Ideal.span {Δ}` is a nontrivial `D`-invariant ideal
  (`1 ∉ Ideal.span {Δ}`, `P ∉ Ideal.span {Δ}`, and `∀ f ∈ Ideal.span {Δ}, D f ∈ Ideal.span {Δ}`).
- Discharges `PiTower.FrozenRound4.T_R4_3a` as `theorem r4_3a`.
-/

namespace PiTower.RamanujanDifferentialRing

open MvPolynomial

/-- Generator `P = X 0` corresponding to the weight-2 Eisenstein series `E₂`. -/
noncomputable abbrev P : MvPolynomial (Fin 3) ℚ := X 0

/-- Generator `Q = X 1` corresponding to the weight-4 Eisenstein series `E₄`. -/
noncomputable abbrev Q : MvPolynomial (Fin 3) ℚ := X 1

/-- Generator `R = X 2` corresponding to the weight-6 Eisenstein series `E₆`. -/
noncomputable abbrev R : MvPolynomial (Fin 3) ℚ := X 2

/-- The modular discriminant polynomial `Δ = Q^3 - R^2` in `ℚ[P, Q, R]`. -/
noncomputable abbrev Δ : MvPolynomial (Fin 3) ℚ := Q ^ (3 : ℕ) - R ^ (2 : ℕ)

/-- The Ramanujan `ℚ`-derivation `D` on `ℚ[P, Q, R]` defined by
`D(P) = (P^2 - Q)/12`, `D(Q) = (P*Q - R)/3`, `D(R) = (P*R - Q^2)/2`. -/
noncomputable def ramanujanDeriv :
    Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
  MvPolynomial.mkDerivation ℚ
    ![((1 : ℚ) / 12) • (P ^ (2 : ℕ) - Q),
      ((1 : ℚ) / 3) • (P * Q - R),
      ((1 : ℚ) / 2) • (P * R - Q ^ (2 : ℕ))]

theorem ramanujanDeriv_P : ramanujanDeriv P = ((1 : ℚ) / 12) • (P ^ (2 : ℕ) - Q) := by
  simp [ramanujanDeriv, P, Q, MvPolynomial.mkDerivation_X]

theorem ramanujanDeriv_Q : ramanujanDeriv Q = ((1 : ℚ) / 3) • (P * Q - R) := by
  simp [ramanujanDeriv, P, Q, R, MvPolynomial.mkDerivation_X]

theorem ramanujanDeriv_R : ramanujanDeriv R = ((1 : ℚ) / 2) • (P * R - Q ^ (2 : ℕ)) := by
  simp [ramanujanDeriv, P, Q, R, MvPolynomial.mkDerivation_X]

/-- Uniqueness of any `ℚ`-derivation on `ℚ[P, Q, R]` satisfying Ramanujan's differential
equations on the generators `P, Q, R`. -/
theorem ramanujanDeriv_unique
    (D : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
    (hP : D P = ((1 : ℚ) / 12) • (P ^ (2 : ℕ) - Q))
    (hQ : D Q = ((1 : ℚ) / 3) • (P * Q - R))
    (hR : D R = ((1 : ℚ) / 2) • (P * R - Q ^ (2 : ℕ))) :
    D = ramanujanDeriv := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · exact hP.trans ramanujanDeriv_P.symm
  · exact hQ.trans ramanujanDeriv_Q.symm
  · exact hR.trans ramanujanDeriv_R.symm

/-- Jacobi's exact eigenvalue identity: `D(Δ) = P * Δ` where `Δ = Q^3 - R^2`. -/
theorem ramanujanDeriv_delta : ramanujanDeriv Δ = P * Δ := by
  have hQ3 : ramanujanDeriv (Q ^ (3 : ℕ)) = Q ^ (2 : ℕ) * (P * Q - R) := by
    rw [Derivation.leibniz_pow, ramanujanDeriv_Q]
    simp only [Nat.reduceSub, smul_eq_mul, mul_smul_comm]
    rw [← Nat.cast_smul_eq_nsmul ℚ 3, smul_smul]
    norm_num
  have hR2 : ramanujanDeriv (R ^ (2 : ℕ)) = R * (P * R - Q ^ (2 : ℕ)) := by
    rw [Derivation.leibniz_pow, ramanujanDeriv_R]
    simp only [Nat.reduceSub, pow_one, smul_eq_mul, mul_smul_comm]
    rw [← Nat.cast_smul_eq_nsmul ℚ 2, smul_smul]
    norm_num
  dsimp only [Δ]
  rw [map_sub, hQ3, hR2]
  ring

/-- The discriminant polynomial `Δ = Q^3 - R^2` is nonzero (witnessed at `(P, Q, R) = (1, 1, 0)`). -/
theorem delta_ne_zero : Δ ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (![1, 1, 0] : Fin 3 → ℚ)) h
  simp [Δ, Q, R] at hev

/-- Every element of `Ideal.span {Δ}` vanishes upon evaluation at `(P, Q, R) = (1, 1, 1)`. -/
theorem eval_ones_eq_zero_of_mem_delta_ideal {f : MvPolynomial (Fin 3) ℚ}
    (hf : f ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ))) :
    MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℚ) f = 0 := by
  rw [Ideal.mem_span_singleton] at hf
  rcases hf with ⟨g, rfl⟩
  simp [Δ, Q, R]

/-- `Ideal.span {Δ}` is `D`-invariant under `ramanujanDeriv`. -/
theorem delta_ideal_invariant :
    ∀ f ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)),
      ramanujanDeriv f ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  intro f hf
  rw [Ideal.mem_span_singleton] at hf ⊢
  rcases hf with ⟨g, rfl⟩
  refine ⟨P * g + ramanujanDeriv g, ?_⟩
  rw [Derivation.leibniz, ramanujanDeriv_delta]
  simp only [smul_eq_mul]
  ring

/-- All iterates `D^[n](Δ)` remain in the principal ideal `Ideal.span {Δ}`. -/
theorem iterate_ramanujanDeriv_delta_mem (n : ℕ) :
    (ramanujanDeriv^[n]) Δ ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  induction n with
  | zero => exact Ideal.subset_span (Set.mem_singleton Δ)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact delta_ideal_invariant _ ih

/-- The ideal `Ideal.span {Δ}` is proper (`1 ∉ Ideal.span {Δ}`). -/
theorem one_notMem_delta_ideal :
    (1 : MvPolynomial (Fin 3) ℚ) ∉ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  intro h
  have hev := eval_ones_eq_zero_of_mem_delta_ideal h
  simp at hev

/-- The weight-2 generator `P` does not belong to `Ideal.span {Δ}`. -/
theorem P_notMem_delta_ideal :
    P ∉ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) := by
  intro h
  have hev := eval_ones_eq_zero_of_mem_delta_ideal h
  simp [P] at hev

/-- **Round 4 Target `R4.3a` (Silver):** Exact proof of `PiTower.FrozenRound4.T_R4_3a`. -/
theorem r4_3a : PiTower.FrozenRound4.T_R4_3a := by
  refine ⟨ramanujanDeriv, ?_, ?_⟩
  · exact ⟨ramanujanDeriv_P, ramanujanDeriv_Q, ramanujanDeriv_R,
      delta_ne_zero, ramanujanDeriv_delta, delta_ideal_invariant,
      one_notMem_delta_ideal, P_notMem_delta_ideal⟩
  · intro D hD
    exact ramanujanDeriv_unique D hD.1 hD.2.1 hD.2.2.1

end PiTower.RamanujanDifferentialRing
