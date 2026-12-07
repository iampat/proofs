import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.Round8Tet4WeakeningChain

/-!
# Round 9, Line 2 staging: the trivial weakening `Transcendental ℚ (^4 π)`

Purpose: record, with kernel checks, that the candidate `R' := Transcendental ℚ (^4 π)` meets the
four literal conditions of the Line 2 goal:

1. the Round 2 reduction implies `R'` (already in `MinimalHypotheses`, cited here);
2. `R'` implies the target;
3. `R'` does not contain the pure step (it is a statement about the single number `^4 π`);
4. `R'` is false in both Lock-1 models M1 (`lock1_t42_kills_lattice_without_pureRelativeStep`) and
   M2 (`lock1_degenerate_kills_pureRelativeStep_alone`): in each, `E (w₃ * ℓ) = N` is algebraic.

This is NOT claimed as movement. `R'` is the target strengthened by one word, and its failure in
M1 and M2 is carried by the crux relation `^3 π * log π = log N` itself (CLAUDE.md §1.4,
hypothesis laundering). The file exists to show that the four literal conditions do not exclude
such statements. Novelty: `routine`. Bearing: `none`.
-/

namespace PiTower.Staging.Round9Line2

open PiTower
open PiTower.Round8Tet4WeakeningChain

/-- Condition 1 (citation): the Round 2 reduction implies `Transcendental ℚ (^4 π)`.
Kernel-checked since Round 2 as `linIndep_tet3_and_step5_implies_transcendental_tet4`. -/
theorem round2_implies_tet4_transcendental
    (hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3])
    (hS4 : SchanuelAtPiTower 4) :
    Transcendental ℚ (tetration Real.pi 4) :=
  linIndep_tet3_and_step5_implies_transcendental_tet4 hlin hS4

/-- Condition 2: `Transcendental ℚ (^4 π)` implies the target. -/
theorem tet4_transcendental_implies_not_int
    (h : Transcendental ℚ (tetration Real.pi 4)) :
    ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  apply h
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- An integer is never transcendental over `ℚ`, in any characteristic-zero field. -/
theorem not_transcendental_intCast {K : Type} [Field K] [CharZero K] (N : ℤ) :
    ¬ Transcendental ℚ (N : K) := by
  intro h
  apply h
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (N : ℚ))

/-- Condition 4, model M1: in the Lock-1 model of R8.2 the pure step fails and the model's
`^4 π` value `E (w₃ * ℓ)` is not transcendental. -/
theorem m1_kills_tet4_transcendental (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K)
      (V₃ V₄ : Submodule ℚ K),
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      ¬ ExpFieldPureRelativePredimStep K E V₃ V₄ ∧
      ¬ Transcendental ℚ ((E (w₃ * ℓ) : Kˣ) : K) := by
  obtain ⟨K, i1, i2, _, _, E, i_K, π_K, ℓ, w₂, w₃, V₃, V₄, _, _, _, _, _, hE0, hE1, hE2, hE3,
    hE4, hV3, hV4, _, _, _, _, _, _, _, _, hnot⟩ :=
    lock1_t42_kills_lattice_without_pureRelativeStep N hN
  refine ⟨K, i1, i2, E, i_K, π_K, ℓ, w₂, w₃, V₃, V₄, hE0, hE1, hE2, hE3, hV3, hV4, hnot, ?_⟩
  rw [hE4]
  exact not_transcendental_intCast N

/-- Condition 4, model M2: in the degenerate Lock-1 model the pure step holds and the model's
`^4 π` value `E (w₃ * ℓ)` is not transcendental. -/
theorem m2_kills_tet4_transcendental (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K)
      (V₃ V₄ : Submodule ℚ K),
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧
      V₃ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ]) ∧
      V₄ = Submodule.span ℚ (Set.range ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]) ∧
      ExpFieldPureRelativePredimStep K E V₃ V₄ ∧
      ¬ Transcendental ℚ ((E (w₃ * ℓ) : Kˣ) : K) := by
  obtain ⟨K, i1, i2, _, _, E, i_K, π_K, ℓ, w₂, w₃, V₃, V₄, _, _, _, _, _, hE0, hE1, hE2, hE3,
    hE4, hV3, hV4, _, _, hpure, _, _⟩ :=
    lock1_degenerate_kills_pureRelativeStep_alone N hN
  refine ⟨K, i1, i2, E, i_K, π_K, ℓ, w₂, w₃, V₃, V₄, hE0, hE1, hE2, hE3, hV3, hV4, hpure, ?_⟩
  rw [hE4]
  exact not_transcendental_intCast N

end PiTower.Staging.Round9Line2
