import Mathlib.NumberTheory.Real.Irrational
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.FrozenRound5

/-!
# Geometric Grids at `T = 0`: `π` on `Icc 1 5`, Euler `exp(i π^k)`, Gel'fond's Quartic Case
(`PiTower.Verified.GeometricGridGelfondQuartic`, Round 5 Track `R5.14a`, Wave 11)

Corollaries of the derivative-free (`T = 0`) `4 × 3` engine
`PiTowerTrdegTwo.ga_gm_trdeg_two_four_three` on GEOMETRIC grids

  `x = (1, β, β², β³)`,  `y = (w, w β, w β²)`,  `x i * y j = w * β ^ (i + j)`.

On such a grid the twelve exponentials `exp (x i * y j)` take only the SIX values
`exp (w * β ^ s)`, `s = 0, …, 5`.  Whenever a corner value (`s = 0`, and in the quartic case also
`s = 4, 5`) is known to be algebraic over the base field, the list of candidates shrinks.  No new
analytic estimate is proved here; every statement is a specialization of the engine.

## Main results
1. **Geometric grid** (`geometric_grid_not_all_algebraic_over`): if `1, β, β², β³` are
   `ℚ`-linearly independent, `w ≠ 0` and `β` is algebraic over `ℚ(θ)`, then one of the six numbers
   `exp (w β^s)`, `s ≤ 5`, is transcendental over `ℚ(θ)`.  Refinements:
   `geometric_grid_exists_transcendental_over` and `geometric_grid_exists_algebraicIndependent`
   (`s ∈ Icc 1 5` when `exp w` is algebraic over `ℚ(θ)`),
   `transcendental_ratio_exists_algebraicIndependent` (every transcendental `β` with `θ = β`) and
   `geometric_grid_exists_algebraicIndependent_pair` (algebraic `β` of degree at least four: two
   of the six values are algebraically independent).
2. **Pure `π`-tower on `Icc 1 5`** (`pi_tower_exists_algebraicIndependent_five`, the
   pre-registered `FrozenRound5.T_R5_pi_trdeg2_five`):
   `∃ k ∈ Finset.Icc 1 5, AlgebraicIndependent ℚ ![π, π ^ (π ^ k)]`, with the five-fold
   disjunction and `2 ≤ trdeg_ℚ ℚ(π, π^π, π^(π²), π^(π³), π^(π⁴), π^(π⁵))`
   (`two_le_trdeg_piTowerSetFive`, `two_le_trdeg_field_piTowerSetFive`).  It is the case `a = π`
   of `pi_base_tower_exists_algebraicIndependent`: for every real `a > 0`, `a ≠ 1`, algebraic over
   `ℚ(π)`, one of `a^π, a^(π²), …, a^(π⁵)` is algebraically independent of `π`.
3. **Euler–geometric** (`euler_geometric_exists_algebraicIndependent`, the pre-registered
   `FrozenRound5.T_R5_euler_geometric_trdeg2`):
   `∃ k ∈ Finset.Icc 2 6, AlgebraicIndependent ℚ ![π, exp (i π^k)]`, with
   `2 ≤ trdeg_ℚ ℚ(π, e^(iπ²), …, e^(iπ⁶))`.
4. **Height four.**  Unconditionally (`tet4_geometric_grid_exists_algebraicIndependent`) one of
   the six numbers `π ^ (³π · π^s)`, `s ≤ 5`, is algebraically independent of `π`; the member
   `s = 0` is `⁴π`.  The CONDITIONAL statement `tet4_int_forces_geometric_partner` takes the
   hypothesis `⁴π ∈ ℤ` and concludes `s ∈ Icc 1 5`.
5. **Gel'fond's theorem in degree four** (`gelfond_quartic_exists_algebraicIndependent`): for
   every `β` with `(minpoly ℚ β).natDegree = 4` and every `w ≠ 0` with `exp w` algebraic, two of
   `exp (w β)`, `exp (w β²)`, `exp (w β³)` are algebraically independent over `ℚ`
   (span form: `gelfond_quartic_exists_algebraicIndependent_of_span`; over an arbitrary `ℚ(θ)`:
   `gelfond_quartic_exists_transcendental_over`).  The instance `β = 2^(1/4)`, `w = log 2` is
   `gelfond_quartic_two_pow_exists_algebraicIndependent` (the pre-registered
   `FrozenRound5.T_R5_gelfond_quartic`), with
   `2 ≤ trdeg_ℚ ℚ(2^(2^(1/4)), 2^√2, 2^(2^(3/4)))` (`two_le_trdeg_two_pow_quartic`,
   `two_le_trdeg_field_two_pow_quartic`).  The input `linearIndependent_quartic_root_two`
   (`1, 2^(1/4), √2, 2^(3/4)` are `ℚ`-linearly independent) is proved by elementary descent from
   the irrationality of `√2`.
6. **O3 hypothesis-necessity witnesses**: `o3_w_ne_zero_necessary`,
   `o3_sqrt_two_not_linearIndependent`, `o3_sqrt_two_grid_all_algebraic`,
   `o3_quartic_degree_necessary`, `o3_sqrt_two_trdeg_le_one`.

## Corner values (which of the six values `exp (w β^s)` is algebraic over the base field)
| instance    | `β`       | `w`        | `θ` | value at `s`      | algebraic over `ℚ(θ)`           |
|-------------|-----------|------------|-----|-------------------|---------------------------------|
| pure `π`    | `π`       | `log π`    | `π` | `π^(π^s)`         | `s = 0`: `π`                    |
| base `a`    | `π`       | `log a`    | `π` | `a^(π^s)`         | `s = 0`: `a` (hypothesis)       |
| Euler       | `π`       | `i π`      | `π` | `exp (i π^(s+1))` | `s = 0`: `-1`                   |
| height four | `π`       | `³π log π` | `π` | `π^(³π π^s)`      | `s = 0`: `⁴π`, ONLY under `h`   |
| quartic     | `2^(1/4)` | `log 2`    | any | `2^(2^(s/4))`     | `s = 0, 4, 5`: `2`, `4`, square |
| `e`-tower   | `e`       | `1`        | `e` | `e^(e^s)`         | `s = 0`: `e`                    |

In the quartic row the value at `s = 5` is the square of the value at `s = 1`, hence algebraic
over every field over which `2^(2^(1/4))` is algebraic.  In general, for `β⁴` in the `ℚ`-span of
`1, β, β², β³`, the exponents `z` with `exp z` algebraic over a field form a `ℚ`-subspace
(`expAlgebraicSubmodule`), which removes `s = 4, 5` (`mul_pow_mem_of_pow_four_mem_span`).

## Honest scope
* The theorems do not say WHICH index works, and they have no bearing on the integrality of `⁴π`:
  the conclusion of `tet4_int_forces_geometric_partner` is the case `a = ⁴π` of the unconditional
  `pi_base_tower_exists_algebraicIndependent`, which holds for EVERY admissible base `a`.  Its
  hypothesis is the negation of the open target `FrozenRound5.T_R5_4d`; the statement carries no
  unconditional credit and is empty if `⁴π ∉ ℤ`.
* Necessity is witnessed for `w ≠ 0` and for the linear-independence hypothesis.  It is NOT
  claimed for `IsAlgebraic ℚ⟮θ⟯ β` (the price of the `T = 0` method, in which the points `x i`
  enter the field), nor for the algebraicity of `exp w` in the degree-four theorem; Schanuel's
  conjecture predicts that both can be dropped.
* For degree `d = 4` the bound `trdeg ≥ 2` is what Gel'fond proved; G. Diaz's later general bound
  `⌊(d + 1) / 2⌋` also equals `2` at `d = 4`.  The conjectured value is `3`.

## O5 Novelty & Prior-Art Accounting (Dated Check: `2026-11-29`)
- **Mathematics (classical, 1949–1974), NOT new mathematics:** A. O. Gel'fond (1949; see his
  book *Transcendental and algebraic numbers*, Moscow 1952, English translation Dover 1960): for
  algebraic `α ≠ 0, 1` and algebraic `β` of degree `d ≥ 3`, at least two of
  `α^β, …, α^(β^(d-1))` are algebraically independent.  Cross-check (text layer of the author's
  PDF and arXiv source): M. Waldschmidt in Springer LNM 1752 (2001), Ch. 14, remark after
  Corollary 2.8 ("his papers contain a proof only of the small transcendence degree result: for
  `d ≥ 3`, the transcendence degree is at least `2`"), and M. Waldschmidt, *Open Diophantine
  Problems*, arXiv:math/0312440 ("the first partial results in the direction of" Schneider's
  conjecture on `α^β, …, α^(β^(d-1))` "are due to A. O. Gel'fond").  The engine is the
  `(d, ℓ) = (4, 3)` case of the small-transcendence-degree theorem (R. Tijdeman 1971,
  W. D. Brownawell 1974, M. Waldschmidt 1974; LNM 1752, Ch. 14, Theorem 2.9), formalized in
  `PiTowerTrdegTwo`.
- **Pinned Mathlib `v4.36.0` (rev `fc4f59e5`):** no file mentions Gel'fond, and no
  `AlgebraicIndependent` statement involves `Complex.exp`, `Real.exp` or `rpow`.
- **This repository:** `PiTowerTrdegTwo` proves the pure `π` statement on `Icc 1 6` from the grid
  `y = (π log π, π² log π, π³ log π)`; the grid `y = (log π, π log π, π² log π)` used here gives
  `Icc 1 5`.  `CoupledPiTowerTrdegTwo` proves `2 ≤ trdeg_ℚ ℚ(log 2, 2^(∛2), 2^(∛4))` with
  derivatives; the quartic statement here needs no `log 2` in the field.
- **Elsewhere:** two web searches found no formalization of Gel'fond's algebraic-independence
  theorem or of a small-transcendence-degree theorem in Lean, Isabelle or Coq (nearest:
  Gel'fond–Schneider in Lean 4, arXiv:2603.24823).
- **O5 tags:** `first formalization` (Lean 4) for the geometric-grid theorem, the `π`, Euler and
  `e` corollaries and Gel'fond's degree-four theorem with its `2^(1/4)` instance; `routine` for
  the linear independence of `1, 2^(1/4), √2, 2^(3/4)` and the auxiliary lemmas;
  `restatement (conditional)` for `tet4_int_forces_geometric_partner`.  Evidence class:
  `Lean kernel`.  External / Human Gate: `no`.
-/

namespace PiTower.GeometricGridGelfondQuartic

open PiTower.PiTowerTrdegTwo
open IntermediateField

/-! ## Section 1: the geometric grid -/

/-- The vector `![1, β, β², β³]` is the family `i ↦ β ^ i`. -/
theorem geomVec_eq (β : ℂ) :
    (![1, β, β ^ 2, β ^ 3] : Fin 4 → ℂ) = fun i : Fin 4 => β ^ (i : ℕ) := by
  funext i
  fin_cases i <;> simp

/-- If `1, β, β², β³` are `ℚ`-linearly independent and `w ≠ 0`, then so are `w, w β, w β²`. -/
theorem linearIndependent_geomY {β w : ℂ}
    (hβ : LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3]) (hw : w ≠ 0) :
    LinearIndependent ℚ (fun j : Fin 3 => w * β ^ (j : ℕ)) := by
  rw [geomVec_eq] at hβ
  have h3 : LinearIndependent ℚ (fun j : Fin 3 => β ^ (j : ℕ)) :=
    hβ.comp (Fin.castLE (by norm_num)) (Fin.castLE_injective _)
  rw [Fintype.linearIndependent_iff] at h3 ⊢
  intro c hc
  apply h3 c
  have h0 : w * (∑ j, c j • β ^ (j : ℕ)) = 0 := by
    rw [Finset.mul_sum, ← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm]
  exact (mul_eq_zero.mp h0).resolve_left hw

/-- Every `θ` is algebraic over `ℚ(θ)`. -/
theorem isAlgebraic_adjoin_simple_gen (θ : ℂ) : IsAlgebraic ℚ⟮θ⟯ θ :=
  isAlgebraic_algebraMap (R := ℚ⟮θ⟯) (A := ℂ)
    (⟨θ, IntermediateField.mem_adjoin_simple_self ℚ θ⟩ : ℚ⟮θ⟯)

/-- **Geometric grid, `T = 0`.**  If `1, β, β², β³` are `ℚ`-linearly independent, `w ≠ 0` and
`β` is algebraic over `ℚ(θ)`, then one of the six numbers `exp (w β^s)`, `s = 0, …, 5`, is NOT
algebraic over `ℚ(θ)`.  This is the engine `ga_gm_trdeg_two_four_three` on the grid
`x = (1, β, β², β³)`, `y = (w, w β, w β²)`, where `x i * y j = w * β ^ (i + j)`. -/
theorem geometric_grid_not_all_algebraic_over {β w : ℂ}
    (hβ : LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3]) (hw : w ≠ 0) (θ : ℂ)
    (hβθ : IsAlgebraic ℚ⟮θ⟯ β) :
    ∃ s ∈ Finset.range 6, ¬ IsAlgebraic ℚ⟮θ⟯ (Complex.exp (w * β ^ s)) := by
  by_contra hcon
  push Not at hcon
  have hx : LinearIndependent ℚ (fun i : Fin 4 => β ^ (i : ℕ)) := by
    rw [← geomVec_eq]
    exact hβ
  refine ga_gm_trdeg_two_four_three hx (linearIndependent_geomY hβ hw) θ
    ⟨fun i => hβθ.pow _, fun i j => ?_⟩
  have hs : (i : ℕ) + (j : ℕ) ∈ Finset.range 6 := by
    rw [Finset.mem_range]
    have hi := i.isLt
    have hj := j.isLt
    omega
  have e : β ^ (i : ℕ) * (w * β ^ (j : ℕ)) = w * β ^ ((i : ℕ) + (j : ℕ)) := by ring
  show IsAlgebraic ℚ⟮θ⟯ (Complex.exp (β ^ (i : ℕ) * (w * β ^ (j : ℕ))))
  rw [e]
  exact hcon _ hs

/-- **Geometric grid with an algebraic corner.**  If moreover `exp w` (the value at `s = 0`) is
algebraic over `ℚ(θ)`, then one of the FIVE numbers `exp (w β^s)`, `s = 1, …, 5`, is
transcendental over `ℚ(θ)`. -/
theorem geometric_grid_exists_transcendental_over {β w : ℂ}
    (hβ : LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3]) (hw : w ≠ 0) (θ : ℂ)
    (hβθ : IsAlgebraic ℚ⟮θ⟯ β) (hw0 : IsAlgebraic ℚ⟮θ⟯ (Complex.exp w)) :
    ∃ s ∈ Finset.Icc 1 5, Transcendental ℚ⟮θ⟯ (Complex.exp (w * β ^ s)) := by
  obtain ⟨s, hs, hsT⟩ := geometric_grid_not_all_algebraic_over hβ hw θ hβθ
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hsT
    rw [pow_zero, mul_one]
    exact hw0
  refine ⟨s, ?_, hsT⟩
  rw [Finset.mem_range] at hs
  rw [Finset.mem_Icc]
  omega

/-- **Partner over a transcendental `θ`, all six indices.**  A transcendental `θ` over whose
field `β` is algebraic is algebraically independent of one of the six numbers `exp (w β^s)`. -/
theorem geometric_grid_exists_algebraicIndependent_range {β w θ : ℂ}
    (hβ : LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3]) (hw : w ≠ 0)
    (hθ : Transcendental ℚ θ) (hβθ : IsAlgebraic ℚ⟮θ⟯ β) :
    ∃ s ∈ Finset.range 6, AlgebraicIndependent ℚ ![θ, Complex.exp (w * β ^ s)] := by
  obtain ⟨s, hs, hsT⟩ := geometric_grid_not_all_algebraic_over hβ hw θ hβθ
  exact ⟨s, hs, algebraicIndependent_pair_of_transcendental hθ hsT⟩

/-- **Partner over a transcendental `θ` with an algebraic corner.**  If `θ` is transcendental and
`β`, `exp w` are algebraic over `ℚ(θ)`, then `θ` is algebraically independent of one of the five
numbers `exp (w β^s)`, `s = 1, …, 5`. -/
theorem geometric_grid_exists_algebraicIndependent {β w θ : ℂ}
    (hβ : LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3]) (hw : w ≠ 0)
    (hθ : Transcendental ℚ θ) (hβθ : IsAlgebraic ℚ⟮θ⟯ β)
    (hw0 : IsAlgebraic ℚ⟮θ⟯ (Complex.exp w)) :
    ∃ s ∈ Finset.Icc 1 5, AlgebraicIndependent ℚ ![θ, Complex.exp (w * β ^ s)] := by
  obtain ⟨s, hs, hsT⟩ := geometric_grid_exists_transcendental_over hβ hw θ hβθ hw0
  exact ⟨s, hs, algebraicIndependent_pair_of_transcendental hθ hsT⟩

/-- **Algebraic ratio of degree at least four.**  If `β` is algebraic, `1, β, β², β³` are
`ℚ`-linearly independent and `w ≠ 0`, then two of the six numbers `exp (w β^s)`, `s = 0, …, 5`,
are algebraically independent over `ℚ` (no hypothesis on `exp w`). -/
theorem geometric_grid_exists_algebraicIndependent_pair {β w : ℂ}
    (hβ : LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3]) (hβalg : IsAlgebraic ℚ β) (hw : w ≠ 0) :
    ∃ s ∈ Finset.range 6, ∃ t ∈ Finset.range 6,
      AlgebraicIndependent ℚ ![Complex.exp (w * β ^ s), Complex.exp (w * β ^ t)] := by
  obtain ⟨s, hs, hu⟩ := geometric_grid_not_all_algebraic_over hβ hw 0
    (IsAlgebraic.tower_top ℚ⟮(0 : ℂ)⟯ hβalg)
  have hu' : Transcendental ℚ (Complex.exp (w * β ^ s)) := Transcendental.of_tower_top ℚ hu
  obtain ⟨t, ht, hv⟩ := geometric_grid_not_all_algebraic_over hβ hw (Complex.exp (w * β ^ s))
    (IsAlgebraic.tower_top ℚ⟮Complex.exp (w * β ^ s)⟯ hβalg)
  exact ⟨s, hs, t, ht, algebraicIndependent_pair_of_transcendental hu' hv⟩

/-- `1, β, β², β³` are `ℚ`-linearly independent for transcendental `β`. -/
theorem linearIndependent_geomVec_of_transcendental {β : ℂ} (hβ : Transcendental ℚ β) :
    LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3] := by
  rw [geomVec_eq]
  exact linearIndependent_pow_of_transcendental hβ 4

/-- **Transcendental ratio, all six indices.**  A transcendental `β` is algebraically independent
of one of the six numbers `exp (w β^s)`, `s = 0, …, 5`, for every `w ≠ 0`. -/
theorem transcendental_ratio_exists_algebraicIndependent_range {β w : ℂ}
    (hβ : Transcendental ℚ β) (hw : w ≠ 0) :
    ∃ s ∈ Finset.range 6, AlgebraicIndependent ℚ ![β, Complex.exp (w * β ^ s)] :=
  geometric_grid_exists_algebraicIndependent_range (linearIndependent_geomVec_of_transcendental hβ)
    hw hβ (isAlgebraic_adjoin_simple_gen β)

/-- **Transcendental ratio with an algebraic corner.**  If `β` is transcendental, `w ≠ 0` and
`exp w` is algebraic over `ℚ(β)`, then `β` is algebraically independent of one of the five
numbers `exp (w β^s)`, `s = 1, …, 5`. -/
theorem transcendental_ratio_exists_algebraicIndependent {β w : ℂ}
    (hβ : Transcendental ℚ β) (hw : w ≠ 0) (hw0 : IsAlgebraic ℚ⟮β⟯ (Complex.exp w)) :
    ∃ s ∈ Finset.Icc 1 5, AlgebraicIndependent ℚ ![β, Complex.exp (w * β ^ s)] :=
  geometric_grid_exists_algebraicIndependent (linearIndependent_geomVec_of_transcendental hβ)
    hw hβ (isAlgebraic_adjoin_simple_gen β) hw0

/-! ## Section 2: real towers -/

/-- `exp ((r log a) c^s) = a ^ (r c^s)` for `a > 0`. -/
theorem exp_ofReal_log_mul_pow {a : ℝ} (ha : 0 < a) (r c : ℝ) (s : ℕ) :
    Complex.exp (((r * Real.log a : ℝ) : ℂ) * (c : ℂ) ^ s) = ((a ^ (r * c ^ s) : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos ha, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- `exp ((log a) c^s) = a ^ (c^s)` for `a > 0`. -/
theorem exp_ofReal_log_mul_pow_one {a : ℝ} (ha : 0 < a) (c : ℝ) (s : ℕ) :
    Complex.exp (((Real.log a : ℝ) : ℂ) * (c : ℂ) ^ s) = ((a ^ (c ^ s) : ℝ) : ℂ) := by
  have h := exp_ofReal_log_mul_pow ha 1 c s
  rwa [one_mul, one_mul] at h

/-- Algebraic independence of two real numbers may be checked in `ℂ`. -/
theorem algebraicIndependent_real_pair_of_complex {a b : ℝ}
    (h : AlgebraicIndependent ℚ ![(a : ℂ), (b : ℂ)]) : AlgebraicIndependent ℚ ![a, b] := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom ℚ ℝ ℂ) := (algebraMap ℝ ℂ).injective
  rw [← AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) hinj]
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-! ## Section 3: towers with ratio `π`, and the pure `π`-tower on `Icc 1 5` -/

/-- **Scaled `π`-tower over `ℚ(π)`.**  For every real `r ≠ 0`, one of the six numbers
`π ^ (r π^s)`, `s = 0, …, 5`, is transcendental over `ℚ(π)` (`β = π`, `w = r log π`). -/
theorem pi_scaled_tower_exists_transcendental_over_pi {r : ℝ} (hr : r ≠ 0) :
    ∃ s ∈ Finset.range 6,
      Transcendental ℚ⟮(Real.pi : ℂ)⟯ ((Real.pi ^ (r * Real.pi ^ s) : ℝ) : ℂ) := by
  have hw : ((r * Real.log Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero hr log_pi_ne_zero
  obtain ⟨s, hs, hsT⟩ := geometric_grid_not_all_algebraic_over
    (linearIndependent_geomVec_of_transcendental transcendental_pi_complex) hw (Real.pi : ℂ)
    (isAlgebraic_adjoin_simple_gen _)
  refine ⟨s, hs, ?_⟩
  rwa [exp_ofReal_log_mul_pow Real.pi_pos] at hsT

/-- **Scaled `π`-tower, algebraic independence.**  For every real `r ≠ 0`, one of the six numbers
`π ^ (r π^s)`, `s = 0, …, 5`, is algebraically independent of `π`. -/
theorem pi_scaled_tower_exists_algebraicIndependent {r : ℝ} (hr : r ≠ 0) :
    ∃ s ∈ Finset.range 6, AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (r * Real.pi ^ s)] := by
  obtain ⟨s, hs, hsT⟩ := pi_scaled_tower_exists_transcendental_over_pi hr
  exact ⟨s, hs, algebraicIndependent_real_pair_of_complex
    (algebraicIndependent_pair_of_transcendental transcendental_pi_complex hsT)⟩

/-- **Tower of base `a` with ratio `π`, over `ℚ(π)`.**  For every real `a > 0`, `a ≠ 1`, that is
algebraic over `ℚ(π)`, one of the five numbers `a^π, a^(π²), …, a^(π⁵)` is transcendental over
`ℚ(π)` (`β = π`, `w = log a`; the corner `s = 0` is `a` itself). -/
theorem pi_base_tower_exists_transcendental_over_pi {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (halg : IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ (a : ℂ)) :
    ∃ s ∈ Finset.Icc 1 5,
      Transcendental ℚ⟮(Real.pi : ℂ)⟯ ((a ^ (Real.pi ^ s) : ℝ) : ℂ) := by
  have hlog : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
  have hw : ((Real.log a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlog
  have hw0 : IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ (Complex.exp ((Real.log a : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
    exact halg
  obtain ⟨s, hs, hsT⟩ := geometric_grid_exists_transcendental_over
    (linearIndependent_geomVec_of_transcendental transcendental_pi_complex) hw (Real.pi : ℂ)
    (isAlgebraic_adjoin_simple_gen _) hw0
  refine ⟨s, hs, ?_⟩
  rwa [exp_ofReal_log_mul_pow_one ha] at hsT

/-- **Tower of base `a` with ratio `π`, algebraic independence.**  For every real `a > 0`,
`a ≠ 1`, algebraic over `ℚ(π)` (for instance `a = π`, or any positive algebraic `a ≠ 1`), one of
`a^π, a^(π²), a^(π³), a^(π⁴), a^(π⁵)` is algebraically independent of `π`. -/
theorem pi_base_tower_exists_algebraicIndependent {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (halg : IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ (a : ℂ)) :
    ∃ s ∈ Finset.Icc 1 5, AlgebraicIndependent ℚ ![Real.pi, a ^ (Real.pi ^ s)] := by
  obtain ⟨s, hs, hsT⟩ := pi_base_tower_exists_transcendental_over_pi ha ha1 halg
  exact ⟨s, hs, algebraicIndependent_real_pair_of_complex
    (algebraicIndependent_pair_of_transcendental transcendental_pi_complex hsT)⟩

/-- `π ≠ 1`. -/
theorem pi_ne_one : Real.pi ≠ 1 := by
  have h := Real.pi_gt_three
  intro h1
  rw [h1] at h
  norm_num at h

/-- **Pure `π`-tower on `Icc 1 5`, transcendence over `ℚ(π)`.**  At least one of
`π^π, π^(π²), π^(π³), π^(π⁴), π^(π⁵)` is transcendental over the field `ℚ(π)`. -/
theorem pi_tower_exists_transcendental_over_pi_five :
    ∃ k ∈ Finset.Icc 1 5,
      Transcendental ℚ⟮(Real.pi : ℂ)⟯ ((Real.pi ^ (Real.pi ^ k) : ℝ) : ℂ) :=
  pi_base_tower_exists_transcendental_over_pi Real.pi_pos pi_ne_one
    (isAlgebraic_adjoin_simple_gen _)

/-- **Pure `π`-tower on `Icc 1 5` (pre-registered `FrozenRound5.T_R5_pi_trdeg2_five`).**  At
least one of the five numbers `π^π, π^(π²), π^(π³), π^(π⁴), π^(π⁵)` is algebraically independent
of `π` over `ℚ`.  Compared with `PiTowerTrdegTwo.pi_tower_exists_algebraicIndependent` the
candidate `π^(π⁶)` is no longer needed: on the grid `y = (log π, π log π, π² log π)` the sixth
value is `exp (log π) = π`, which lies in `ℚ(π)`. -/
theorem pi_tower_exists_algebraicIndependent_five :
    ∃ k ∈ Finset.Icc 1 5, AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ k)] :=
  pi_base_tower_exists_algebraicIndependent Real.pi_pos pi_ne_one
    (isAlgebraic_adjoin_simple_gen _)

/-- Explicit five-fold disjunction. -/
theorem pi_tower_algebraicIndependent_disjunction_five :
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ Real.pi] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 2)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 3)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 4)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 5)] := by
  obtain ⟨k, hk, h⟩ := pi_tower_exists_algebraicIndependent_five
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk5⟩ := hk
  interval_cases k
  · left
    simpa using h
  · right; left
    exact h
  · right; right; left
    exact h
  · right; right; right; left
    exact h
  · right; right; right; right
    exact h

/-- At least one of `π^π, …, π^(π⁵)` is transcendental over `ℚ`. -/
theorem pi_tower_exists_transcendental_five :
    ∃ k ∈ Finset.Icc 1 5, Transcendental ℚ (Real.pi ^ (Real.pi ^ k)) := by
  obtain ⟨k, hk, h⟩ := pi_tower_exists_algebraicIndependent_five
  exact ⟨k, hk, h.transcendental 1⟩

/-- The six numbers `π, π^π, π^(π²), π^(π³), π^(π⁴), π^(π⁵)`. -/
noncomputable def piTowerSetFive : Set ℝ :=
  {Real.pi} ∪ (fun k : ℕ => Real.pi ^ (Real.pi ^ k)) '' (Finset.Icc 1 5 : Finset ℕ)

/-- **Pure `π`-tower on `Icc 1 5`, transcendence degree.**
`2 ≤ trdeg_ℚ ℚ[π, π^π, π^(π²), π^(π³), π^(π⁴), π^(π⁵)]`. -/
theorem two_le_trdeg_piTowerSetFive :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ piTowerSetFive) := by
  obtain ⟨k, hk, hind⟩ := pi_tower_exists_algebraicIndependent_five
  have h0 : Real.pi ∈ piTowerSetFive := Or.inl rfl
  have h1 : Real.pi ^ (Real.pi ^ k) ∈ piTowerSetFive :=
    Or.inr ⟨k, by exact_mod_cast hk, rfl⟩
  exact two_le_trdeg_adjoin_of_pair h0 h1 hind

/-- **Pure `π`-tower on `Icc 1 5`, transcendence degree (field form).**
`2 ≤ trdeg_ℚ ℚ(π, π^π, π^(π²), π^(π³), π^(π⁴), π^(π⁵))`. -/
theorem two_le_trdeg_field_piTowerSetFive :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ piTowerSetFive) := by
  obtain ⟨k, hk, hind⟩ := pi_tower_exists_algebraicIndependent_five
  have h0 : Real.pi ∈ piTowerSetFive := Or.inl rfl
  have h1 : Real.pi ^ (Real.pi ^ k) ∈ piTowerSetFive :=
    Or.inr ⟨k, by exact_mod_cast hk, rfl⟩
  exact two_le_trdeg_field_adjoin_of_pair h0 h1 hind

/-! ## Section 4: the Euler–geometric family `exp (i π^k)` -/

/-- **Euler–geometric family over `ℚ(π)`.**  At least one of
`exp (i π²), exp (i π³), exp (i π⁴), exp (i π⁵), exp (i π⁶)` is transcendental over `ℚ(π)`
(`β = π`, `w = i π`; the corner `s = 0` is `exp (i π) = -1`). -/
theorem euler_geometric_exists_transcendental_over_pi :
    ∃ k ∈ Finset.Icc 2 6,
      Transcendental ℚ⟮(Real.pi : ℂ)⟯ (Complex.exp (Complex.I * (Real.pi : ℂ) ^ k)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw : Complex.I * (Real.pi : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hpi
  have hw0 : IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ (Complex.exp (Complex.I * (Real.pi : ℂ))) := by
    rw [mul_comm, Complex.exp_pi_mul_I]
    exact isAlgebraic_one.neg
  obtain ⟨s, hs, hsT⟩ := geometric_grid_exists_transcendental_over
    (linearIndependent_geomVec_of_transcendental transcendental_pi_complex) hw (Real.pi : ℂ)
    (isAlgebraic_adjoin_simple_gen _) hw0
  refine ⟨s + 1, ?_, ?_⟩
  · rw [Finset.mem_Icc] at hs ⊢
    omega
  · have e : Complex.I * (Real.pi : ℂ) * (Real.pi : ℂ) ^ s =
        Complex.I * (Real.pi : ℂ) ^ (s + 1) := by ring
    rwa [e] at hsT

/-- **Euler–geometric family (pre-registered `FrozenRound5.T_R5_euler_geometric_trdeg2`).**  At
least one of the five numbers `exp (i π^k)`, `k = 2, …, 6`, is algebraically independent of `π`
over `ℚ`. -/
theorem euler_geometric_exists_algebraicIndependent :
    ∃ k ∈ Finset.Icc 2 6,
      AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ k)] := by
  obtain ⟨k, hk, htr⟩ := euler_geometric_exists_transcendental_over_pi
  exact ⟨k, hk, algebraicIndependent_pair_of_transcendental transcendental_pi_complex htr⟩

/-- The six numbers `π, exp (i π²), exp (i π³), exp (i π⁴), exp (i π⁵), exp (i π⁶)`. -/
noncomputable def eulerGeometricSet : Set ℂ :=
  {(Real.pi : ℂ)} ∪
    (fun k : ℕ => Complex.exp (Complex.I * (Real.pi : ℂ) ^ k)) '' (Finset.Icc 2 6 : Finset ℕ)

/-- **Euler–geometric family, transcendence degree.**
`2 ≤ trdeg_ℚ ℚ[π, e^(iπ²), e^(iπ³), e^(iπ⁴), e^(iπ⁵), e^(iπ⁶)]`. -/
theorem two_le_trdeg_eulerGeometricSet :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ eulerGeometricSet) := by
  obtain ⟨k, hk, hind⟩ := euler_geometric_exists_algebraicIndependent
  have h0 : (Real.pi : ℂ) ∈ eulerGeometricSet := Or.inl rfl
  have h1 : Complex.exp (Complex.I * (Real.pi : ℂ) ^ k) ∈ eulerGeometricSet :=
    Or.inr ⟨k, by exact_mod_cast hk, rfl⟩
  exact two_le_trdeg_adjoin_of_pair h0 h1 hind

/-- **Euler–geometric family, transcendence degree (field form).**
`2 ≤ trdeg_ℚ ℚ(π, e^(iπ²), e^(iπ³), e^(iπ⁴), e^(iπ⁵), e^(iπ⁶))`. -/
theorem two_le_trdeg_field_eulerGeometricSet :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ eulerGeometricSet) := by
  obtain ⟨k, hk, hind⟩ := euler_geometric_exists_algebraicIndependent
  have h0 : (Real.pi : ℂ) ∈ eulerGeometricSet := Or.inl rfl
  have h1 : Complex.exp (Complex.I * (Real.pi : ℂ) ^ k) ∈ eulerGeometricSet :=
    Or.inr ⟨k, by exact_mod_cast hk, rfl⟩
  exact two_le_trdeg_field_adjoin_of_pair h0 h1 hind

/-! ## Section 5: height four -/

/-- Every finite `π`-tower is positive. -/
theorem tetration_pi_pos (h : ℕ) : 0 < PiTower.FrozenRound5.tetration Real.pi h := by
  cases h with
  | zero => exact one_pos
  | succ n => exact Real.rpow_pos_of_pos Real.pi_pos _

/-- `⁴π = π ^ ³π`. -/
theorem tetration_pi_four :
    PiTower.FrozenRound5.tetration Real.pi 4 =
      Real.pi ^ PiTower.FrozenRound5.tetration Real.pi 3 := rfl

/-- **Height four, unconditional.**  One of the six numbers `π ^ (³π · π^s)`, `s = 0, …, 5`, is
algebraically independent of `π`.  The member `s = 0` is `⁴π` itself, so EITHER `⁴π` is
algebraically independent of `π`, OR one of `π ^ (³π · π^s)`, `s = 1, …, 5`, is. -/
theorem tet4_geometric_grid_exists_algebraicIndependent :
    ∃ s ∈ Finset.range 6,
      AlgebraicIndependent ℚ
        ![Real.pi, Real.pi ^ (PiTower.FrozenRound5.tetration Real.pi 3 * Real.pi ^ s)] :=
  pi_scaled_tower_exists_algebraicIndependent (tetration_pi_pos 3).ne'

/-- **Height four, CONDITIONAL (`restatement (conditional)`, zero unconditional credit).**  IF
`⁴π` were an integer `N`, then one of the five numbers `π ^ (³π · π^s) = N ^ (π^s)`,
`s = 1, …, 5`, would be algebraically independent of `π`.  The hypothesis `h` is the negation of
the open target `FrozenRound5.T_R5_4d`; it is used only to discard the index `s = 0` of
`tet4_geometric_grid_exists_algebraicIndependent`.  The statement does not help to decide whether
`⁴π` is an integer: by `pi_base_tower_exists_algebraicIndependent` the same conclusion holds for
`a ^ (π^s)` with ANY positive `a ≠ 1` algebraic over `ℚ(π)`. -/
theorem tet4_int_forces_geometric_partner
    (h : ∃ N : ℤ, PiTower.FrozenRound5.tetration Real.pi 4 = (N : ℝ)) :
    ∃ s ∈ Finset.Icc 1 5,
      AlgebraicIndependent ℚ
        ![Real.pi, Real.pi ^ (PiTower.FrozenRound5.tetration Real.pi 3 * Real.pi ^ s)] := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨s, hs, hsI⟩ := tet4_geometric_grid_exists_algebraicIndependent
  have hs0 : s ≠ 0 := by
    rintro rfl
    have htr : Transcendental ℚ
        (Real.pi ^ (PiTower.FrozenRound5.tetration Real.pi 3 * Real.pi ^ 0)) :=
      hsI.transcendental 1
    apply htr
    rw [pow_zero, mul_one, ← tetration_pi_four, hN]
    exact isAlgebraic_intCast N
  refine ⟨s, ?_, hsI⟩
  rw [Finset.mem_range] at hs
  rw [Finset.mem_Icc]
  omega

/-! ## Section 6: the quartic field `ℚ(2^(1/4))` -/

/-- The real fourth root of two. -/
noncomputable def quarticRootTwo : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)

/-- `2^(1/4) > 0`. -/
theorem quarticRootTwo_pos : 0 < quarticRootTwo := Real.rpow_pos_of_pos (by norm_num) _

/-- `(2^(1/4))^s = 2^(s/4)`. -/
theorem quarticRootTwo_pow (s : ℕ) : quarticRootTwo ^ s = (2 : ℝ) ^ ((s : ℝ) / 4) := by
  unfold quarticRootTwo
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- `(2^(1/4))⁴ = 2`. -/
theorem quarticRootTwo_pow_four : quarticRootTwo ^ 4 = 2 := by
  rw [quarticRootTwo_pow]
  norm_num

/-- `(2^(1/4))² = √2`. -/
theorem quarticRootTwo_sq : quarticRootTwo ^ 2 = Real.sqrt 2 := by
  rw [quarticRootTwo_pow, Real.sqrt_eq_rpow]
  norm_num

/-- `(2^(1/4))³ = 2^(3/4)`. -/
theorem quarticRootTwo_pow_three : quarticRootTwo ^ 3 = (2 : ℝ) ^ ((3 : ℝ) / 4) := by
  rw [quarticRootTwo_pow]
  norm_num

/-- A rational linear relation between `1` and `√2` is trivial. -/
theorem sqrt_two_rat_relation {p r : ℚ} (h : (p : ℝ) + (r : ℝ) * Real.sqrt 2 = 0) :
    p = 0 ∧ r = 0 := by
  have hr : r = 0 := by
    by_contra hne
    have hne' : (r : ℝ) ≠ 0 := by exact_mod_cast hne
    apply irrational_sqrt_two
    refine ⟨-p / r, ?_⟩
    rw [Rat.cast_div, Rat.cast_neg, div_eq_iff hne']
    linear_combination (-1 : ℝ) * h
  subst hr
  have hp : (p : ℝ) = 0 := by simpa using h
  exact ⟨by exact_mod_cast hp, rfl⟩

/-- A rational cubic relation satisfied by `q = 2^(1/4)` is trivial.  Descent: multiplying
`(a + c q²) + q (b + d q²) = 0` by `b - d q²` gives `(b² - 2d²) q = P + Q q²` with `P, Q`
rational; squaring gives `(P² + 2Q²) + (2PQ - (b² - 2d²)²) √2 = 0`.  The irrationality of `√2`
forces `P = Q = 0`, then `b² = 2d²`, then `b = d = 0`, then `a = c = 0`. -/
theorem quarticRootTwo_rat_relation {a b c d : ℚ}
    (h : (a : ℝ) + (b : ℝ) * quarticRootTwo + (c : ℝ) * quarticRootTwo ^ 2 +
      (d : ℝ) * quarticRootTwo ^ 3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h4 := quarticRootTwo_pow_four
  have hsq := quarticRootTwo_sq
  have key1 : ((b ^ 2 - 2 * d ^ 2 : ℚ) : ℝ) * quarticRootTwo =
      ((2 * c * d - a * b : ℚ) : ℝ) + ((a * d - b * c : ℚ) : ℝ) * quarticRootTwo ^ 2 := by
    push_cast
    linear_combination ((b : ℝ) - (d : ℝ) * quarticRootTwo ^ 2) * h +
      ((c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 * quarticRootTwo) * h4
  have key2 : (((2 * c * d - a * b) ^ 2 + 2 * (a * d - b * c) ^ 2 : ℚ) : ℝ) +
      ((2 * (2 * c * d - a * b) * (a * d - b * c) - (b ^ 2 - 2 * d ^ 2) ^ 2 : ℚ) : ℝ) *
        Real.sqrt 2 = 0 := by
    rw [← hsq]
    push_cast
    push_cast at key1
    linear_combination (-(((b : ℝ) ^ 2 - 2 * (d : ℝ) ^ 2) * quarticRootTwo +
      (2 * (c : ℝ) * (d : ℝ) - (a : ℝ) * (b : ℝ)) +
      ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) * quarticRootTwo ^ 2)) * key1 -
      ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) ^ 2 * h4
  obtain ⟨hPQ, hn⟩ := sqrt_two_rat_relation key2
  have hP : 2 * c * d - a * b = 0 := by
    have h0 : (2 * c * d - a * b) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (a * d - b * c)]) (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).mp h0
  have hn0 : b ^ 2 - 2 * d ^ 2 = 0 := by
    have h0 : (b ^ 2 - 2 * d ^ 2) ^ 2 = 0 := by
      linear_combination (2 * (a * d - b * c)) * hP - hn
    exact (pow_eq_zero_iff two_ne_zero).mp h0
  have hbd : b = 0 ∧ d = 0 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hn' : (b : ℝ) ^ 2 - 2 * (d : ℝ) ^ 2 = 0 := by exact_mod_cast hn0
    have hprod : ((b : ℝ) + (d : ℝ) * Real.sqrt 2) *
        ((b : ℝ) + ((-d : ℚ) : ℝ) * Real.sqrt 2) = 0 := by
      push_cast
      linear_combination hn' - (d : ℝ) ^ 2 * h2
    rcases mul_eq_zero.mp hprod with h1 | h1
    · exact sqrt_two_rat_relation h1
    · obtain ⟨hb, hd⟩ := sqrt_two_rat_relation h1
      exact ⟨hb, neg_eq_zero.mp hd⟩
  obtain ⟨hb, hd⟩ := hbd
  subst hb hd
  have hac : (a : ℝ) + (c : ℝ) * Real.sqrt 2 = 0 := by
    rw [← hsq]
    simpa using h
  obtain ⟨ha, hc⟩ := sqrt_two_rat_relation hac
  exact ⟨ha, rfl, hc, rfl⟩

/-- **`1, 2^(1/4), √2, 2^(3/4)` are `ℚ`-linearly independent** (equivalently, `2^(1/4)` has
degree four over `ℚ`). -/
theorem linearIndependent_quartic_root_two :
    LinearIndependent ℚ
      ![(1 : ℝ), (2 : ℝ) ^ ((1 : ℝ) / 4), Real.sqrt 2, (2 : ℝ) ^ ((3 : ℝ) / 4)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hreal : (g 0 : ℝ) + (g 1 : ℝ) * quarticRootTwo + (g 2 : ℝ) * quarticRootTwo ^ 2 +
      (g 3 : ℝ) * quarticRootTwo ^ 3 = 0 := by
    rw [quarticRootTwo_sq, quarticRootTwo_pow_three]
    simp only [Fin.sum_univ_four, Rat.smul_def] at hg
    simpa [quarticRootTwo] using hg
  obtain ⟨h0, h1, h2, h3⟩ := quarticRootTwo_rat_relation hreal
  intro i
  fin_cases i <;> assumption

/-- The complex form `1, β, β², β³` with `β = 2^(1/4)` used by the engine. -/
theorem linearIndependent_geomVec_quarticRootTwo :
    LinearIndependent ℚ
      ![1, (quarticRootTwo : ℂ), (quarticRootTwo : ℂ) ^ 2, (quarticRootTwo : ℂ) ^ 3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hC : (((g 0 : ℝ) + (g 1 : ℝ) * quarticRootTwo + (g 2 : ℝ) * quarticRootTwo ^ 2 +
      (g 3 : ℝ) * quarticRootTwo ^ 3 : ℝ) : ℂ) = 0 := by
    simp only [Fin.sum_univ_four, Rat.smul_def] at hg
    push_cast
    simpa using hg
  have hreal : (g 0 : ℝ) + (g 1 : ℝ) * quarticRootTwo + (g 2 : ℝ) * quarticRootTwo ^ 2 +
      (g 3 : ℝ) * quarticRootTwo ^ 3 = 0 := by exact_mod_cast hC
  obtain ⟨h0, h1, h2, h3⟩ := quarticRootTwo_rat_relation hreal
  intro i
  fin_cases i <;> assumption

/-! ## Section 7: Gel'fond's theorem in degree four -/

/-- If `exp z` is algebraic over `K`, so is `exp (c z)` for every rational `c`. -/
theorem isAlgebraic_exp_rat_mul {K : Type} [Field K] [Algebra K ℂ] {z : ℂ}
    (hz : IsAlgebraic K (Complex.exp z)) (c : ℚ) :
    IsAlgebraic K (Complex.exp ((c : ℂ) * z)) := by
  have hint : ∀ n : ℤ, IsAlgebraic K (Complex.exp ((n : ℂ) * z)) := by
    intro n
    rw [Complex.exp_int_mul]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [zpow_natCast]
      exact hz.pow m
    · rw [zpow_neg, zpow_natCast]
      exact (hz.pow m).inv
  refine IsAlgebraic.of_pow (n := c.den) c.den_pos ?_
  have e : Complex.exp ((c : ℂ) * z) ^ c.den = Complex.exp ((c.num : ℂ) * z) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hc : (c : ℂ) * (c.den : ℂ) = (c.num : ℂ) := by exact_mod_cast Rat.mul_den_eq_num c
    linear_combination z * hc
  rw [e]
  exact hint c.num

/-- The exponents `z` for which `exp z` is algebraic over `K` form a `ℚ`-subspace of `ℂ`. -/
def expAlgebraicSubmodule (K : Type) [Field K] [Algebra K ℂ] : Submodule ℚ ℂ where
  carrier := {z | IsAlgebraic K (Complex.exp z)}
  add_mem' := fun {a b} ha hb => by
    show IsAlgebraic K (Complex.exp (a + b))
    rw [Complex.exp_add]
    exact IsAlgebraic.mul ha hb
  zero_mem' := by
    show IsAlgebraic K (Complex.exp 0)
    rw [Complex.exp_zero]
    exact isAlgebraic_one
  smul_mem' := fun c z hz => by
    show IsAlgebraic K (Complex.exp (c • z))
    rw [Rat.smul_def]
    exact isAlgebraic_exp_rat_mul hz c

/-- Membership in `expAlgebraicSubmodule`. -/
theorem mem_expAlgebraicSubmodule {K : Type} [Field K] [Algebra K ℂ] {z : ℂ} :
    z ∈ expAlgebraicSubmodule K ↔ IsAlgebraic K (Complex.exp z) := Iff.rfl

/-- If `β⁴` is a rational combination of `1, β, β², β³`, then a `ℚ`-subspace containing
`w β^s` for `s ≤ 3` contains `w β^s` for every `s`. -/
theorem mul_pow_mem_of_pow_four_mem_span {β w : ℂ} (V : Submodule ℚ ℂ)
    (hβ4 : β ^ 4 ∈ Submodule.span ℚ (Set.range ![1, β, β ^ 2, β ^ 3]))
    (h : ∀ s < 4, w * β ^ s ∈ V) : ∀ s, w * β ^ s ∈ V := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hβ4
  rw [geomVec_eq] at hc
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases hs : s < 4
    · exact h s hs
    · have e : w * β ^ s = ∑ i : Fin 4, c i • (w * β ^ (s - 4 + (i : ℕ))) := by
        have hpow : β ^ s = β ^ (s - 4) * β ^ 4 := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow, ← hc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Rat.smul_def, Rat.smul_def, pow_add]
        ring
      rw [e]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ih _ ?_)
      have hi := i.isLt
      omega

section DegreeFour

open Polynomial

/-- A number whose fourth power is a rational combination of `1, β, β², β³` is algebraic. -/
theorem isAlgebraic_of_pow_four_mem_span {β : ℂ}
    (hβ4 : β ^ 4 ∈ Submodule.span ℚ (Set.range ![1, β, β ^ 2, β ^ 3])) : IsAlgebraic ℚ β := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hβ4
  refine ⟨X ^ 4 - (C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * X ^ 3), ?_, ?_⟩
  · intro h0
    have h4 := congrArg (fun p : ℚ[X] => p.coeff 4) h0
    simp [coeff_X_pow] at h4
  · simp only [Fin.sum_univ_four, Rat.smul_def] at hc
    simp at hc ⊢
    linear_combination -hc

/-- Degree four gives the `ℚ`-linear independence of `1, β, β², β³`. -/
theorem linearIndependent_geomVec_of_natDegree_minpoly {β : ℂ}
    (hdeg : (minpoly ℚ β).natDegree = 4) : LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3] := by
  rw [geomVec_eq]
  have h := linearIndependent_pow (K := ℚ) β
  rw [hdeg] at h
  exact h

/-- Degree four puts `β⁴` in the `ℚ`-span of `1, β, β², β³`. -/
theorem pow_four_mem_span_of_natDegree_minpoly {β : ℂ} (hdeg : (minpoly ℚ β).natDegree = 4) :
    β ^ 4 ∈ Submodule.span ℚ (Set.range ![1, β, β ^ 2, β ^ 3]) := by
  have hint : IsIntegral ℚ β := by
    by_contra hni
    rw [minpoly.eq_zero hni] at hdeg
    simp at hdeg
  have haeval := minpoly.aeval ℚ β
  rw [(minpoly.monic hint).as_sum, hdeg] at haeval
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at haeval
  have hsum : ∑ i ∈ Finset.range 4, (-(minpoly ℚ β).coeff i) • β ^ i =
      -∑ i ∈ Finset.range 4, (algebraMap ℚ ℂ) ((minpoly ℚ β).coeff i) * β ^ i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_smul, Algebra.smul_def]
  have e : β ^ 4 = ∑ i ∈ Finset.range 4, (-(minpoly ℚ β).coeff i) • β ^ i := by
    rw [hsum]
    linear_combination haeval
  rw [e, geomVec_eq]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)

end DegreeFour

/-- **Gel'fond's theorem in degree four, over an arbitrary `ℚ(θ)`.**  Let `1, β, β², β³` be
`ℚ`-linearly independent with `β⁴` in their `ℚ`-span (that is, `β` is algebraic of degree four),
let `w ≠ 0` and let `exp w` be algebraic.  Then for EVERY complex `θ` one of the three numbers
`exp (w β)`, `exp (w β²)`, `exp (w β³)` is transcendental over `ℚ(θ)`.  With `α = exp w` these are
`α^β`, `α^(β²)`, `α^(β³)` for the determination `w` of `log α`. -/
theorem gelfond_quartic_exists_transcendental_over {β w : ℂ}
    (hβ : LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3])
    (hβ4 : β ^ 4 ∈ Submodule.span ℚ (Set.range ![1, β, β ^ 2, β ^ 3]))
    (hw : w ≠ 0) (hα : IsAlgebraic ℚ (Complex.exp w)) (θ : ℂ) :
    ∃ s ∈ Finset.Icc 1 3, Transcendental ℚ⟮θ⟯ (Complex.exp (w * β ^ s)) := by
  by_contra hcon
  push Not at hcon
  have hβθ : IsAlgebraic ℚ⟮θ⟯ β :=
    IsAlgebraic.tower_top ℚ⟮θ⟯ (isAlgebraic_of_pow_four_mem_span hβ4)
  have hall : ∀ s, w * β ^ s ∈ expAlgebraicSubmodule ℚ⟮θ⟯ := by
    refine mul_pow_mem_of_pow_four_mem_span _ hβ4 fun s hs => ?_
    show IsAlgebraic ℚ⟮θ⟯ (Complex.exp (w * β ^ s))
    interval_cases s
    · rw [pow_zero, mul_one]
      exact IsAlgebraic.tower_top ℚ⟮θ⟯ hα
    · exact not_not.mp (hcon 1 (Finset.mem_Icc.mpr ⟨le_refl 1, by norm_num⟩))
    · exact not_not.mp (hcon 2 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩))
    · exact not_not.mp (hcon 3 (Finset.mem_Icc.mpr ⟨by norm_num, le_refl 3⟩))
  obtain ⟨s, -, hs⟩ := geometric_grid_not_all_algebraic_over hβ hw θ hβθ
  exact hs (hall s)

/-- **Gel'fond's theorem in degree four (span form).**  Under the hypotheses of
`gelfond_quartic_exists_transcendental_over`, two of the three numbers `exp (w β)`,
`exp (w β²)`, `exp (w β³)` are algebraically independent over `ℚ`. -/
theorem gelfond_quartic_exists_algebraicIndependent_of_span {β w : ℂ}
    (hβ : LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3])
    (hβ4 : β ^ 4 ∈ Submodule.span ℚ (Set.range ![1, β, β ^ 2, β ^ 3]))
    (hw : w ≠ 0) (hα : IsAlgebraic ℚ (Complex.exp w)) :
    ∃ s ∈ Finset.Icc 1 3, ∃ t ∈ Finset.Icc 1 3,
      AlgebraicIndependent ℚ ![Complex.exp (w * β ^ s), Complex.exp (w * β ^ t)] := by
  obtain ⟨s, hs, hu⟩ := gelfond_quartic_exists_transcendental_over hβ hβ4 hw hα 0
  have hu' : Transcendental ℚ (Complex.exp (w * β ^ s)) := Transcendental.of_tower_top ℚ hu
  obtain ⟨t, ht, hv⟩ :=
    gelfond_quartic_exists_transcendental_over hβ hβ4 hw hα (Complex.exp (w * β ^ s))
  exact ⟨s, hs, t, ht, algebraicIndependent_pair_of_transcendental hu' hv⟩

/-- **Gel'fond's theorem in degree four (Gel'fond 1949, case `d = 4`).**  Let `β` be an algebraic
number of degree four, `w ≠ 0` a complex number with `α = exp w` algebraic.  Then at least two of
the three numbers `α^β = exp (w β)`, `α^(β²) = exp (w β²)`, `α^(β³) = exp (w β³)` are
algebraically independent over `ℚ`. -/
theorem gelfond_quartic_exists_algebraicIndependent {β w : ℂ}
    (hdeg : (minpoly ℚ β).natDegree = 4) (hw : w ≠ 0) (hα : IsAlgebraic ℚ (Complex.exp w)) :
    ∃ s ∈ Finset.Icc 1 3, ∃ t ∈ Finset.Icc 1 3,
      AlgebraicIndependent ℚ ![Complex.exp (w * β ^ s), Complex.exp (w * β ^ t)] :=
  gelfond_quartic_exists_algebraicIndependent_of_span
    (linearIndependent_geomVec_of_natDegree_minpoly hdeg)
    (pow_four_mem_span_of_natDegree_minpoly hdeg) hw hα

/-! ## Section 8: the tower `2^(2^(s/4))` -/

/-- `log 2 ≠ 0` in `ℂ`. -/
theorem ofReal_log_two_ne_zero : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  exact_mod_cast h

/-- `exp (log 2) = 2` is algebraic over `ℚ`. -/
theorem isAlgebraic_exp_log_two : IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  have h := isAlgebraic_natCast (R := ℚ) (A := ℂ) 2
  simpa using h

/-- `(2^(1/4))⁴ = 2 · 1` lies in the `ℚ`-span of `1, 2^(1/4), √2, 2^(3/4)`. -/
theorem quarticRootTwo_pow_four_mem_span :
    (quarticRootTwo : ℂ) ^ 4 ∈ Submodule.span ℚ
      (Set.range ![1, (quarticRootTwo : ℂ), (quarticRootTwo : ℂ) ^ 2,
        (quarticRootTwo : ℂ) ^ 3]) := by
  have e : (quarticRootTwo : ℂ) ^ 4 = (2 : ℚ) • (1 : ℂ) := by
    have h := quarticRootTwo_pow_four
    rw [Rat.smul_def, mul_one]
    exact_mod_cast h
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- **Quartic tower of `2` over an arbitrary `ℚ(θ)` (index form).**  For every complex `θ`, one
of `2^(q^s)`, `s = 1, 2, 3`, with `q = 2^(1/4)`, is transcendental over `ℚ(θ)`. -/
theorem quartic_two_pow_exists_transcendental_over (θ : ℂ) :
    ∃ s ∈ Finset.Icc 1 3,
      Transcendental ℚ⟮θ⟯ (((2 : ℝ) ^ (quarticRootTwo ^ s) : ℝ) : ℂ) := by
  obtain ⟨s, hs, hsT⟩ := gelfond_quartic_exists_transcendental_over
    linearIndependent_geomVec_quarticRootTwo quarticRootTwo_pow_four_mem_span
    ofReal_log_two_ne_zero isAlgebraic_exp_log_two θ
  refine ⟨s, hs, ?_⟩
  rwa [exp_ofReal_log_mul_pow_one (by norm_num)] at hsT

/-- The numbers `2^(q^s)`, `s = 1, 2, 3`, are `2^(2^(1/4))`, `2^√2`, `2^(2^(3/4))`. -/
theorem two_rpow_quarticRootTwo_pow_mem {s : ℕ} (hs : s ∈ Finset.Icc 1 3) :
    (2 : ℝ) ^ (quarticRootTwo ^ s) ∈
      ({(2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 4)), (2 : ℝ) ^ Real.sqrt 2,
        (2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℝ) / 4))} : Finset ℝ) := by
  rw [Finset.mem_Icc] at hs
  obtain ⟨h1, h3⟩ := hs
  interval_cases s
  · rw [pow_one]
    exact Finset.mem_insert_self _ _
  · rw [quarticRootTwo_sq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rw [quarticRootTwo_pow_three]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- **Quartic tower of `2` over an arbitrary `ℚ(θ)`.**  For NO complex number `θ` are the three
numbers `2^(2^(1/4))`, `2^√2`, `2^(2^(3/4))` all algebraic over the field `ℚ(θ)`. -/
theorem gelfond_quartic_two_pow_not_all_algebraic_over (θ : ℂ) :
    ¬ (IsAlgebraic ℚ⟮θ⟯ (((2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) : ℂ) ∧
      IsAlgebraic ℚ⟮θ⟯ (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) ∧
      IsAlgebraic ℚ⟮θ⟯ (((2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℝ) / 4)) : ℝ) : ℂ)) := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨s, hs, hsT⟩ := quartic_two_pow_exists_transcendental_over θ
  rw [Finset.mem_Icc] at hs
  obtain ⟨hs1, hs3⟩ := hs
  interval_cases s
  · rw [pow_one] at hsT
    exact hsT h1
  · rw [quarticRootTwo_sq] at hsT
    exact hsT h2
  · rw [quarticRootTwo_pow_three] at hsT
    exact hsT h3

/-- **Gel'fond's quartic case for `α = 2`, `β = 2^(1/4)` (pre-registered
`FrozenRound5.T_R5_gelfond_quartic`).**  At least two of the three numbers `2^(2^(1/4))`, `2^√2`,
`2^(2^(3/4))` are algebraically independent over `ℚ`. -/
theorem gelfond_quartic_two_pow_exists_algebraicIndependent :
    ∃ u ∈ ({(2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 4)), (2 : ℝ) ^ Real.sqrt 2,
        (2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℝ) / 4))} : Finset ℝ),
      ∃ v ∈ ({(2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 4)), (2 : ℝ) ^ Real.sqrt 2,
          (2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℝ) / 4))} : Finset ℝ),
        AlgebraicIndependent ℚ ![u, v] := by
  obtain ⟨s, hs, hu⟩ := quartic_two_pow_exists_transcendental_over 0
  have hu' : Transcendental ℚ (((2 : ℝ) ^ (quarticRootTwo ^ s) : ℝ) : ℂ) :=
    Transcendental.of_tower_top ℚ hu
  obtain ⟨t, ht, hv⟩ :=
    quartic_two_pow_exists_transcendental_over (((2 : ℝ) ^ (quarticRootTwo ^ s) : ℝ) : ℂ)
  exact ⟨_, two_rpow_quarticRootTwo_pow_mem hs, _, two_rpow_quarticRootTwo_pow_mem ht,
    algebraicIndependent_real_pair_of_complex
      (algebraicIndependent_pair_of_transcendental hu' hv)⟩

/-- **Gel'fond's quartic case, transcendence degree.**
`2 ≤ trdeg_ℚ ℚ[2^(2^(1/4)), 2^√2, 2^(2^(3/4))]`. -/
theorem two_le_trdeg_two_pow_quartic :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ
      ({(2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 4)), (2 : ℝ) ^ Real.sqrt 2,
        (2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℝ) / 4))} : Set ℝ)) := by
  obtain ⟨u, hu, v, hv, hind⟩ := gelfond_quartic_two_pow_exists_algebraicIndependent
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  exact two_le_trdeg_adjoin_of_pair hu hv hind

/-- **Gel'fond's quartic case, transcendence degree (field form).**
`2 ≤ trdeg_ℚ ℚ(2^(2^(1/4)), 2^√2, 2^(2^(3/4)))`. -/
theorem two_le_trdeg_field_two_pow_quartic :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 4)), (2 : ℝ) ^ Real.sqrt 2,
        (2 : ℝ) ^ ((2 : ℝ) ^ ((3 : ℝ) / 4))} : Set ℝ)) := by
  obtain ⟨u, hu, v, hv, hind⟩ := gelfond_quartic_two_pow_exists_algebraicIndependent
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  exact two_le_trdeg_field_adjoin_of_pair hu hv hind

/-! ## Section 9: the tower of `e` -/

/-- `e` is transcendental as a complex number. -/
theorem transcendental_exp_one_complex : Transcendental ℚ (Complex.exp 1) :=
  PiTower.transcendental_exp_of_isAlgebraic_ne_zero isAlgebraic_one one_ne_zero

/-- **Tower of `e`.**  At least one of `e^e, e^(e²), e^(e³), e^(e⁴), e^(e⁵)` is algebraically
independent of `e` over `ℚ` (`β = e`, `w = 1`; the corner `s = 0` is `e` itself). -/
theorem exp_tower_exists_algebraicIndependent :
    ∃ s ∈ Finset.Icc 1 5,
      AlgebraicIndependent ℚ ![Real.exp 1, Real.exp (Real.exp 1 ^ s)] := by
  obtain ⟨s, hs, h⟩ := transcendental_ratio_exists_algebraicIndependent
    transcendental_exp_one_complex one_ne_zero (isAlgebraic_adjoin_simple_gen _)
  refine ⟨s, hs, algebraicIndependent_real_pair_of_complex ?_⟩
  have e1 : ((Real.exp 1 : ℝ) : ℂ) = Complex.exp 1 := by
    rw [Complex.ofReal_exp, Complex.ofReal_one]
  have e2 : ((Real.exp (Real.exp 1 ^ s) : ℝ) : ℂ) = Complex.exp (1 * Complex.exp 1 ^ s) := by
    rw [one_mul, Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_one]
  rw [e1, e2]
  exact h

/-! ## Section 10: O3 hypothesis-necessity witnesses -/

/-- **O3 witness (`w ≠ 0` cannot be dropped).**  With `w = 0`, `β = θ = π` (so that `1, β, β², β³`
are `ℚ`-linearly independent and `β` is algebraic over `ℚ(θ)`), every `exp (w β^s) = 1` is
algebraic over `ℚ(θ)`. -/
theorem o3_w_ne_zero_necessary :
    ∃ (β θ : ℂ), LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3] ∧ Transcendental ℚ θ ∧
      IsAlgebraic ℚ⟮θ⟯ β ∧ ∀ s : ℕ, IsAlgebraic ℚ⟮θ⟯ (Complex.exp ((0 : ℂ) * β ^ s)) := by
  refine ⟨(Real.pi : ℂ), (Real.pi : ℂ),
    linearIndependent_geomVec_of_transcendental transcendental_pi_complex,
    transcendental_pi_complex, isAlgebraic_adjoin_simple_gen _, fun s => ?_⟩
  rw [zero_mul, Complex.exp_zero]
  exact isAlgebraic_one

/-- `(√2)² = 2` in `ℂ`. -/
theorem ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

/-- **O3 witness (degree two is too small).**  For `β = √2` the family `1, β, β², β³`
`= 1, √2, 2, 2√2` is NOT `ℚ`-linearly independent (`2 · 1 - β² = 0`). -/
theorem o3_sqrt_two_not_linearIndependent :
    ¬ LinearIndependent ℚ
      ![1, ((Real.sqrt 2 : ℝ) : ℂ), ((Real.sqrt 2 : ℝ) : ℂ) ^ 2,
        ((Real.sqrt 2 : ℝ) : ℂ) ^ 3] := by
  intro h
  rw [Fintype.linearIndependent_iff] at h
  have h0 := h ![2, 0, -1, 0] (by
    simp [Fin.sum_univ_four, Rat.smul_def, ofReal_sqrt_two_sq]) 0
  simp at h0

/-- `2^((√2)^(2m)) = 2^(2^m)`. -/
theorem two_rpow_sqrt_two_pow_even (m : ℕ) :
    (2 : ℝ) ^ (Real.sqrt 2 ^ (2 * m)) = (2 : ℝ) ^ (2 ^ m : ℕ) := by
  rw [pow_mul, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast 2 (2 ^ m), Nat.cast_pow,
    Nat.cast_ofNat]

/-- `2^((√2)^(2m+1)) = (2^√2)^(2^m)`. -/
theorem two_rpow_sqrt_two_pow_odd (m : ℕ) :
    (2 : ℝ) ^ (Real.sqrt 2 ^ (2 * m + 1)) = ((2 : ℝ) ^ Real.sqrt 2) ^ (2 ^ m : ℕ) := by
  rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ Real.sqrt 2) (2 ^ m), ← Real.rpow_mul (by norm_num),
    Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- `√2` is algebraic over every `ℚ(θ)`. -/
theorem isAlgebraic_ofReal_sqrt_two (θ : ℂ) : IsAlgebraic ℚ⟮θ⟯ ((Real.sqrt 2 : ℝ) : ℂ) := by
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [ofReal_sqrt_two_sq]
  have h := isAlgebraic_natCast (R := ℚ⟮θ⟯) (A := ℂ) 2
  simpa using h

/-- For `β = √2`, `w = log 2`, every `exp (w β^s) = 2^((√2)^s)` lies in `ℚ(2^√2)`. -/
theorem isAlgebraic_exp_log_two_mul_sqrt_two_pow (s : ℕ) :
    IsAlgebraic ℚ⟮(((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)⟯
      (Complex.exp (((Real.log 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ s)) := by
  rw [exp_ofReal_log_mul_pow_one (by norm_num)]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [two_rpow_sqrt_two_pow_even]
    have h := isAlgebraic_natCast (R := ℚ⟮(((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)⟯) (A := ℂ)
      (2 ^ 2 ^ m)
    simpa using h
  · rw [two_rpow_sqrt_two_pow_odd, Complex.ofReal_pow]
    exact (isAlgebraic_adjoin_simple_gen _).pow _

/-- **O3 witness (the linear-independence hypothesis of the geometric-grid theorem cannot be
dropped).**  For `β = √2`, `w = log 2 ≠ 0` and `θ = 2^√2`, the number `β` is algebraic over
`ℚ(θ)`, the family `1, β, β², β³` is not `ℚ`-linearly independent, and EVERY `exp (w β^s)` is
algebraic over `ℚ(θ)`: the six values are `2, θ, 4, θ², 16, θ⁴`. -/
theorem o3_sqrt_two_grid_all_algebraic :
    ∃ (β w θ : ℂ), w ≠ 0 ∧ IsAlgebraic ℚ⟮θ⟯ β ∧
      ¬ LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3] ∧
      ∀ s : ℕ, IsAlgebraic ℚ⟮θ⟯ (Complex.exp (w * β ^ s)) :=
  ⟨((Real.sqrt 2 : ℝ) : ℂ), ((Real.log 2 : ℝ) : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ),
    ofReal_log_two_ne_zero, isAlgebraic_ofReal_sqrt_two _, o3_sqrt_two_not_linearIndependent,
    isAlgebraic_exp_log_two_mul_sqrt_two_pow⟩

/-- Two powers of one element are never algebraically independent. -/
theorem not_algebraicIndependent_pow_pair {A : Type} [CommRing A] [Algebra ℚ A] (a : A) (m : ℕ)
    {n : ℕ} (hn : 0 < n) : ¬ AlgebraicIndependent ℚ ![a ^ m, a ^ n] := by
  intro h
  rw [algebraicIndependent_iff] at h
  have h0 := h (MvPolynomial.X 0 ^ n - MvPolynomial.X 1 ^ m) (by
    simp only [map_sub, map_pow, MvPolynomial.aeval_X]
    simp [← pow_mul, mul_comm])
  have h1 := congrArg (MvPolynomial.eval ![(2 : ℚ), 1]) h0
  simp at h1
  have h3 : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  linarith

/-- **O3 witness (degree four cannot be lowered to two in Gel'fond's theorem).**  For `β = √2`
and `w = log 2` every hypothesis of `gelfond_quartic_exists_algebraicIndependent_of_span` holds
except the linear independence of `1, β, β², β³`, and the conclusion FAILS: the three numbers
`exp (w β^s)`, `s = 1, 2, 3`, are `2^√2`, `4`, `(2^√2)²`, and no two of them are algebraically
independent. -/
theorem o3_quartic_degree_necessary :
    ∃ (β w : ℂ), β ^ 4 ∈ Submodule.span ℚ (Set.range ![1, β, β ^ 2, β ^ 3]) ∧ w ≠ 0 ∧
      IsAlgebraic ℚ (Complex.exp w) ∧ ¬ LinearIndependent ℚ ![1, β, β ^ 2, β ^ 3] ∧
      ¬ ∃ s ∈ Finset.Icc 1 3, ∃ t ∈ Finset.Icc 1 3,
        AlgebraicIndependent ℚ ![Complex.exp (w * β ^ s), Complex.exp (w * β ^ t)] := by
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ), ((Real.log 2 : ℝ) : ℂ), ?_, ofReal_log_two_ne_zero,
    isAlgebraic_exp_log_two, o3_sqrt_two_not_linearIndependent, ?_⟩
  · have e : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (4 : ℚ) • (1 : ℂ) := by
      have h4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
      rw [h4, ofReal_sqrt_two_sq, Rat.smul_def, mul_one]
      norm_num
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · rintro ⟨s, hs, t, ht, hind⟩
    have hval : ∀ k ∈ Finset.Icc 1 3,
        Complex.exp (((Real.log 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ k) = 4 ∨
        ∃ j : ℕ, 0 < j ∧ Complex.exp (((Real.log 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ k) =
          (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) ^ j := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨hk1, hk3⟩ := hk
      rw [exp_ofReal_log_mul_pow_one (by norm_num)]
      interval_cases k
      · right
        exact ⟨1, one_pos, by rw [pow_one, pow_one]⟩
      · left
        have h := two_rpow_sqrt_two_pow_even 1
        rw [mul_one] at h
        rw [h]
        norm_num
      · right
        refine ⟨2, two_pos, ?_⟩
        have h := two_rpow_sqrt_two_pow_odd 1
        rw [mul_one] at h
        rw [h]
        norm_num
    have halg4 : IsAlgebraic ℚ (4 : ℂ) := by
      have h := isAlgebraic_natCast (R := ℚ) (A := ℂ) 4
      simpa using h
    rcases hval s hs with hs4 | ⟨i, hi, hsi⟩
    · have htr := hind.transcendental 0
      simp only [Matrix.cons_val_zero] at htr
      rw [hs4] at htr
      exact htr halg4
    · rcases hval t ht with ht4 | ⟨j, hj, htj⟩
      · have htr := hind.transcendental 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at htr
        rw [ht4] at htr
        exact htr halg4
      · rw [hsi, htj] at hind
        exact not_algebraicIndependent_pow_pair _ i hj hind

/-- The `ℚ`-algebra of polynomial expressions in one real number has transcendence degree at most
one. -/
theorem trdeg_range_aeval_le_one (a : ℝ) :
    Algebra.trdeg ℚ (Polynomial.aeval (R := ℚ) a).range ≤ 1 := by
  have h := trdeg_le_of_surjective (Polynomial.aeval (R := ℚ) a).rangeRestrict
    (AlgHom.rangeRestrict_surjective _)
  rwa [Polynomial.trdeg_of_isDomain] at h

/-- **O3 witness (transcendence degree in degree two).**  Replacing `β = 2^(1/4)` by `β = √2` in
`two_le_trdeg_two_pow_quartic` destroys the bound: the three numbers `2^β`, `2^(β²)`, `2^(β³)`
are `2^√2`, `4`, `(2^√2)²`, and they generate a `ℚ`-algebra of transcendence degree at most
one. -/
theorem o3_sqrt_two_trdeg_le_one :
    Algebra.trdeg ℚ (Algebra.adjoin ℚ
      ({(2 : ℝ) ^ Real.sqrt 2, (2 : ℝ) ^ (Real.sqrt 2 ^ 2),
        (2 : ℝ) ^ (Real.sqrt 2 ^ 3)} : Set ℝ)) ≤ 1 := by
  have hself : (2 : ℝ) ^ Real.sqrt 2 ∈
      (Polynomial.aeval (R := ℚ) ((2 : ℝ) ^ Real.sqrt 2)).range :=
    ⟨Polynomial.X, Polynomial.aeval_X _⟩
  have hle : Algebra.adjoin ℚ
      ({(2 : ℝ) ^ Real.sqrt 2, (2 : ℝ) ^ (Real.sqrt 2 ^ 2),
        (2 : ℝ) ^ (Real.sqrt 2 ^ 3)} : Set ℝ) ≤
      (Polynomial.aeval (R := ℚ) ((2 : ℝ) ^ Real.sqrt 2)).range := by
    refine Algebra.adjoin_le ?_
    rintro x (rfl | rfl | rfl)
    · exact hself
    · have h := two_rpow_sqrt_two_pow_even 1
      rw [mul_one] at h
      rw [h]
      exact pow_mem (ofNat_mem _ 2) _
    · have h := two_rpow_sqrt_two_pow_odd 1
      rw [mul_one] at h
      rw [h]
      exact pow_mem hself _
  exact (trdeg_le_of_injective (Subalgebra.inclusion hle)
    (Subalgebra.inclusion_injective hle)).trans (trdeg_range_aeval_le_one _)

/-! ## Section 11: conformance with the pre-registered Round 5 statements

The three theorems below are type-checked against the frozen definitions of
`PiTower.Verified.FrozenRound5`; they certify in the kernel that the statements proved above are
the pre-registered ones. -/

/-- `pi_tower_exists_algebraicIndependent_five` proves `FrozenRound5.T_R5_pi_trdeg2_five`. -/
theorem pi_trdeg2_five_conforms_to_frozen : PiTower.FrozenRound5.T_R5_pi_trdeg2_five :=
  pi_tower_exists_algebraicIndependent_five

/-- `euler_geometric_exists_algebraicIndependent` proves
`FrozenRound5.T_R5_euler_geometric_trdeg2`. -/
theorem euler_geometric_trdeg2_conforms_to_frozen :
    PiTower.FrozenRound5.T_R5_euler_geometric_trdeg2 :=
  euler_geometric_exists_algebraicIndependent

/-- `gelfond_quartic_two_pow_exists_algebraicIndependent` proves
`FrozenRound5.T_R5_gelfond_quartic`. -/
theorem gelfond_quartic_conforms_to_frozen : PiTower.FrozenRound5.T_R5_gelfond_quartic :=
  gelfond_quartic_two_pow_exists_algebraicIndependent

end PiTower.GeometricGridGelfondQuartic
