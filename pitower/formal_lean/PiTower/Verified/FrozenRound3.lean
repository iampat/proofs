/-
# PiTower Round 3: frozen target statements (Oracle O1)

Reconciled Round 3 O1 statement file, dated 2026-11-28. It is the outcome of Protocol 1 (Blind
Double Derivation): model families "gemini" and "claude" each derived Lean signatures from Part I
of `pitower/purposes_round3.md` alone, both drafts were saved before they were compared, and every
discrepancy was resolved against Part I before this file was committed. The statement (O1) owner
of this file is model family "claude".

* This file imports Mathlib modules ONLY. No project module is imported; every helper is inlined
  here.
* It holds statements only: `def T_<id> : Prop` for every frozen target and
  `def W_<id>_<tag> : Prop` for every O3 hypothesis-necessity witness specification.
  It contains no theorem and no proof.
* A target `T_<id>` counts as proved only once the Oracle-owned check module carries
  `theorem frozen_<id> : T_<id>`. A witness specification `W_<id>_<tag>` is discharged in the
  O3 witness module.
* From the freeze tag on, this file is append-only, byte for byte. The import list below is part
  of the frozen bytes and cannot be extended, so every later block may use only what these
  imports provide. A later block reopens the namespace `PiTower.FrozenRound3` after the last
  line of this file.
* Words such as "open" in the docstrings below describe the mathematical literature on the date
  above. The live status of each target is kept in `pitower/contracts/frozen_round3.json`.

Conventions used in every statement below.

* `x ^ y` with `x y : ℝ` is Mathlib's real power `Real.rpow`. For `0 < x` it equals
  `Real.exp (Real.log x * y)`. For `x ≤ 0` it is a convention value with no mathematical content,
  which is why every target restricts its base to `0 < x` (or to a named positive constant).
* `Real.pi ^ k` with a numeral `k` is the natural-number power.
* `Real.log` is the natural logarithm, `Real.exp` and `Complex.exp` the exponential.
* A rational `r` "is not an integer" is written `¬ ∃ m : ℤ, r = (m : ℚ)`.
* `Transcendental ℚ x` is Mathlib's `¬ IsAlgebraic ℚ x`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace PiTower.FrozenRound3

/-! ## Inlined helpers -/

/-- Right-associative real tetration (power tower of height `h`):
`tetration x 0 = 1` and `tetration x (h + 1) = x ^ tetration x h`, with the real power.
Hence `tetration x 1 = x ^ (1 : ℝ)` (which equals `x`), `tetration x 2 = x ^ x` up to that
rewriting, and `tetration x 4` is the tower `x ^ (x ^ (x ^ x))`. -/
noncomputable def tetration (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => x ^ tetration x h

/-- Schanuel's statement at one real tuple `x : Fin n → ℝ`. It is used below only as an explicit
hypothesis (an instance of an open conjecture), never as a proved fact:
if the `x i` are linearly independent over `ℚ`, then the field
`ℚ(x 0, …, x (n-1), exp (x 0), …, exp (x (n-1)))` has transcendence degree at least `n` over `ℚ`.
This is exactly the instance of Schanuel's conjecture at the tuple `x`, written inside `ℝ`. -/
def SchanuelAt {n : ℕ} (x : Fin n → ℝ) : Prop :=
  LinearIndependent ℚ x →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range fun i => Real.exp (x i)))

/-! ## Track I: unconditional transcendence lattice -/

/-- **T1.1a (Bronze).** For every positive rational `r` that is not an integer,
`r ^ r` is irrational. -/
def T_T1_1a : Prop :=
  ∀ r : ℚ, 0 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → Irrational ((r : ℝ) ^ (r : ℝ))

/-- **T1.1b (Bronze).** For every positive rational `r` that is not an integer,
`r ^ (r ^ r)` is transcendental over `ℚ`. -/
def T_T1_1b : Prop :=
  ∀ r : ℚ, 0 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) →
    Transcendental ℚ ((r : ℝ) ^ ((r : ℝ) ^ (r : ℝ)))

/-- **T1.1c (Bronze, O2 uniform).** For every positive rational `r` and every height
`h ∈ {1, 2, 3}`: if the tower of height `h` over `r` is an integer, then `r` is an integer. -/
def T_T1_1c : Prop :=
  ∀ r : ℚ, 0 < r → ∀ h ∈ ({1, 2, 3} : Finset ℕ),
    (∃ N : ℤ, tetration (r : ℝ) h = (N : ℝ)) → ∃ m : ℤ, r = (m : ℚ)

/-- **T1.2 (Bronze).** For every nonzero real algebraic `a`: if `log π` is algebraic, then
`π ^ (a * π)` is transcendental. Equivalently, for each such `a`, at least one of `log π` and
`π ^ (a * π)` is transcendental. -/
def T_T1_2 : Prop :=
  ∀ a : ℝ, a ≠ 0 → IsAlgebraic ℚ a → IsAlgebraic ℚ (Real.log Real.pi) →
    Transcendental ℚ (Real.pi ^ (a * Real.pi))

/-- **T1.3 (Bronze).** For every nonzero real algebraic `a`, `exp (a * π)` is transcendental. -/
def T_T1_3 : Prop :=
  ∀ a : ℝ, a ≠ 0 → IsAlgebraic ℚ a → Transcendental ℚ (Real.exp (a * Real.pi))

/-- **T1.4a (Silver; Six Exponentials Theorem, Lang and Ramachandra).** If `x 0, x 1` are
complex numbers linearly independent over `ℚ` and `y 0, y 1, y 2` are complex numbers linearly
independent over `ℚ`, then at least one of the six numbers `exp (x i * y j)` is transcendental. -/
def T_T1_4a : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (Complex.exp (x i * y j))

/-- **T1.4b (Silver).** For every nonzero real `a`, at least one of the four numbers
`π ^ (a * π)`, `π ^ (a * π ^ 2)`, `π ^ (a * π ^ 3)`, `π ^ (a * π ^ 4)` is transcendental. -/
def T_T1_4b : Prop :=
  ∀ a : ℝ, a ≠ 0 →
    Transcendental ℚ (Real.pi ^ (a * Real.pi)) ∨
    Transcendental ℚ (Real.pi ^ (a * Real.pi ^ (2 : ℕ))) ∨
    Transcendental ℚ (Real.pi ^ (a * Real.pi ^ (3 : ℕ))) ∨
    Transcendental ℚ (Real.pi ^ (a * Real.pi ^ (4 : ℕ)))

/-! ## Track II: level-4 towers and the primary target -/

/-- **T2.1a(i) (Bronze).** For every real `r` with `0 < r < 1`, the tower of height 4 over `r`
lies strictly between `0` and `1`, hence is not an integer. -/
def T_T2_1a_i : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    0 < tetration r 4 ∧ tetration r 4 < 1 ∧ ¬ ∃ N : ℤ, tetration r 4 = (N : ℝ)

/-- **T2.1a(ii) (Bronze).** For every real `r > 1`, the tower of height 4 over `r` exceeds `1`,
hence any integer value it takes is at least `2`. -/
def T_T2_1a_ii : Prop :=
  ∀ r : ℝ, 1 < r →
    1 < tetration r 4 ∧ ∀ N : ℤ, tetration r 4 = (N : ℝ) → 2 ≤ N

/-- **T2.1a(iii) (Bronze).** For every rational `r > 1` that is not an integer and every integer
`N ≥ 2`, the three real numbers `log r`, `r ^ r * log r`, `log N` are linearly independent
over `ℚ`. No hypothesis on the tower of height 4 is made. -/
def T_T2_1a_iii : Prop :=
  ∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ N : ℤ, 2 ≤ N →
    LinearIndependent ℚ
      ![Real.log (r : ℝ), (r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ), Real.log (N : ℝ)]

/-- **T2.2 (reference only, conditional, zero tier credit).** For every rational `r > 1` that is
not an integer and every integer `N ≥ 2`: the instance of Schanuel's statement at the triple
`(log r, r ^ r * log r, log N)` implies that the tower of height 4 over `r` is not `N`.
The instance enters as an explicit hypothesis. -/
def T_T2_2 : Prop :=
  ∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ N : ℤ, 2 ≤ N →
    SchanuelAt (n := 3)
      ![Real.log (r : ℝ), (r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ), Real.log (N : ℝ)] →
    tetration (r : ℝ) 4 ≠ (N : ℝ)

/-- **T2.3a (Breakthrough, O2 uniform; open).** For every positive rational `r`: if the tower of
height 4 over `r` is an integer, then `r` is an integer. -/
def T_T2_3a : Prop :=
  ∀ r : ℚ, 0 < r → (∃ N : ℤ, tetration (r : ℝ) 4 = (N : ℝ)) → ∃ m : ℤ, r = (m : ℚ)

/-- **T2.3b (Breakthrough; open).** The tower of height 4 over `22 / 7` is not an integer. -/
def T_T2_3b : Prop :=
  ¬ ∃ N : ℤ, tetration ((22 : ℝ) / 7) 4 = (N : ℝ)

/-- **T2.3c (Breakthrough; open).** At least one of `π ^ π` and `2 ^ (2 ^ √2)` is irrational. -/
def T_T2_3c : Prop :=
  Irrational (Real.pi ^ Real.pi) ∨ Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))

/-- **T2.3d (Breakthrough; PRIMARY TARGET; open).** The tower of height 4 over `π` is not an
integer. -/
def T_T2_3d : Prop :=
  ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)

/-! ## O3 hypothesis-necessity witness specifications

Each `W_<id>_<tag>` states that a target fails once the tagged hypothesis is dropped.
"Statement level" means the target with that hypothesis deleted is false.
"Conclusion level" means only that the conclusion fails at an instance violating the hypothesis;
this weaker form is used where the statement-level form would need a fact that is itself open.
Hypotheses whose necessity is open carry no specification here and are recorded in the manifest. -/

/-- T1.1a, hypothesis "`r` is not an integer" (statement level). -/
def W_T1_1a_nonint : Prop :=
  ∃ r : ℚ, 0 < r ∧ ¬ Irrational ((r : ℝ) ^ (r : ℝ))

/-- T1.1a, hypothesis `0 < r` (statement level; the instance is a convention value of the real
power at a negative base). -/
def W_T1_1a_pos : Prop :=
  ∃ r : ℚ, (¬ ∃ m : ℤ, r = (m : ℚ)) ∧ ¬ Irrational ((r : ℝ) ^ (r : ℝ))

/-- T1.1b, hypothesis "`r` is not an integer" (statement level). -/
def W_T1_1b_nonint : Prop :=
  ∃ r : ℚ, 0 < r ∧ ¬ Transcendental ℚ ((r : ℝ) ^ ((r : ℝ) ^ (r : ℝ)))

/-- T1.1b, hypothesis `0 < r` (statement level; convention value at a negative base). -/
def W_T1_1b_pos : Prop :=
  ∃ r : ℚ, (¬ ∃ m : ℤ, r = (m : ℚ)) ∧ ¬ Transcendental ℚ ((r : ℝ) ^ ((r : ℝ) ^ (r : ℝ)))

/-- T1.1c, hypothesis `0 < r` (statement level; convention value at a negative base). -/
def W_T1_1c_pos : Prop :=
  ∃ r : ℚ, ∃ h ∈ ({1, 2, 3} : Finset ℕ),
    (∃ N : ℤ, tetration (r : ℝ) h = (N : ℝ)) ∧ ¬ ∃ m : ℤ, r = (m : ℚ)

/-- T1.1c, hypothesis `h ∈ {1, 2, 3}` (statement level; the height `0` must be excluded).
Whether the upper restriction `h ≤ 3` can be removed is open and is recorded in the manifest. -/
def W_T1_1c_height : Prop :=
  ∃ r : ℚ, 0 < r ∧ ∃ h : ℕ,
    (∃ N : ℤ, tetration (r : ℝ) h = (N : ℝ)) ∧ ¬ ∃ m : ℤ, r = (m : ℚ)

/-- T1.2, hypothesis `a ≠ 0` (conclusion level). -/
def W_T1_2_a_ne_zero : Prop :=
  ¬ Transcendental ℚ (Real.pi ^ ((0 : ℝ) * Real.pi))

/-- T1.2, hypothesis "`a` is algebraic" (conclusion level). -/
def W_T1_2_a_alg : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ ¬ Transcendental ℚ (Real.pi ^ (a * Real.pi))

/-- T1.3, hypothesis `a ≠ 0` (statement level). -/
def W_T1_3_a_ne_zero : Prop :=
  ∃ a : ℝ, IsAlgebraic ℚ a ∧ ¬ Transcendental ℚ (Real.exp (a * Real.pi))

/-- T1.3, hypothesis "`a` is algebraic" (statement level). -/
def W_T1_3_a_alg : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ ¬ Transcendental ℚ (Real.exp (a * Real.pi))

/-- T1.4a, hypothesis "`x 0, x 1` linearly independent over `ℚ`" (statement level). -/
def W_T1_4a_x_indep : Prop :=
  ∃ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ), LinearIndependent ℚ y ∧
    ∀ (i : Fin 2) (j : Fin 3), ¬ Transcendental ℚ (Complex.exp (x i * y j))

/-- T1.4a, hypothesis "`y 0, y 1, y 2` linearly independent over `ℚ`" (statement level).
Whether independence of only two of the `y j` already suffices is open (Four Exponentials)
and is recorded in the manifest. -/
def W_T1_4a_y_indep : Prop :=
  ∃ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ), LinearIndependent ℚ x ∧
    ∀ (i : Fin 2) (j : Fin 3), ¬ Transcendental ℚ (Complex.exp (x i * y j))

/-- T1.4b, hypothesis `a ≠ 0` (statement level). -/
def W_T1_4b_a_ne_zero : Prop :=
  ¬ (Transcendental ℚ (Real.pi ^ ((0 : ℝ) * Real.pi)) ∨
     Transcendental ℚ (Real.pi ^ ((0 : ℝ) * Real.pi ^ (2 : ℕ))) ∨
     Transcendental ℚ (Real.pi ^ ((0 : ℝ) * Real.pi ^ (3 : ℕ))) ∨
     Transcendental ℚ (Real.pi ^ ((0 : ℝ) * Real.pi ^ (4 : ℕ))))

/-- T2.1a(i), hypothesis `0 < r` (statement level). -/
def W_T2_1a_i_pos : Prop :=
  ∃ r : ℝ, r < 1 ∧
    ¬ (0 < tetration r 4 ∧ tetration r 4 < 1 ∧ ¬ ∃ N : ℤ, tetration r 4 = (N : ℝ))

/-- T2.1a(i), hypothesis `r < 1` (statement level). -/
def W_T2_1a_i_lt_one : Prop :=
  ∃ r : ℝ, 0 < r ∧
    ¬ (0 < tetration r 4 ∧ tetration r 4 < 1 ∧ ¬ ∃ N : ℤ, tetration r 4 = (N : ℝ))

/-- T2.1a(ii), hypothesis `1 < r` weakened to `0 < r` (statement level). -/
def W_T2_1a_ii_gt_one : Prop :=
  ∃ r : ℝ, 0 < r ∧ ¬ (1 < tetration r 4 ∧ ∀ N : ℤ, tetration r 4 = (N : ℝ) → 2 ≤ N)

/-- T2.1a(iii), hypothesis "`r` is not an integer" (statement level). -/
def W_T2_1a_iii_nonint : Prop :=
  ∃ r : ℚ, 1 < r ∧ ∃ N : ℤ, 2 ≤ N ∧
    ¬ LinearIndependent ℚ
      ![Real.log (r : ℝ), (r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ), Real.log (N : ℝ)]

/-- T2.1a(iii), hypothesis `1 < r` weakened to `0 < r` (statement level). -/
def W_T2_1a_iii_gt_one : Prop :=
  ∃ r : ℚ, 0 < r ∧ (¬ ∃ m : ℤ, r = (m : ℚ)) ∧ ∃ N : ℤ, 2 ≤ N ∧
    ¬ LinearIndependent ℚ
      ![Real.log (r : ℝ), (r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ), Real.log (N : ℝ)]

/-- T2.1a(iii), hypothesis `2 ≤ N` weakened to `1 ≤ N` (statement level). -/
def W_T2_1a_iii_N_ge_two : Prop :=
  ∃ r : ℚ, 1 < r ∧ (¬ ∃ m : ℤ, r = (m : ℚ)) ∧ ∃ N : ℤ, 1 ≤ N ∧
    ¬ LinearIndependent ℚ
      ![Real.log (r : ℝ), (r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ), Real.log (N : ℝ)]

/-- T2.2, hypothesis "`r` is not an integer" (statement level). -/
def W_T2_2_nonint : Prop :=
  ∃ r : ℚ, 1 < r ∧ ∃ N : ℤ, 2 ≤ N ∧
    SchanuelAt (n := 3)
      ![Real.log (r : ℝ), (r : ℝ) ^ (r : ℝ) * Real.log (r : ℝ), Real.log (N : ℝ)] ∧
    tetration (r : ℝ) 4 = (N : ℝ)

/-- T2.3a and T2.3d, true negative: a real fourth super-root. Some positive real `t` that is not
an integer has an integer tower of height 4. So T2.3a is false once `ℚ` is replaced by `ℝ`, and
no argument blind to the arithmetic nature of the base can prove T2.3a or T2.3d. -/
def W_T2_3a_real_superroot : Prop :=
  ∃ t : ℝ, 0 < t ∧ (¬ ∃ m : ℤ, t = (m : ℝ)) ∧ ∃ N : ℤ, tetration t 4 = (N : ℝ)

/-- T2.3d, true negative inside the unit interval of `π`: some real `t` with `3 < t < 4` and
`t ≠ π` has an integer tower of height 4. So no argument that uses only `3 < π < 4`, or only
that `π` is not an integer, can prove T2.3d. Nothing is asserted about the arithmetic nature
of `t` (its irrationality is open). -/
def W_T2_3d_decoy : Prop :=
  ∃ t : ℝ, 3 < t ∧ t < 4 ∧ t ≠ Real.pi ∧ ∃ N : ℤ, tetration t 4 = (N : ℝ)

end PiTower.FrozenRound3

/-! ## Staged Gold freeze: Track IV finite partial-field & ELA-extension barrier (`T4.2`) -/

namespace PiTower.FrozenRound3

/-- For a `ℚ`-subspace `V ≤ D` of a partial exponential field `(F, D, E)`, the subset
`V ∪ E(V)` of `F`. -/
def expGraphSet {F : Type} [Field F] [CharZero F]
    {D : Submodule ℚ F} (E : D → Fˣ)
    (V : Submodule ℚ F) (hVD : V ≤ D) : Set F :=
  (V : Set F) ∪ Set.range (fun x : V => ((E ⟨x.1, hVD x.2⟩ : Fˣ) : F))

/-- Non-negativity of Zilber's predimension `δ(V) ≥ 0` over `ℚ̄` (`algebraicClosure ℚ F`),
written without cardinal-to-natural truncation as `dim_ℚ V ≤ trdeg_{ℚ̄} ℚ̄(V ∪ E(V))`. -/
def ZilberPredimNonnegOverQBar {F : Type} [Field F] [CharZero F]
    {D : Submodule ℚ F} (E : D → Fˣ)
    (V : Submodule ℚ F) (hVD : V ≤ D) : Prop :=
  Module.rank ℚ V ≤
    Algebra.trdeg ↥(algebraicClosure ℚ F)
      (IntermediateField.adjoin (E := F) ↥(algebraicClosure ℚ F) (expGraphSet E V hVD))

/-- **T4.2 (Gold — Lean 4 Finite Partial-Field Barrier & Free Kernel-Preserving ELA-Extension).**
For every integer `N ≥ 2`, there exists a countable algebraically closed characteristic-zero
exponential field `(K, E)` with surjective exponential `E : K → Kˣ`, standard cyclic kernel
`2 * i_K * π_K * ℤ` (`i_K ^ 2 = -1`, `π_K` transcendental over `ℚ`), and 5-dimensional finite
tower configuration `D₀ = span_ℚ(y)` (`y = ![i_K * π_K, ℓ, π_K * ℓ, w₂ * ℓ, w₃ * ℓ]`,
`LinearIndependent ℚ y`, `E(y) = ![-1, π_K, w₂, w₃, N]` encoding `${}^4 π_K = N`) that preserves
non-negativity of Zilber's predimension `δ_{ℚ̄}(V) ≥ 0` over `algebraicClosure ℚ K` on every
finite-dimensional `ℚ`-subspace `V ≤ K` with `¬ D₀ ≤ V`. -/
def T_T4_2 : Prop :=
  ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ : K) (D₀ : Submodule ℚ K) (y : Fin 5 → D₀),
      E 0 = 1 ∧
      (∀ a b : K, E (a + b) = E a * E b) ∧
      Function.Surjective E ∧
      (y 0 : K) = i_K * π_K ∧ (y 1 : K) = ℓ ∧ (y 2 : K) = π_K * ℓ ∧
      (y 3 : K) = w₂ * ℓ ∧ (y 4 : K) = w₃ * ℓ ∧
      ((E (y 0 : K) : Kˣ) : K) = -1 ∧ ((E (y 1 : K) : Kˣ) : K) = π_K ∧
      ((E (y 2 : K) : Kˣ) : K) = w₂ ∧ ((E (y 3 : K) : Kˣ) : K) = w₃ ∧
      ((E (y 4 : K) : Kˣ) : K) = (N : K) ∧
      i_K ^ (2 : ℕ) = -1 ∧
      Transcendental ℚ π_K ∧
      LinearIndependent ℚ y ∧
      D₀ = Submodule.span ℚ (Set.range fun j : Fin 5 => (y j : K)) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      (∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
        ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top)

/-- T4.2, hypothesis `2 ≤ N` weakened to `1 ≤ N` (statement level): at `N = 1`, `E₀(y 4) = 1`
forces `y 4 ∈ ker E₀ = 2 i_K π_K ℤ = 2 y 0 ℤ`, violating `LinearIndependent ℚ y`. -/
def W_T4_2_N_ge_two : Prop :=
  ∃ N : ℤ, 1 ≤ N ∧
    ¬ ∃ (K : Type) (_ : Field K) (_ : CharZero K)
        (D₀ : Submodule ℚ K) (E₀ : D₀ → Kˣ)
        (i_K π_K : K) (y : Fin 5 → D₀),
        (y 0 : K) = i_K * π_K ∧
        ((E₀ (y 4) : Kˣ) : K) = (N : K) ∧
        LinearIndependent ℚ y ∧
        (∀ d : D₀, E₀ d = 1 ↔ ∃ k : ℤ, (d : K) = (k : K) * (2 * i_K * π_K))

/-- T4.2, necessity of restricting `δ_{ℚ̄}(V) ≥ 0` to subspaces `¬ D₀ ≤ V` (statement level):
on `D₀` itself, `trdeg_{ℚ̄}(D₀ ∪ E₀(D₀)) ≤ 4 < 5 = rank_ℚ D₀` in every characteristic-zero
partial exponential field realizing the 5-point configuration with `LinearIndependent ℚ y`. -/
def W_T4_2_proper_subspace : Prop :=
  ∀ (N : ℤ) (K : Type) [Field K] [CharZero K]
    (D₀ : Submodule ℚ K) (E₀ : D₀ → Kˣ)
    (_ : E₀ 0 = 1) (_ : ∀ a b : D₀, E₀ (a + b) = E₀ a * E₀ b)
    (i_K π_K ℓ w₂ w₃ : K) (y : Fin 5 → D₀),
    (y 0 : K) = i_K * π_K → (y 1 : K) = ℓ → (y 2 : K) = π_K * ℓ →
    (y 3 : K) = w₂ * ℓ → (y 4 : K) = w₃ * ℓ →
    ((E₀ (y 0) : Kˣ) : K) = -1 → ((E₀ (y 1) : Kˣ) : K) = π_K →
    ((E₀ (y 2) : Kˣ) : K) = w₂ → ((E₀ (y 3) : Kˣ) : K) = w₃ →
    ((E₀ (y 4) : Kˣ) : K) = (N : K) →
    i_K ^ (2 : ℕ) = -1 →
    LinearIndependent ℚ y →
    D₀ = Submodule.span ℚ (Set.range fun j : Fin 5 => (y j : K)) →
    ¬ ZilberPredimNonnegOverQBar E₀ D₀ le_rfl

end PiTower.FrozenRound3
