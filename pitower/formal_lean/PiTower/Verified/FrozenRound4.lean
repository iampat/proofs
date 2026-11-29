/-
# PiTower Round 4: frozen target statements (O1 — Search-First & Barrier-Aware Frontier)

Imports Mathlib modules ONLY. Holds `def T_<id> : Prop` for Round 4 formal targets and
`def W_<id>_<tag> : Prop` for Round 4 O3 hypothesis-necessity witnesses.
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace PiTower.FrozenRound4

/-! ## Shared Inlined Definitions -/

/-- Right-associative real tetration. -/
noncomputable def tetration (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => x ^ tetration x h

/-- Subset `V ∪ E(V)` of `F` for a partial exponential homomorphism `E : D → Fˣ`. -/
def expGraphSet {F : Type} [Field F] [CharZero F]
    {D : Submodule ℚ F} (E : D → Fˣ)
    (V : Submodule ℚ F) (hVD : V ≤ D) : Set F :=
  (V : Set F) ∪ Set.range (fun x : V => ((E ⟨x.1, hVD x.2⟩ : Fˣ) : F))

/-- Non-negativity of Zilber's predimension `δ(V) ≥ 0` over `ℚ̄` (`algebraicClosure ℚ F`). -/
def ZilberPredimNonnegOverQBar {F : Type} [Field F] [CharZero F]
    {D : Submodule ℚ F} (E : D → Fˣ)
    (V : Submodule ℚ F) (hVD : V ≤ D) : Prop :=
  Module.rank ℚ V ≤
    Algebra.trdeg ↥(algebraicClosure ℚ F)
      (IntermediateField.adjoin (E := F) ↥(algebraicClosure ℚ F) (expGraphSet E V hVD))

/-- Abstract Algebraic Independence of Logarithms of Algebraic Numbers `(AIL)` in `(F, E)`:
for every `ℚ`-linearly independent tuple `λ : Fin n → F` with `E(λ i)` algebraic over `ℚ`,
the tuple `λ` is algebraically independent over `ℚ`. -/
def SatisfiesAIL (F : Type) [Field F] [CharZero F] (E : F → Fˣ) : Prop :=
  ∀ {n : ℕ} (lam : Fin n → F),
    LinearIndependent ℚ lam →
    (∀ i : Fin n, IsAlgebraic ℚ ((E (lam i) : Fˣ) : F)) →
    AlgebraicIndependent ℚ lam

/-- Abstract Qualitative Baker Theorem `(Baker)` in `(F, E)`:
for every `ℚ`-linearly independent tuple `λ : Fin n → F` with `E(λ i)` algebraic over `ℚ`,
`1, λ 0, …, λ (n - 1)` are linearly independent over `algebraicClosure ℚ F`. -/
def SatisfiesBaker (F : Type) [Field F] [CharZero F] (E : F → Fˣ) : Prop :=
  ∀ {n : ℕ} (lam : Fin n → F),
    LinearIndependent ℚ lam →
    (∀ i : Fin n, IsAlgebraic ℚ ((E (lam i) : Fˣ) : F)) →
    LinearIndependent ↥(algebraicClosure ℚ F) (Fin.cons (1 : F) lam)

/-- Abstract Four Exponentials Property `(4E)` over all of `(F, E)`. -/
def SatisfiesFourExp (F : Type) [Field F] [CharZero F] (E : F → Fˣ) : Prop :=
  ∀ (x y : Fin 2 → F),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ (i j : Fin 2), Transcendental ℚ ((E (x i * y j) : Fˣ) : F)

/-- Abstract Six Exponentials Property `(6E)` over all of `(F, E)`. -/
def SatisfiesSixExp (F : Type) [Field F] [CharZero F] (E : F → Fˣ) : Prop :=
  ∀ (x : Fin 2 → F) (y : Fin 3 → F),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ ((E (x i * y j) : Fˣ) : F)

/-- Shepherdson (1964) / Mourgues–Ressayre (1993) integer part of an ordered field `R`:
a subring `Z_R` of `R` such that for every `x : R`, there exists a unique `z ∈ Z_R` with
`z ≤ x ∧ x < z + 1`. -/
def IsShepherdsonIntegerPart {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (Z : Subring R) : Prop :=
  ∀ x : R, ∃! z : R, z ∈ Z ∧ z ≤ x ∧ x < z + 1

/-! ## Track IV: Abstract Implications, Rational-Base Barrier & Ordered Integer-Part Structure -/

/-- **R4.1a (Bronze — Abstract `(AIL) ⇒ (Baker) ∧ (4E) ∧ (6E)` over Arbitrary Char-0 E-Fields).**
In every algebraically closed field `F` of characteristic `0` equipped with an exponential
homomorphism `E : F → Fˣ` (`E(a + b) = E(a) * E(b)`), Algebraic Independence of Logarithms `(AIL)`
unconditionally implies Qualitative Baker `(Baker)`, Four Exponentials `(4E)`, and Six Exponentials
`(6E)` over the entire field `F`. -/
def T_R4_1a : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (E : F → Fˣ),
    (∀ a b : F, E (a + b) = E a * E b) →
    SatisfiesAIL F E →
    SatisfiesBaker F E ∧ SatisfiesFourExp F E ∧ SatisfiesSixExp F E

/-- **R4.1b (Silver — Rational-Base Height-4 Exponential-Field Barrier `K_r`).**
For every rational `r > 1` that is not an integer and every integer `N ≥ 2`, there exists a
countable algebraically closed characteristic-zero exponential field `(K, E)` with surjective
exponential `E : K → Kˣ`, standard cyclic kernel `τ * ℤ` (`τ` transcendental over `ℚ`), and
4-point rational-tower configuration `x = ![τ, λ, β * λ, γ * λ]` (`E(λ) = r`, `E(r * λ) = β`,
`E(β * λ) = γ`, `E(γ * λ) = N`, so `${}^4_λ r = N` along branch `λ`) such that Zilber's
predimension `δ_{ℚ̄}(V) ≥ 0` holds on every finite-dimensional `ℚ`-subspace `V ≤ K` not containing
`T_r = span_ℚ(λ, β * λ, γ * λ)` (hence `(K, E)` satisfies LW, AIL, Baker, 4E, 6E, and `SC_2`). -/
def T_R4_1b : Prop :=
  ∀ r : ℚ, 1 < r → (¬ ∃ m : ℤ, r = (m : ℚ)) → ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K) (T_r : Submodule ℚ K) (t : Fin 3 → T_r),
      E 0 = 1 ∧
      (∀ a b : K, E (a + b) = E a * E b) ∧
      Function.Surjective E ∧
      Transcendental ℚ τ ∧
      IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧
      Transcendental ℚ γ ∧
      (t 0 : K) = lam ∧ (t 1 : K) = β * lam ∧ (t 2 : K) = γ * lam ∧
      ((E lam : Kˣ) : K) = (r : K) ∧
      ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧
      ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      LinearIndependent ℚ t ∧
      T_r = Submodule.span ℚ (Set.range fun j : Fin 3 => (t j : K)) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      (∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ T_r ≤ V →
        ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top)

/-- **R4.1c (Gold — Ordered Exponential-Field & Shepherdson Integer-Part Dichotomy Core).**
In every strictly ordered field `R` equipped with a Shepherdson integer part `Z` and a strictly
increasing positive exponential homomorphism `E : R → R` (`E(0) = 1`, `E(x + y) = E(x) * E(y)`,
`1 + x ≤ E(x)` for all `x : R`):
(1) `Z` contains the standard integers `ℤ` (`∀ n : ℤ, (n : R) ∈ Z`), is archimedean iff `Z = range Int.cast`,
    and every `z ∈ Z` with `0 < z` satisfies `1 ≤ z`;
(2) for every base `b : R` with `3 < b ∧ b < 4` and logarithm `ℓ : R` (`1 < ℓ`, `E(ℓ) = b`), the
    iterated tower `w₀ = 1, w_{k+1} = E(w_k * ℓ)` satisfies `b < w₂`, `w₂ < w₃`, `w₃ < w₄`, and
    no two consecutive tower rungs `w_k, w_{k+1}` can both lie in `Z` whenever `(b, Z)` satisfies
    single-step integer-exponent irrationality `∀ z ∈ Z, 1 ≤ z → E(z * ℓ) ∈ Z → b ∈ Z` with `b ∉ Z`. -/
def T_R4_1c : Prop :=
  ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (Z : Subring R) (E : R → R),
    IsShepherdsonIntegerPart Z →
    E 0 = 1 →
    (∀ x y : R, E (x + y) = E x * E y) →
    StrictMono E →
    (∀ x : R, 1 + x ≤ E x) →
    (∀ n : ℤ, (n : R) ∈ Z) ∧
    (∀ z : R, z ∈ Z → 0 < z → 1 ≤ z) ∧
    ((∀ x : R, ∃ n : ℕ, x ≤ (n : R)) ↔ ∀ z : R, z ∈ Z → ∃ n : ℤ, z = (n : R)) ∧
    ∀ (b ℓ : R), 3 < b → b < 4 → b ∉ Z → 1 < ℓ → E ℓ = b →
      (∀ z : R, z ∈ Z → 1 ≤ z → E (z * ℓ) ∈ Z → b ∈ Z) →
      let w₂ := E (b * ℓ)
      let w₃ := E (w₂ * ℓ)
      let w₄ := E (w₃ * ℓ)
      b < w₂ ∧ w₂ < w₃ ∧ w₃ < w₄ ∧ ¬ (w₂ ∈ Z ∧ w₃ ∈ Z) ∧ ¬ (w₃ ∈ Z ∧ w₄ ∈ Z)

/-! ## Track I: Ramanujan Differential Ring & Overconvergent Holonomy Bound -/

/-- **R4.3a (Silver — Ramanujan `(P, Q, R)` Differential System & Jacobi Discriminant Eigenvalue).**
In the polynomial ring `ℚ[P, Q, R]` (`MvPolynomial (Fin 3) ℚ` with `P = X 0, Q = X 1, R = X 2`),
there exists a unique `ℚ`-derivation `D` satisfying Ramanujan's differential equations
`D(P) = (P^2 - Q) / 12`, `D(Q) = (P * Q - R) / 3`, `D(R) = (P * R - Q^2) / 2`; under `D`, the
modular discriminant polynomial `Δ := Q^3 - R^2` is nonzero, satisfies Jacobi's exact eigenvalue
identity `D(Δ) = P * Δ`, and all iterated derivatives `D^[n](Δ)` belong to the principal ideal
`Ideal.span {Δ}` with leading P-power congruence `D^[n](Δ) - P^n * Δ ∈ Ideal.span {Q, R} * Ideal.span {Δ}`
?(more cleanly: `Ideal.span {Δ}` is a non-trivial `D`-invariant ideal: `∀ f ∈ Ideal.span {Δ}, D f ∈ Ideal.span {Δ}`,
while `1 ∉ Ideal.span {Δ}` and `P ∉ Ideal.span {Δ}`). -/
def T_R4_3a : Prop :=
  let P : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let Q : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let R : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  let Δ : MvPolynomial (Fin 3) ℚ := Q ^ (3 : ℕ) - R ^ (2 : ℕ)
  ∃! D : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ),
    D P = ((1 : ℚ) / 12) • (P ^ (2 : ℕ) - Q) ∧
    D Q = ((1 : ℚ) / 3) • (P * Q - R) ∧
    D R = ((1 : ℚ) / 2) • (P * R - Q ^ (2 : ℕ)) ∧
    Δ ≠ 0 ∧
    D Δ = P * Δ ∧
    (∀ f ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)),
      D f ∈ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ))) ∧
    (1 : MvPolynomial (Fin 3) ℚ) ∉ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ)) ∧
    P ∉ Ideal.span ({Δ} : Set (MvPolynomial (Fin 3) ℚ))

/-- **R4.3b (Gold — Arithmetic Holonomy / Borel–Dwork Overconvergent Integrality Bound).**
Core analytic-arithmetic engine of Calegari–Dimitrov–Tang (`arXiv:2510.04156` §2–§3):
if an entire (or disk-convergent on `‖z‖ ≤ R` with `R > 1`) complex function `f : ℂ → ℂ` is
differentiable on `ℂ`, satisfies `‖f z‖ ≤ M` on `‖z‖ ≤ R` (`1 < R`), and all of its Cauchy/Taylor
derivatives at `0` satisfy `(iteratedDeriv n f 0) / n! ∈ range (Int.cast : ℤ → ℂ)` for every
`n ≥ N₀`, then `(iteratedDeriv n f 0) = 0` for all sufficiently large `n` (so `f` is a complex
polynomial of degree explicitly bounded by `max N₀ ⌊log M / log R⌋₊ + 1`). -/
def T_R4_3b : Prop :=
  ∀ (f : ℂ → ℂ) (R M : ℝ) (N₀ : ℕ),
    Differentiable ℂ f →
    1 < R → 0 < M →
    (∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M) →
    (∀ n : ℕ, N₀ ≤ n → ∃ a : ℤ, iteratedDeriv n f 0 = (n.factorial : ℂ) * (a : ℂ)) →
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → iteratedDeriv n f 0 = 0

/-! ## Track II: Breakthrough Targets Carried Forward -/

def T_R4_4a : Prop :=
  ∀ r : ℚ, 0 < r → (∃ N : ℤ, tetration (r : ℝ) 4 = (N : ℝ)) → ∃ m : ℤ, r = (m : ℚ)

def T_R4_4b : Prop :=
  ¬ ∃ N : ℤ, tetration ((22 : ℝ) / 7) 4 = (N : ℝ)

def T_R4_4c : Prop :=
  Irrational (Real.pi ^ Real.pi) ∨ Irrational ((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2))

def T_R4_4d : Prop :=
  ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)

/-! ## Round 4 O3 Hypothesis-Necessity Witness Specifications -/

/-- R4.1a: dropping `(AIL)` allows an E-field homomorphism violating `(Baker)` / `(4E)`
(conclusion level: trivial constant homomorphism `E = 1` if `E` were not standard, or `E` where `AIL` fails). -/
def W_R4_1a_ail_needed : Prop :=
  ∃ (E : ℂ → ℂˣ), (∀ a b : ℂ, E (a + b) = E a * E b) ∧ ¬ SatisfiesFourExp ℂ E

/-- R4.1b: dropping non-integrality of `r` (`r = 2`, `N = 2`) makes `x_1 = λ` and `x_3`
violate `r^r` irrationality (`2^2 = 4 ∈ ℚ`). -/
def W_R4_1b_nonint : Prop :=
  ∃ r : ℚ, 1 < r ∧ ∃ q : ℚ, (r : ℝ) ^ (r : ℝ) = (q : ℝ)

/-- R4.3b: dropping `1 < R` (`R = 1`, geometric series or `f(z) = exp(...)`? On `‖z‖ ≤ 1`,
Wait: for an entire function `f`, `1 < R` always exists, whereas on a disk or if integrality of
`(f^(n)(0))/n!` is dropped—e.g. `f(z) = Complex.exp z` has `(f^(n)(0))/n! = 1/n! ∈ ℚ`, NOT `ℤ`,
and infinitely many nonzero derivatives!). -/
def W_R4_3b_integrality_needed : Prop :=
  ∃ (f : ℂ → ℂ) (R M : ℝ),
    Differentiable ℂ f ∧ 1 < R ∧ 0 < M ∧
    (∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M) ∧
    (∀ n : ℕ, ∃ q : ℚ, iteratedDeriv n f 0 = (n.factorial : ℂ) * (q : ℂ)) ∧
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ iteratedDeriv n f 0 ≠ 0

end PiTower.FrozenRound4
